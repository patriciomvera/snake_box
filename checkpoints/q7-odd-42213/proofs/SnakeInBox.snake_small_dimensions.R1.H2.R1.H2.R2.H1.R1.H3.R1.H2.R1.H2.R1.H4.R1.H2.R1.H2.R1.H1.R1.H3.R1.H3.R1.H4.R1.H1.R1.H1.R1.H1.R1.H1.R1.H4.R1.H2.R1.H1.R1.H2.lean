import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021539) (lf 57349) (lf 57349)) (lf 1368103) (lf 141300197695649) (lf 8523833435)) (node (node (lf 86321394720901) (lf 12885450816) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 8707854109071898083468) (lf 3391763)) (node (lf 47830433718291) (lf 846777897163456660) (lf 139103053766813) (lf 3547567)) (node (lf 88521357615255) (lf 139101174472885) (lf 1621361843396968488) (lf 85771570872336))) (node (node (node (lf 872488965) (lf 15435874339) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 15369609413) (lf 141304224653501)) (node (node (lf 96217938911367) (lf 15302418532) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 8781650092566125265038) (lf 3522845)) (node (lf 13745439023113) (lf 106115288719541) (lf 52232909938719) (lf 3539287)) (node (lf 53328528793625) (lf 35738356211743) (lf 139104127590573) (lf 1335320))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (lf 828759099802157192) (lf 1035941177349128326) (lf 9445881521099734106302)) (node (node (lf 7674566190327676371080) (lf 983126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 1728661) (lf 3195179)) (node (lf 120409073885339) (lf 12819341499) (lf 1585320401457250336) (lf 3285391)) (node (lf 88521290514576) (lf 140200686117051) (lf 1076488969238724782) (lf 86871887822876))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 1794255) (lf 3326211)) (node (node (lf 15944596496389) (lf 15436021862) (lf 15944596496389) (lf 15944596496389)) (lf 12282388627) (lf 8255135771) (lf 3522871)) (node (lf 103914386186381) (lf 68723839311917) (lf 13208364209366475784230) (lf 3187075)) (node (lf 55528894341157) (lf 35738356260913) (lf 2056419) (lf 139648446742556)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885426211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724199943) (lf 9445602264933595480224) (lf 16980599003)) (node (node (lf 95118293049477) (lf 125357211287616) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 7449747535) (lf 3375385)) (node (lf 47830433718279) (lf 1396146124410372118) (lf 139103053652125) (lf 3342663)) (node (lf 87421577519247) (lf 103915996946589) (lf 1007723) (lf 100065222246416))) (node (node (node (lf 2483134469) (lf 1335403) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 15369609413) (lf 1153060609606910140)) (node (node (lf 1187857) (lf 1925187) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 53331750395921) (lf 3178789)) (node (lf 1261025489527685128) (lf 105565532897460) (lf 105785658228184424664121374) (lf 3211615)) (node (lf 35736342732825) (lf 69823350956063) (lf 1135037413930401964) (lf 12885426200))) (node (node (node (lf 4764852231) (lf 126455112319016) (lf 4764852231) (lf 4764852231)) (lf 876589) (lf 1630345) (lf 9408965512754617893054)) (node (node (lf 1204243) (lf 15435874400) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 1613973) (lf 3326251)) (node (lf 1286173) (lf 16845856923) (lf 8634112179769926238370) (lf 3457393)) (node (lf 303139) (lf 106115691307167) (lf 7449747505) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 139650057355316) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 1053962173398220994) (lf 3514795)) (node (node (lf 10182728842672787832836) (lf 1925240) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1387141674136125460) (lf 14967070875) (lf 3162431)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 1108012517094375590) (lf 3391869)) (node (lf 95119098552453) (lf 1441187619047604256) (lf 1859763) (lf 98966650126366)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 581699) (lf 9372081034554964132026)) (node (node (lf 918828892453707908) (lf 12885884992) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 6375989263) (lf 3490073)) (node (lf 47832446984199) (lf 105015642742935) (lf 53332690034719) (lf 3260747)) (node (lf 8191210140627843104918) (lf 7084401006900703232156) (lf 2056427) (lf 125353990062096))) (node (node (node (lf 11074084997) (lf 16912449571) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 56630687948871) (lf 2089087)) (node (node (lf 82209907429036952849072140) (lf 16913031292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605713) (lf 114912791199888) (lf 3211559)) (node (lf 10404369013426501156891) (lf 1531963) (lf 139652943790238) (lf 3440993)) (node (lf 35736342700049) (lf 69823216672815) (lf 8523735087) (lf 786456))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 745551) (lf 17249042624)) (node (node (lf 10403094675) (lf 17046683744) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1540282755446358038) (lf 3424565)) (node (lf 51131384569877) (lf 35738222026781) (lf 129757741859012) (lf 3391859)) (node (lf 1351843) (lf 140200551866551) (lf 1007699) (lf 13087506460))) (node (node (node (lf 9731907719) (lf 12214517814) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 7315628109) (lf 3211529)) (node (node (lf 12147925139) (lf 16912449656) (lf 12147925139) (lf 12147925139)) (lf 99517816152213) (lf 53332555816989) (lf 3309887)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 8121016421) (lf 3539325)) (node (lf 125905424130181) (lf 106115691323553) (lf 17114783927) (lf 10603905054)))) (node (node (node (node (lf 1335443) (lf 786467) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 1630403) (lf 1711436586065559612)) (node (node (lf 113809185431687) (lf 1597526) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 16040714439) (lf 3293467)) (node (lf 100066162565266) (lf 9076653869361651925142) (lf 69825498701903) (lf 3359063)) (node (lf 1318945) (lf 35738356244535) (lf 8389500973) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 828759099802173604) (lf 15503843527) (lf 1720444884026638398)) (node (node (lf 97316511015053) (lf 15301640278) (lf 97316511015053) (lf 97316511015053)) (lf 4362477585) (lf 12470404365078690807826) (lf 3326247)) (node (lf 102815008792731) (lf 4228341787) (lf 53332689952801) (lf 3539297)) (node (lf 88521357631633) (lf 96114251527134608856825886) (lf 140203773452495) (lf 1925144))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 1679555) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 15301804132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 6376104027) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 35738221977645) (lf 129757741613220) (lf 3424633)) (node (lf 1351717) (lf 140200551833759) (lf 2056439) (lf 126454307012636))) (node (node (node (lf 11342520453) (lf 12214689846) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 15906480325) (lf 3211535)) (node (lf 12147925125) (lf 846777897163571364) (lf 12839366271999406604316) (lf 3440961)) (node (lf 86440483642843358226989070) (lf 139100906021045) (lf 991333) (lf 3441023)) (node (lf 6641602578041397330052) (lf 106115557171361) (lf 2056315) (lf 10604183582))))) (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 7121298999747529801888) (lf 8523833403)) (node (node (lf 112709673787525) (lf 13087801408) (lf 112709673787525) (lf 112709673787525)) (lf 7449485359) (lf 1695823) (lf 3490067)) (node (lf 30238650343447) (lf 1499191) (lf 16980353229) (lf 3211591)) (node (lf 105014166282395) (lf 106115557073053) (lf 893035) (lf 86871082516496))) (node (node (node (lf 1409359877) (lf 15436374118) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 1876165) (lf 141304224522429)) (node (node (lf 113810124955783) (lf 15435874371) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715618958) (lf 1712209) (lf 3359007)) (node (lf 18143619751945) (lf 101717107974313) (lf 69825364418639) (lf 3178845)) (node (lf 35736342749201) (lf 69823350956087) (lf 130307497500845) (lf 11274616856))) (node (node (node (lf 1543577607) (lf 11274993704) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 1630405) (lf 9445881521099733975230)) (node (node (lf 7674638256168252850316) (lf 16912449622) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 14161584277) (lf 3244331)) (node (lf 102815008776339) (lf 12685107355) (lf 1585320401323032608) (lf 3342703)) (node (lf 105563922088092) (lf 106115691372719) (lf 1144045712696787118) (lf 10469269532))) (node (node (node (lf 13745036271623) (lf 12080472116) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 1925327) (lf 3350935)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 14967087323) (lf 3522875)) (node (lf 103914654638229) (lf 68723839311901) (lf 1108016365720846534) (lf 3219847)) (node (lf 55528894275589) (lf 35738356260897) (lf 2056403) (lf 10603487262)))) (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 9445602264933327044768) (lf 16980598971)) (node (node (lf 112710479093893) (lf 126456722931776) (lf 112710479093893) (lf 112710479093893)) (lf 4228243471) (lf 5436465167) (lf 3408153)) (node (lf 47832447000599) (lf 1396149973036613654) (lf 1826911) (lf 3162443)) (node (lf 105014032031895) (lf 139100905971885) (lf 1941739) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 13758931077) (lf 1153060609606779068)) (node (node (lf 26939175854089) (lf 983107) (lf 26939175854089) (lf 26939175854089)) (lf 4362477615) (lf 6510223377) (lf 3227941)) (node (lf 1261025489527668744) (lf 101717040857256) (lf 140202699612319) (lf 3318163)) (node (lf 53328528777241) (lf 69823216705591) (lf 1957999) (lf 548888))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 385059) (lf 1613961) (lf 141304359002305)) (node (node (lf 1812111379) (lf 876640) (lf 1812111379) (lf 1812111379)) (lf 864788446912544936) (lf 120960373522580) (lf 3244337)) (node (lf 51129505521685) (lf 9224227824150620029082) (lf 1876069) (lf 3482023)) (node (lf 319523) (lf 140200686117039) (lf 893009) (lf 100066027552796))) (node (node (node (lf 22541666230281) (lf 105565330604086) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 1679437) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 16912449643) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3211583)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 1108016365720617126) (lf 3416479)) (node (lf 125905692598437) (lf 1441187618913386528) (lf 1728691) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 1597603) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 680003) (lf 2072701)) (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 14966989007) (lf 3522841)) (node (lf 100615985488019) (lf 135801968320663) (lf 53332690001999) (lf 3293515)) (node (lf 8191210140627843104910) (lf 9298023808194401697964) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 13221568645) (lf 16912769148) (lf 13221568645) (lf 13221568645)) (lf 101716168335525) (lf 47834057990151) (lf 1720444884832075870)) (node (node (lf 82209907429036952849072136) (lf 17046683715) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4362477613) (lf 1728595) (lf 3227943)) (node (lf 10404369013426366930962) (lf 4228358203) (lf 139652943691934) (lf 3473761)) (node (lf 53328528744465) (lf 69823216672799) (lf 69826438291535) (lf 15301640216))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 745539) (lf 3162371)) (node (node (lf 14161191059) (lf 126459138850916) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 1540278906820018198) (lf 3506485)) (node (lf 51131384569869) (lf 68723839311931) (lf 129757741858980) (lf 3252619)) (node (lf 1368227) (lf 140200551866527) (lf 1007667) (lf 10469687324))) (node (node (node (lf 11342520455) (lf 12214599734) (lf 11342520455) (lf 11342520455)) (lf 15906218149) (lf 6241755149) (lf 3227913)) (node (node (lf 99516339626117) (lf 17046683768) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447589) (lf 68725987057741) (lf 3350935)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 991335) (lf 3359103)) (node (lf 99517413499013) (lf 141300197744817) (lf 16577781943) (lf 10603986974)))) (node (node (node (node (lf 1597587) (lf 1335392) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1728707) (lf 1711436585126035516)) (node (node (lf 96217938927759) (lf 786499) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 13893165199) (lf 3326235)) (node (lf 100065692762246) (lf 9076626847213796245654) (lf 53332689936415) (lf 3408215)) (node (lf 18144022470681) (lf 35738356244511) (lf 7315497005) (lf 10469212184))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 13893165191) (lf 141304358887647)) (node (node (lf 97317584773263) (lf 15435874390) (lf 97317584773263) (lf 97317584773263)) (lf 91880723694654925561987088) (lf 1794259) (lf 3457321)) (node (lf 120407194837147) (lf 8254906427) (lf 53332555735073) (lf 3162467)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 140203773452463) (lf 983064))) (node (node (node (lf 13355901063) (lf 12080300084) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 1794253) (lf 3252619)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 6241869907) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 35738221977629) (lf 1892455) (lf 3449251)) (node (lf 29140078370853) (lf 140200551768223) (lf 2023651) (lf 10469859356))) (node (node (node (lf 11342585993) (lf 12214796342) (lf 11342585993) (lf 11342585993)) (lf 8707709976289488437388) (lf 15906611405) (lf 3293455)) (node (lf 810733704834072708) (lf 846777897163571348) (lf 12839492372788972978204) (lf 3473729)) (node (lf 86441664234464075638292494) (lf 139100906021021) (lf 827433) (lf 3506559)) (node (lf 8412490009117514285188) (lf 141300197728433) (lf 8523849851) (lf 139648580960286))))) (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 30239321546759) (lf 9445602264933595545776) (lf 114248139091603012690067514)) (node (node (lf 95118293082253) (lf 12885606464) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 5436465223) (lf 3178773)) (node (lf 47830836387863) (lf 1396149973036711974) (lf 14832738461) (lf 3227975)) (node (lf 122606352326811) (lf 139101174472877) (lf 909419) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 876579) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 1613957) (lf 139104127525053)) (node (node (lf 113811198828687) (lf 15436636262) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 6510223439) (lf 3490079)) (node (lf 1261025489527685140) (lf 106115288719529) (lf 52232641437727) (lf 3277149)) (node (lf 53328528793617) (lf 35738356146207) (lf 139104127393965) (lf 12080021528))) (node (node (node (lf 2617319431) (lf 11275075624) (lf 2617319431) (lf 2617319431)) (lf 368675) (lf 13356277897) (lf 9445881521099197104318)) (node (node (lf 7674638256168252850312) (lf 17046683734) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 1810629) (lf 3260715)) (node (lf 981886983818403986) (lf 16845873339) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 105563922071696) (lf 106115691372703) (lf 7449976913) (lf 10940022812))) (node (node (node (lf 22541666164743) (lf 12080578612) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 1794243) (lf 3416479)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 16846135515) (lf 3178813)) (node (lf 103914386137229) (lf 33538661785629) (lf 1108016365720846502) (lf 3277179)) (node (lf 88255274378863047984037892) (lf 1441187619047702576) (lf 2056371) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 548899) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 9445602263833815416992) (lf 17114816731)) (node (node (lf 112711552966797) (lf 12885778496) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 6375989319) (lf 3424537)) (node (lf 47832446984211) (lf 101717107957927) (lf 53332690034775) (lf 3195211)) (node (lf 122606218076311) (lf 139100905971869) (lf 1958123) (lf 9664380944))) (node (node (node (lf 9463472261) (lf 983075) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 15369543813) (lf 1139548160517701820)) (node (node (lf 44533509398537) (lf 1597560) (lf 44533509398537) (lf 44533509398537)) (lf 3288719377) (lf 14027448465) (lf 3309861)) (node (lf 1269787) (lf 105565532897448) (lf 140202699514015) (lf 3375457)) (node (lf 53328528777233) (lf 69823216705567) (lf 8523735143) (lf 1597464))) (node (node (node (lf 4764917767) (lf 11275272232) (lf 4764917767) (lf 4764917767)) (lf 483363) (lf 1712265) (lf 17249059068)) (node (node (lf 82814444134824463330082835) (lf 983136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 52232641372183) (lf 3375413)) (node (lf 33537050976269) (lf 1548349) (lf 130307497681061) (lf 3539313)) (node (lf 417827) (lf 140200686117023) (lf 663601) (lf 105563585773596))) (node (node (node (lf 9740061023700435124228) (lf 12214362166) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 6241787981) (lf 3383707)) (node (node (lf 99516339626131) (lf 17046683755) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136010772) (lf 1810525) (lf 3244351)) (node (lf 8117414157133615939732) (lf 95507501207548606221221916) (lf 9076870067985174806694) (lf 3441021)) (node (lf 99517145063557) (lf 106115691421873) (lf 1126035161941164210) (lf 105563719991326)))) (node (node (node (node (lf 1335431) (lf 704547) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 811075) (lf 1711436586065690716)) (node (node (lf 9961593105864873598982) (lf 139650862661696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702671) (lf 16040730831) (lf 3244315)) (node (lf 100615985488007) (lf 7010591510958326464662) (lf 69825498701911) (lf 3342667)) (node (lf 8191210140627843072142) (lf 9298023808194401632412) (lf 8389501029) (lf 9664659472))) (node (node (node (lf 11074117765) (lf 17046683683) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 56630687883271) (lf 1720444884832075838)) (node (node (lf 82209907429036952849055752) (lf 17047249022) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362477609) (lf 6107619411) (lf 3260711)) (node (lf 10404369013426501148690) (lf 4094124083) (lf 53332690051153) (lf 3490145)) (node (lf 53330676293657) (lf 69823216607263) (lf 69826438291503) (lf 15435874328))) (node (node (node (lf 13355786375) (lf 105565196386356) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 12175328519692063703106) (lf 3187075)) (node (node (lf 10403111059) (lf 15301697636) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 1540282755446259734) (lf 3522869)) (node (lf 85835946946058649289785356) (lf 33539064504349) (lf 125909249589412) (lf 3375481)) (node (lf 1466531) (lf 105015642808479) (lf 679987) (lf 10469769244))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 7315496973) (lf 3293449)) (node (node (lf 10537312389) (lf 139654889193596) (lf 10537312389) (lf 10537312389)) (lf 101716973625493) (lf 53332555702301) (lf 3375425)) (node (lf 1302559) (lf 139101174472891) (lf 843817) (lf 3383707)) (node (lf 125906229502117) (lf 141300197744801) (lf 139654554501302) (lf 125354929586206)))) (node (node (node (node (lf 873787397950718084) (lf 15301640227) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774343) (lf 1859779) (lf 141304224768221)) (node (node (lf 113810124972175) (lf 1597536) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 16040845519) (lf 3391773)) (node (lf 100066162565254) (lf 9076653869361651826838) (lf 69825498701855) (lf 3424599)) (node (lf 53328528793629) (lf 69823350956091) (lf 68726792429645) (lf 10603446296))) (node (node (node (lf 7231862348606289805445) (lf 105564391079976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828755251310133384) (lf 15503777927) (lf 141304358887615)) (node (node (lf 97316510998665) (lf 876630) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783081) (lf 1728659) (lf 3522857)) (node (lf 102814874558611) (lf 8254873627) (lf 1585320401457348688) (lf 3359079)) (node (lf 106113677910161) (lf 106115691405495) (lf 131407143362735) (lf 16912449560))) (node (node (node (lf 13356032135) (lf 12080382004) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 1925325) (lf 3260675)) (node (node (lf 15944596496403) (lf 139653278580836) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 6241869851) (lf 3473719)) (node (lf 88521223397525) (lf 68723839311925) (lf 6912794663) (lf 3506553)) (node (lf 29139809902597) (lf 9371810785588751483038) (lf 2023635) (lf 10469965852))) (node (node (node (lf 756683911430455428) (lf 138550679928886) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 14832738445) (lf 3457297)) (node (lf 1237015) (lf 828761849185206420) (lf 16980353243) (lf 3506497)) (node (lf 86441664369572614550798358) (lf 106115557138605) (lf 8120999977) (lf 3539327)) (node (lf 8412526037914533249156) (lf 141300197728417) (lf 8389615707) (lf 11274616867))))) (node (node (node (node (node (lf 548871) (lf 12215148598) (lf 548871) (lf 548871)) (lf 56628540153895) (lf 9445602264933595545760) (lf 17114833147)) (node (node (lf 112710479126669) (lf 12885688384) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 6376005711) (lf 3277077)) (node (lf 30238247673863) (lf 1396149973036711958) (lf 16980353181) (lf 3293511)) (node (lf 122606352326807) (lf 139101174472861) (lf 876643) (lf 98965710602256))) (node (node (node (lf 1409392645) (lf 1925155) (lf 1409392645) (lf 1409392645)) (lf 6715398561535624495238) (lf 15369543813) (lf 1153060609606910172)) (node (node (lf 927837190414786694) (lf 876611) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622121) (lf 6510223437) (lf 3522847)) (node (lf 1261021641035644936) (lf 106115288703145) (lf 69825364418591) (lf 3293533)) (node (lf 53330676293663) (lf 69823350956079) (lf 1067481769849749676) (lf 12214255640))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 1712327) (lf 9445881518900173848766)) (node (node (lf 7674638256168252833928) (lf 15301640288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 1810581) (lf 3309867)) (node (lf 981886983952621714) (lf 12550824091) (lf 15504023779) (lf 3408241)) (node (lf 1335331) (lf 140200686117047) (lf 7449976881) (lf 92369446043676))) (node (node (node (lf 13745036271621) (lf 138550545711156) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 1925339) (lf 3449251)) (node (node (lf 29139004465157) (lf 983147) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136125476) (lf 16846151899) (lf 3309885)) (node (lf 121508719730829) (lf 68723570810925) (lf 1071983720075411622) (lf 3375485)) (node (lf 99517413531813) (lf 1441187619047702560) (lf 1859795) (lf 92369580261406)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 1597507) (lf 17114816699)) (node (node (lf 918828891648401540) (lf 15772155968) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468943) (lf 7449731143) (lf 3473689)) (node (lf 47832447049751) (lf 101717107859607) (lf 69825498701915) (lf 3244363)) (node (lf 7010483411371519295630) (lf 139100905906333) (lf 1925347) (lf 9664462864))) (node (node (node (lf 10000343173) (lf 1335416) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 1630279) (lf 1153060608667254972)) (node (node (lf 82209907356971112272592904) (lf 16912449603) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416605737) (lf 14027432081) (lf 3326245)) (node (lf 10404368998033204142098) (lf 105565532881064) (lf 139652943790286) (lf 3408225)) (node (lf 53330676293661) (lf 34638307647519) (lf 8523735119) (lf 704536))) (node (node (node (lf 4765048839) (lf 138549740404776) (lf 4765048839) (lf 4765048839)) (lf 876603) (lf 114362498449544) (lf 17249059008)) (node (node (lf 10134659219) (lf 16912449632) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 1540282755446358086) (lf 3391797)) (node (lf 51129237020685) (lf 35738222026805) (lf 130307497435301) (lf 3359091)) (node (lf 811043) (lf 105015911309471) (lf 1657385143260282928) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 13087719478) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 7315529805) (lf 3178761)) (node (node (lf 10537312403) (lf 17047576702) (lf 10537312403) (lf 10537312403)) (lf 101716973740197) (lf 68725987057755) (lf 3277119)) (node (lf 8117414157133615939724) (lf 95509714830349899919622172) (lf 843877) (lf 3506557)) (node (lf 125906229469349) (lf 106115691421857) (lf 17114783975) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 1335382) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 1614019) (lf 1711436586065690684)) (node (node (lf 87420906365063) (lf 704579) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 14966972615) (lf 3277083)) (node (lf 86871553228934) (lf 9076653869361651925158) (lf 53332690001951) (lf 3162451)) (node (lf 8191210140077751713934) (lf 1564735) (lf 8389501005) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 17046986878) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 12027736546106338197510) (lf 1720444884831944766)) (node (node (lf 88520417992845) (lf 786518) (lf 88520417992845) (lf 88520417992845)) (lf 3288670225) (lf 5839151123) (lf 3309863)) (node (lf 87421711769747) (lf 8254890043) (lf 53332690051105) (lf 3514795)) (node (lf 53330676293649) (lf 96111964126363120197550110) (lf 110621361574202983892762670) (lf 876568))) (node (node (node (lf 10134610055) (lf 12080144436) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 1695949) (lf 3195139)) (node (node (lf 14161207443) (lf 15772450916) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 1794139) (lf 3359031)) (node (lf 85837127537679366701088780) (lf 68723570860085) (lf 1062975421309026468) (lf 3408249)) (node (lf 1859747) (lf 140200551833775) (lf 1666398938913718322) (lf 125354795368476))) (node (node (node (lf 9731907717) (lf 126456051843126) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 15906513101) (lf 3326217)) (node (lf 12147990677) (lf 103915996881045) (lf 68725987057693) (lf 3408193)) (node (lf 52231030448159) (lf 103916399665309) (lf 8121016361) (lf 3408255)) (node (lf 125906229436549) (lf 106115557171377) (lf 3080313) (lf 126454441230366)))) (node (node (node (node (lf 1089541) (lf 15302156388) (lf 1089541) (lf 1089541)) (lf 100617059360903) (lf 1679557) (lf 141304224653533)) (node (node (lf 113811198713999) (lf 15301640259) (lf 113811198713999) (lf 113811198713999)) (lf 16040583343) (lf 16040714383) (lf 3490077)) (node (lf 18143619768341) (lf 9076653868811560468630) (lf 69825364451415) (lf 3490135)) (node (lf 35736342749209) (lf 35738356211759) (lf 139104127590605) (lf 286744))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 127007486173319) (lf 140204578824383)) (node (node (lf 6493974569610265067656) (lf 1925206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 14698569875) (lf 3162411)) (node (lf 120407060603027) (lf 94905178124558541550665754) (lf 1585320401457348640) (lf 3228009)) (node (lf 106113677893777) (lf 106115691405471) (lf 140203773255855) (lf 17046683672))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 1695939) (lf 3293443)) (node (node (lf 29138736029715) (lf 15435915366) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 6376087635) (lf 3506487)) (node (lf 103914654638235) (lf 35738221912093) (lf 61029808136231) (lf 3539321)) (node (lf 55528894308389) (lf 1581121) (lf 2023603) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 15906480269) (lf 3522833)) (node (lf 30238247673875) (lf 846776247694688404) (lf 14832853149) (lf 3522881)) (node (lf 86441664369572614550765582) (lf 106115557138589) (lf 991273) (lf 9663873040)) (node (lf 8412526040113556504708) (lf 141300197695665) (lf 8389615675) (lf 11275624488))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x133a302c5890c09 0x21da47bc4310a26 0x141c3ee48f98ae6 0x23ee1a6835b0c5a) (w 0xc5618a85df0639 0xc76346875b0e61 0x3cc0f983890601 0x23f616c83188e63)) (q (w 0xecc47fc5fb0c6d 0xf041e582589203 0x240e2e886368783 0x1a24336871909a9) (w 0x241e28b8129120b 0x1c62484c51709a9 0x1dd436b490b8eea 0xc1c487c689121b))) (q (q (w 0x2402488c2cf024a 0x1dac3b449018a3a 0x185448ac72f1227 0x167427989178a7e) (w 0xec410183048b3b 0x1aa436181e504a2 0x194c32c86550cb6 0xa8405349198012)) (q (w 0x177c2f48564814f 0x5cc1a181469237 0x242c344414782d6 0x174c183491d89a2) (w 0x1de436f891f8c6e 0x1c7438f86670cd2 0x24862ea84d08ccf 0x43c491c2cf060d)))) (q (q (q (w 0x249e3038626924b 0x1d9c494c7750ee5 0xbfc11a82fa9257 0x24b607182e8846b) (w 0x512497c5d506b6 0x24220a2c2e105be 0x1d0435a4909820a 0xefc1e482588d6b)) (q (w 0x1a763b5869c9263 0x1dd43aa49338e5e 0x18aa49ac5f70ee6 0x1bda49bc6070c96) (w 0xe0449b49398ed6 0x24f63ba872c9277 0x25062a0893f8ee6 0x1d3e336874f0bad))) (q (q (w 0x2242368c75b0da1 0x250e47888f30c96 0x86c4a2c3d90629 0x17c41ec8318928f) (w 0x1c6649e87189293 0x1cdc39a493d899e 0x15044a6c6fd1297 0x254649c86ce929f)) (q (w 0xcf6270833d0269 0x138644a894910d5 0x254e33286cf05d5 0x133c4aac5d10c65) (w 0x2566303862892af 0x1bd24adc3a30c6d 0x15c4463495d8eea 0x258648686f492bf))))) (q (q (q (q (w 0x9624b1c1e704b1 0xa1c18249658586 0xb3c17542878516 0xa2c248809492cf) (w 0x1a7e334869e8923 0x1cd42fb86690eb9 0x1b1c39587128cd3 0xbea39ac25108aa)) (q (w 0x25ae078896985ba 0x1b224b6c0f10039 0x1d5a364c2510cc6 0x17dc4b7c6cf0ed6) (w 0xc624b3c96712e3 0x86418a49738be2 0xf042024975878a 0x18aa4bbc38103ce))) (q (q (w 0x182c12c4979871a 0x25f6134825892f7 0x724bfc76b0d9d 0x1b4a456c82f115a) (w 0x15e43d949818e6e 0x261609b801c9307 0x9624c3c2130629 0x25743b943d187a2)) (q (w 0x25764a883ea8ee7 0x26260e881d30479 0x1be44c5c75b0eb1 0x1cf63ba873c931b) (w 0x263e2ee85eb0635 0xbb4369869f02a9 0x264e2f8831a9323 0x8fa363c6c704a1)))) (q (q (q (w 0x4fc2754995843a 0x79c120413f897e 0x240c26844bf8586 0x266627b815a932f) (w 0xc224cdc96107cd 0x1db2336c66d0dae 0x1d6c3b646d18da2 0x25b607c896c8daf)) (q (w 0x1da24cec92b0c2d 0x267e1f389399272 0x63c24b84e90a5d 0x108c2aa44e9832a) (w 0x268e2ea82e89343 0x1c724d2c1a70f39 0x269e3bc871d8eb6 0x1b6e3bc875b0db5))) (q (q (w 0x19624d4c637060a 0x26ae00486c30ea6 0x15442aa82730b51 0x9b41398240935b) (w 0xe2c12c49af8b52 0x26ce27684ca9363 0x5121bcc3791361 0xc640ca81970372)) (q (w 0x26d64a585409363 0xbf24dbc9150c31 0xb3c173496392c6 0x26ee16c82fc9373) (w 0x15424dec515099d 0xe8c1f449bf8b3e 0x270e2cf85529383 0x9624e2c2cf0609)))))) (q (q (q (q (q (w 0x19821bdc37b071e 0xb7406c46618cc6 0xf3c13782588cc7 0xb6447e82fd05f6) (w 0x272616f85ec938f 0x1b7c38fc7370e3d 0x3b607689689397 0x27124b4c2df04b1)) (q (w 0x17ec30c49cd8746 0x274648a8542939f 0x274e29f894d07cd 0x186249ec93d0a7d) (w 0x25441f3499f933e 0x26dc29f495185d2 0x275638c853e936f 0x185a4ebc60f04b1))) (q (q (w 0xd741f589d99272 0x272e4e5830893b7 0x277608582cf09aa 0x1a2a483c105120d) (w 0x19ac34949df9226 0x102c1c189308d27 0x15024f0c1bb081a 0x196400449e38956)) (q (w 0x4e40c846598cb6 0x279603581288cb7 0x74c11089690631 0x27a616c82f893cf) (w 0x1b8235ec66b0d79 0x85c12c46e18cd6 0x5be09c816e93d7 0x942335c66b0da9)))) (q (q (q (w 0x1b0c12846d59356 0x26ae2e886148d87 0x962387c70f08a9 0xddc12c49ed86e2) (w 0x24e430d43778712 0x17941a2896293df 0x1d2c3a449638b22 0x27c609d84ea8e93)) (q (w 0x4aa4f9c60d0a56 0x1dac34549f580c2 0x9bc17d49f78d9e 0x27ee2e9895a93f3) (w 0x1f324fec5a10aa5 0x18da4ffc1b50356 0x194c0044a018ba6 0xf1420146538caa))) (q (q (w 0x280e06b85ec8cab 0x14fa35dc74b0d75 0x272c2694a058356 0x282607e84d4940f) (w 0x100a4ebc59113ad 0x6844834a0b837a 0x1a363ad868c920f 0x2836092875b8df2)) (q (w 0x1902507c3a10615 0x174c3194a118c0e 0x285608287ea9427 0x150250bc2cf0611) (w 0x17541844a198b92 0x10b42aa4a1b89a6 0x287e2ea84d2943b 0x65a510c2b507d5))))) (q (q (q (q (w 0x1d6c094415f82be 0x1922511c3eb0eb7 0x3940954a2587b2 0x28a609b816c944f) (w 0x1862515c0850185 0x1da4516c2e90ba6 0xba2332c6650d9e 0x2612367c6911302)) (q (w 0x13140b9816d0102 0x1c642a044c58992 0xb3418c44c989aa 0x210c28a88508ed3) (w 0x12f417085ec9303 0x3bc09b80d8930b 0x28be25e82e101b3 0x28b2518c3d30c91))) (q (q (w 0x150a516c76f0da6 0x5b2519c3e9129a 0x165430a4a358276 0xd241a385ec946f) (w 0x16641b38616868f 0xd0e1a183928693 0x134a1c9c60f1461 0xdf44f64a3181fa)) (q (w 0xfa44b0830a93db 0x283650683ea92c3 0x28e629383a90c6d 0x28ee00c8015022d) (w 0x102c20382c113d9 0x103416383c0947b 0x26c0624a3f880e 0x290e2d686329483)))) (q (q (q (w 0x2916006800b022d 0x962523c08502e5 0xe0c12c4a498b76 0x13843f6438386e6) (w 0xc6a270c0fd020a 0x170a525c05b00ba 0x9c40b94a4d8932 0x16cc2da8734949f)) (q (w 0x16d620c896c8b67 0xe0a4b6c5470ac9 0x2946205840d0786 0x185a529c3cd0fd1) (w 0x10bc2b64a558b2a 0xc6a52cc5ab14af 0xa442054a5b81fa 0x29761be89ed1262))) (q (q (w 0x101c20682c71261 0x298604d82a294bf 0x27b452e89310582 0x15a252eca5f06fa) (w 0x29961008a63885e 0x1d62533c221062d 0x1d6630c86d78dae 0x962534c90b0ea9)) (q (w 0x4e41a54a6b877a 0x17c41e3831694db 0x29c609c816c94df 0x15a24bec29312f9) (w 0xfec5204a7380aa 0x29de2f482f894eb 0xbf253cc5ef0ad1 0x19840044a7b8bd2))))))) (q (q (q (q (q (q (w 0x29f604d81948cc3 0xf7253fc0970189 0xf5c1e843dd8682 0x2a060fb82fc87a3) (w 0xb6447e82990635 0x2a163b986389507 0x23f2543c5f314cd 0x2a0c1ee4a898be6)) (q (w 0x27e417e43dd91fa 0x1bfe38086fe93f3 0x1342545c03502e5 0x269e2938a39134e) (w 0xbec54189c707b9 0x17c447e43dd85b2 0x27425048fd878e 0x4740098118938f))) (q (q (w 0xe141ba82588233 0x2a362ba88e0823b 0x2a3e08e82971421 0x23fa353c7010d4d) (w 0x26341f4499d933a 0x17842ab4a918bee 0xf4c3214a938c4e 0x191a54ac9d704b2)) (q (w 0x23fa322c6450bb2 0x127c05346478a4e 0x16462c88610814f 0x1702220c4190881) (w 0x10742a445c18b1a 0x89e0e982268a93 0x169a2e1c58d0b85 0x162c2d445a78b16)))) (q (q (q (w 0x7ee0e881fa8b53 0x7f20fcc1d103f1 0x7440ff41fd83a2 0x184619088fc83ff) (w 0x293247ec1d112f9 0x72c108497d8b1a 0x83e0e5820e8423 0x10da25cc4130971)) (q (w 0x16142db44378822 0x15162c385448b6f 0x25d20f2c1c903c9 0x1cc4ca4975822a) (w 0x12fe19384be932b 0x279a507c10f141d 0x162c4d749e78be6 0x138608584e0935f))) (q (q (w 0x2a3a526c1bd14bd 0x16142d94a5f87f6 0x29760de8a5c8b67 0x13124bbc1d112ed) (w 0x72448c44c5882e 0x197e32f80089233 0x2232bc6570011 0x1a0406640098cba)) (q (w 0x33634180cc8cbb 0x942340c6bf04a1 0x1b1412846838d82 0xcfe371833e84a3) (w 0x115235fc70b08a9 0x1c4422a46c18e1a 0x1b8e38984548d8b 0x12e222ac71508a9))))) (q (q (q (q (w 0x1cec2a244b98e2e 0x175e3a885d68a8b 0x1a8a302c7650c09 0x1dac32e46a38eea) (w 0x175e3b585d68cbb 0x1a4233ec74b0cf9 0x1cdc35246918e6e 0x33639b80cc8d4b)) (q (w 0x19fa350c7010d41 0x1c0419f467f8e02 0x1ba63b086e8867f 0x1afa340c7610d01) (w 0x1d8425c46bf8ec2 0x15163b085448973 0x1a0a32bc7630cad 0x1d8c36046838ec6))) (q (q (w 0x19ce3a986728d83 0x1aca355c7530d55 0x1d4c38246b38ea6 0x1c163a9873e8e03) (w 0x942004c7410011 0x1d0436242518e82 0x19d639586748d8b 0x1a6233dc72b0cf5)) (q (w 0x1cac38346998e56 0x1c2e39587268e0f 0x1b8a32fc72b0cbd 0x1bcc35746e38e56) (w 0x1a6e379869a8d5f 0x19da35cc6f30d71 0x117c00e46778de6 0x106e20d801c88bf)))) (q (q (q (w 0x7220bc4170039 0x103c00e46f3901e 0x106620c801c881f 0x7220ec41d0039) (w 0x119400e445988b2 0x1c36420801c88cb 0x72388c8a10039 0x22c400e47139106)) (q (w 0x1c5e45a801c8e2b 0x72393c8990039 0x229400e472b90de 0x1cee3d6801c8e6f) (w 0x7239fc89d0039 0x1f4400e474190b2 0x6e00d8468803b 0x11a23a5c81308d1))) (q (q (w 0x5c23440118022 0x11a6415874a802f 0x1bca2a4c1d70a91 0x204420746f3838e) (w 0x10760eb841c881f 0x15123a5c32512e9 0x1ffc3864545839e 0x1c4640f87108e1b)) (q (w 0x1c52389c80b0e25 0x20dc38b47159066 0x1c9e40b87268e2f 0x1cda395c8070e55) (w 0x1e8439d47379046 0x1cfe40d873e8e77 0x723a0c8030e81 0x279c18a401d8f8a)))))) (q (q (q (q (q (w 0xfb61f68a5e8ea3 0x13123a9c32712ed 0xb4436a44c58372 0xba40ee86d585a6) (w 0xc40fd476185da 0x22b20fdc2fd13f2 0x23a400880170036 0xe8408783068ec7)) (q (w 0x1dae2f985688ecb 0x1b8418347758436 0x9dc31547ad8efa 0x7fa407c5a70fa3) (w 0x8744ca823d04d2 0x205e1d989249027 0x183c4fc839505f5 0xb7417e43958bca))) (q (q (w 0xf444b9482383de 0x149429086e29057 0x21660f682fc9083 0x2372437c57910bd) (w 0x15e443a48838af2 0x22762bc88da9133 0x22861ae83630f91 0x17da407c80f0c4d)) (q (w 0x86c2b248a5931a 0xfb41e5840a9163 0xb1c53543ed823a 0x22d620684070582) (w 0x18aa4bac3c30815 0xfb420349778a0e 0x11ec13985a687db 0x18ac136897a931b)))) (q (q (q (w 0x181c321497b8c5e 0xb1c1608258932b 0x297e07f865893cf 0x29ae25284a708a9) (w 0x14fa547c0e10255 0xb6c53645118a22 0x2a6603888ac952f 0x20bc47489e70f29)) (q (w 0x2a7604b872a9537 0xc1a54fc93f0a7d 0x2a8e07f8aa185ae 0x2a962bf857b11b1) (w 0x1faa553c50f0a7d 0x1fea554c87f079a 0x2aa655483c5078e 0x2aae314847b0b4d))) (q (q (w 0x18aa556c5d5060d 0x243434aaf8c16 0x2a9e2788aa68d0f 0x2ac63c581b90f99) (w 0x1c4a559c0dd0cbd 0x2ad600880170036 0xc2255bc5d30609 0x5c38b4ab9840a)) (q (w 0x31a55dc8ef0022 0x265255ec08100ee 0x1c453f4abf8c96 0x2b061e6840894ff) (w 0x44561c4ad018d 0x2fa562c08100ee 0x2b2604b8ac7810a 0x18da565c4a70a85))))) (q (q (q (q (w 0x41c52f4acd875a 0x26ce06d89b294bf 0x1e0e0df81bb0f05 0x247a567c103060d) (w 0x1ce439686e11252 0x2b462fd8a54923f 0xdb635f86e506d9 0xccc1dc82510ddd)) (q (w 0x2b562c4861495a7 0x22b256bc5ff0c31 0x18d256ccabd14fe 0x18e256dc2810506) (w 0x2562141c2810506 0xb641964add8c96 0x2b0256fc30105fe 0x2adc56d4ac18376))) (q (q (w 0xbea55bc28104fe 0x2982570c2d90642 0xf644ca4a6187aa 0xa0413f830a95c7) (w 0x2b562c18ad484ff 0x2b5a572c25f0c35 0x1a1c0754ae786a6 0x1a1e1c08ae081d7)) (q (w 0x27a2574c6930ebd 0x1012575c3210702 0x37427d4aed878e 0x1c3c36286590e4a) (w 0xbfc2f2862a95df 0x16242c2863295e3 0xe5c1a683e695e7 0x12243194af58c56)))) (q (q (q (w 0xf9a244c5190a82 0xec20b4af7873a 0xd4c1cd83e68077 0x2bee110831e95f3) (w 0x4400d80170e21 0x2b961308ae495fb 0xc2257fc6510c85 0xe5c31b422b8456)) (q (w 0xee0e8803a9603 0xfa2447c88f1569 0x40c1844ab5874a 0x2c1618e81289607) (w 0x1b1a57bc35315ed 0x1c9a153c2a7055e 0x22fc00d8011002e 0x1c9e4948636855f))) (q (q (w 0xeea45fc1b915b1 0x17843244ad98dde 0x1a3437c83e6960f 0x2a1654283e89613) (w 0xc1a585c60b0c59 0x27ee486892913f6 0x2b82586c3cd0c89 0x1d8a587c37f01ee)) (q (w 0x16ac3194b118a06 0x240636d89009627 0x26da54fca9f11fd 0x5c01d4b158bf6) (w 0x2c5e2f085648077 0x267e27b8363133d 0x1b8a4ecc9d907cd 0x2aea58cc5190a1e)))))))) (q (q (q (q (q (q (q (w 0x14fa477c8ef0036 0xa7c4f64abb929a 0x6f45268a5d147a 0x29762548542947b) (w 0xbe258dc4f70a7d 0x150258ec1d503a2 0x2c860958b1f863a 0x2c8e37a890d060d)) (q (w 0xd8c4cf83e70ba6 0x16644f783ea933f 0xe8c4fd49ef86c2 0x158c14d822693f7) (w 0x163c2a442278ad2 0x27ec37a83e88a93 0x13942c849fb8746 0x14fc49f863289cb))) (q (q (w 0x2c962fd8632927f 0x299a593c08702e5 0xddc17d4a6787aa 0xc8c43a4b2981ee) (w 0xaa455a4b2b908e 0x40c1d08306956b 0x40c1d0817e965b 0x2cc6030823a965f)) (q (w 0x82e1cf820b0609 0x297c182c20d0611 0x2cce36386c30cbe 0x2cd603780750e25) (w 0x212259bc6690a7d 0xa9411f4b398ae2 0x84c1eb83169677 0x31401680c2967b)))) (q (q (q (w 0xac615883ea967f 0x185a28dc51b0a81 0x252c3ae4b4186ba 0x6ac27b89169687) (w 0x2d1e2a784ca968b 0x30c062802d0121 0x24624b8440805b 0x133a5a4c5f11421)) (q (w 0x17c41f64b4b8a16 0x14c53943ed878e 0x2d362e884d094e7 0x1c6629f871909a1) (w 0x211a5a7cb430a81 0x192c1f64b518af2 0x2d4e3258a1087db 0x18e25aac09b031d))) (q (q (w 0x174438c4b578b5a 0x186a5adc9b716b3 0x145c2a049d193a2 0x4543864b5d834e) (w 0x3c43864b5f8226 0x279c4f04b6181f2 0x141c49b4b6386e6 0x1643864b65870e)) (q (w 0x2d9e18c8317019e 0x1c3a5b4c5af0c65 0x2d8c5264b6b8d56 0x27a41de88fc96c7) (w 0x61c0c6816a91fb 0x63625a8718830f 0xfaa5b6c4ef0a1a 0x134a572c36115ca))))) (q (q (q (q (w 0x29a42fb4b6f8216 0x104c2088b6f14d3 0x2dce2bc889e96e3 0x17dc5bac90d0ea9) (w 0xb3c5bcc30716ef 0x2df62a385ec96f7 0x4925bfc1ab0a85 0x2e0e0d58b8181c6)) (q (w 0x199a5c2c1b50249 0x6525c3c5150746 0x278a5c4c6450542 0x1d542fb41a5834a) (w 0x225c5b787aa9717 0x104c20887551216 0x9443024b8d8bee 0x2e3e4c585f68c0b))) (q (q (w 0x21b64558b8d10d9 0x158a5c6ca6909a5 0x2e462f785b90872 0x26f25c9c57d113d) (w 0x2e56209841114d2 0x18b25cbc75d0bed 0xe143144b998a0e 0x17da5cdc5a10c0e)) (q (w 0x1aac0f24b9d8eae 0x2e860df80c4973f 0x15625d1c5471341 0xb3c5674ba58846) (w 0x2ea659183e6974f 0x2e9a5d5c5fb12b5 0x11e42d34ba78766 0x1a9635286de975b)))) (q (q (q (w 0x40c59683a102fa 0x2ec62118550975f 0xba25d9c10b0251 0x36c1744bb5859e) (w 0x2ee60d989e2976f 0x29e25bcc5d316f1 0x29e621e8547043a 0x2e5a5ddc1a907cd)) (q (w 0x2ef60948b978d22 0x256a5dfc19f07cd 0xfaa5e0c5fb126a 0x9e42d448a5914a) (w 0x2f161d183e49787 0x2f1e16783a3060d 0x9dc2d44bc98216 0x25064a086389797))) (q (q (w 0xf9a5e6c087018d 0x145c29f4bcf835e 0x2f4e10e823c97a3 0x8f25eac35b07cd) (w 0x1bfc1f54bd78436 0xf443a84bd9856a 0x2f6e43688a91022 0xba25eec21b0635)) (q (w 0xb842074bdf859a 0x1dd40f8831f087a 0x9cc5ed832f0466 0x17c42a385550aa2) (w 0x9f43024bdb90da 0x96419b835d06b2 0xb3416f85d705ce 0x203420988a91022)))))) (q (q (q (q (q (w 0x21b42298415114e 0xc7c119832e866f 0x764139833712e6 0xb8c1ef85550aa2) (w 0xcde43688b30be2 0xc7c2d582010ac1 0x10442f085e90c92 0xcdc43685f1082a)) (q (w 0x108c1ec8bdb1146 0xf7c43689bd1166 0x133c28580fd05c6 0x104c26981050fde) (w 0xcde44b87ab0822 0x114e2b2897d0ad1 0x19ac3ab83371135 0x1d54485873d0ebe))) (q (q (w 0x289219bcb730bee 0x145444d45618be2 0x20fc19189491166 0x3f408287ef0aee) (w 0x1d5448584d3099e 0x1eac20984110bee 0xcdc42b82d9112e 0xf6418f460590da)) (q (w 0x2e5444d473d8be2 0x50c1a54a25912e 0xbcc12c89d7081e 0x151c4d081f503ee) (w 0xf6416c88a91022 0x89441f8b9310da 0x25cc39e83230442 0x3f451288b307b2)))) (q (q (q (w 0x21b419b885705b2 0x10445c686051146 0xbea19bc8970826 0x4145c646058646) (w 0x104444b83370fde 0x26ea19bc7ab0826 0x103a454c32303de 0x17a417089a103e2)) (q (w 0x2aa43f789730e96 0x26f448480fd1166 0xc0c209841109a6 0x29a443683250f56) (w 0x103c2bf883e881f 0xcdc44088971136 0x22cc4a387ee881f 0x26f448488a301fa))) (q (q (w 0x225c44d857109a6 0x20fc3aa83251216 0x103c44f857d0bee 0x104c20883371102) (w 0x8f219bc7ab10da 0xd741f3440f80f2 0x225e49083088fdf 0x170a44fc3d3152d)) (q (w 0xb6c17c4297852e 0xaf44b2494783de 0x26ee2f9831692cb 0x1152512c5ef0ac5) (w 0x272254bc47109b2 0xec439a49c98be6 0xe343e64b8d8756 0x2e562a387749727))))) (q (q (q (q (w 0x24fa4e3c4ad138d 0x6d44d24bdb8bf6 0x9641bd8b0a934b 0x5c00d873a9617) (w 0x2d223dcc7b90022 0x24841834b4987a2 0x2f86485890d0216 0xba25f1c19b1701)) (q (w 0xb1411d46d58daa 0x25925f2c07503d2 0x17840dd840914da 0x2ae40f24be78bd2) (w 0x1b0c32f86ab0222 0x99430d4ab98d8e 0xa8424f85c097d3 0xd9c5f482e68b83))) (q (q (w 0x134a5f4c91312fe 0x1b844858309009e 0x2fae088875f0eaa 0x265a5f6c485086d) (w 0x2fc61d18bef8a2a 0x29a426889351205 0x26da49ac5270752 0x1352534c4f706c6)) (q (w 0x2c240924bf3885e 0x280e2a48a029613 0x4aa5fac0f910b1 0x2fd43794bf795d2) (w 0xc6c10c80f117f3 0x8f25fdc32305b2 0x20d25fec1ed005e 0x23f41e88809126a)))) (q (q (q (w 0x8fc3f182f703ce 0x14408a8815047a 0x71c1888bfd0de6 0x3f4191882d104e) (w 0x1645fc48fd819e 0x2fec06788fd062e 0x207247ec32305b2 0x2ffe0f78bfb8ae2)) (q (w 0x2ff43798051047a 0x208419180cf0626 0xc4e41688fd0be6 0x17cc4108bff1059) (w 0xf0c4c34bfd91fa 0x71c5fe82f913da 0xc4c19182d9104e 0xa94030824097fb))) (q (q (w 0x1bfc34983eb0256 0x1f0c0d485f70ebe 0x36c41381c706ee 0x20b45fe88090f3e) (w 0xc8c16c82f9069a 0x3006149823897fb 0xc8c5fe8213062a 0x41449a43138626)) (q (w 0x20845ff8312926b 0xc4e41688fd0be6 0x1f0c4e784f71031 0x71c1bc83771062) (w 0x23f61a68913104e 0xc5408981150de5 0x7b447e821307aa 0x17dc3ab82fb05fa))))))) (q (q (q (q (q (q (w 0x20b4189832305b2 0x44c08a8bf891fb 0xb6447e88351292 0x280c08b48fd8646) (w 0x25cc18b80590436 0x1d7c37f83e7072e 0x71c1a689630bee 0xc4c454832305b2)) (q (w 0x24d441a85f1033e 0x1e7c41688fd0fc6 0x86406a811692c7 0xb644b182fa822f) (w 0x17c459e83130646 0x23f43f18935106a 0x1e7c191882d05b2 0xc8c16c8bf48fc7))) (q (q (w 0x1f8e3f1881491fb 0x209c0e389ed05f5 0x2024189832305b2 0x2fec41041c78fc6) (w 0x71c1e182131376 0xc4c45487e31012 0x71e41682d90646 0x1ff2189c22112d9)) (q (w 0x71e41681c70afe 0x4aa3f1c95509a1 0x44379480980d6 0x258e2f582fc92ab) (w 0x27f24b6c10b0611 0x17dc4164a0383ea 0x2fd62bc881c967b 0x14f25fcc57f1059)))) (q (q (q (w 0x79c11c4bfb89da 0x17ec28a8a4297fb 0x7340e5896c97ff 0x17ec28a86328397) (w 0x1b840e5879e92db 0x17bc3214c038ebe 0x71c6018804980b 0x251a0e3cb3d102a)) (q (w 0x19321b8c32706e2 0x108c2654b3d8c62 0x301e0d08bd09807 0x300c2a385051359) (w 0x15e4410881d0846 0xda43e188270ae6 0x184c0e481cd05ce 0x15a2604c1c71002))) (q (q (w 0x7c4379821d087a 0x15e4410881d1342 0x17742f384bd0ae6 0x302406d82ea8de7) (w 0x20040e481cd0de6 0x1ff2379c82d038e 0x1bce4bf86f317f2 0x12cc40ec42f1461)) (q (w 0x1bce3798b9c9463 0x20b25cec4770aa1 0xb7c18b46f38de6 0x3026164823e97f3) (w 0x302e2fb896f05d5 0x11fc606c2790b4d 0x7240e68c0a981f 0x132a605c1c71002))))) (q (q (q (q (w 0x25c41734c118bc6 0x290615f8a409827 0x73425a86010bad 0x11b427d41cf839e) (w 0x14540da853e982b 0x1d744a58819182f 0x3066416879f0bee 0x134437483b71205)) (q (w 0xdbc0d0811f0dca 0x252c0e582e70a7e 0x1b84335890b1252 0x38c3af87550eba) (w 0x206428a8c0b0bee 0x9140e481cd1832 0x2004379824d0496 0x3066416879f038e))) (q (q (w 0x68408f83b7132d 0x1ba43858c150a82 0x9141b786e50dce 0x1454379824d0496) (w 0x9160e3880101c6 0x122424285d11379 0x11b439186bf0497 0x9140da8541182a)) (q (w 0x24a44a581cb05ce 0x1b8433581cf1216 0x1d7c3ab87550eba 0x145460585f701c6) (w 0x209440681c9039a 0x1e7c0e388010de6 0xc4a0e7cc19105a 0x73c40c42458be6)))) (q (q (q (w 0x9364b8882c839f 0x12f421e843912a9 0x20846018b950976 0x29b2189c8270ae6) (w 0x128c2a0436f85be 0x2fd42cf83128d7f 0x15fc0e587fd100a 0x141c2fb875f0dc2)) (q (w 0x38c1a687c31732 0x93417582e701b6 0x1e7c0e788350c0e 0x1bcc41881c9039a) (w 0x71e0e38801105a 0x72626a8a590fc5 0xc5418b80fd0bd2 0x169a0e5c5150be6))) (q (q (w 0x71c40a41cd84da 0x73e20a8544838f 0x2e6a126c47f1785 0x17cc53343138c96) (w 0x15165b887aa882b 0xe52372c583152d 0x67c59743958c0e 0x68e0d18ab48dcf)) (q (w 0x204a374c64b0ea5 0x67c5d746f38016 0x1d4e15989ee8e47 0x2bfa3cfc1d717cd) (w 0x118429947c38bde 0x176c2b545318a62 0x1cc37945338ace 0x15ae2c7879e8acf)))))) (q (q (q (q (q (w 0x1bce2bb857d11a5 0x1e7e426807b0f29 0x1ff642680731159 0x2aca400c1e715d5) (w 0x2d1a402c1c701c2 0x18ac3178af10bc6 0x3dc1c68507101b 0xee00d803a9027)) (q (w 0x178c1398bad0995 0xe344bc8af10c5e 0x5ca40ac50701ee 0x20863178819981e) (w 0x225a412c1e305d5 0x134a413c90d1216 0x2b8a416c4b70202 0x42c09348318be2))) (q (q (w 0x181c3258c04906b 0x235e46b8afc92ab 0x181c4b8c5f10bd9 0x27be08084d092f3) (w 0x23b436087290a51 0x110c26545299166 0xc2252cc5b50e53 0x16da533c10d05ae)) (q (w 0x145c4624a978512 0x14543fd4ab38a3a 0x14ca559cab30fe2 0x16ec3244ab58b76) (w 0x2bae27b87dc95c7 0x17bc2b6858d1491 0xf1419283148b1b 0x136c26f853c9493)))) (q (q (q (w 0x2bc62e88b6889bf 0x17da302c2d90c09 0x6c415847598eb2 0xb3c59183e48563) (w 0x147c3194afd8746 0x149c3f14b238c02 0x14842684b2f820a 0x2de431a4521820a)) (q (w 0x1c263848436968f 0x4a25b4c5e70995 0x2e6e0828b71833e 0x2ebe2a0846d0a7d) (w 0x1d822d9c1c70b65 0x71c3294761838e 0x260e380088ca7 0x198232bc1c70cad))) (q (q (w 0x71c32c4661838e 0x197e0e3865e8cb3 0x1b22363c1c70d8d 0x71c36146c9838e) (w 0x1a060e386808d87 0x942341c1c70d05 0x71c39a4251838e 0xa9e0e382a68e6b)) (q (w 0x3aa577c1c715dd 0x71c56940eb838e 0x297e0e38a5e95a7 0x2e32599c1c71665) (w 0x71c36a4b8d838e 0x71e0e38ab88dab 0x83a1d4c3a9177d 0x1c9255cc65f0d6e))))) (q (q (q (q (w 0x2efe60a87258d8a 0x2f0e45c8ba31175 0x22c25f3c65f0d8d 0x1ec3bf48b18a8e) (w 0xc6c109825897eb 0x30162ec85e50c16 0x302e03686530cdd 0x30560f2865f0d59)) (q (w 0x115260cc5150c71 0xe641534c1b8cc2 0x2c6a153c3e707d6 0x24943ce4b1b835e) (w 0xe5c1e383cd0f4e 0x5c40c28172924b 0x8fc0188238830b 0x307e2f28626983b))) (q (q (w 0x9e613c827702e5 0x30524f5c1d313d5 0x305617382e90056 0x1c3a610c32313d1) (w 0x25a2611c5130a1a 0x20ae18a882b0426 0x2f724b4c3d10c91 0x3e42654bdd8be6)) (q (w 0xb3c0858306984b 0x149c08284d0984f 0x30ae2f988b09853 0x162e2c7858b1761) (w 0x14ca2c7cab311fd 0x1742b14c2d885e 0x1c0421b4c2f8aca 0x166439a4c318e1e)))) (q (q (q (w 0x30d62f786409867 0x135261bc10b104d 0x19843724c398216 0x1c2633087089877) (w 0x282261ec5fb0c29 0x15b4504c31f085e 0x15e446b4c3f8be6 0x118c23388e90b16)) (q (w 0x17545b7445d88ba 0x43426844638612 0x162e2f78b5288cf 0x27ea474c5d5176d) (w 0x27ee28a81b50216 0x2d4e28a8b8709a9 0x1b840858aad16dd 0x2ab63aa890b0ebe))) (q (q (w 0x1cd25dbc2d9062d 0x3f418f4c41851a 0x6d41f44c43872e 0x311e1528a90988b) (w 0x185a4cdc99b184d 0x1eb431c4c498bf6 0x42c1d18b871242 0x157c4d44c4b8a2a)) (q (w 0x14545c38b531242 0x26a608583a31896 0xbb22d9c4ef0b65 0x2aec1f54b5383b2) (w 0x1eb649087ac9577 0x42c5d58c4d8cce 0xe5c6134bab8746 0x314652f86c2989f))))))))) (q (q (q (q (q (q (q (q (w 0xb9a61cc5151871 0x44c06c4c5385a2 0xbaa06cc4bd05c2 0x13bc5354c559242) (w 0x198262bc53f0a82 0x185a62cc1010212 0x290a62dc5ff06ae 0x29ac2a04c5d8bf6)) (q (w 0x1fbe0da87ee98bf 0x118a502c4f71409 0x118e0858047008a 0x318610786830d61) (w 0x318e1d3839d0d8d 0xc2a222c4450ab1 0x24843b24c658402 0x2972633c517021e))) (q (q (w 0x44432c4a5d89e6 0x194c34280e898d3 0x194084812681d3 0x31ae13186c68d0b) (w 0x3164330843509a5 0x1f8439e87c098db 0x123c5924c6f8f96 0x1102638c523099e)) (q (w 0x113c062849b012e 0x31ce5f684ce8937 0xee25c9c3811725 0xf344aa4c758dd6) (w 0x18b42fc863292ab 0x31e62ff861698ef 0x63a63dc1bb0fe5 0x17c44724c7d8272)))) (q (q (q (w 0xeda63fc31b0be6 0xd4c63c4c81851a 0x321611285689907 0x17642fc8b010631) (w 0xf0c0e98258990f 0x117418c831b077a 0x16242c3874e9913 0x76c1ac82ec8b0f)) (q (w 0x2b363018acc8e9f 0x77c16781db1231 0x323604b805e9917 0x323e30183330c6d) (w 0x21aa648c5f1063d 0xf42649c7cb070e 0x325622e83c71016 0xd5c6294c979922))) (q (q (w 0xe6c1d286c298a7 0x25614580949933 0xa2e2f883c7157d 0xc5a64dc8751112) (w 0xbb264ec1d503a6 0x154264fc1db06ca 0x4345504ca18bc2 0x328e2d081f89543)) (q (w 0x32960a8814b07cd 0x9621e0c45d0781 0x1174498425988ba 0x1ba622e86e89263) (w 0x27823a8c45d0ea1 0x11741bd49e188ba 0xdde22e837686f7 0x27b24d6c45d1359))))) (q (q (q (q (w 0x11741c149ed88ba 0x294622e8a508707 0x29321e8c45d07a1 0x117408e4a4d88ba) (w 0xde622e8378823b 0xf7254ac45d1529 0x117400843dd88ba 0x22d622e88b48023)) (q (w 0x25ea51fc45d147d 0x11744f3497b88ba 0x5e22e801693cf 0x2b1200dc45d0035) (w 0x11745944ac588ba 0x28f622e8a3c9653 0x2d8a1f6c45d07d9 0x11745a44b6388ba))) (q (q (w 0x259622e89649693 0xea585c45d1615 0x11744b4403b88ba 0x27ae22e89ea92d3) (w 0x3012415c45d1055 0x2554430445d88ba 0x25563f4885510d2 0x1d02602cad511d5)) (q (w 0x45418a4ca78022 0x32ae1cf86c69953 0x18b423f82790b4d 0x6c3954cad82e6) (w 0x181c6564caf8022 0x6ec3c04cb1871a 0x134a558cab1037a 0xb3c5f54cb3885e)))) (q (q (q (w 0x31ee63d87d4996b 0x329e00d8017194d 0x32de49889650805 0xbec37482db12c9) (w 0x1ba61c08b1d0602 0x2c76008801b0e19 0x103420383bd12c9 0x4744b28974881b)) (q (w 0x9624bac40d06ea 0x60408b4cb987b6 0x96416f834b062e 0xb9a08bc5f11056) (w 0xd643634cbb8ba6 0xd8c3e34cbd869e 0x330665d8618997f 0x169a5c4c3db1711))) (q (q (w 0x5cc3168085010e 0x12b421c844e9987 0x17bc1ed8ae2998b 0x64007872a95c7) (w 0x964044872a998f 0x5cc0b68139026e 0x28ec18d4089998e 0xafc05f4a3b83a6)) (q (w 0x5ac0b9818906f6 0x26c05f41898102 0x33260318128998f 0x222665c10517c5) (w 0x962044c80706f6 0x5b40428ccd8272 0x792667c37b02e6 0x7bc6104cd18d52)))))) (q (q (q (q (q (w 0xf541e7825899a7 0xaf41618116879f 0x20aa08bc3c7080a 0x28402f482b87a2) (w 0x5c00e405f842a 0xdea66ac0110036 0x21c0638173057e 0x9bc3174cd7895e)) (q (w 0x74c4c9880699b3 0x4143e0499383aa 0x337623b844e99b7 0x337e1ac81e105cd) (w 0x3f42708aa912e5 0xe7c4e244e1820a 0x2c722dbc5b7152e 0x5c6574a97802e))) (q (q (w 0x32be1de8258963b 0x2a42670c2d917b9 0x962671c39f0556 0x83a538c37b14e2) (w 0x299c5508ce5850a 0x1cde3ba873699cf 0x32da674c21b1375 0x100c161816d0272)) (q (w 0xdc44b28240996f 0xb0c4984ceb83de 0x32be1e18cae99db 0x33be08981150e7d) (w 0x1f6239bc41d0e6d 0x16c431a4cf18eea 0x33d61ea898699e7 0x17cc5ca897d1161)))) (q (q (q (w 0x85c10e80889163 0x33de13282e68113 0x318c31a85c707c9 0x17ec1ae86170692) (w 0xf3c32d82588b8f 0x2b6e56d83e48cb7 0xe0a67cc0fd0e79 0x10362068a51057a)) (q (w 0x294608a81131159 0xf267dc97d0ac9 0x145c3fc4cfd849a 0x3406084865e99ff) (w 0xb644fc8c8907b9 0x27e6657898687bb 0x27f2681c5c10325 0x275c44f4d0583d6))) (q (q (w 0x16ec58b489f84b2 0x2c5e10b85ef15c6 0x1d8a683c10b0249 0xae43ca4d098a56) (w 0x34360d987949a17 0x2b22687c0c50f29 0x168412c4ac980de 0x29dc4fe82589a23)) (q (w 0x9041488379128e 0x29cc5e94947847a 0x344e37f874c97a7 0x251e0f78989128d) (w 0x1322564c2c51591 0x345628984a50862 0x30ca68bc1a10e31 0x145c68b4c338b2e))))) (q (q (q (q (w 0x1f241c388549a2f 0xa2614486349a33 0xfa268dc6931735 0x16fc3244d1d8556) (w 0x27cc3b1852d1a3f 0x2ae2690c5df0bd6 0x16e43b14d23808a 0x34262968d089a4b)) (q (w 0x133a56dc3a715b5 0x16ac2994d27885e 0x6542e086489a53 0x7c421385589a57) (w 0x7c42138cfd1a5b 0x34be2ed855499fb 0x492698c1f1084e 0x292c20c4d3393ee))) (q (q (w 0x34d610083089497 0x62e65b818b02d9 0xc2465bc28515a5 0x12ac2a14d37984e) (w 0xfcc5fc4d398366 0x31cc29e43f392ca 0x34ee1ea831e98e7 0x4925a5c42f1695)) (q (w 0x142c4904d3d833e 0x350609d816a9a7f 0x306a6a1c367196d 0x15b26a2c4350862) (w 0x10bc6944d478bd2 0x6dc15c83e89a53 0xbac1ac81e49a93 0xafc12c4d4b85d2)))) (q (q (q (w 0x253c6a44d4d858a 0x23326a7c4ab036e 0x354630989430a2a 0x16ac4708c2b10f5) (w 0x18045918a4312b6 0x1fe416486549aa7 0x6640d981a10f2a 0x10d45034655864a)) (q (w 0xdec4104d55841a 0x335e2848cd69043 0x2842655c3991955 0x28462f785bb07b6) (w 0x25626abc34d02e5 0x19c62c4d598b42 0x108465086269ab7 0x941764ca18b3e))) (q (q (w 0x145441888f29abb 0x357e28b87f90a16 0xc944ba8607022d 0x34f60828d3c822f) (w 0x3586295852d1639 0x101a6b1c37b0c55 0x33b60dd89e119da 0x1342645c1dd1915)) (q (w 0x4446aa49cb9396 0x8042178a069aab 0xf02503c5650ac6 0x12744ca4d658626) (w 0x2792320c6070c82 0x2aac4bd49e58366 0x279c16082c70c16 0x6cc4044aab8812))))))) (q (q (q (q (q (q (w 0x6cc4f1831d1acf 0x35ae1a682ec9ad3 0x22d4205837513cd 0x1d82205c3c5037a) (w 0x19ac1764761993e 0xde46ac8a94916b 0xbaa64fc99507b6 0x9bc0fc4c8b9916)) (q (w 0x11ec27187629ab3 0x16ec08e8959126e 0x138e4ca858b0c82 0x265641783130782) (w 0x15526b6c2a109d1 0x1552651c5511946 0x231a213c42703ee 0x2d426b7c8450afa))) (q (q (w 0x15fc3e34d718afe 0x26244b2823e9ae7 0x35de2bf88509aeb 0x231a2c5c5bb0b15) (w 0x16ec2b24d798af2 0x35f62bf87a29af7 0x8e26bfc57f1071 0x7bc682896513d6)) (q (w 0x21226c0c54706e2 0x10e42994d838afe 0x200465789ba9b0b 0x200619382d90436) (w 0x4741c283c10b15 0x9646b685688783 0xc3616f830d1236 0x162e3b184ad117d)))) (q (q (q (w 0x5cc09d8137010e 0x169c3164d6d82da 0x280c6578b669b0f 0xc8434382d9084e) (w 0x360c41d85470be6 0xf1464e4b67908e 0x1ffc2b98b669b13 0x362e2b988d296cf)) (q (w 0x35ea3b0c27d0ec1 0x27ae2f7825913d6 0x11724dfc421137d 0xbaa22ec5e11a0a) (w 0xdbc12c4d7b9402 0x1dce3b98a0086df 0x18b26c6c1a90fa9 0x34a2280c6090a02))) (q (q (w 0xf4c65c4d298402 0x2bee1e78afa87a7 0xb2a5a4c5bb1691 0xa5606380c1052a) (w 0xc32165c3cf0ea1 0xc3616583cf0bd2 0x80e101865f1979 0xdba65cc60b1a21)) (q (w 0xdbe31685a1079e 0x317a688c52b152d 0x1940944c5f8d92 0x9642de82449b1f) (w 0x182c2cf85a111de 0x20dc315862f0c12 0x18ac65c862e9b23 0x88469d4cb986f6))))) (q (q (q (q (w 0x168466c89fc9a77 0x33661558cbc93fb 0x9126c9cbe10d11 0x5041a54d958b76) (w 0x9641e8876305be 0xdec31685a10b3e 0x506303882f1b2a 0x12bc6cbc0870901)) (q (w 0x14262cf84210a12 0x253e0db894f07d5 0x27f465c830d15f5 0x25424fec5f30a8e) (w 0x17cc69d47738ee6 0x25fc50082e892a3 0xf9437a86f71252 0x2bee1918ce087cb))) (q (q (w 0x1ba2662c07b1989 0x12d429046e9864e 0x25a62f889688a43 0x28ea384c4110e11) (w 0xc9c6754a3b83aa 0x227e1bb889e99c3 0x33f2206c3250819 0xc944ba4ceb80f2)) (q (w 0x69628e81a492eb 0xfca618c4111861 0x160c61943f387fe 0x30ce2088d4487ff) (w 0x1382643c5e5190d 0x1467344e18606 0x335e03d8cd699cf 0x22208bc64b022d)))) (q (q (q (w 0x179469040898436 0x62e0dd818a99fb 0x622690c1b91ad9 0x9cc5d64189801e) (w 0x18b42f584cb0a9e 0xc0428382fb0bca 0x20522a7c38d01ee 0x6e456448139026)) (q (w 0x2b261938d80902b 0x345a270c63109c1 0xf6c67e4bad820a 0xdbe1bd836e99fb) (w 0x31120c4c1b90311 0x341412c4d178556 0x34ee1b785e10c16 0xc7a6a2c43b089d))) (q (q (w 0x1c226b6c5d90bca 0x196a6c0c5af0b5a 0x31aa32dc3cf14fa 0x16e44e34a7d8cbe) (w 0x2e440a049c78a5a 0x6a409241418a8e 0x366621e8c8c98d7 0x35ea336c66d0d11)) (q (w 0x7741754d7b92fe 0x1bdc4948d7a9b37 0x1dcc1f34d7b8dea 0x6bc0da879a8ee7) (w 0x4a4030844e9b3b 0x14b41ed8d1e9b3f 0x36862d88a849a3f 0x1bd24d3c105134d)))))) (q (q (q (q (q (w 0x4a26d1cc4517c2 0x242c3468da588c6 0x369e37a86f9121a 0x1b226d4c0630f29) (w 0x211a6d5c2b30556 0x2322379c6f31672 0x211259cc8450aee 0x15dc4724dad8afe)) (q (w 0x15fc3f3457790a2 0x36c62bf87fe9b5f 0x20ea693cd270ad1 0x15f443a4db38afe) (w 0x17a418c457d9076 0x257c4644db58bb6 0xc7c1cb863892bf 0x15a429985e90b56))) (q (q (w 0x26f4268842f01fa 0x14542f9890b1252 0x36e608a87169b6f 0x2ba62fb8ae90249) (w 0x2abe1bc8aaf04b1 0x18aa6c5c5791b15 0xb7c4f54dbb8bc2 0xf444dd8dbd8bd2)) (q (w 0x15e440f4dbf8436 0x370e14f88b09b83 0x218269dcd951a75 0xe5c6234dc58ae6) (w 0x84c6008316988f 0x75c3108625155e 0x7bc2aa85591a5e 0x334c1c5832305b2)))) (q (q (q (w 0x371e2478c309803 0x372669e81051239 0x4926e5caa51099 0x373607e891d923a) (w 0x31124daca6b1369 0x34cc1754d7b9af6 0x1d3a699c2d30202 0xe9c6318cbd12ba)) (q (w 0x6d46998d7b0cbe 0x257603480650a2a 0x35ee6318da10d8d 0x247625b81011239) (w 0x318c6bd834f07c9 0x1a44ae81db0cbe 0x145448e82b500ca 0xd646bd43e5836a))) (q (q (w 0x2414092495d869e 0x2fb426d84ce920b 0x25726bdc7070dc6 0x424268495d99b2) (w 0x36863718d7b09b6 0x12dc6c04dcf894a 0x317a6e8c4d10fc6 0x24a439c874f1646)) (q (w 0x1a2c344869312fe 0x2a14095839d074e 0xad40da851507ca 0x272425d8762873b) (w 0x96421c860b074f 0x17cc41782450ac6 0x15444d08273137e 0x9621f2c5470846))))) (q (q (q (q (w 0x181c6ca8b91074e 0xf942d5839d11e6 0x108c4d0855104e6 0x22ac4738547137e) (w 0x372c466887b105e 0x13f42818a96873b 0x21941ce884c874f 0x284c175439d8f76)) (q (w 0x1ce4396866b1252 0x2a160388c8c9427 0x317e112843d022a 0x2552646c3c70c81) (w 0x255628585150a2e 0x15046e9c31d0249 0x375e28b81051bab 0x3766285828b1301))) (q (q (w 0x2aaa6edc3c1126d 0x1e5433581bd1ad6 0x2c842a0806b0e72 0x377646c81df105e) (w 0x1b4c062869113e9 0x4741fb82ed0136 0x102c0de8aab069a 0x377425184ab0f2a)) (q (w 0x23640ef882f078a 0x25fc4858c5487ef 0x414092868b0d12 0x23640ef83f70ff2) (w 0xa844be43f79abe 0x1504251844f0182 0x76401880351426 0xf944d08ca30b56)))) (q (q (q (w 0x23cc2a388650846 0x13b4608862a8817 0x1fe43a88c0707f2 0xe45228a13195e) (w 0x16ac0ec8273037a 0x26842058ca30aa2 0x35a43ca842307ca 0xfdc2a3899511e6)) (q (w 0x17cc4268865105e 0x2a6a1f2cd5f0f76 0x18ac20483f78c16 0x1f741e28507070e) (w 0x6840d981ab0ff2 0xf963dd83e50332 0x15441398a450ea1 0x10040de83f51946))) (q (q (w 0x151c20584231342 0x35a43ca864b154a 0x21ec1f2884d1aa2 0xf963dd839d1122) (w 0x294445682251b31 0x34821fcc0f501de 0xe1c3ca8cc307ee 0x3bc54c83f887ef)) (q (w 0x141c3ca83f701ea 0x328c01c8a8a87ef 0x151c28384231342 0x1f741c38aa50073) (w 0x1eec1f281990356 0xe761ce8891109a 0xf9620482c112f5 0xe7446643f9869a)))))))) (q (q (q (q (q (q (q (w 0x229411682ec873b 0x8b62fb875f0cd6 0x301a200c515190d 0x2ba2205cd3d063a) (w 0x142c4184751820a 0x25ee60b853f10a2 0x1f4630387d1124d 0x100431582770c4d)) (q (w 0x25ec27687d110a2 0x4943f380fd0596 0x1a4c494894b1a7a 0x17dc3af87550eba) (w 0xcbc2bf87ff1076 0x29aa200c39d07be 0x104c25a897b8cc2 0x15042528709137a))) (q (q (w 0x1fea4cac51515e6 0xe724fac7e51bb6 0xfe41764a138afe 0x26543c28025037a) (w 0x13b46ed88510956 0x49429f85410086 0x242c494894b0256 0x1d543ae86930cd6)) (q (w 0xf142fb891d0ebe 0x20e441e87e71bb2 0x10042ad8a130ffe 0x4721fcc39d0ea2) (w 0x29341a68c930ec2 0x19ac6b386850f12 0xcac2fb875f0d26 0x20ec429880710f2)))) (q (q (q (w 0xfe43f5886d10d6 0xfe61ce84010ea2 0xf14283838707c9 0x20f43f387850f8e) (w 0x6d40cc857f0ffe 0x10060d581b30342 0x1fac3c48c931499 0x100443588070656)) (q (w 0x6d40d081b30356 0x19221fcc39d07f2 0x1d861ec84018b72 0x305c29f87e10a16) (w 0x33542fb875d1296 0x642526c5f30f9a 0x3f42858319028a 0x1a4c4a581250a7e))) (q (q (w 0x7f20a2c75f0eba 0x9ec008803b1946 0x26c405b80bb013a 0x17cc0a28db5038a) (w 0x1d7c349812501fa 0x1d744a5853f0a16 0x22545ea88688077 0x35c205bc39707b2)) (q (w 0x2ee12985e506de 0x5160ea81d30635 0xea0e9c3d90c9d 0x13f460b87c7016e) (w 0x188c30f85030a0e 0x1d744a586ff09da 0x1a4c09280fd0596 0x1f9c41e85f70ebe))))) (q (q (q (q (w 0xee3ff832f0ea2 0x2ee3ff80bb0595 0x2ee05d89490c9d 0xf9c17483970ed1) (w 0xec05d87c706b6 0x1a4c335812501fa 0x1f9c2fb875f0dfe 0xcbc5098839107a)) (q (w 0x17cc1ce875107f2 0x2ee01c8d708077 0x18ca0fec24b0a81 0x174c500824b9902) (w 0x1bc417682eb191e 0x12944ca8d7b004a 0x14fc5d785410086 0x24a44a5812b024a))) (q (q (w 0x1d74349866b1216 0x24742fb875f0eaa 0x212c41c8dd910a2 0xf7c325857f107e) (w 0x1d441fc855b0076 0xe42be403b873a 0xd341ad87cb0372 0x8b6429883b045a)) (q (w 0x21ac325899510fd 0x1e240348101045a 0x359c342812b024a 0x1a4c48589291296) (w 0x17dc3af87550eba 0x1d4401d883b0fd6 0xee1fc839d0ab6 0x14f463984b514d5)))) (q (q (q (w 0x104420989bc845b 0x89421e8a8484f7 0x15f6166831e87f3 0x145426a8d810fc5) (w 0x1f1c0cc80ba8c47 0x20f40d587c7070e 0x9453e40bb836a 0x284c05d47698666)) (q (w 0x1e6a01dc03b073a 0x123c62040bb92ee 0x32bc110857c92ef 0xd341c2811d05d2) (w 0x140c3dc49b18be6 0x35f41ce4a1389fa 0x33641f4403b8076 0x36b253ecc6307ce))) (q (q (w 0xdea01dc39d0076 0x132c0b985eb082a 0x141c212808101ea 0x1fcc3c787d519de) (w 0x514165439d9036 0x3d40b941458be6 0x123438442cb8102 0x2a2e04e8194950b)) (q (w 0x2a6651782cb0e7d 0x2d32555c0470e11 0x15f251cca390a4e 0x274c174857d872e) (w 0x22443ee8d5f06b6 0xf9a4e9c21b0be6 0x224447d82e90afa 0x15f610d85f30dfe)))))) (q (q (q (q (q (w 0x1d8c3fc876111e5 0x1ce429f850b0a2a 0x274c30e861f0afa 0x13b42f980fd020a) (w 0x141c4ff850309fa 0x23cc05b84008afb 0x1f743b187f90803 0x142c28a8d5f0c3a)) (q (w 0x1bf439c853f180e 0x15f409286910d26 0x141c27e850313fe 0x15022bec5f309da) (w 0x257429f8baf1b42 0x1d8c38e894b0906 0x1dcc2d287790ef6 0x23cc0da83cf0c6e))) (q (q (w 0x22ac41788910ff2 0x4146b6839711ce 0x17e410d855b01fa 0x7223b0c6070c12) (w 0x494344890b1252 0x1d8444888f3036a 0x18bc3158d5f0c0e 0x72610d85f31b76)) (q (w 0x342432489f31a49 0x193a317c5a50c9e 0x78c46c89c319fa 0x96413e8cbd0cbe) (w 0x7641ad87dd0c5e 0xb7c31682eb05d2 0x35b416685e90bd6 0x22ac47385f3063e)))) (q (q (q (w 0x1fe40e98891105e 0x3f408281010212 0x2fca0e9c1c90436 0x193c571858d0a16) (w 0x35b4417862f04b2 0xc7c16f85eb0bd2 0x10bc3ba41e38be6 0x1f740f187f91212)) (q (w 0x17a431682e906b6 0x17cc18f8d6d059a 0x1a2448581c90436 0x78e44881b5024a) (w 0x29aa2c6cbef11e5 0x2d740be86c909ba 0x1fe415585170816 0xd641a7858d07b2))) (q (q (w 0x239c1cb8b09188a 0x24a448586a31156 0x1ce434886fd0d12 0x5f60da81250d26) (w 0x1e54205c07b0311 0x6e468546a38956 0xdbc2d588190b9e 0x15042858ae30c92)) (q (w 0x20bc2f980f50d46 0x1a8e52885930c0e 0xaac128c25115b1 0x2c24168876184ba) (w 0xd6c17482ed141a 0x239c0ba86a30fba 0x1a4c39c868f0e92 0x1a8e31881b5024a))))) (q (q (q (q (w 0x113c11d841f0399 0x1e545ca81d900f6 0x128c255842f05d6 0x145c5ae89091242) (w 0x181c31686a30ff2 0x1ce40be81e30c9e 0x49434486931216 0x72444881b503a6)) (q (w 0x5f601d821b0afa 0x23ca0e6c4fd1621 0xc7c39e83970ee6 0x17546e487f91b9a) (w 0x8ea0e9c2e9059a 0xa4c12c41e3852e 0x28343b08b088afb 0x23cc3fc873d01fa))) (q (q (w 0xb3416885150a2e 0x86c2f982e903a6 0x22440da88e705da 0x5f601d817d069a) (w 0x9641c881b91481 0xc7c16f8c1f04ee 0xf9c05683970f2a 0x128c0e4834d07d6)) (q (w 0x1fe403080fd09da 0x4ac092853f0a82 0x20bc44881b51a7a 0x72610d85f31abe) (w 0x1f7428585150801 0x141c30e81cd0a7e 0x22b20e9c5f309da 0x1e541fc89eb17ca)))) (q (q (q (w 0x17a416f82e10956 0x86c2a0864f0e7a 0x9b411d4391905e 0x187610d840184e6) (w 0x18b4135826f0475 0x2b8c16f82590c3a 0x145447986070e7a 0x3f40e983910a16)) (q (w 0x4ac09287f900c2 0x20bc44881b51a7a 0x1a444a586f70392 0x86c0be86d312fe) (w 0x5f643288cd0076 0x242c49485ab0fc5 0x1504217872d0a66 0x21ea0e4c5150992))) (q (q (w 0x25444be417d82fa 0x36ec2f285650eea 0x74e10d85f30c56 0x30720c4c0f50311) (w 0xc5c52882df12ca 0x17cc19283c51492 0x8e21c8c82f0436 0xfc4657862904e6)) (q (w 0xc945ee83150bca 0x30221f8c9750436 0x72425587950f3e 0xc94114811711e6) (w 0x35d230ec82f0436 0xe1c1ba81c100f6 0x86c19289750c3a 0x7061c888cd105e))))))) (q (q (q (q (q (q (w 0x72411f84ab0f3d 0x184c0e0894307e6 0x17cc19283df0452 0x706466882f0436) (w 0xe443fc81050342 0xec0be887b119a 0x13f42818cd482fb 0x1f5460b87e08c3b)) (q (w 0x2cda314c4ed0a0e 0x310c1f346a389da 0x2cc23b0c1a918d6 0x1dce1f5812b054a) (w 0x36da4aec0fd15d1 0x1d7c3aa866b1346 0x215444388950bee 0xf8c31a88d09347))) (q (q (w 0x35b407e8125036a 0x1dd42d5897d053e 0x18ac6dd85f90aca 0x1a4c10d85f30c52) (w 0x252c3aa89290ebe 0x29343e046298eba 0x141c27e87d513fe 0x2564315847b09da)) (q (w 0x34f41ad86290c0e 0x18a62fb875f0d26 0x181c3ba881d03a5 0x1fcc283862b1b76) (w 0x1d843b981b50faa 0xbb416685d503b2 0x86c2f9862905d2 0x1d54485866b0dfe)))) (q (q (q (w 0x17dc3af86931a7a 0x8ec03a8cee8c53 0x1e3c1bd82bf12a2 0x6c440d87d50fe6) (w 0x7643b08773036a 0xd3417482ed059a 0x1a4c3358d3d0c52 0x17cc2fb875f0dfe)) (q (w 0x10bc48246298436 0x36ec0e9877501fa 0x14543348c1709da 0x6d43a887e910d2) (w 0x14b42958ca68c6b 0x2564418862b08f6 0x1d443f486350c0e 0xacc6314635836a))) (q (q (w 0xfac1f38da11387 0x1d7c3aa86ff1216 0x15045d784a50bee 0x156c28a8669182e) (w 0x257439e49d3836a 0x140c3e8825905be 0x2844296852b194e 0xd344e988691062)) (q (w 0x6d43a887e90c6a 0x218c42b880310ba 0x36ea314c21b0c52 0x1b242b28a6b17f6) (w 0x18cc13185ab0b62 0x17542e884b505d6 0x268c28a8db7191e 0x223444085f3112a))))) (q (q (q (q (w 0x24a43af866b110e 0x17dc3ae894b0eaa 0x2dc3f645b190aa 0x301c3e689ff0c82) (w 0x141c27e80b7911e 0x2564315847b09da 0x17cc2d886310c0e 0x252c3af86ff110e)) (q (w 0x2da2d8c5f70eba 0x13b428384fd0a06 0x3f469f40b78c62 0x1f441e88c970c86) (w 0xba430382cd016e 0x252c2d8834d1346 0x1d7437f866b1216 0x221c2fb875f0eaa))) (q (q (w 0x17cc31488551016 0x2d4c3b940b78436 0xd6c5ef87608b63 0x18b45cc861c8c53) (w 0x16e40ec823b04da 0xb7c48d82eb13d6 0x86c16681d50bd2 0x10045cc461d8c0e)) (q (w 0xc7c63787e507a2 0x86c2f9861d0e7a 0x16c230ec6070c62 0x3f4030861d069a) (w 0x18a40da81250256 0x187231ac5f30436 0x49409580fd00c2 0x2a642f48a728ec3)))) (q (q (q (w 0x86c2f9873d0c3a 0x1dce3ea85070fe6 0x1dcc67780f50815 0x1d840cc81b10f1e) (w 0x102e3ea85070fe6 0x2b8c55a85d51695 0x102c1a6837b05d2 0x18d440d87f30faa)) (q (w 0x19ac4858d3d0c52 0x1d7c3aa86ff0d26 0x181c10d85f30bee 0x18d60f88a1c8817) (w 0x341443747618a8e 0x1cf42f482df13d6 0x6d43a887e912ba 0x193c205880310ba))) (q (q (w 0xec0be80b70436 0x14cc48d8a088817 0x240c31983970b56 0x17cc28a8db70ba2) (w 0x326a3b9c9291216 0x27ac31d8d050af2 0x1cf42f482df1236 0x1d4409287ed01fa)) (q (w 0x22543af86931016 0x86c2fb87550ee6 0x28bc59a861c8c77 0x2cd40c4461d8fda) (w 0x187408a81130e26 0x27fc3f6878b0a0e 0x18ec0d081b30356 0x1dcc44a875f0cd6)))))) (q (q (q (q (q (w 0x62610d85f70eaa 0x1d440928cf90fd9 0x16ec15f8a608c3b 0x1fb43c5837b0c77) (w 0x18740d081b313fe 0x6241a682e9059a 0x1a4c3358773112a 0x221c2fb875f0eaa)) (q (w 0x2dc20588551016 0x2de01d821b02fa 0x1dd40ec849903c5 0xb342f4891b05d6) (w 0x1e420c41898436 0xb840c4877514e6 0x6262f981d50bd2 0x78e20e84190ee9))) (q (q (w 0x2222205cdc31855 0xd7c363461d8af2 0x270c1f5435186a2 0x362451d483187ce) (w 0x3f44d883f09103 0x1d7c349866b024a 0xfc64ba81990bee 0x1840c48a5b024d)) (q (w 0x1d7c11f86930cd6 0xfc42fb864b07e6 0x626192821b0be6 0xc9444083c1022d) (w 0x1dcc5c541178be6 0x86c0c4885d10d2 0x2dc1928881022e 0x2de0be803b0be6)))) (q (q (q (w 0x376c55f85031ac1 0x45e43f8aa90bde 0x29f441882431979 0x35ea1f8c65f0313) (w 0x2ebc28a8189094a 0x156c60b85150a82 0x242c37f887910da 0x4243ae894b0eaa)) (q (w 0x1d7c34981b5024a 0x13f427543f38bee 0x358458e84bd0286 0x29e44df8b910e56) (w 0x151c682876113d6 0x21fc30388071132 0x34f43f5887307e6 0x17dc3af869310d6))) (q (q (w 0xec0be80b710a6 0xbac14687688287 0x12dc481804705d2 0x134426a89210fc6) (w 0x1f2c5b2887f0a2a 0x21b409281270356 0x3bc54e43f390f2 0x12ec09d8c03031e)) (q (w 0x26fc4988cc5163a 0x22642a38d050846 0x1f2c64985070596 0x6640d981ab0f12) (w 0x1fac07e83df100e 0x24a443983f3020a 0x1a4c33587551216 0x92a275c5f70ebe))))) (q (q (q (q (w 0x323c2e98a010de2 0x129417682eb1af6 0x150429f8baf004a 0x1d7c3358515132a) (w 0x252c3aa89291216 0x45a125c5f70eba 0x4aa08bc7eb100e 0x42408b84eb0496)) (q (w 0x21cc1f981050202 0x242c494814307be 0x1d7c3aa86930cd6 0x21b442988790bee) (w 0xec2ad817d016e 0xf4416f831e816f 0x50e10d8772822f 0x1cea0bec2d105d1))) (q (q (w 0x151c3b08a79130a 0x92e30389830be6 0x1d543d381430f7e 0x1d521f9c7b10bee) (w 0xea275c5f70286 0x26ea01dc0b707e6 0x16ac1cb856d0bd2 0x13543f18903085e)) (q (w 0x17cc485892909a2 0x16ac52b84ce87e7 0x1eea31cc6391206 0x2ab201dc0b70076) (w 0x2d1c2fb85ab185a 0x2434632810b1252 0x2e1442e40b78216 0x21545cb872b8216)))) (q (q (q (w 0xe8c05b8b8a8ed3 0x18411e40b790aa 0x1a4c18488350402 0x7642fb875f0dc2) (w 0x1da408582cf12ce 0x1da601d83030652 0x1a0a418c4b71571 0x2ae435884b70b0e)) (q (w 0x118c1318333041e 0x20d45da8285004a 0x19ac4858c270612 0x1d7c3aa86e10d26) (w 0x21b416789670bee 0x1f8a447c10b0606 0x240e61c88271a52 0x242c494885d12aa))) (q (q (w 0x246e085855b0eaa 0x223c3b485f707be 0x25562ad803b0452 0x6ac320875114a5) (w 0x13f4281885d194e 0x17bc5b28ddb0f92 0x200c4aa88690c96 0x156c1148769111e)) (q (w 0x8ac44747518076 0x8ae08582cf12ce 0x1b8434988351236 0x28fa3b4c55b0ebe) (w 0x1da4434864b0782 0x1ac3c3872b10aa 0x66411588391006 0x1b843498835024a)))))))))) (q (q (q (q (q (w 0x1d4419585f70ebe 0xec08583030ab6 0x1cae0778a288457 0x1d460858b851199) (w 0x209c26883b11061 0xc0c436890b17c2 0x2d4c11c47698216 0xfaa1f0c2a507c2)) (q (w 0x20c61ac82ed04ba 0x1d4601d822b0ea1 0x1b8c2a5846b0b4d 0x12d42898d4b0c5e) (w 0x2dbc26a862b0966 0x1f74000804f0a0e 0xd341ad88fb041e 0x1b0c1f586ab0d66))) (q (q (w 0x17bc41883e11956 0x233447981b50c0e 0x156c47383290ff2 0x25fc114830310da) (w 0x1a4437e890b0d16 0xe7c1cc83970eca 0xb3c1848201184e 0x1d44344890d178e)) (q (w 0xf8601d822b0216 0x42c48589291205 0xf84448462f8a2a 0x33340c943e18456) (w 0x1aae24a84930546 0xaec2c087050d95 0x173c176827d04be 0x1d140ec85ab0b86)))) (q (q (q (w 0x8ec299854b0d9a 0x10f42c985a70c5e 0x128c35580170a02 0x24c405f80c5010e) (w 0x22b410e8815012e 0x141c165872b0592 0x1f743ca87f9070e 0x6640d581b30342)) (q (w 0x156c093812500c2 0x18c41ef82290216 0x1a2215dc8cd105e 0xaee46682bb0c5e) (w 0xe5c092890f184d 0x73446686410356 0x17bc5b28ddb0fba 0x20bc15d894311e6))) (q (q (w 0x42c30983e107be 0x8ac432803b0456 0x16dc53585ce8577 0xc0c43685130a1a) (w 0x2fb426a43e18e86 0x23ec2c983e10a82 0x1c1c30382b507d6 0x32ac47982050d92)) (q (w 0x2f1c1848399073e 0x1bf439c874f184e 0x25fc486890b0e92 0x1a2434786910d26) (w 0x23340da8b850d16 0x156c473884d1122 0xaec01d82cf0216 0x12dc64543e18456))))) (q (w 0x21b428a83ab09a2 0xb3c18482050606 0x23cc2f784e28b03 0x309c1cb85811286) (w 0x1a244bf890d1216 0xf7c08586130d16 0x271c82f11ce 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,515044718053547161499015979150),(28,626467483793940725390038532253),(29,9335092931772841115668),(47,59848285192545700758487175),(68,42041521148061108579830053115740192822),(72,126458804101254),(74,9961593115210722435078),(83,131401304367238),(91,4685712041824969354593798757711897),(93,9445872513896585330712),(102,129660319644891343849947155),(108,100615985537171),(116,19948309149407446254534660),(117,19949194611137382822494212),(118,846777897163399315),(139,631423775873356776761120276630),(140,12215107735),(142,1139516821281816738),(159,9224371956933029240979),(160,631425893117061772820895473784),(161,124830114095224165166227543),(162,8523224525002106986646),(163,544759509646406076895413289100),(175,549702808392734963764938588302),(183,66497856896837421320347788),(190,1387141674538803220),(194,67405731857672160349945996),(195,67405731727066671241920652),(196,122113314269300151913193504),(197,36557684854659762871980939756489072788),(198,29319919527921814218211350),(209,1441187618040832017),(210,1585336894332592145),(224,5132021616359445528856806908231702),(227,28317776298909169624835092882556359134184931999748),(228,571978473257269585834351525910),(229,63477573954799910717945228102432727127),(230,139103053660280),(231,213861857525859),(233,42540448223624118919108842243398819990),(241,69822218352273219801628804),(242,10773348923201055662084),(252,810742502202318980),(253,68915560935102388437680265),(254,7748752081750438496607742378762272),(255,1026919682631049348),(257,144290691023950803611259243151416832868356),(261,11437445232199360462895),(263,10847144907794660253702),(264,10847144912193109417990),(275,74357461319984127709347974),(277,76473081297101808331857940),(278,4549831194903980950039906486256018878334779398),(282,6936791021115222950025),(290,1071983720276615343),(293,77078356093366037499551768),(294,16913375373),(296,311992928758686608703401328670),(300,102266259734690),(316,8744747577974843482260),(317,1540300898059345987),(319,1396146124343336982),(321,1720444882952527919),(323,1396146124410445839),(324,14093884496541143916583),(325,1148557008100139191),(330,515041091128496350622567727240),(331,139654017433777),(339,1000352269719158943043713048608),(343,119860593524822),(344,11806208974138261053457),(349,76473081297128196610924564),(357,8117414157133615865989),(386,11437445226701466550279),(390,42207978910917190386422308070963273878),(393,1148557008569901229),(394,855785096552431766),(398,2892057),(411,991299),(414,1270082716897075218),(415,130870721258093759498174490),(417,9298023808193998979227),(419,1108009767241474203),(420,1711436586065240109),(424,14905446628856040898589),(438,144294678971646624732480153884450944811036),(439,5132068668962635871980456785469597),(440,1031430430090764457),(443,851279847053607069),(444,1139514621721690274),(445,1139514621251829917),(449,869298643609600157),(456,8523265057398551994488),(457,9408947493956987871391),(458,77078282130749907755303060),(462,42041521058933656733356340453394579472),(467,1139532215585407016),(468,11806488200064943775769),(480,9408979015304142626978),(487,860288145685758111),(488,1148522920622260386),(489,1148522919883980959),(494,628947895684105556716598509716),(496,626467482428845584003503431700),(498,5192923322692747408753945948192913),(502,77078355922229802355146912),(504,53171695959879536681135821328010493956),(505,8377207150223629689048501349703702),(507,42041521167875403353609635647879839760),(508,8523220008206863573127),(511,37782953658532082238308398),(512,1067448230785368200),(517,9371986446865275478185),(518,77378373722800370482413725),(519,828755251310133381),(522,8523224525002509770911),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,124804368744580),(531,125909249466501),(539,1468229558850871302),(544,126457663250566),(546,1062975419496824969),(553,9372054001961546399910),(554,15053020595190753755202),(556,923326993851793540),(558,626473528423020785786737148054),(559,932334193106534532),(561,103374594950219900188172295),(562,986377388634980484),(563,12617996332616565317651),(564,119860593524899),(580,115465402853049207104331808),(584,9961669676404387733510),(589,569515289445811285570845024392),(604,1751949738842415122),(607,869294245496037512),(610,59546533321462762991394950),(612,29319919505397767626555414),(623,1585320401255948368),(624,631405037375556232685008658455),(625,3133599104534249721588673044497183104166993940),(626,1144052860663341242),(628,76774132205442189797539982),(629,69822218352253976670117975),(640,1139540462795194525),(644,1139536613564719249),(648,12986944727639021322271),(653,12986944721041146249247),(656,1540281106178498585),(660,628911624662493794067850821662),(664,17047478430),(665,130857387475110),(674,66526292500535),(676,15436906723),(679,139100570427549),(688,9408965508355497320607),(691,8523422683936004055175),(693,633893913775676830700539207837),(699,1144040760464621689),(702,860289795288826018),(707,227056332455986),(709,539803518839196218551904116856),(710,945889562543094055549257891862),(711,115461787430825099138965566),(712,1144052860663316666),(718,37783433323428041827393568),(723,130307430383788),(724,138554371571884),(728,435612610616132115422792332304440208072724),(729,21104030009139818081447655068085469228),(730,896315842521899142),(736,16040902799),(737,139654017433774),(739,8195039380925048233427537427439669),(747,1878068121400131634),(770,846777347407683732),(776,1148524020133961878),(782,125357211459648),(785,7748727257968783134995920359309316),(788,435612610616322763330503279049835930656788),(791,124830113842983000930181145),(794,125909249368197),(796,63477573991950504935607605853692813374),(797,631419242253923238865752285329),(800,9445881522749001294014),(802,1153061708313116862),(803,14093884498192089202719),(809,1751936540138848260),(810,477901681429948178974202142745),(811,1769950938648330244),(812,1787965337157812228),(813,4503148070054836992469201363058833),(814,126033542186047456325828627),(815,1823994134176776196),(816,1842008532686258180),(817,7748447747163028619411),(818,15385147558008749203476),(819,12655038443398636167190),(820,2891897),(821,3547445),(822,1265541735216627734),(825,3252489),(826,3318025),(827,3350793),(829,3318031),(830,3481873),(831,3547409),(832,1751958533056086060),(833,1769972931565568044),(834,10330568516986596392967),(835,1139516820879220884),(838,3449113),(840,3514649),(841,3547417),(844,3318043),(845,3350811),(846,3416349),(847,3514653),(848,3547421),(849,995362044612689952),(850,2547999),(851,3547423),(855,3350821),(857,3252519),(858,3285287),(860,3350823),(861,3481897),(862,3547433),(863,1585381974309847072),(864,14499618272979467206722),(865,1783483730447679532),(866,14794766178158820032578),(867,1819512527466643500),(868,1842030525603495980),(871,1265544484197122068),(872,3121461),(874,51177427936563469212387987540404125700),(875,3121529),(877,3137847),(880,3547447),(881,14942340130748496445506),(882,15053034108739421585474),(883,86441664383096057816621070),(884,9408978994412616229012),(889,126459139391609),(895,3547457),(896,3252551),(899,3318087),(900,3763487110841554223108),(901,3318109),(902,756685010740740136),(903,14610298737421724516418),(904,1026900988382969956),(905,864771401797632064),(906,1134987379439861884),(907,1143994578694602878),(908,29319919527919614859411478),(910,3449175),(911,3514711),(913,28412155085398837223964697),(914,12876304794493026664514),(915,1860056473280430142),(916,120960373547156),(917,8117414157133750182035),(920,828761848849604741),(922,262470492037476332793191841836),(923,59848580340443732211957862),(925,80273342496792),(926,9408663734191356371094),(927,80273342496864),(928,810728206269186100),(932,3481969),(933,869295344739147911),(937,563000535318634528),(940,563017031751532604),(941,1445673074249875464),(944,127008962322565),(945,119860593524856),(946,11437373174605322534943),(948,68623971400984126681762589449790734340),(949,1040455772025577638),(953,124830114095222515898785879),(954,1040455772025577641),(961,869283249304879120),(975,75324599894032),(982,115767265224433358701256726),(988,119860593524760),(993,77078319285472674836906174),(1000,1153061709319733421),(1009,115465033918161135642271766),(1015,96718677692073663508422681),(1022,657600871001948200),(1024,76473081355682694657548450),(1026,14942159953224739758086),(1028,10330361346455935025169),(1030,77380587539282837779161236),(1031,9445872513899271258316),(1033,140754468380829),(1035,11437553330685045284895),(1036,71637267518359673010102420),(1038,1540340484101824594),(1040,5192923325111595100091296790061204),(1041,8449437547607555735699),(1042,11363649242107861958661),(1043,15237433991081509568534),(1045,77075810226505036154028182),(1046,1540278906014343187),(1048,96725429056282854917668884),(1056,122407650373614628820762655),(1068,6789217068525546537093),(1078,1491011),(1079,125356406153268),(1088,1107991623554752675),(1089,139653278580857),(1095,299612320325443395514253123604),(1099,103374594981762691779313686),(1100,125356540370998),(1102,138553766936697),(1103,77075699505508196780597405),(1104,810733703222796349),(1106,544971293066657824),(1108,1031424932129874068),(1110,80273342496888),(1112,9371986446864738533545),(1114,1950091627557322772),(1119,62870636590033325060661368),(1131,1026940575633997924),(1140,1387190604416909365),(1143,1144034165945630846),(1147,12618036870511105556559),(1148,126456051998774),(1149,76473782525577637195653173),(1150,100617462030469),(1151,1720444885033271358),(1152,11474446839726003904543),(1154,28412966809682178847457300),(1155,3579060201952221798408),(1156,12618009843414641926169),(1157,3383639),(1158,3383607),(1160,18740379584583234373206036),(1161,3416445),(1162,3121505),(1163,37783433354953239219109920),(1164,28318010464902690997973752619012672195767316824068),(1166,3468379716618840866835),(1167,13023973324872827199510),(1168,1540282755446104086),(1169,1396149973036736534),(1170,93701159728911090192916504),(1171,1153061709319864540),(1172,3383679),(1173,3137917),(1174,11363464594523139842073),(1175,11363568183911840456729),(1176,869299742987010207),(1177,2892061),(1178,4686017978110256078873),(1179,1148557007965921468),(1180,3121473),(1181,1148557007965921461),(1182,29319919527919614859722784),(1183,38387896273767753061204000),(1184,38387453493361538668937248),(1185,1157494381789249600),(1186,9408668240539762811030),(1187,9335083926778918805640),(1188,9408668240540568117398),(1189,3514721),(1190,2892097),(1191,29319919473864323226796049),(1192,8523220018653901873302),(1193,1878030185027371028),(1195,115465033918161135642271814),(1196,1153061709319864508),(1197,14093884496543291547703),(1199,126459139006560),(1200,19647332212727234408218646),(1201,950360688592978068),(1202,869296994543542434),(1203,544965795038658580),(1204,77078245444448234050519202),(1205,103366442524819),(1206,14093884498193632993367),(1207,3088693),(1208,9408965501757622247602),(1209,9408695262688423854230),(1210,77380587377132908953485472),(1211,2251609936497299083896645445173292),(1212,9408979012556504359090),(1213,262472608100405034158728986628),(1214,139654017376430),(1215,3416373),(1216,1144006670839177256),(1217,15301812248),(1218,1126035161940942995),(1219,7010591510958125162646),(1220,101166412488840),(1221,3449209),(1222,130307430523045),(1223,950360688727212182),(1224,148568824309665231264286933004),(1225,1148519070989205558),(1226,520009949623907060520481399600283062943748),(1227,115465033918152339079282710),(1228,703187724824897537175839735820),(1229,215421214167891416914290016281),(1230,38388007008281438160666684),(1231,309514328670826706480123846678),(1232,15369781412),(1234,86867928686625),(1235,38387896170176713347817497),(1236,314473646016451012195346997273),(1237,1711436585126035539),(1238,1135033015347019972),(1239,9298226478423836270728),(1241,115461875015701),(1242,1062275868051603612512635338784),(1243,37783433305411993916112928),(1244,1387141674270367780),(1245,8523251547150365376678),(1246,12618144956902162448454),(1247,139103590695117),(1248,11806488200064608370720),(1249,14905541226988472623153),(1250,1396149973036736550),(1251,9408879922918536241297),(1252,9224412492627606724791),(1253,28412966863738020437475350),(1254,11437553318590417379366),(1255,1711437685778513980),(1256,37782916796576829731733536),(1257,38384034543922639212583284120706580505),(1258,1544788004811014176),(1259,1148555905367113890),(1260,37783433354935644885319712),(1261,37783433354935644281241632),(1262,28412966809694825110355993),(1263,3121433),(1264,77378373727307818400473245),(1265,1585320401456857105),(1266,10330613552982870114321),(1267,869296994543485073),(1268,846777897297813668),(1269,77077544414110445611589794),(1270,869298644079460514),(1271,12617996332616565071891),(1272,75566055071195379098968221),(1273,9408830389920510238877),(1274,76473081477285380610834462),(1275,2531609),(1276,477900472504155614534926876822),(1277,38386973832963681350451225),(1278,2854841154338232605954894408971943643020763286),(1279,864776896871931929),(1281,1139536614974202029),(1282,12987070831177568067609),(1283,4990062091780815168226278605471766),(1285,58337681405931764137058449),(1286,19647258394216945212899348),(1287,11437373174605322436639),(1288,9445881522747994398879),(1289,139103053660184),(1290,6715326459403781218327),(1291,1396146124611698710),(1292,12987007780782785044512),(1293,103374594950228148538884118),(1294,125909249327237),(1295,1540278906014556182),(1296,1441187618913329184),(1297,19647258394216945212899336),(1298,1148548762367180998),(1299,10330415389651463372805),(1301,62870636653085369849487502),(1302,15790975927630359339028),(1303,824246153520529555),(1304,1540347084393341015),(1305,29319845686888028522807328),(1306,66499000599473590939918484),(1307,1711436586065633372),(1308,115465033918148489311936534),(1310,77378373727310567179542673),(1312,62870599741582824055120008),(1313,1720444884832018526),(1314,10604437637),(1315,66497856833787026402869393),(1316,7121267464103569645718),(1317,609126650177158998776142250116),(1319,66497856833789775383339156),(1320,824246153117728888),(1322,1711436586065633340),(1324,8117513257767505510534),(1326,12987070831176427241489),(1327,14647012062339038109700),(1328,71937838568131166416920721),(1329,1108012517094113351),(1330,1108012517093335079),(1331,1396163716931960851),(1332,37783433305411992103944221),(1333,15053020599039849799746),(1334,75564874335441879278280861),(1335,9408708773487305965734),(1336,5131994375935777747448446611333268),(1337,1108012517093875847),(1338,5213094309532466471032427897823368),(1339,1022420481855627428),(1340,1148544913941799047),(1341,1022418282630906004),(1343,7674638256169192398983),(1344,8449437547608159715461),(1345,9076626847213997645974),(1346,3763563672035219521540),(1347,8523251547150365376687),(1348,8523251547150365401238),(1349,67103020796430335752716433),(1350,15436021801),(1351,10330320812410021150725),(1352,544971293200875552),(1353,77380587570812985120686244),(1354,633902378211913112409670434975),(1355,981897982156013608),(1356,36557583430225090296899925075257507936),(1357,869296994543140880),(1359,38388006895683750760792096),(1360,1396163717401862163),(1361,1396149973036507155),(1362,1867817),(1363,12987079838376621506589),(1364,869299739899117598),(1365,3763487110841554247684),(1366,13909236883231651323929),(1367,77380587498728999716487330),(1368,725166955476254736),(1369,139648580722783),(1370,1148544911861473446),(1371,14094708658021262041135),(1372,252559716987521837668862312452),(1373,29319919527907518755242016),(1374,7674638256169058181253),(1376,77380661164111953040498845),(1377,7637744768020833730696),(1378,65893984233300869403254917),(1379,53199119357155448965939336),(1380,76473081517817778801025186),(1381,1585320401323008032),(1382,1720444882952609823),(1383,11437260579116744433689),(1384,1711437685778587708),(1385,311992928795602618697247981598),(1386,208915598762076),(1387,1711436584052031547),(1389,115464222261428487545389103),(1390,1148557009039663292),(1391,7084396500551491420308),(1392,869298094457921684),(1393,9408965504507206557855),(1394,114859759342597481028755488),(1395,1711436584052072507),(1396,544953148775776276),(1397,702630269400391773),(1398,77380661164111953577566384),(1399,168797668150216573936684183442075429158916),(1400,1720444882952806479),(1401,210015244607582),(1402,792359005730277234365593821216),(1403,11806488233050628382752),(1404,11806479192865621934111),(1405,1040432131384615062),(1406,38385793119740276307787798),(1407,77078319285480921174114494),(1408,1720480069539807326),(1409,11437229051169768464409),(1410,1589788262325731336),(1411,9408947493957323702462),(1413,76473265944715673285705885),(1414,9445881514501053358239),(1415,106115154485405),(1417,1720506457818873950),(1418,38388006895683750760775712),(1419,9408879931163330027679),(1420,122408425186410819356295234),(1421,12987070831177568362525),(1423,1265564827913945120),(1424,29319919473846178935898120),(1425,1720444884026613847),(1426,1720444885033402462),(1427,66498484090639526938181777),(1428,6789217068525882196125),(1429,8412548563055132721192),(1430,11437274089915626545177),(1431,115465033918161135172050969),(1433,3456759802610970293228846808983953707041439748),(1435,544988887534764064),(1436,126455112474720),(1437,828755251309903921),(1438,17249042559),(1439,7674638256168252850309),(1440,14020088513050138124341),(1441,3088737),(1442,37783433354953239218593817),(1444,633902378470208066786254225570),(1446,1540298698834763798),(1447,1697910392141512736),(1448,125355600846888),(1450,57430433512784046031290513),(1451,1720444883556876350),(1452,37178048044889095121666070),(1453,309514329740872988338164072470),(1454,12986944724889504325663),(1455,6752265023136403062824),(1456,815243901531111464),(1457,77378373727300121617735825),(1458,140204712665245),(1459,626455997227676850904057167912),(1460,124809335308436),(1461,10810269458237556883522),(1462,4612122917624860639254),(1463,12617964804669589348377),(1464,10330469432297236119560),(1465,15301812291),(1466,3088695),(1467,2547833),(1468,554009278781251606),(1469,544969643463712790),(1470,9224480049372071608498),(1471,12986944727638283100185),(1472,10330415389651731947542),(1473,10330613559580208341014),(1474,10330613566177009647636),(1475,103670074941846170930438166),(1476,77380661294709194334920854),(1477,3375225),(1478,2576128490155799620174094440783916),(1479,3448953),(1480,140203236540623),(1481,1139514621720789020),(1482,1040457421293019305),(1483,2302073),(1484,1139548160517439645),(1485,10330568530181138620424),(1486,1031448573509214404),(1487,14647165178680061501444),(1488,62871263855893024783581320),(1489,15504023716),(1490,15839568036),(1491,11437553313092724842521),(1492,19647332235249081641074710),(1493,38388006882169101775986713),(1494,3579082729299630088217),(1495,1585320401457225760),(1496,15839568098),(1497,10330568524683647590408),(1498,1387141674270367764),(1499,9076653869361651949734),(1500,1585320401456799761),(1501,11806208975238779346969),(1502,544953148775776264),(1503,2515281262251981717995589676318748),(1504,4686036011202409668663),(1505,90166799401046),(1506,11806488200064943972400),(1507,11437553318590417379350),(1508,93696436884977388666396697),(1509,138554371571901),(1510,62871706577752443885592712),(1511,11806353092076257116189),(1512,12986944727638752886815),(1513,74357461319976430255505543),(1515,8523224525001905701000),(1516,1950094376806195232),(1517,38388006954232195318513696),(1520,15237433991081979469849),(1521,10330415389101976133654),(1523,262463237744553761983627837444),(1524,15385147558008279416877),(1525,13909236889828251287559),(1526,1468229559052197894),(1528,945889557857517472536567668758),(1530,92917926658064),(1531,1697874653382606856),(1532,9076653871010986516646),(1534,6789217067426303516838),(1535,14093884498193163231319),(1536,9335083933376122888361),(1537,125908847050900),(1538,208924121587804),(1539,12986944727638752878617),(1541,19948751844240868136501252),(1542,130307430383757),(1543,15906668685),(1544,138003474841748),(1545,544968543817842724),(1546,51177306242105847302383458256748167174),(1547,106390158035981836829073433),(1548,14093884489946423287870),(1549,262470492037476332790507159556),(1552,846777347407683748),(1553,119687567288493311217205314),(1554,990907379897245829),(1555,11437373172956055117849),(1556,12618144951404268347417),(1557,1071983720276615337),(1559,1108016365720846471),(1560,32040297760945562395926534),(1561,262474421489161483201370275844),(1562,9445881521099197178046),(1563,15237433991081509568537),(1564,103367843486942513972305945),(1565,269899643983874462136911577092),(1566,1711437685778645084),(1567,56829324605287432133439569433671221335),(1570,11806353092076257017881),(1571,860284843727527968),(1572,1711437685778645052),(1573,38387453493357689371549721),(1574,115759333124481663594061846),(1575,11437841561061196996633),(1576,2150098843603716468584700197396484),(1577,1387177408666705956),(1579,1010265462141159845005571407904),(1580,15089828501747556081668),(1581,1711436585125765173),(1582,1720444885033345118),(1583,1040432129908023431),(1584,262474118076930293647676858374),(1587,103374594995273491332653087),(1588,119989097627488584571437060),(1589,10330469431197724491796),(1590,8296352310013454361379438493581316),(1592,115465033918169381509677135),(1594,118479379190005248588890142),(1595,945862663279975253389777682526),(1596,1711436585125773371),(1597,869283245211238428),(1598,57430876234641815261855886),(1599,55617340012335922936791142),(1601,1711436585125814331),(1602,9076838540037124972679),(1603,115461676867485035196833886),(1604,74356059178275094828253334),(1606,77380661434359818600587447),(1607,1720444882952626235),(1608,9408695262138332397718),(1609,9334903781686459678748),(1610,1148522920622260288),(1612,14610298723676822274079),(1614,1107989974287311011),(1615,5192928284428498092626627888693407),(1616,1153060608197492941),(1617,76473007717332334281031812),(1618,11806335077677747380245),(1619,981897982156111924),(1620,7010591510957521100935),(1621,14905446628856175190060),(1622,626473226154834526316784754836),(1623,869299743725289634),(1624,631425893006340754539971584148),(1625,1540340479806816278),(1626,13909236889828251312135),(1627,311992928795602618697113722910),(1628,77380587539282836839481501),(1629,1387176309222187044),(1630,14905446628856040955950),(1631,6198808639032118452264),(1632,114859316620739711664037924),(1635,53199193144132843315757192),(1636,10330320810210796642311),(1637,10330568523584068886553),(1639,5131994375935408803559223275454609),(1640,14315123785353289572356),(1641,1031427681043259561),(1642,981897982155915292),(1643,626459623562386836869090541713),(1645,5829873736664723169303),(1646,1067465824917815432),(1647,11363649248705133297709),(1648,8449478080004202184840),(1649,544971292731105312),(1650,10847144917140509089798),(1651,93702598165064096694992915),(1652,8523251547150365376681),(1653,1135033011521355909),(1654,633883637721715633571864240285),(1655,824246153117728864),(1656,68311614543131388364505116),(1657,1720444884831682607),(1658,6789226074075533926550),(1659,11363685274753373192237),(1661,76775866384068989785850022),(1662,631415918482700567427897598072),(1663,711634718332543063),(1664,122406949266701350246432772),(1665,72241804224151581202047130),(1666,1139536614974136489),(1667,10330568524683647590420),(1668,1148540514217484408),(1670,648584323548848153),(1671,62870636594528677679530000),(1672,77077249176143169047486504),(1673,3023169),(1674,3800466176182080241686),(1675,11806353092076257009689),(1676,9334903780586948034588),(1677,15975272216736261414920),(1678,1441187619047596064),(1679,9408965512752537133215),(1681,252559716987521837668862337028),(1683,846825344332520074560618029138),(1685,5172633493308243056721180897829014),(1686,129757741392005),(1687,135805055565988),(1688,135805055344773),(1689,26296092093637178211598355),(1690,1396207697397170198),(1691,28317999314527931696611639795903146108757618139158),(1692,1585320401322582033),(1693,42374274387271434591836377308275663005),(1694,10330568530181138620436),(1696,66499000473372251483439244),(1697,2555893127108827505275501581492254),(1698,936862535100989575),(1699,9076870067983295602854),(1700,1441205211435089937),(1702,837766848812695697),(1703,436900845264027665),(1704,9482765930569507987520),(1705,7748447496214732698310197086183489),(1706,3800421137435417001991),(1707,8117288054694178029629),(1708,851279296895164548),(1709,123615875086315979421130761),(1710,11363464594521126412293),(1713,77380587633858429014261917),(1714,9408979014204631015586),(1715,10330613552982870097937),(1717,1387212592636002324),(1718,1130507972356915350),(1719,125355600846944),(1720,15302197369),(1721,92369446707228),(1723,139649252049017),(1724,15301812320),(1726,11275280408),(1727,98967321780276),(1728,4685972933314735030276),(1729,126455112474726),(1730,130857387548838),(1731,76473782489603825087250604),(1733,15436906617),(1734,702614322790277145),(1735,10330361346455935041543),(1736,5192925808547866119542767762202750),(1737,10367493555622657843225),(1738,1148544913941913775),(1739,71334740861516989099909265),(1741,11363433067675876753413),(1742,85768417058849),(1743,84632482110379185909473302),(1744,4516366426594739012669546754088781122900607001),(1745,240188780588150954005828599833),(1746,6937351691901245574968838457573383),(1747,97019507005258390101475335),(1748,648584318716813319),(1749,1842030526073356337),(1750,11275280480),(1751,92369580924958),(1752,11275624569),(1753,100066833408054),(1754,1022421581367271574),(1756,76773541770015293968515198),(1757,1153060608063275196),(1758,77077544220451813343961250),(1759,77077544224957611994587298),(1760,15302156409),(1762,126455917781044),(1763,33551602663466231138934790),(1765,15302197368),(1767,4516366426594739020097489442643918561135312921),(1768,7748727257968672454558416405315588),(1769,1589788262325731348),(1770,29319919473846178935914516),(1771,29319661219429147404869652),(1773,9408979015305954599074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c4948dd11871 0x23640ef82eb0d9a 0x2d8c01c88f31aa2 0x1f743fc838716ca) (w 0x6640d581a10f2a 0x49434289e500d2 0xcac46684e3024e 0x42c181882f109a)) (q (w 0xec16782bb0456 0x8ac43283e107be 0x1efc28a895a8457 0x260a15dc5f90c0e) (w 0x259c0ec87bb1746 0x8ac3d2803b0f76 0x376c3208a128077 0x13c26a422b924a))) (q (q (w 0x138e088830907c3 0x2ee1a6835b0175 0x1dd22c0c5071ac5 0x17842f185b78e52) (w 0x12cc65987748d0b 0x11542658b6918b2 0x1a14407846b083e 0x57c4fe46ab8a0e)) (q (w 0x102c67782a103a6 0x1aac3b08c2b1162 0x17dc28387551216 0x232c40d87d50fe6) (w 0x148c43988cd1136 0x36c285851f0a4e 0xec07280e30c62 0x17e45898c3e82bf)))) (q (q (q (w 0x24a458085e10bca 0x255a0e9c5f91216 0x2e54615842f0b56 0x2da42598d268543) (w 0x189c40784790996 0x24a40e982a10a0e 0x86c2fb87551216 0x21cc46687d50be6)) (q (w 0x57c01d80e301b6 0x5c00d841682bf 0xa86216842908d2 0x394091806507e1) (w 0x36b4466412381be 0x373c0c4415f82be 0x305c2a08baf07e3 0x1f344ff87cf0853))) (q (q (w 0x252c485875f0dfe 0x1d544948af30eba 0x10a2313c5150bee 0x50c436886b036a) (w 0x242c494894b15e6 0x1d7c3aa875d0dfe 0x10a628a855b0bee 0x354c0dc8a411041)) (q (w 0x1c7c4d3877b0ff2 0x36843cf84b50c02 0x1e5425184a50dc6 0x278c5d785410312) (w 0x6d437a872d0a7e 0x1f7444885070286 0x21ec47388ab105e 0x8a428a855b0852))))) (q (q (q (q (w 0x57c01d80e301b6 0x189e31387dc8853 0x242c3af86ff07e1 0x2ebc3aa892915e6) (w 0x1d744a58515036a 0x72c1ea858087e3 0x24a4485851503a6 0x7441108cb88d97)) (q (w 0x141c6b88ba30ee6 0x105a382c5f70eaa 0x132c0898729884a 0x8842c085e3190e) (w 0x141c28a86cb044a 0x1c1431346cb9252 0x1502382c55b01c6 0x21ac0da8c1707e2))) (q (q (w 0x1d744a5870510da 0xfc628a855b0bee 0x18ac07e838f0289 0x2942382c1d307e6) (w 0x178c64384cb084a 0x24a438282210b02 0x1c1641785070a2a 0x48c0c48d010251)) (q (w 0x37c07286f50d12 0x1fe40828a388e87 0x1d0c48589290e0a 0x22ac448884d036a) (w 0x189c1f8887b11ce 0xcbc07180db0ab6 0x57e0af803b0852 0xfc62088413099d)))) (q (q (q (w 0x57e0af86310c9d 0x5141fc838f1531 0x141c3c781b9073a 0x2aaa1c7c7f30faa) (w 0x48426a87e3091e 0xe7628a80df01ca 0xfe6082852707e5 0xc94440897518f6)) (q (w 0x36b443985f30436 0x1d540af803b01c6 0xf1466d44118bee 0x158a214c1cb07e6) (w 0x132c31985ab0886 0x1764313c5e30bf2 0x324c2838dbb0c56 0x24a41ef81430f96))) (q (q (w 0x47c4ca47058a2a 0x242c06f80e50212 0x1d744a587551252 0x38c6b947438bee) (w 0x36ec313862a8e9f 0x17cc3a783870a0e 0x17dc3aa892901b6 0x10443828db30a2a)) (q (w 0x38c0af85f70eaa 0x372a208c03b01b6 0x18ac2f186851806 0x21ec3ee83870a0e) (w 0xec07180db0822 0x62c524441182be 0xfe43f94627864a 0x206c10d83250c4e)))))) (q (q (q (q (q (w 0x1f541c385071b5a 0xec07180db10e6 0xfe62fb875502be 0x242c10d83250851) (w 0x1f2c6b985151252 0x10a62fb875501c6 0x2e6465783f504f1 0xc940e988810396)) (q (w 0x1454494890b0436 0x72e2f98507070e 0x132c3c284c50fcd 0xfc25981b30342) (w 0xe7431184d10252 0x39406d87ff0e86 0x242c3af869301be 0x14542fb87551252))) (q (q (w 0x156c0e5857f0a0e 0xe1c2fb875501b6 0x1e2426287ea8397 0x12cc0d981a10996) (w 0x188c2688129007e 0x72c4038743073a 0x156c21483870a0e 0x1a4c06f80e501b6)) (q (w 0x1d54494890b0ebe 0xec1fc85150bee 0x7020e5c15f0822 0xe4432a87f9020a) (w 0x300c55241c1919a 0x242c28384d10966 0x2d433f873883a7 0x278c15b84ab0723)))) (q (q (q (w 0x5cc03f803907ee 0x48408f87f90376 0x141c01d80db020a 0xe1c0e0884d119a) (w 0xb0404f82a2873b 0x2c2c3b182210b7a 0x32bc01c88190a02 0x6fc0b98087010a)) (q (w 0x74c34489e50f2a 0x141c0e0884d073a 0x1f746a888cd070e 0x10440e5887b105e) (w 0x36c071815f07be 0x4246c7415f8076 0x72e275885c8383 0x35fa1cec4bb194d))) (q (q (w 0x57c43288530396 0x13c61c888682bf 0x2f1c18483b11572 0x1d54370890b184e) (w 0x21b408585f70ebe 0x27c20e5c2cf0606 0xfd628386090976 0x1c7c3be8bf11199)) (q (w 0x22445e386df0dc2 0x42c2ad82290396 0x3942bf81ca87ef 0x81410141cb81be) (w 0x1bd41728123045e 0x1b744868afd0d76 0x22444268bc7056a 0x156c1fb81cb11ce))))) (q (q (q (q (w 0x394181886d0216 0x2dc432412381be 0x2de0af803b0246 0x132c39584250e7d) (w 0x1f543f983870a0e 0x12cc0948c390332 0xfc65a8045009e 0xc0c43682291572)) (q (w 0x205c3aa890b0d26 0xec4167810b0612 0x48e3af86e1184e 0x71e0ef81db038d) (w 0x1454271857f0ed1 0x1b8448581231b5a 0x36c2fb875f0eaa 0x37c07280e3059e))) (q (q (w 0x1da40278c388397 0x1454085890b104e 0x1b843be858c83b7 0x42c3188c270cce) (w 0xb2c68641df8a2a 0xfc02288ad0252 0xfc6c042039572 0x18cc2658037115a)) (q (w 0x1b842e884b30efa 0x80c18489dd1396 0x1fe40dd872b02e6 0x1a240ef83b10766) (w 0xc0c436810b03b6 0x8a44668515059e 0x76e28383870ab6 0x80e20182c1199d)))) (q (q (q (w 0x1fe44f281bb0f2a 0x42c0ef83970766 0x20bc28388cd070e 0x233428a81d30d12) (w 0x1f740ed832b109a 0xc0c06d855b0396 0x38c0af80b70216 0x2de01d80df01ca)) (q (w 0x42c41383e10ed1 0x18bc3aa41d39216 0x77e42e81db8bee 0x6f41c385070405) (w 0x2dc0ef88648407 0x298c26940b782be 0x265a0afc4b30bce 0xe8c5e38b870db6))) (q (q (w 0xf241f241df8a2a 0x1f545b288d085cb 0x21b416781c68793 0x22431d41c78606) (w 0xe3c3f98ccf065e 0x6640d8819f0f1e 0x221c40d88730a0e 0x181c50885808113)) (q (w 0x141c69d8d7887c3 0x1ac1c743e59036 0x1fcc1f2832f108a 0x2344044812910e6) (w 0x23342fb875f0d26 0x36c05b80e30faa 0x2d242c0438f8076 0xf9630385070fa2))))))) (q (q (q (q (q (q (w 0xae40d18cbd1149 0x1d7c37f865f1816 0x4fc00d41a38bee 0x107c29987370b72) (w 0x142c2658443084a 0x11c26984d50966 0x8a410d81a3007e 0x242c30385070ab6)) (q (w 0x326209fc5f70eaa 0x2294548865906b2 0x4fc42282b500ca 0x37c0728129071e) (w 0x221c465889b10e6 0x23342fb875f0d26 0x2dc3ea88d10112 0x22601d80db01c6))) (q (q (w 0x1cf42f485eb0b6d 0x1fcc6d6813f8436 0x234404480fd020a 0x1f5428388cd10e6) (w 0xec06d80b701c6 0x211415f82a28113 0x333c0e385bb0136 0x6c41f1878f05ce)) (q (w 0x1fcc40d88cb0332 0xe7c1cc8397165a 0x42c1848201184e 0x32f415341c7859e) (w 0xa9e231865f1572 0xc241cf81c70252 0x1a4c335890b184e 0x1d7c3aa86ff0dc2)))) (q (q (q (w 0x232c46888870bee 0x42c167886d119a 0x3942ad80890606 0x38c3ea850701be) (w 0xf2401d80db016e 0x22601d80e3016e 0x144c2868d910d55 0x12ac4528541069a)) (q (w 0x22cc47688f30572 0x22540da864f0a0e 0x142c1fa88ee838f 0x11c52084d5095a) (w 0x22cc09480611816 0xe3e3cc81b90452 0xe3c07e830d063d 0x333c66b825307aa))) (q (q (w 0x86c0e387990372 0x22540da8507106e 0x35dc47941c78be6 0x242402381a2861b) (w 0x71c3fd81a39736 0x39406d830d0452 0x1d7c34988ed01be 0x1d744a587551216)) (q (w 0x22cc07187e10bee 0x22540da803b11e6 0xa9a0e3c089016e 0x309c0948309073e) (w 0x71c43f810b059e 0x3942ad8895036a 0x23b4044803b01be 0x1a4c37086ff1166))))) (q (q (q (q (w 0x17dc3aa890b0ebe 0x29820e3c0b711e6 0x23bc4f382210b7a 0x4ec09c8087199e) (w 0x5b40b987fb0f32 0x20dc0cc81a10366 0x86c31342a7870e 0x15a41128716861b)) (q (w 0x178c2658443084a 0xe440c8b990bc2 0x20dc0dd872b061a 0xc362f983870a0e) (w 0x4a402384a51861 0x14844848541175e 0xc344fa8ab3020a 0x141c476855b054e))) (q (q (w 0x12cc21284ca854f 0xc3601f8cb50e2e 0x279419582030f31 0x1cac1868ab90452) (w 0x141c45988370376 0xa141cb83870d26 0x309c08582cf0612 0x80e3af86e110fe)) (q (w 0x1504186c4a50e11 0x2acc0d0890909c6 0x21fc167820313ea 0x242c4a581c7054e) (w 0x1d543ae86e10d26 0x1f842fb85070ebe 0x2dc06d855b11e6 0xec06f80e501c6)))) (q (q (q (w 0x32cc67841c78112 0x10942658b690966 0x3f40898115003a 0x68a00ec55b027e) (w 0x1d54485875f0d26 0x118c55c41a38bee 0x4a4184839f0407 0x1f2c08582cf184e)) (q (w 0x8a40d187c1003a 0x376c3e689ff0e9e 0x37c07280db0ab6 0x1b843e787db0f8a) (w 0x1d54485875f0d26 0x7607187dd0bee 0x15843248c4f0f95 0x33543e085b90a5a))) (q (q (w 0x13b427e8503180e 0x1d74370894b003a 0x38c3ee85f70ebe 0xa8a00ec5ef0c0e) (w 0x85c15f809b07b6 0xa9e0dc8ccf0b76 0x2da4259881d0ee9 0x4540f184250996)) (q (w 0x4fe283813f0226 0x1cf439b8a3112f1 0x754007801503ae 0x156c10d813f0032) (w 0x1054667413f81b6 0x78e2f48b9083ab 0x36c195cc031ae1 0x144c555438f8a0e)))))) (q (q (q (q (q (w 0x12cc1e4c4d109a6 0x37c2ad8129071e 0x1a4c3aa890b027e 0x6d407285f70ebe) (w 0x89439484ca871f 0x28bc4b983150bd6 0xf642f78c9d0a0e 0x2ac42f581d487c7)) (q (w 0x10944f284cb0f16 0xe3c2838713107a 0xf8c07e8113022a 0xf6409f832f193a) (w 0x1a4c2f780e301b6 0x17dc3aa890b0ebe 0xec044801d16ca 0x10042d3413f838e))) (q (q (w 0x107c55a837b1732 0x181c2658c030886 0x1840af81d58a0e 0x1a4c2f781b50252) (w 0x17dc3aa890b0ebe 0xc36023830c82bf 0x145c48481290a82 0x57c1c7c7ed0342)) (q (w 0x1d7c3498b650ab6 0x1d744a587551216 0x112c0ea415f8bee 0x15920eac5070996) (w 0x17ac2f38c910c7a 0x86c2f780fd03aa 0xf8e10d815f07ca 0x202c3f281b50345)))) (q (q (q (w 0x8a41f188111052 0xc3448441a396ca 0x252c3aa890b16ba 0x4a46d7830d8eba) (w 0x1a4c06f80e5036a 0x3941c785f70ebe 0x242c3af869301be 0x17dc3ae894b0eaa)) (q (w 0xe3c0828dae871f 0x156c09f81a3071f 0x2d9406f80e501b6 0x71c01d8089003a) (w 0x2e646068170827f 0x85c20b837b026e 0x754212841f0ace 0x141c30384cb1806))) (q (q (w 0xf244c484b30347 0x156c0da812900c2 0x1d54485875f0d26 0x2ae21f1cb650652) (w 0x12cc1848cb5050a 0x21ac0d182cf184e 0x1b842ad83e31016 0x2d94194886d0ebe)) (q (w 0x12442a043e38452 0xae42558d490166 0x195c15386790f12 0x48408f899310d6) (w 0xf8c07e810b0212 0x141c06f80e501b6 0x252c3af867f0dfe 0x2d94194886d0eba))))) (q (q (q (q (w 0x118c605412182ea 0xcaa1f1c86d1076 0x141c09483c90966 0x1d54485875f0d26) (w 0x36ca195c1b50bee 0x39406d832b0216 0x107c265432b81be 0xfe62bf883c87ef)) (q (w 0x17dc2ad81210656 0xec044801d16ca 0x1faa090c13f038e 0x7541008309061a) (w 0xf244c485d50966 0x1b842ad812900c2 0x1d54485875f0d26 0x42c50a430d836a))) (q (q (w 0x57c1678d348657 0x2d94186880b10d6 0xcac2fb875f0dc2 0x4fc1948121071e) (w 0x37c07280db0ab6 0xec044801d16ca 0x6045224121838e 0x32441bd817302e2)) (q (w 0x1d8c31e85bb0116 0x2e442b2843d0832 0x179c25e84bb0eea 0x17bc10d81d50bd6) (w 0x4fe41783e50a0e 0x4fc42681411549 0x74090850701b6 0x4fe04481c70076)))) (q (q (q (w 0x2e6453685a504b1 0x18f42dd876306f6 0x179c25d8a071722 0x181c0d185eb0966) (w 0x50641783e10bde 0x9cc0fc84bb0021 0x108c4df85511722 0x2a942a38ba31806)) (q (w 0x141c06d8141109a 0x24220a0c2cf0216 0x1c7c0948c0b008e 0x368c36f8689056a) (w 0xe845968d4f17c2 0xb3c0a087f90a2e 0x4fc194887b0216 0x4844558891036a))) (q (q (w 0x3940e3801d16ca 0x76044803b01be 0x21ba044cb1f0251 0xe72090cb910a8e) (w 0x151c60189bf1722 0x21a401d80db10de 0x4fe00e8865016e 0x13f42818121194d)) (q (w 0x219405b8869027e 0x12d426840b7803a 0x1ec209fc51f0243 0x1eac0744141816e) (w 0x3a401582e681d3 0xcbc36540bb8176 0x1e8401d80db0286 0x1294371415f816e)))))))) (q (q (q (q (q (q (q (w 0x6245d78541154e 0x138c05d4181835e 0xb3c1d18aa10576 0x6043cd815f0f4e) (w 0x19ac48589291296 0x1d543ae86ff0dc2 0xf7c2fb864f0ebe 0x1eec3db87ab0076)) (q (w 0x1efc0a085150f4a 0x50c6be40bb816e 0x5043dd85f70eaa 0x119a0a1c0b70f7e) (w 0x3f402f415f896e 0x16ac13887e314e2 0x87403985330476 0x5b409c817312ca))) (q (q (w 0x35f421e81bb070e 0x1cac074801f0e76 0x1e6c28381bb070e 0x242c3d0803b01b6) (w 0x2dc2fb87551252 0x1c0c0a5822c81d3 0x39c32b8661132a 0x252c271815f01d2)) (q (w 0x1d74370890b1252 0xb3c2fb875f0eaa 0x2ec3d481430f4e 0x1eec3db87ab0ab6) (w 0x1e943df81410a2a 0x205a05dc0b70076 0x1e740a187a716ee 0x1e943dd87bf0176)))) (q (q (q (w 0x6e466740bb816e 0x3a628382a681cf 0x1eec05d824b1af9 0x26fc3dc4141816e) (w 0x179c25d8b911306 0x9020a1c7a10346 0x76415282b917ea 0xd6c0d782e7114a)) (q (w 0x1d7c33581430f36 0x1e746be87a50bee 0x36c1ef87650652 0xb3c3d880bb0076) (w 0x1e9c2fb875f0dc2 0x2dc3d287bb0282 0x1e84325822a8283 0x5043d441438bde))) (q (q (w 0x17dc3af86e10286 0x2ec05b87a50f76 0xad415c87848177 0x50e04b80c08283) (w 0x32da0a5c5f11919 0x2ed20b6c30906ca 0x13520c0c12513ee 0x68e48588270aba)) (q (w 0x38c0e3c6cf0249 0x756167810b0356 0x25fc485892105d1 0x2f8c115c68b0d12) (w 0x492116c10501c6 0x75443d422b8456 0x17742f5831683ab 0xa9e08589e48497))))) (q (q (q (q (w 0xaee486890b18cd 0x1c8a186c4bb0bd9 0x132a065c2d70196 0x4400b841b01f6) (w 0x167c15084690036 0x8b6293822c8657 0x15b21b2c10b0301 0x88e2de8223087e)) (q (w 0x106a1c7c0cf01f5 0x364c69e439d88d2 0xc9457643c98742 0xf9627a854287c3) (w 0x43c33387ad132d 0x69c5e844018766 0x10462128c24834f 0x9d606182750059))) (q (q (w 0x1f9a214c0e115dd 0x142c296853f033a 0x6761e585bf0c8a 0x1e144f3809f0059) (w 0x14f40cc81ad0946 0x4740ce89810a7e 0xe9c3e38375070a 0x141c27687ff107a)) (q (w 0x6ac683402d8a06 0x6762b98848813f 0x1ffc41e88510782 0xf0606d8c0286eb) (w 0xdd21e5cb931a31 0x17bc0ce43758afe 0x359449b83a70c82 0x15fc3ff883d10a2)))) (q (q (q (w 0x1e8a1bac3751ae2 0x7e4549422d845a 0x6f413a8b3f0b3e 0xb0411687e70136) (w 0x278c25187850846 0x4741a685150a82 0xe1c3e383850ffe 0x17dc3ae894b005a)) (q (w 0xb641e83811072 0x1f1c01681ab0f45 0xeda016c83d070e 0x8b65ab8a430676) (w 0x35c41ba857f0059 0x36c01d8848805b 0x178c2fc8c031486 0x252c29f84ed0c56))) (q (q (w 0x17dc3aa875d1252 0xf8a01dc51505c6 0x27c0af89e30046 0x1a4c485894b0252) (w 0x1d7c3aa875d0dc2 0x17dc08583030a2a 0x1f1c3d1833b96ce 0x152c01d88391026)) (q (w 0xb41ba8d710afe 0x141c1728cb886eb 0x6cc3f387c70f0a 0x1ffc3d181a10356) (w 0x88c00b42e58332 0x35c42bf82e4870b 0xb61fc8375005a 0x15920cec0bb0339)))))) (q (q (q (q (q (w 0x17bc2dd8c350532 0xde42b98d830a8e 0x214430387ff033a 0x274c6c1419d9ae2) (w 0x212c0ce87a30ae6 0xd34016857f107e 0xe64098038833b 0x18ac2a38b91074d)) (q (w 0x35dc2b986071b06 0xa660ce8d710afe 0x18245b08223152d 0x18ac4068aaf0bb2) (w 0x20e435185470ffe 0x9cc4df85150076 0x108c2a385511746 0x6bc01c8d728077))) (q (q (w 0x15cc6c1803b0332 0xb40ce82990afe 0x1002016cdad1ae2 0xacc65540398a4e) (w 0xf9201dc3eb07ce 0x29fc386419d894e 0x32c214cc1b9157a 0x13ea172c50701ee)) (q (w 0x141c65643758e4a 0xf8e0348c58874f 0x7f2034c069151d 0x252c3aa89291216) (w 0x12dc26941fd8eba 0x2eba200cc590cc2 0xcec05d443f8cd2 0x152c2b98d830f46)))) (q (q (q (w 0xb441e864b10a2 0x2c3c05d433b9ae2 0x290c08588491076 0x12d430087a309a2) (w 0x252c29f8541177e 0x1d740fe890b1252 0x212c41f86130eaa 0xb4325898110a2)) (q (w 0x20f419d85f70f8e 0x20f43258981087e 0x13461841fd805a 0x7f2026c4cf09a2) (w 0x12b454b41fd8afe 0xe1420d433b895e 0x132c53885dd0976 0x36bc30f872b01ee))) (q (q (w 0xe0450184271ae6 0x6ac0d08551137e 0x108c6be85470176 0x66401685731b06) (w 0x35c40fe83f91b62 0x1434278853e83fb 0x10bc2668d9e870b 0x17b41788c0287f3)) (q (w 0x12ec00b841a887f 0x109c30f843f097a 0x2ec4df85511722 0x181c2a385ef1746) (w 0x15cc3278d830846 0x7f41ef8d71005a 0x151c5d8402d9b62 0x13c453541fd8aee))))) (q (q (q (q (w 0x347221fc5410a7e 0x1b8c01d8351073e 0x4360868c688887 0xea225c0450cb1) (w 0x192c586446786a2 0x1246100823a88d3 0x13163718cbd0075 0x1f02266c19d0885)) (q (w 0x1e743f681ab16ca 0x13ee0858b8089d7 0x140607280df0cc1 0x135424284f115dd) (w 0x15b62a0853f175e 0x15b461184a907c9 0x196432b867100da 0x1e021f2c02301ba))) (q (q (w 0x192c5b284090592 0xe1426644a9879a 0x1ada1c2c30310da 0x108c227456d8e0e) (w 0xf9425b80ea8b03 0x134426a8023008e 0xf961f88129024a 0x108c0f585a10ab1)) (q (w 0x1fac3f287f512d2 0x44c6dc43f18c0e 0x15cc05d87b48b1b 0x1f6434984fa8b6f) (w 0x23e42fb85730ebe 0x16dc05b8b651b8a 0x38c06f81228b7f 0x23942fb80db01ca)))) (q (q (q (w 0x15cc43b8861111e 0x2dc01682290b7e 0x15cc44541238b6e 0x16dc05b81230b7f) (w 0xc2410181288247 0xe7c37086931216 0x39406f875f0eaa 0xb3c44785f716f6)) (q (w 0x21b443b88610216 0x48c2db80b70ae6 0xf92091c02d0452 0x247c33386890b0a) (w 0x14541d1862f1896 0x29dc4d042038216 0xf960f78381064e 0x1e843d48ac91305))) (q (q (w 0x362a2dbc5730f6a 0xf962b9888b07ca 0x169c3888073097d 0x256407c80f10a06) (w 0xe0432586e91276 0x220a25fc5791112 0xf9425f81db83b6 0x2e8a25fc02d0b6e)) (q (w 0x16de1f285a783de 0xb42db84bf1131 0x29ac5a744bf8246 0x83c25a86b90bee) (w 0x1354268839f009e 0x42c4858be1104e 0x1f5c07487f4841f 0x368c3c883850742))))))) (q (q (q (q (q (q (w 0x36c2e684ab094a 0x1a243968b850a82 0xb4114820f0dea 0x15e446a810b0ab6) (w 0x9b42488a6681d3 0x227c5cc80eb03ce 0x1f5c030802308c6 0x1a4c2668b850252)) (q (w 0x181c08582e30dfe 0x242c486837911aa 0x17dc3af875d1296 0x235a1c2c579005a) (w 0x79c2d282ff03c6 0x36c1fa889f1732 0x1cb42668b850fae 0xde41c286f50d12))) (q (q (w 0x143428b87f5162e 0x2354074850b0a26 0x80c44186070af2 0x362c6e089830216) (w 0xb8c01682290c26 0x78e2b987b481d3 0x1cb45c289b30a7d 0x188417f42038d12)) (q (w 0x80a1c2c0db193e 0x2392101c10b041e 0x2e5c28a8b85070a 0x80c28585170fee) (w 0x78c085857311be 0x34bc2f481d70bce 0x8a421189a10ab2 0x2e8c01680e903de)))) (q (q (q (w 0x3a601680e903de 0x3a447c85a71131 0x21b40168123097e 0x48e2b987d881d3) (w 0x223c5b281cb11c9 0x6ac09185731116 0x23e41f28dc503c6 0x72e074802d0452)) (q (w 0xb9427584a913fd 0xf2c0d981a10332 0x260c0ed81ab05c6 0x3a401688990176) (w 0x16dc05d41db8396 0x72e01681cb03b6 0x78c05d85a71305 0xb407481cb036a))) (q (q (w 0x72e071862881d3 0x176c6da8233063d 0x36c6b541db8bd2 0x80e2f08b690c5a) (w 0x66409180fd1701 0xfb45b283131056 0x362c2118c011b8a 0x2e0c091420f864a)) (q (w 0x3f45228a6d05cb 0x25946578c89023a 0x16842f085e9057a 0x7c469689a10482) (w 0x30046e28d3100f2 0xc940f18d8b0846 0x300c06880fa8627 0x32241a5861f0bba))))) (q (q (q (q (w 0x96411882df080a 0xc5422e89a1023a 0x49407e8db5130e 0x30040a481ab01c6) (w 0x168465783250846 0x17740ae8c02870b 0xb7c2018c890696 0x11744d082590462)) (q (w 0xc946da8987062a 0x8c61c38507195e 0x62c2598ab309a1 0x1e4a0c5c0fd1806) (w 0x6cc20182c90ae6 0x62c06d81250332 0x141c1c3823101fa 0x168465783850246))) (q (q (w 0x83c19287551216 0x17dc3af86930626 0x108c6008dc503c6 0x62e01680e91b16) (w 0x80c07e850705c9 0x17a40ec81eb1912 0x37142a885590bb6 0xc946c584231802)) (q (w 0x7440eb89a0841f 0x1a4c0c5820e83a3 0x78c2fb875f0cd6 0xb46c581d101d2) (w 0x194c45386808317 0xb4c08481e50d52 0x20c4176828105a2 0x22941f382e9024a)))) (q (q (q (w 0x1a4c37f835b01c6 0x75e2fb875f0cd6 0x48c28380f516d1 0x7c0f889a103ae) (w 0x30046e285790452 0x6d40748d8b0846 0xb40f1818b0b7e 0x75c6ae812a841f)) (q (w 0x19ac349835b01c6 0xbaa0ebc5f70ebe 0x8c616685eb0782 0x145c1fc849507e1) (w 0x134c08a80170a16 0x12ec20d80fd09a2 0x26142f68c910966 0xc0c30385f107a2))) (q (q (w 0x178c57a831e85cb 0x18dc3fd43138bba 0x35b41cb83cf1566 0xbac1a685d30c56) (w 0x300c06d85b11a7a 0x8c40da81d10626 0x134408a8ab28627 0x300c25984bd0836)) (q (w 0xc4c07e812501b6 0x8cc11882e50c9e 0x1a4c37f89a103b2 0x24a4485875f0cd6) (w 0x83c0e885f70eaa 0x6d40eb81230a0e 0x30046e2818b0b7e 0x15e40f180e90846)))))) (q (q (q (q (q (w 0x16842cf802d0452 0x311c11d434b9b16 0x3f40308219063e 0x3bc092812b083a) (w 0x17a42a68b6901b6 0x17dc3af86930bb6 0x32e41098312870b 0x1a4c37f882b0c9e)) (q (w 0x1d54494875f0cd6 0xd2c2d081d10bee 0x141c1c289a103b2 0x8a42bc81d70246) (w 0x62c2df81b5041e 0x78c2118c011b8a 0xc4e0168d8b01d2 0x86408a82e51565))) (q (q (w 0x12cc25e841b09a2 0x3f409280db1806 0x26840ec82310626 0x1a4c2cf85a1070a) (w 0x1d54485875f0cd6 0x141c10781d10bee 0x16fc0da81d70246 0x108c6008dc50316)) (q (w 0x15e40f180e91b16 0x80a107c02d0452 0x83c2a8855903b2 0x6d40eb81230a0e) (w 0x1d7c335818b0b7e 0x108c6008dc50bee 0x8a46c5857903c6 0x1872091c0e9005a)))) (q (q (q (w 0xb44c180b71002 0x2de6e0812301d2 0x308411c829306f1 0x1734548418b8646) (w 0x79c6df88830392 0x26ec07e83970316 0xc8c16c8afb036a 0x370405b80bb1306)) (q (w 0xb407481230436 0x2e8c0f780ba816f 0xb409180b701d3 0x2de25d89f2805b) (w 0xc12091c115063d 0x32ac361865f021a 0x3e439d410d8732 0x72606f891c8317))) (q (q (w 0x80e084843509a9 0x119a107c4b713dd 0xb960d48c6b100a 0xb920ebc1a903ad) (w 0x15cc46442e59b4a 0x282a189c02d060b 0xb46bc434b8592 0xf063938754870b)) (q (w 0x2eda091c2250245 0xf2e10d83230be6 0xc4c074802d1b59 0x42c0ef402d870a) (w 0x77e37e844281d3 0x42c4d48b871699 0xe5c4dd43138a2a 0x180c1d58636870b))))) (q (q (q (q (w 0xfb607c8a8087cb 0xfc64318b411119 0x29b21fcc5931681 0x26b2202c5d90bbe) (w 0x344c2e7441b8bb6 0xfbc4c3811c88bb 0xed467943ef864a 0x2de27f80b688cf)) (q (w 0x12462cc85951829 0x12a609480230249 0x24343468aa30cc2 0x283a25fc6f50df2) (w 0x10402286e70d4a 0x4a4056854089d7 0x42c5f086890e5a 0x12a422581288b33))) (q (q (w 0x1b843498aa30616 0x144c22a8a5d0e72 0xaa436186c90b32 0xf9c1f4836106a6) (w 0x306a154c10b16da 0x12a40948a5d008a 0x252c551830b0a26 0x1bf44868be10d1a)) (q (w 0x2db415486f50df2 0x2b9c36142a98216 0x29ec50e444b95ca 0x13bc22a459983ee) (w 0x122428a8c17175e 0x1a0c37583bb0bf6 0x9fa2d3c1b50d92 0x16c654885f716ea)))) (q (q (q (w 0x4a416a804517cd 0x16c4183830b0952 0x1d7c3708aa30d26 0xe0c0b945b78bee) (w 0xce01989ae8bbf 0x7642e983f90ab1 0xfe61ae82ed05d2 0x216a300c35d1825)) (q (w 0x15e4456461f805a 0x15e40e8881e8c43 0x540078019115a 0xae40d883ea801f) (w 0x188e0d88808802b 0x185a313c70b09f1 0x18a62c9824d1aae 0x18b6167835d1751))) (q (q (w 0x302a31dc09b0705 0x78465d463d8202 0x26b20f0c34906ce 0x188445688d7005a) (w 0x11941578417083a 0xabe007845908be 0x293a20ec2d912e1 0x116613c855704de)) (q (w 0x134a232c5d30eb1 0x183418645578ba2 0x18865ce89ac861b 0x11dc0fc8031089d) (w 0x19564d6855104e6 0xc84308805914dd 0x37c32b466785b2 0x2a8461380ea8caf))))))))) (q (q (q (q (q (q (q (q (w 0x50a334c30310da 0x24e4510467180e2 0x19e61b181a90c36 0x1a164bf89131981) (w 0x2b0a351c4f30a85 0x1a1439746a5837e 0x26e44fb81288d57 0x155c30a46b98216)) (q (w 0x1b34335890b0ee2 0x19b633681288d97 0x32e2367c0df1571 0x1a9400846db8c9e) (w 0x42352c50509fe 0x229236ec50509fe 0x1c5a373c26704c2 0x301a374c96b0432))) (q (q (w 0x13b446885f71686 0x1c5c06784bd1806 0x1c0e2c687fb118a 0x2392382c5470ed5) (w 0x16402d87050ae6 0x1c0c0f88d768e23 0xbb2381c8830e22 0x23ca388c0e306d2)) (q (w 0x278c3cc47038e06 0x33b40cc81bf1566 0xc9441b864d081a 0x1f843ae894b11a2) (w 0x17dc3af866b0e22 0x231401688f510d2 0x27e41c1440d83b2 0x20dc192840d04de)))) (q (q (q (w 0x1d7c33587110fc2 0xb447a88690bee 0x1022206c1d9118a 0x10346bb47138c9a) (w 0xf742f98576881b 0x4140cd812501b6 0x2c3c3f08321106e 0x2aa454485768337)) (q (w 0xf7620683210606 0x23141ee8b970335 0x27b4374419b881a 0x7b46578987062a) (w 0x1034190819b03ce 0x66e47988370e06 0xf760f7888311e5 0x132c55c84b31969))) (q (q (w 0x309c1848505050a 0x151c3f086e1135a 0x38c06f80e50ebe 0x17dc21188e501b6) (w 0x22cc441857312ce 0x8a4085802d03b2 0x1352206c869059e 0xf74206457782ee)) (q (w 0x23cc0cd887f118a 0x23ca0cdc8f31aee 0xb3c30043dd8afe 0x1ba60f78882881b) (w 0x66c44a840d10d2 0x23cc462802d11ea 0xf761ee885103b2 0x134c24684d90a51))))) (q (q (q (q (w 0x6d40cf811f1242 0xb42ca88f4823f 0x7f2294c8f3118a 0x23742c988f30452) (w 0x175408f41fd8a52 0xeec4208920823f 0x1a0c32f86eb0212 0xfac1f382810d8e)) (q (w 0x394238811f0dce 0xb4c16882ed0d0a 0x21440f7886906ba 0x23b429488dd03fa) (w 0x1bfc3ab81d91166 0x1d54485875f0cd6 0x231401688f50bee 0xf74479819b112a))) (q (q (w 0x3dc3028d76823f 0xd8c43481fd8fc2 0x47c30b8b41069a 0x17dc3ab89130ba6) (w 0x2254462802d11ea 0xf7443f88f30336 0xd341b181fc823f 0x180443483dd10fe)) (q (w 0xb447a81d9023e 0x23cc462819b112a 0x2ca42c68cf483fb 0x1f846bb832303da) (w 0x22940cf81a90ff6 0x21a416c883703fa 0x23d40ec811f0c02 0x23140cd8895005a)))) (q (q (q (w 0x7f61ee887f11e6 0x22540fe82b510a1 0x180443486e90336 0xb447a81d9023e) (w 0x23cc462819b112a 0xd0c0b9411f8f7e 0xe045e5416b82d6 0x7f628a8b148337)) (q (w 0x13521a1cb59127d 0x42c4858c3714ca 0x2f843968c068777 0x155423c803287bb) (w 0x2982019c1f10aa6 0x23fa238c3830442 0x14540858479989a 0x163609c81688a53))) (q (q (w 0x17da302cdd30a85 0x1ac4672468597ee 0x214a374c309060e 0x41408587e907b2) (w 0xaa60da82a88e07 0x19c05780270255 0x34e44a68014804f 0x17dc5bc83c0815f)) (q (w 0x21921e0c3b30206 0x26c13a47178c3e 0x150213ac2c1037a 0xf02391c51d0342) (w 0x22c24043c18a3a 0x12f407784ca8e4b 0x17fc39a47278846 0x1cd41b083b68e53)))))) (q (q (q (q (q (w 0x18dc592828d191e 0x1cde37186f10bf6 0x5ba39dc4ff1a81 0x5be16089e70706) (w 0x170a12fc25f0b6d 0x151c68245c3853e 0x195e07286568e7f 0x9ae1a0826b0af9)) (q (w 0x289c072802512cd 0x15f625786708683 0x6e44f383bf18f9 0x1ebc07187d2877f) (w 0x1d0e0d78a688ce3 0x20e21580830901 0xe6e1d2839b0d01 0x32121d2c02d115d))) (q (q (w 0x198a3a7c5f3087a 0xc3e16c82fb061e 0x884122829f063d 0x33ec3b542458be6) (w 0xb6425e85ed13ae 0x95c00c85f30a8e 0x3c4187429f84aa 0x17b41a38345053e)) (q (w 0xb642a385f3097a 0xc3e07882fe853f 0x9640fa855304ee 0x6416c85470442) (w 0x18fc2e14345853e 0x33c069831f0bda 0x15943b5849905b2 0x34e2f98547068a)))) (q (q (q (w 0x7d42a9827705fd 0x26fc304801a868f 0x170c2728a588b87 0x365412280d70bda) (w 0x1264069834704b2 0xa7c1a2876b0aca 0x151c2f980130032 0x287420b401985b2)) (q (w 0x10640fb80d38aaa 0x151c2b28563044a 0xa7e2f981d10032 0x34e06981f7055d) (w 0x7d41a384c30aa9 0x25f431f83d10bda 0x1dac02d8245063e 0xb642a380d3044a))) (q (q (w 0xa7c2f981d10032 0xf6079803c8033 0x48a122c75b1441 0xc3400b41238be6) (w 0x67c5de429f8b72 0x168c1508550861b 0x45e08b82588543 0x151c15782a1002d)) (q (w 0x3c2f98d95022e 0x45e157805b044a 0x95e4be82570b21 0xc7c18a82d9065d) (w 0x62e078818a8543 0x186c140846f0e69 0x2b9457383eb07ce 0x11c0228a1a863f))))) (q (q (q (q (w 0x1d54485875f0dc2 0x10dc2b68ce4868b 0x115c22d852e868f 0x178430789ea882f) (w 0x12a402786688833 0x42c5568d070616 0xc2e3af86930dc2 0x130e1838ce50611)) (q (w 0x2c92186c30d10a9 0x64a146c8ff051a 0x5bc06344e58272 0x158e2b98d828a5f) (w 0x16620a5c64b0295 0x13c1a3456d81f2 0x16460dc865a868f 0x375a0b7c1bf02dd))) (q (q (w 0x37c69945998342 0x11b62368bbe8b47 0xf722d8c39f0b61 0x2b5422543dd8a2e) (w 0x170e57987368897 0xc7a266c1af0999 0x25945fe431f95aa 0x86c1e583bd195e)) (q (w 0x15fc42743bd801e 0x18262b988e28797 0x936126827902d5 0x2fe213cc58307e1) (w 0xd8415843f187a2 0x183e00783d08b07 0x26e231fc011055d 0x19ac1b38c4904ca)))) (q (q (q (w 0x196e3ab89130ebe 0x13662fe84d90c31 0x198e1908caf062d 0xc1a334c3691259) (w 0x15f219ac3350666 0x196c2fb457d810e 0x10b45b485548cb7 0xd74452442d83e2)) (q (w 0x1d461bd8b988e6f 0x12a4092815f01d5 0x1d54349890b068a 0x6842fb8bbd0ebe) (w 0xdb23adc4f70a2e 0x185419a82670b2e 0xb4427436d8c32 0xb6419188588ecb))) (q (q (w 0xdc44b282388ed3 0x1e5a3b5c32703de 0x157c3f147758366 0x91c1cc85b68abf) (w 0x82c0864247849e 0x18342958642821b 0x11f623e80c2849f 0x2f44f3813d02d1)) (q (w 0x16de0218344827b 0x10862108cdd0aa1 0x19643308c23087d 0xf8c095460d81d6) (w 0x29ac35143e3824a 0x315c289850d08aa 0x1e4628a828c8d47 0x6441c98057014d))))))) (q (q (q (q (q (q (w 0xf340dd84050326 0x1fa4434813906e6 0x142c28b85150f92 0x6cc69c854109ee) (w 0x219c42d87870956 0x35fa02bc8650c3e 0x1d744a580570592 0x35fa02bc7a510ca)) (q (w 0x2194401805712ca 0x29e2ab8a5480af 0x2eaa1c9c1050489 0xb545d444058a2a) (w 0x12fc35142d586a6 0x1bf410484bf9296 0x42c1558c4512c2 0x12fc37e4797836a))) (q (q (w 0x42c6d344bf8216 0x242c50f83068f33 0x7a4207479d921a 0x170c3738c48881f) (w 0x14fc5d785a709de 0x2bdc3c8848911fe 0x1bfc48989291296 0x1d7c3ab87550eba)) (q (w 0x17ec49a85f7036a 0x171462445a78a2a 0x13bc28a896d0b86 0x17dc43245c589e6) (w 0x12243b685c48f57 0x262c494894b0a82 0x215c3d587550eba 0x219c28a85fb0606)))) (q (q (q (w 0x1245f645c58176 0x1a6c380813302f6 0x122439184550e1e 0x24a44a5820f1212) (w 0x1d543ae86a71216 0x17dc08285150ebe 0x17ec2ad85c5075a 0x13bc431885710ca)) (q (w 0x2ec43384f709e6 0x122c0248c308267 0x1714082817f1212 0x1a9c38e894b0a82) (w 0x18dc3be87790ef6 0x156c27784f30266 0x2ec43385150bf6 0x14544328b3710c6))) (q (q (w 0x193423884088093 0x16ac1e2880300ae 0x219c3aa892912da 0x1fa43d588690176) (w 0x6ac0d087870f92 0x215402481990366 0xc0c42b88630b4e 0x21a443280bb10ce)) (q (w 0x1f244508bba8093 0x12442e405790aa 0x2192024c7a510b6 0x2f4c3a0413390de) (w 0x4cc39f803303d6 0x31fc41585e905c2 0x18c42f9855b1006 0x1112019c21b0092))))) (q (q (q (q (w 0x7ac11c8bd704da 0x4ce10d8b951b7e 0xc3454880611675 0x1fa442a8397033e) (w 0xb840898a6f19d2 0x36fc20787410f4a 0xcc07e81330ace 0x86c02488651006)) (q (w 0x13b40d3885c8067 0x155a099c85b02e2 0x326452a8659008e 0x217c09980571142) (w 0x8ec0f5827104de 0x18412d885710c6 0x242c3ab8913061a 0x1bfc3ae894b0eaa))) (q (q (w 0x17dc3af86930952 0x21540cf871710ce 0x19620bdc86510b6 0xfa43c38c9900c6) (w 0x12a40bd82a5058a 0x17dc3af86ff0d26 0x3543f4819f061a 0x218c07e80cf0226)) (q (w 0x21543d2821b10ae 0x96c4328033064a 0x10460540cf8192 0x4cc09681790156) (w 0x494138826f01b6 0x252c11d80570952 0xa9437f86930d4e 0x2a443af875d00c2)))) (q (q (q (w 0x216c38185f7177a 0x1c5c433822910ae 0x21540cf839710ca 0x33c39e8c910fd2) (w 0x86c02480c905c2 0xce01987a5064a 0x21940248a7910dd 0x9b4696886e8083)) (q (w 0x1d040f480790476 0x219410d80330082 0x1d0406b8b7c8067 0x10642f98a790ec2) (w 0xf4410d8dbd1922 0x21bc02488030066 0x13dc5bf403390ca 0x9644eb89c88083))) (q (q (w 0x15e6bf88648093 0x11ec4d640338066 0x1942067c5510157 0xcc6e240d58c0e) (w 0xc7c2a1403390ca 0x44e27b836301af 0x1852099c4a91865 0x5e6279853d08de)) (q (w 0x2424082820f0265 0x300a099c5170342 0x295442f417b897a 0x9be08284d484db) (w 0x1e92138c39f0d01 0x216c01988530c5e 0xc364328b8b10ba 0x1d5218fc5151781)))))) (q (q (q (q (q (w 0x1e9408585f70346 0x216c28a830d10c2 0x2194019885310ba 0xc365c588648347) (w 0xee42a3833504d9 0x6d42f786ed0776 0x150443086b30eb6 0x130c489894b0a7a)) (q (w 0x1d7424284310ba2 0x2484142804f0eae 0x30dc2fb84d509a2 0x242c3d2810b17c2) (w 0x215c289830d121a 0x15c114803310a6 0x187c43381a310d2 0x3392136c85d10ca))) (q (q (w 0x5e437186b70ae6 0x134402785d1096a 0x218c4138be109aa 0x9b402b822910ae) (w 0x1d5c48987a50216 0x1d744a587551216 0xcc429885d0bee 0xc36432861f10ce)) (q (w 0x16dc306857319cd 0x2ef409284a90d6e 0x218c27985370dc6 0x9b402b822910ae) (w 0x1a4c37087a50216 0x17dc3ae894b0ebe 0x187c433803310a6 0x2174186850d10ca)))) (q (q (q (w 0x1ad42b984c287d3 0xc2414283b90dde 0x17442ff8b7917d6 0x6d40d5836d0ba6) (w 0x8a442b88630a86 0x42c13681a300ae 0x244c3af86e10f4a 0x17dc3ae894b0eae)) (q (w 0x187c433803310a6 0xc34286851710ca 0x1b20d1c3e910ba 0x2ef425486770b6e) (w 0x34e40d1853914d6 0x218c186850d07d2 0x42c02b822910ae 0x252c3af86930f4a))) (q (q (w 0x214c42e85f70eba 0xce42d88650066 0x1fc202bca7513d9 0x68e1cb83cd159e) (w 0x22e2136c9ed0065 0xe04019430d8af2 0x1c54078882287d3 0x15b43b5824100a6)) (q (w 0x20cc0f7837112ca 0xb444e8327005a 0xe0c0b78cc686e3 0x10660da88a4881f) (w 0x64a222c4ff1469 0xefa237c3d30a5a 0x2d541c140b98172 0x13920b0c1b902c2))))) (q (q (q (q (w 0xb1e4f382c71262 0xca238c3af1a45 0x3bc1574395872a 0x17ec4ce448b81ea) (w 0x14e64808ba689cb 0x2b7449d898d0601 0x23f401943818702 0xda427b84648a7b)) (q (w 0xb8415744658cd2 0x11c09987088acf 0x24242a08baf090a 0x1d54485851716da) (w 0x12a4094875d1296 0x12160d0875f0d26 0xc846b883bd1b15 0x17dc4b78464877b))) (q (q (w 0x1dc040840e88cb 0x169e19080328adb 0x171602980510629 0xca30fc5fb0eb1) (w 0x9941764677961e 0xf2a132c3671892 0x22ea1b8c8c306e2 0xb445c43cb805a)) (q (w 0x16ce27985b28d03 0x1c0634186eb076d 0x305222ec45d07d5 0x14fa381c2e901be) (w 0x365402446ab8d56 0x1c564ea84d48e13 0x1c5e165872b055d 0x245a38ec2b908b9)))) (q (q (q (w 0x1b2239fc5fd0a1a 0x67c1c9474186c2 0x19844a586a28727 0xfac62d8daa8eb7) (w 0x252c37b87710d46 0x6d4369897f0cd6 0x1984351476186ba 0x1de61e28ca88ed7)) (q (w 0x44a33cc4f70cf1 0xb74187411389b2 0x32f46558d16861f 0x48628681208f0f) (w 0x309c1848d4305d1 0xb3c08586df0da6 0x1eae1ae8bb48f4b 0x1a8c364839f0f2d))) (q (q (w 0x1e5e0da830310da 0x1e6425f894b0732 0x6d4181886d0dfa 0xb561cc82d4897f) (w 0x173a3d6c2b9129d 0xac32f47b7854a 0xba466f8cab0222 0x27141848a6705ce)) (q (w 0xc0c43686e10cd6 0x10e44e34111859e 0x1f0648f8a188f73 0x213a008c0110739) (w 0x18fa1cec83d197e 0x2dc200dc01b002e 0x3dc019463f8206 0x4600b80108f8b)))))))) (q (q (q (q (q (w 0x5e28684f10319 0x1bd43448ca50249 0x13f4281801a831b 0x1f2654284d089fb) (w 0x248a3e7c5af1719 0xc7469c47d194be 0xe84316431d9ace 0x185c3688bb48fb7)) (q (w 0xc241428c608fcb 0x24440928689121a 0x16167800501be 0x12fe1ae84bf1441) (w 0x1fa61b38cf70c2d 0x200662e892b15a1 0x2a5a138c39904e1 0xdfc0194803810e))) (q (q (w 0x42c0d5834286ff 0xd1460543438a2a 0x2ef469c80dd01c2 0x252c27b810b0356) (w 0x21321a2c5f70eba 0xd1404f48078bee 0x20fc42187650f46 0x201c3af8693109a)) (q (w 0x15c62b8884c868b 0x43c0af84850f45 0x1d54485884b0a2e 0x21345b2884f0bee) (w 0x211c07b8c02900f 0x13b42488a550066 0x20fc19a8c790eb2 0x10c426140f7909a)))) (q (q (q (w 0x1bac37786c10d6a 0x12cc0bc80f70772 0x134402782850ba2 0x48426a88971242) (w 0x1b841ef884b107e 0x1d5c489875f0cd6 0x57c403875d1296 0x210c2fb87551216)) (q (w 0xd143e38b65109e 0x1e8a07bc84d10a2 0x3dc183415f8216 0x1d7c370815f1242) (w 0x21342fb87551216 0x14dc1b640f79086 0x212c41f87a30616 0x144c3ab891307be))) (q (q (w 0x1b844918b790a1a 0x2d9442785f70ebe 0xd1a183c7c7109a 0x174c2ab83090aba) (w 0x1d54485875f0dc2 0x3dc28983070bee 0xd144288843109a 0x341c06d8628866b)) (q (w 0x108c2a387a30aa2 0x13b429b8d710ac6 0x1d5c489875f0d26 0x21345b2884f0bee) (w 0x10c640387e70376 0xa1418482cf06d9 0x1d6430a826715a6 0x20fc18383350862))))) (q (q (q (q (w 0x1d7c37083df1096 0x213c2fb87571226 0x2144403884d16ca 0x143428983450f8e) (w 0x210c0af884301ee 0x1e1401387a281ef 0x2d7c0ca8093012e 0x210a013c01f0e1a)) (q (w 0x5ba0afc84d005a 0x1c5c56081150172 0x2d7c0b040b98376 0xfec04d80c3167e) (w 0x5860dd87ff0706 0xefc061852d1005 0x1c5c08a8097032a 0x6ec1e387ff02c2))) (q (q (w 0x4142424161816e 0x5bc14c42678bee 0x36454b833b010e 0x83c13387e7016e) (w 0x1f1c3ff884b0f46 0x17dc3aa890b09ee 0x20ec276815f109e 0x2ee43d14307909a)) (q (w 0x252c28583070f0a 0xc1e42685f70eba 0x1e8c133c20f04cd 0xc1c29687e7066b) (w 0x212c2fb87551216 0x142c0af884f109a 0x83c24243079086 0x2d7c3f387a30a2e)))) (q (q (q (w 0x1d54485884b01fa 0x212c19a43458bee 0x21342fb87551216 0x25c5dc8784866b) (w 0x3640ca870d0f46 0xf1c19a87e70376 0xd142fb875d1296 0x13dc3e383071086)) (q (w 0x213441d815f109e 0xb4c06f80cc86db 0xfc3308c59096e 0x1c3401387a3025a) (w 0x1f9c0dd80d90322 0x14d429b85170d46 0x212c41f834506da 0x1a4c5878033078e))) (w 0x1d744a5875f0cfe 0x1f1c18388430bee 0x20ec0af884f09ee 0x27909a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,144296672407940112621859237044169738469395),(4,1805979735667294212),(7,163),(8,981900731069595794),(10,1441187618913198097),(11,3579078225696647258134),(12,127008962437301),(13,14631420108),(14,9335092931772841107481),(19,631407756905040883306010689576),(22,16979533911),(25,1474612),(28,69824827285535),(29,122113314174702019414515744),(30,59244043621148172366184581),(32,12987070831176628543513),(36,631419243840500862888850063522),(38,6936846558568276579038940627583052),(43,42705668583689965552067585973433802888),(47,59848285192545700758487175),(52,10330361346456203501573),(65,8707854109071897665669),(68,29319919473846178935914504),(72,126458804101254),(74,9961593115210722435078),(79,84628386433217747979804692),(83,940937797626606989540978032662),(85,9298226492170550616260),(87,3579082717203525738513),(91,140202430685341),(92,42540468424318194002043678809056845969),(93,139103724535895),(101,28412155085388391460806675),(103,1135033015347159236),(105,8449626698791435518086),(106,141304358985920),(107,4237620758465098451033610514185888561751359520),(108,100615985537171),(115,626464157218677831915835392145),(116,38386973832963681350492185),(117,19949194611137382822494212),(118,846777897163399315),(123,7121199886465027727400),(134,3456759802611396243640586916833859183545827332),(136,8782545832198088765692615363829798),(137,4237620758465098451034516765774698018983116829),(139,5172586446448372684998147017162884),(140,12215107735),(142,1139516821281816738),(143,17047003262),(144,1540284404982276118),(145,8523251546600273862791),(153,56830176156968597781785874137180528665),(158,32071438929596323254228307310650990729),(159,1540300897656692758),(160,92368640942129),(161,62870046294216368882516103),(162,8523224525002106986646),(163,544759509646406076895413289100),(165,1148557007093506231),(175,16979918888),(176,349852646799735538830931178181651961356328),(181,5111711971772587458231506138464396),(182,3456787025698743914287273994032821927711842326),(183,544751954487240799467821211788),(188,114860939934234693262360653),(189,125908846542995),(190,1387141674538803220),(192,18135916674775919785852948),(194,67405731857672160349945996),(195,67405731727066671241920652),(196,122113314269300151913193504),(197,99515802632216),(198,1020090702294815356998461366294),(205,1067465274826399925),(206,1585320400316006429),(209,767599900499239650310750617625),(210,1585336894332592145),(211,12986944727638753157151),(224,10330568516987066195975),(227,18135842874288826065534996),(228,3468379728164182761491),(229,53175367506875337320618076055888175129),(230,139103053660280),(231,213861857525859),(232,1876131),(233,8376949633909195151582347344945156),(234,450646445653527055394662490137),(235,299611715862578624195939508249),(237,8375677594009993519254),(239,71115847932763770206471923401461334045),(240,14020912673430744506413),(241,15436029976),(242,10773348923201055662084),(252,810742502202318980),(253,68915560935102388437680265),(254,38388006895682650913603616),(255,1026919682631049348),(257,12618036868861837647879),(261,11437445232199360462895),(263,1540282755445891091),(264,10847144912193109417990),(273,9076838540037728886919),(275,74357461319984127709347974),(277,232759023736076107084845989908),(278,7748667836847118829219899267989534),(280,11364225794678043615268),(282,6936791021115222950025),(290,19647258362691747821305864),(291,299601439181428140105944735766),(293,950363987329343654),(294,623993416772076007855203000468),(295,9445881518898898518175),(296,311992928758686608703401328670),(299,9372081034555299676359),(300,102266259734690),(303,164714279199478351238307587385444461125654),(306,114859316629765052390809620),(307,6936893606032609820045690420846617),(309,105016045478050),(310,869298643609600052),(311,12617996332615759814681),(312,14352044306644888641580),(314,515044718680813029445344657553),(316,14020390286112150470763),(317,1540300898059345987),(319,1396146124343336982),(321,1720444882952527919),(323,1396146124410445839),(324,14093884496541143916583),(325,1148557008100139191),(326,1720444885033271343),(330,515041091128496350622567727240),(331,139654017433777),(332,515036255277603405470345863208),(335,631423777792034362898391646343),(336,74356022311808544502235286),(339,84628386433217748785111057),(340,20771337609743961784390301034488209425),(343,9798992004),(344,11806208974138261053457),(349,15237447501881062907935),(355,4503172830366779974592985813885070),(357,8117414157133615865989),(362,4611978784842451255318),(370,255944016192933682284735817875106930245337399871873046),(386,15436030048),(389,113944468511401040792485913),(390,15301812310),(391,103366241058963),(393,38387195238940657437827097),(394,855785096552431766),(398,3579082704007037354001),(399,38388007003771790749605943),(405,626469297182814283415147675804),(410,50779496546733699465805855),(411,991299),(413,981899629007347752),(414,1270082716897075218),(415,130870721258093759498174490),(416,84629271732816998652125189),(417,314470019017608721424500105241),(419,3763487110844574400551),(420,1711436586065240109),(421,58337681405931763667296401),(424,14905446628856040898589),(434,26296350433634148407255060),(439,5132068668962635871980456785469597),(440,1135013221117165689),(442,307041169708493860410606764060),(443,851279847053607069),(444,1139514621721690274),(445,1139514621251829917),(447,106115556941876),(448,77078356079860737182703764),(449,869298643609600157),(450,8523224525002509697087),(455,810733704968315012),(456,106690655276233193636855816),(457,26296534923586286502748168),(458,77078282130749906077515828),(461,14352044306644888551455),(462,9298023796647515365416),(466,68177841807427),(467,76473782489586229948162196),(468,11806488200064943775769),(477,1022612829911044034013405044761),(478,1026926830194958457),(479,477898356109135971996419629198),(480,4686017983607143129113),(484,28412966787176825497002004),(485,139103656943718),(487,860288145685758111),(488,1148522920622260386),(489,1148522919883980959),(494,29319845718411576177057817),(496,77380661164111953510400169),(497,1012719580152844817852717539348),(498,1720444882952609847),(500,139101174472756),(502,1031425481885761669),(503,626455997522892336470261244054),(504,631423775873361286408464285858),(505,8377207150223629689048501349703702),(506,1139532766213562525),(507,120960373596308),(508,940927525594490895379565289492),(511,37782953658532082238308398),(512,1012738318503066872746860396548),(514,38388006895679900658098201),(517,9371986446865275478185),(518,4612230989720119058468),(519,36557684857128993526488914619855372424),(520,120960373399685),(522,8523224525002509770911),(523,17047478477),(524,4464548950739721256985),(525,1135042911152996548),(526,9408965501757622247605),(528,1031448573240721544),(531,125909249466501),(532,168797668150216573936684183444274720972806),(534,1031445272289509509),(539,1468229558850871302),(543,1010265461440143036156815343645),(544,126457663250566),(545,53171269989667405922270528087676682269),(546,8080520668986331078804),(549,980563370873363775201135149088),(553,9372054001961546399910),(554,15053020595190753755202),(556,567044850418962585529831628948),(558,33249444896445931912036384),(559,932334193106534532),(561,103374594950219900188172295),(562,4612231007312170688537),(563,1720444884831559711),(564,9408979019154379514015),(566,307041169708493862060008423452),(567,631411988293118629725665968270),(568,16948995741288587545664319651470974980),(572,38388006882169101574660118),(574,66800826302577616448790670),(580,115465402853049207104331808),(581,10537312390),(589,569515289445811285570845024392),(596,1261025489527685125),(604,1751949738842415122),(607,170158797699022534635124915750953040478233),(609,767611684168060962188527058950),(610,435579043755355389315240166094248790573088),(612,29319919505397767626555414),(614,58492522448082075042694697135748079645),(620,1711436584253612092),(623,1585320401255948368),(624,631405037375556232685008658455),(625,103374594981762691779411975),(626,4686036004055584063548),(628,76774132205442189797539982),(629,232759023920552554471440326663),(637,84628017354219986402648089),(638,16980353230),(640,15089733919008555704326),(644,1139536613564719249),(648,12986944727639021322271),(653,12986944721041146249247),(656,1540281106178498585),(660,38388006895679900456771609),(663,36557989103176568615828316027817656456),(664,17047478430),(665,130857387475110),(668,38388006895662307666550809),(670,100616656429108),(674,66526292500535),(676,15436906723),(679,139100570427549),(683,1540298698364862486),(687,7748727257969004527485739950465046),(688,9408965508355497320607),(691,100617327526020),(693,633893913775676830700539207837),(694,4462608014786254092588978835431557),(696,92365889773608),(699,103366367625806230646415382),(702,7563885733583007129735),(704,125908041646216),(705,11806479192864682352657),(707,227056332455986),(709,539803518839196218551904116856),(710,56826413324834500674486412),(711,115461787430825099138965566),(712,549700692145365843257385468049),(716,3579060207449779937300),(718,37783433323428041827393568),(721,3209972179399069605907),(723,106115288719412),(724,138554371571884),(728,4464404830053214715926),(729,2576175538225075449395465035399212),(730,896315842521899142),(731,1697904891965546503),(735,126456723087424),(736,16040902799),(737,519972560685161018099072178292426002579486),(738,855785096552194183),(739,8195039380925048233427537427439669),(747,1878068121400131634),(751,544751954376560335575319740556),(768,4612230989719984816164),(770,29319845686869884097708052),(772,138553901154425),(774,3925075450783618357533252707112160277534130180),(775,140200551833772),(776,1148524020133961878),(782,125357211459648),(783,572025880273715260),(784,1135033015347060932),(785,10330469437794794242065),(787,14942295096402295488540),(790,37781330218940160975044630),(791,124830113842983000930181145),(794,125909249368197),(796,63477573991950504935607605853692813374),(797,58337644395336281235792015),(798,1764733055693061634021262897496068),(799,10330469445491778330632),(800,9445881522749001294014),(802,1153061708313116862),(803,14093884498192089202719),(809,1751936540138848260),(810,623990999141824737876567720101),(811,14499438108649850052614),(812,1787965337157812228),(813,4686036011199792324653),(814,126033542186047456325828627),(815,1823994134176776196),(816,1842008532686258180),(817,609124836751527081486377599138),(818,15385147558008749203476),(819,1148524020133961863),(820,11363757328498918924313),(821,3547445),(822,16624574865262901811396616),(824,85767678763029),(825,3252489),(826,3318025),(827,106115154288692),(828,37782916796561983707258905),(829,3318031),(830,3481873),(831,3547409),(832,139103522725988),(833,1769972931565568044),(834,544953148775759880),(835,1139516820879220884),(838,3449113),(840,3514649),(841,3547417),(844,3318043),(845,3350811),(846,3416349),(847,3514653),(848,3547421),(849,1010265462141159845005101645856),(850,547227834528895546174341185669),(851,3547423),(853,309514329740872973494287368224),(855,3350821),(857,3252519),(860,215419702752330945951726510088),(861,3481897),(862,3547433),(863,1585381974309847072),(865,1783483730447679532),(866,14794766178158820032578),(867,1819512527466643500),(868,1842030525603495980),(869,93394131737687874263891990),(871,16948995716527066676862577939511820292),(872,3121461),(874,51177427936563469212387987540404125700),(875,3121529),(877,628950012964663488185845956765),(878,121509860581509),(880,3547447),(881,14942340130748496445506),(882,15053034108739421585474),(883,544995482657988640),(884,970638686314141785788682256390),(889,126459139391609),(895,3547457),(896,262462633466165444101101944862),(897,51177306242105847302383458256748224518),(898,1040457421293019302),(899,3318087),(900,631419243951253399769156255906),(901,3318109),(902,756685010740740136),(903,14610298737421724516418),(904,11363757328497979400217),(905,76776087573841296512909472),(906,29319919527919614054105110),(907,66497856775239681491214470),(908,29319919527919614859411478),(910,33249444896445931911905297),(911,3514711),(913,12987079838375883300889),(914,71334740861516989099909253),(915,125908846616723),(916,2535605765745977991584529250631724),(917,8117414157133750182035),(920,828761848849604741),(922,262470492037476332793191841836),(923,4612230989719984799776),(925,8080394567646874599564),(926,9408663734191356371094),(927,37782916796576830470152224),(928,123617277219031559224901678),(929,4612235510914549817373),(932,3481969),(933,869295344739147911),(935,127008761110663),(936,9335178530957926088861),(937,563000535318634528),(941,71282386837639178132926644044307677188),(944,51343966905819920648634667916560080921),(945,119860593524856),(946,756672915240050728),(948,824258248953725061),(949,58488567378209362856227501089109360644),(953,124830114095222515898785879),(954,9297807599672186118169),(956,7121271975399778410631),(961,869283249304879120),(963,67132504420684027294155672100308090905),(968,14093884498192760496175),(971,58488567378209362856223011785616490521),(972,11843201538727830822919),(974,15237402456538739040278),(975,75324599894032),(978,582584350045143931915580874082809567977492),(981,11363757335096324431892),(982,3579091732649453518865),(987,1657421977034260560),(988,1148544912465322129),(992,2576140871672402891056360156561430),(993,77078319285472674836906174),(994,10537312308),(996,6936836650514047664979981656702980),(999,2576140874392338474293129160089644),(1000,983018085378861543177628884996),(1005,37781330187413862662529046),(1009,115465033918161135642271766),(1010,37783433354932895636430868),(1012,114859316620756203868667949),(1015,96718677692073663508422681),(1022,657600871001948200),(1024,4686036001307275018300),(1026,14942159953224739758086),(1033,140754468380829),(1042,11363649242107861958661),(1046,1540278906014343187),(1048,96725429056282854917668884),(1078,1491011),(1089,139653278580857),(1095,299612320325443395514253123604),(1100,125356540370998),(1102,138553766936697),(1103,77075699505508196780597405),(1106,544971293066657824),(1108,1031424932129874068),(1110,80273342496888),(1114,1950091627557322772),(1119,62870636590033325060661368),(1140,1387190604416909365),(1147,12618036870511105556559),(1149,76473782525577637195653173),(1151,1720444885033271358),(1154,28412966809682178847457300),(1155,3579060201952221798408),(1156,12618009843414641926169),(1157,3383639),(1158,3383607),(1160,18740379584583234373206036),(1161,3416445),(1162,3121505),(1163,37783433354953239219109920),(1164,28318010464902690997973752619012672195767316824068),(1168,1540282755446104086),(1169,1396149973036736534),(1171,1153061709319864540),(1172,3383679),(1175,11363568183911840456729),(1176,869299742987010207),(1177,2892061),(1178,4686017978110256078873),(1179,1148557007965921468),(1181,1148557007965921461),(1182,29319919527919614859722784),(1183,38387896273767753061204000),(1184,38387453493361538668937248),(1185,1157494381789249600),(1186,9408668240539762811030),(1187,9335083926778918805640),(1188,9408668240540568117398),(1189,3514721),(1192,8523220018653901873302),(1193,1878030185027371028),(1199,126459139006560),(1201,950360688592978068),(1203,544965795038658580),(1205,103366442524819),(1206,14093884498193632993367),(1209,9408695262688423854230),(1211,2251609936497299083896645445173292),(1213,262472608100405034158728986628),(1215,3416373),(1216,1144006670839177256),(1217,15301812248),(1218,1126035161940942995),(1223,950360688727212182),(1224,148568824309665231264286933004),(1228,703187724824897537175839735820),(1229,215421214167891416914290016281),(1231,309514328670826706480123846678),(1232,15369781412),(1234,86867928686625),(1237,1711436585126035539),(1238,1135033015347019972),(1239,9298226478423836270728),(1242,1062275868051603612512635338784),(1243,37783433305411993916112928),(1244,1387141674270367780),(1245,8523251547150365376678),(1246,12618144956902162448454),(1247,139103590695117),(1248,11806488200064608370720),(1249,14905541226988472623153),(1250,1396149973036736550),(1254,11437553318590417379366),(1255,1711437685778513980),(1256,37782916796576829731733536),(1259,1148555905367113890),(1260,37783433354935644885319712),(1261,37783433354935644281241632),(1262,28412966809694825110355993),(1263,3121433),(1264,77378373727307818400473245),(1267,869296994543485073),(1268,846777897297813668),(1273,9408830389920510238877),(1277,38386973832963681350451225),(1282,12987070831177568067609),(1285,58337681405931764137058449),(1286,19647258394216945212899348),(1291,1396146124611698710),(1294,125909249327237),(1296,1441187618913329184),(1297,19647258394216945212899336),(1298,1148548762367180998),(1301,62870636653085369849487502),(1302,15790975927630359339028),(1305,29319845686888028522807328),(1307,1711436586065633372),(1310,77378373727310567179542673),(1313,1720444884832018526),(1314,10604437637),(1315,66497856833787026402869393),(1317,609126650177158998776142250116),(1320,824246153117728888),(1322,1711436586065633340),(1324,8117513257767505510534),(1326,12987070831176427241489),(1327,14647012062339038109700),(1331,1396163716931960851),(1333,15053020599039849799746),(1335,9408708773487305965734),(1336,5131994375935777747448446611333268),(1337,1108012517093875847),(1341,1022418282630906004),(1344,8449437547608159715461),(1345,9076626847213997645974),(1347,8523251547150365376687),(1349,67103020796430335752716433),(1350,15436021801),(1352,544971293200875552),(1354,633902378211913112409670434975),(1355,981897982156013608),(1357,869296994543140880),(1359,38388006895683750760792096),(1362,1867817),(1364,869299739899117598),(1367,77380587498728999716487330),(1368,725166955476254736),(1371,14094708658021262041135),(1372,252559716987521837668862312452),(1373,29319919527907518755242016),(1378,65893984233300869403254917),(1379,53199119357155448965939336),(1381,1585320401323008032),(1382,1720444882952609823),(1383,11437260579116744433689),(1384,1711437685778587708),(1386,208915598762076),(1387,1711436584052031547),(1389,115464222261428487545389103),(1391,7084396500551491420308),(1392,869298094457921684),(1393,9408965504507206557855),(1394,114859759342597481028755488),(1395,1711436584052072507),(1396,544953148775776276),(1397,702630269400391773),(1400,1720444882952806479),(1401,210015244607582),(1403,11806488233050628382752),(1404,11806479192865621934111),(1407,77078319285480921174114494),(1409,11437229051169768464409),(1410,1589788262325731336),(1411,9408947493957323702462),(1415,106115154485405),(1420,122408425186410819356295234),(1421,12987070831177568362525),(1424,29319919473846178935898120),(1425,1720444884026613847),(1426,1720444885033402462),(1427,66498484090639526938181777),(1428,6789217068525882196125),(1429,8412548563055132721192),(1431,115465033918161135172050969),(1433,3456759802610970293228846808983953707041439748),(1436,126455112474720),(1438,17249042559),(1440,14020088513050138124341),(1442,37783433354953239218593817),(1446,1540298698834763798),(1448,125355600846888),(1453,309514329740872988338164072470),(1454,12986944724889504325663),(1455,6752265023136403062824),(1456,815243901531111464),(1458,140204712665245),(1460,124809335308436),(1461,10810269458237556883522),(1462,4612122917624860639254),(1463,12617964804669589348377),(1465,15301812291),(1474,10330613566177009647636),(1476,77380661294709194334920854),(1478,2576128490155799620174094440783916),(1479,3448953),(1480,140203236540623),(1484,1139548160517439645),(1485,10330568530181138620424),(1487,14647165178680061501444),(1488,62871263855893024783581320),(1489,15504023716),(1490,15839568036),(1491,11437553313092724842521),(1494,3579082729299630088217),(1495,1585320401457225760),(1497,10330568524683647590408),(1498,1387141674270367764),(1500,1585320401456799761),(1502,544953148775776264),(1505,90166799401046),(1506,11806488200064943972400),(1508,93696436884977388666396697),(1509,138554371571901),(1510,62871706577752443885592712),(1511,11806353092076257116189),(1516,1950094376806195232),(1517,38388006954232195318513696),(1520,15237433991081979469849),(1524,15385147558008279416877),(1525,13909236889828251287559),(1535,14093884498193163231319),(1537,125908847050900),(1538,208924121587804),(1539,12986944727638752878617),(1541,19948751844240868136501252),(1543,15906668685),(1544,138003474841748),(1548,14093884489946423287870),(1553,119687567288493311217205314),(1554,990907379897245829),(1555,11437373172956055117849),(1556,12618144951404268347417),(1559,1108016365720846471),(1560,32040297760945562395926534),(1561,262474421489161483201370275844),(1563,15237433991081509568537),(1564,103367843486942513972305945),(1565,269899643983874462136911577092),(1566,1711437685778645084),(1570,11806353092076257017881),(1572,1711437685778645052),(1573,38387453493357689371549721),(1576,2150098843603716468584700197396484),(1577,1387177408666705956),(1580,15089828501747556081668),(1581,1711436585125765173),(1582,1720444885033345118),(1583,1040432129908023431),(1584,262474118076930293647676858374),(1587,103374594995273491332653087),(1589,10330469431197724491796),(1590,8296352310013454361379438493581316),(1592,115465033918169381509677135),(1594,118479379190005248588890142),(1595,945862663279975253389777682526),(1596,1711436585125773371),(1599,55617340012335922936791142),(1601,1711436585125814331),(1610,1148522920622260288),(1616,1153060608197492941),(1617,76473007717332334281031812),(1618,11806335077677747380245),(1621,14905446628856175190060),(1623,869299743725289634),(1626,13909236889828251312135),(1628,77380587539282836839481501),(1629,1387176309222187044),(1630,14905446628856040955950),(1635,53199193144132843315757192),(1636,10330320810210796642311),(1637,10330568523584068886553),(1640,14315123785353289572356),(1641,1031427681043259561),(1647,11363649248705133297709),(1648,8449478080004202184840),(1649,544971292731105312),(1651,93702598165064096694992915),(1653,1135033011521355909),(1655,824246153117728864),(1658,6789226074075533926550),(1662,631415918482700567427897598072),(1663,711634718332543063),(1665,72241804224151581202047130),(1667,10330568524683647590420),(1668,1148540514217484408),(1671,62870636594528677679530000),(1672,77077249176143169047486504),(1674,3800466176182080241686),(1677,15975272216736261414920),(1679,9408965512752537133215),(1685,5172633493308243056721180897829014),(1686,129757741392005),(1687,135805055565988),(1691,28317999314527931696611639795903146108757618139158),(1692,1585320401322582033),(1694,10330568530181138620436),(1698,936862535100989575),(1699,9076870067983295602854),(1700,1441205211435089937),(1702,837766848812695697),(1706,3800421137435417001991),(1708,851279296895164548),(1709,123615875086315979421130761),(1714,9408979014204631015586),(1718,1130507972356915350),(1719,125355600846944),(1720,15302197369),(1724,15301812320),(1726,11275280408),(1730,130857387548838),(1731,76473782489603825087250604),(1733,15436906617),(1734,702614322790277145),(1738,1148544913941913775),(1739,71334740861516989099909265),(1741,11363433067675876753413),(1742,85768417058849),(1748,648584318716813319),(1749,1842030526073356337),(1754,1022421581367271574),(1763,33551602663466231138934790),(1770,29319919473846178935914516),(1773,9408979015305954599074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec066c0810a5d 0x37c33080630f0a 0x2dc094812500c2 0x1a8c3f38c590376) (w 0x212c41f85370a2e 0x1a4c27b87c70ffe 0x17dc3ae894b0ebe 0x13b43d1801f109a)) (q (w 0xcec03b80cc8323 0x1f9c3c28783016e 0x1e8c0c883351772 0x17dc3ae894b004e) (w 0xcc42687ff1086 0x213c27b87c7161e 0x9e41d84ed02be 0x17dc3aa890b04cd))) (q (q (w 0x6462968d10819b 0x2d845af8a8116a1 0xc8433382d90c22 0x57c42784650066) (w 0x252c3d18c070fce 0x9c41d85f70eba 0x2a2a0afc84d1086 0x18ec05c42678a5a)) (q (w 0x5bc0dd81610186 0x12bc28287ff010e 0xb1c5628b5e8173 0x2a5c296809d04ce) (w 0x2dc69c87850172 0x1e8c60387e70376 0x57c3ae87c71296 0xf1c01388430bee)))) (q (q (q (w 0x21343ff80f71076 0x210a013c84510a2 0x2e342e140b98eca 0x13c6e340f791fe) (w 0x25b462e81790242 0x26040858c371872 0x17ec318884b1086 0x24a448587571226)) (q (w 0x17dc3ae894b0eaa 0x1e8c41d8027109a 0x30404e86dc82bf 0x20439d833b0a5e) (w 0x317c386807701ea 0x1f1c4248ab101b2 0x281462e87e70f0a 0x210c4c080cd1772))) (q (q (w 0x1d74494894b02be 0x212c3d185f70eaa 0x9c31883df0ffe 0x8946a340c1909a) (w 0x48e2f9843d0246 0x213405c80c11089 0x30628b80cc8173 0xd8400c87971075)) (q (w 0x320c39b88a50066 0x212c2e585cd1ae2 0x1d744a587571226 0x3360da884d0bee) (w 0x40461180210cb1 0x4ac50289990212 0x1a2c397869f024a 0x13dc0718665145a))))) (q (q (q (q (w 0x1e1419d829882bf 0x58641f865900ce 0x1e1404381b90285 0x308c2a084a3015a) (w 0x212c41f82a502c2 0x40401f845b08d6 0x2b603081050fce 0x50e0cb815d0329)) (q (w 0x586253859713a1 0x26da0b7c2dd0065 0x93a133c5fd09de 0x2b44381424f87b2) (w 0x17ec1a4835705a2 0xb7601688ea85a7 0xc1e0d480e31061 0xfac5a0825d1975))) (q (q (w 0xca190c3590dce 0x7cc01943358712 0x79e0f3803283e7 0xca17cc2f90065) (w 0x1cc401942fd85fa 0xbee17d8032868b 0xca1b0c37d0065 0xc0401942ff85fe)) (q (w 0x3ee17180fa8603 0xca079c0f30065 0x3e401940f181e2 0xbd617a803281f3) (w 0xca193c3270065 0x8d401941ed83da 0xc8e1918032846b 0xca16cc2d90065)))) (q (q (q (w 0xbc401942ef85de 0xb6e16d803285e3 0xca0f7c1ef0065 0x7dc01941f583ea) (w 0xcbe171832e83ef 0x7e2194c2e30651 0xb8c0ff41f985c6 0xbce179803283ff)) (q (w 0xca17bc2f70065 0xe2c019436d871a 0xe264f4803286fb 0xca1bbc3770065) (w 0xde4019438b8c22 0xe36541803286f3 0xca1fdca810065 0x7ec019443194f6))) (q (q (w 0x1216343803283f7 0xca248cadf0065 0x24ec019455d95c2 0x170e59480328ac7) (w 0xca2feca3d0065 0x22a401946119656 0x18ee52c80328c53 0xca343c8130065)) (q (w 0x309401945b58b6a 0x1b0667080328d6b 0xca36ec89f0065 0x334c01940ed81da) (w 0x153e2a780328dcf 0xca375c2e31945 0xb8c00e4427884e 0x1cc65578032803b)))))) (q (q (q (q (q (w 0xca195c2e30655 0xb8c05d473b928e 0xe3e171838e8177 0x19520b5c2e302d5) (w 0x1074019465585c6 0x66e0cd8032883b 0xca3acc2e31ab1 0x199c019479792d6)) (q (w 0x6600c80328ccf 0xca13cc2e304f1 0x34c019403d807a 0x62e0c5803281a7) (w 0x9321f6c3ed0065 0x198c019424d85c6 0x198e4b1803285c7 0xca3b4c7690065))) (q (q (w 0xef4019437186e2 0x15e02b8032877b 0xca187c30f0065 0xe0401944118822) (w 0x43e08787da8067 0x3c16083830279 0xe0652f8126827b 0x13fe27f85050035)) (q (w 0x366a3edc0e51665 0x354322480381ca 0x117206ac5ef0c92 0x291c36e445d8b56) (w 0x9d4136464586ee 0x10c6218855484eb 0x343a2aacd3d1121 0x1e52403c4a30956)))) (q (q (q (w 0x20bc2558807077e 0xd4c3a043bf8376 0x1d06279816086a7 0x20262ba801911c1) (w 0x9543ca8a9b158d 0xd601a808e84ab 0x1562047c4890e69 0x9c4668448983de)) (q (w 0x14fc289811284e3 0x210c422839d0f8e 0xe762e986168227 0x15661b484f70cc9) (w 0x6b625581ad0a85 0x199661e8b8f0ed9 0x1ef23b6c5151641 0x58c60147758eea))) (q (q (w 0x12f425d801082c7 0x117c0398d448023 0x202e00c8b3888bf 0x74a406c43d089d) (w 0x42c61b8c390abe 0x394494890b0a2a 0x203e2ed8b068abf 0x16cc4b6452d8a5a)) (q (w 0xf3c2c7811e8b67 0x1b022c7c39707a2 0x3c4456481180e6 0x245a314c6290a7a) (w 0x21ea409c5fb0a2a 0x9462c48159372 0x22440da88cc902f 0x15d442648198f76))))) (q (q (q (q (w 0x15d45d188e0903b 0x208642681f9103f 0x208e48589290fc5 0x17b441186cd0461) (w 0x23842fa854d0b5a 0x1024326801d1732 0x2fc11d816503b2 0x16427388210592)) (q (w 0x64c28a80fd022a 0x24c4479818f0f8a 0x9544f9813b1806 0x15f4038801b0022) (w 0x6640e8800b012e 0x1fe40d987951032 0x23340d587dd0342 0x1c5a02cc8c10f76))) (q (q (w 0x351204bc2af0ada 0x25c0388059095a 0x20640cc842303a2 0x6843fc81b30f2a) (w 0x1eec46681ab0fba 0x5a405e858080b3 0xb1c1b98139092e 0x12b404e88bf13ce)) (q (w 0x74402c84ff098e 0x6cc3ca88190332 0x6ac3ee81a10ff2 0x160202cc7bb119a) (w 0x74406282c7092e 0x27425688190332 0x1f7402c872709fe 0x1fe40d987950356)))) (q (q (q (w 0x25e3dd88cd0342 0x59c498846f0e25 0x25c09e80c31456 0x13fc28384ad013a) (w 0x16407781370e4e 0x6ac3ca87f90fba 0x206446681b30342 0x1663dd81d10332)) (q (w 0x26b404bc5471519 0xabc39385050a0e 0x2a403b80710f3e 0x2c1460340bd8846) (w 0x1643dd88c1020a 0x30e03088cd09da 0x2334077c4ab0b31 0x2f4460879501b6))) (q (q (w 0xd44d0413b8f76 0x4ec5b4814708b2 0x2f421180c30e4e 0xd63fc846108ae) (w 0x12ac47985151281 0x23342d58397079a 0x2a32061c4a1032a 0xa9c43d83c50246)) (q (w 0x12ac2a087390d26 0x30c285849d119a 0x28c21d80510ffa 0x2132051c0130016) (w 0x30e03c8031103e 0x22b406c8bb310f5 0x150439c86930186 0x142c46681238956))))))) (q (q (q (q (q (q (w 0x1e5403080590f76 0x1454091413b9182 0x1e54030805911e6 0x203a091c7bb1182) (w 0x4dc0c989ad093e 0x30c22b8423115a 0x233409183cd16ca 0x1643dd80a30276)) (q (w 0x230401a80bd0f2a 0x1d641bf4035889a 0x11fc456817300e6 0x444d085510062) (w 0x1c9c2118c0316d2 0x2682051c03509fe 0x15421189bf0caa 0x1c9c07a88ad00e6))) (q (q (w 0x28c3e2803509fe 0x15437589ac80ab 0x22b403987c50846 0x13fc39380a301ea) (w 0x3d43fe8097006a 0xd427f87270146 0x1562ba87fc806b 0x1fe407e894910f5)) (q (w 0xe4c12284bf065e 0xd7447387bb0452 0x2bc3cf40a39122 0x1d4c0fe88f30146) (w 0x13b428388f106ba 0x28e3dd889100c2 0x1c9c5b480f500a9 0x108c46088cd0146)))) (q (q (q (w 0x151c47085e900b2 0x141428389ac80ab 0x7e411487fd0e4e 0x26842a8803104e6) (w 0x8d2018c42300aa 0x207421184891796 0x26b402ac54711c2 0x1c9c0b785050a0e)) (q (w 0x28e01887c50846 0x141c4d685e900a9 0xc43e284230a0a 0x1ff42b48a8c80ab) (w 0x34c21385dd00a6 0x28c02a8b691806 0x1f1421181d10892 0x145c04440318062))) (q (q (w 0x1643dd88c1020a 0x1e5425587f900c2 0xd40dd88cd037e 0x200c61940318062) (w 0x3bc29089210f3e 0x239c0828517120e 0x74546403580c2 0x4ac345855911e2)) (q (w 0x14e3dd80e300c2 0x11a46b285c1032d 0x2ee43b6850b11e6 0x1fe4029879f0956) (w 0xe3c06480d1006a 0x25fc0e8802f01f6 0x1ce40ce86891216 0x23c400e88e10d26))))) (q (q (q (q (w 0x164095868b0ab2 0xc43ee80e300c2 0x13b40bd402f8f76 0x1cc03c8d39055e) (w 0x15d43dd80b90f3e 0x23843498739005e 0x1a2c2ac88f1003a 0x38c03080590256)) (q (w 0xbe3dd80310fba 0xd6c51080150f3d 0x1a4437e802f1122 0x18402c80e30256) (w 0xbe3dd80310fba 0x21ec1a6810b1445 0x18a415c87fd061e 0x1e7c039807903de))) (q (q (w 0x18402c87bb109a 0x2d40a78d38806b 0x19f44a5862300a7 0x1be437d86fd0d1a) (w 0x34e202ac4ab056a 0x12ac0a8814d0722 0x54c33e80b48113 0x224095831d0d1e)) (q (w 0xad42558055002a 0x2260ce860c80ab 0x8a43cb88090659 0x4ac0e080888147) (w 0x1bf4346894b00d2 0x28c1a68a210df2 0x1dc03888ad0192 0x224401a80550f2a)))) (q (q (q (w 0x18402c88e71156 0xbc3dd80310fba 0xb0404d847c806b 0x1560de826d04ea) (w 0x21ec10285cd045d 0x154187855d03b2 0x13b42a18c070ff2 0x12f403e8c03089a)) (q (w 0xc403081d1001a 0xfc1148035005e 0x1eec0e0868f0d76 0xadc029400d80b2) (w 0xabc03b87950956 0x704347867d001a 0x22ac0ce860d007e 0xbc030805911ce))) (q (q (w 0x1f7407080dd01b6 0x23ca006c7bb0062 0xe2c47888e117fe 0x42c43d84850032) (w 0x1a4c494812901fa 0x36c00687390e5a 0xbc3dd806100b2 0x1124113400d806a)) (q (w 0x18bc47985ef14e6 0x21ec2ba88e10a8e 0x3409586890452 0x202402c87bb00c2) (w 0x3c4218400d805e 0x1e40f78327115a 0xd400680b91022 0x230421181d1005e)))))) (q (q (q (q (q (w 0xbe1ec87f8801b 0x2132006c00d1199 0x340e886c11012 0x67406e860c8063) (w 0x1a24396809f00d2 0x23842a380ce806b 0x300c23d819a80a7 0x15625e879701e2)) (q (w 0x1a62b18b910399 0x23cc3ee862f0069 0x10844d680690a9e 0x154456803f087a) (w 0x108c2a384270aa2 0x16447387bb1156 0x1b04426803110f6 0x2134546800d03a2))) (q (q (w 0x230400681d10d82 0x2f644264031919a 0xbec0f78721069a 0x12cc260866316de) (w 0x1ce426640358bd6 0x1a4c28680558dfa 0x49448287dd0d22 0xd460180db0f8a)) (q (w 0x239c455810b1a2a 0x2304018889100b2 0x23c201ac7bb119a 0x213431587dd0cf2) (w 0x7bc17b87c50b26 0x34bc60185510c9e 0x263c2ec85db0be2 0xd443d82d91496)))) (q (q (q (w 0x16c21e805d11c2 0x108c0e880130016 0x1eec46680311122 0x12f40694035885e) (w 0xd42da863b16d2 0x2a3201ac42303a2 0x26b400d83790446 0x3421181d10842)) (q (w 0xbec0f788ad109a 0x12ec260866307da 0x17742f585e7097a 0x11dc4d7405b806a) (w 0x17621184890e76 0x23cc2f7829f1449 0x1084178887b13f6 0x23842a38ba30032))) (q (q (w 0x17442682b50aea 0x300c07888ad089e 0x1eec211805b0d6a 0x23340188891001a) (w 0x252201ac0351182 0x14543fc88f314a2 0xbec1a68abb0a2e 0x2aa02dc2d907da)) (q (w 0x151c5c8855109fa 0x15d44fd88e111e6 0x164211805b10f6 0x224415a803509da) (w 0x131c3dd88cd0062 0x26ba018c8c1006a 0x2134244873b08f6 0x3421180350062))))) (q (q (q (q (w 0xd626382fe8063 0xd202dc47b1796 0x17a401ac05b0c4a 0x108c0f784891342) (w 0xa3c35b821080b7 0x2014153822f0b9e 0x19fc3a480b30aea 0xadc18e86930d7a)) (q (w 0x1e5439c873300d6 0x113c25184ad0a86 0x176455803f0876 0x28c15385a710f5) (w 0x150c3ca87390d26 0xc402c84a3095a 0x1eec02d884d09da 0x10e45464069919a))) (q (q (w 0x1740698069089e 0x73428388c10fba 0x7d4179854d0b52 0x108c0e8803503b2) (w 0xc400680590f76 0x16c42688cd09da 0x268201ac47b0b26 0x154202ec5e905de)) (q (w 0x108c02e8035012e 0xd602d884d0062 0x16e28a85ad17b5 0x133444883271039) (w 0x1a4434986fd0e72 0x42c04f8d15002e 0x1eec47388ab10f6 0x174191881c80bb)))) (q (q (q (w 0xbd43ee8ba311c2 0xc402c80db0f8a 0x2a3442640319182 0x108424a801080bb) (w 0x34c21e8c2f089e 0x12f42ee842303a2 0x1740f789a080d3 0xc46018b6900d2)) (q (w 0x233401a800d0846 0xd60b0815e8063 0x239c3dd88ab1182 0x23c4466803100b2) (w 0x294467f406989da 0x26bc2708d2d16b6 0x23c41e383251b6a 0x340a038c3df0bd2))) (q (q (w 0xf34456880f026e 0x19643fc803f0376 0x1c3c285851719d6 0x2d6c06d80e501be) (w 0x21ec085836516da 0x58447388ab00e2 0x1cd2038c54711e2 0x42c16a839f16da)) (q (w 0xbc32140779336 0x1ca2017c50b0a2e 0x2aec4db82670556 0x1d4c03b887b005e) (w 0x178403888910ca2 0x22ac21189ad0836 0x1eec0b0800d11ce 0x16446688f10062)))))))) (q (q (q (q (q (q (q (w 0x186c2e58542805f 0x1a2c34989130e72 0x39406f86590382 0x28b434883e280e3) (w 0x1434611845500e2 0x22ac47381610906 0x115462c8b5a80e3 0x1c4355826703ba)) (q (w 0x23040b0802f109a 0x1f7427f85050906 0x239c3dd88ab00d2 0xc447888cd00b2) (w 0x704280402f89da 0xb1c403406987c6 0x142c3ca8783013a 0x14fc69c85430ff2))) (q (q (w 0x14840994071980e 0x126424a858080ef 0x3424044c80f00fb 0x238403b87f9079a) (w 0x239c21189ad0a8e 0x1cb448587390d26 0x3446688c100e2 0x1de0e887bb00b2)) (q (w 0x342421180891359 0x17445d687f9079a 0x244c03b85970c2a 0x141446080710e5e) (w 0xda444887dd09fe 0x1eec0e8802f06ba 0x23c4466800d00b2 0x2302017c4ed0062)))) (q (q (q (w 0xbc479805300b6 0x233402c842309da 0x174449e402f91e2 0x261408b4053922e) (w 0x2dbc62c887b003e 0x10bc2a388ab0aae 0x16e2e885f90bde 0x1e5455887170fb9)) (q (w 0x186c69c834d06d2 0x1c6c48589130e5a 0x17e43e183df00b6 0xda401a405b91e2) (w 0x22ac0de852f0fba 0x2a5201ac8e70f76 0xd432880d50b76 0x1dbc4a58d390f2a))) (q (q (w 0x1fe41e9805b0c2a 0x142c289851708aa 0x204c47985ef00a6 0x23c447388ab0e7e) (w 0x177a01ac42f0f76 0x14e3e18ae30376 0x254403586b910f5 0x6ec20783830f2a)) (q (w 0x51440a405b869a 0x16c448832f0ec2 0x14c0c28187069a 0x23c447388ab07a6) (w 0x25ea029c84d0f76 0x145c48384c900ca 0x1a4351405b820a 0x1c8448586930e5a))))) (q (q (q (q (w 0x1fe402988f3137a 0x17ac25985a300b6 0x10b4601884d0bc6 0x1c9c157801f01ea) (w 0xd427b84ef0fba 0x11dc2c9842f087a 0x11ac22d842108fe 0x15440ec827308ae)) (q (w 0x7442a38ba3135a 0x16447388ab0846 0x230401888f1001a 0xd63dd88cd005e) (w 0x2cf43d2405380ba 0xd341cb86910ad6 0x42c1b28911024a 0x3d4157874b10f6))) (q (q (w 0xfe43ee88910e4e 0x239c4bf89130ab2 0x233401888f100b2 0x14c0ba88c10f76) (w 0xbc2118b6901b6 0x49440b86a280bb 0x174345872f0256 0x23c402c88e71156)) (q (w 0x36c3dd88cd1182 0x108c0ec89a116d2 0x11042c04065805e 0x1a64d7845708ee) (w 0x15446968a511b69 0x108c1e2832500d2 0x1a60298035001a 0x29443bb858f03b5)))) (q (q (q (w 0x2e94696805d03d6 0x23c421181d10aa2 0x22b202ec053119a 0x1f7406d872719d6) (w 0xd743b0871105da 0x1eec45580691122 0x23c4466803111ce 0x194029802f1182)) (q (w 0x276a034c05d0b26 0x23cc32f89d91386 0xb9c39e80e50ba6 0xd743b0823105da) (w 0x1d2c10c81151122 0x1742c98069007e 0x168c02988e71156 0x23c403287bb119a))) (q (q (w 0x164018802f1182 0x1b4c072875a80a7 0x1762d189b906ca 0x1a444a584a90ed5) (w 0xbac14287da80d3 0x1b7c36989230612 0x1741ab836700d2 0x17608582cf0b46)) (q (w 0x300c36c80db12a5 0x355410684b30612 0x21ec167810b00ba 0x239c455806500a6) (w 0x233401888f100b2 0x230401a88e10f76 0x33ac4264053805e 0x10d4456805b01ea)))))) (q (q (q (q (q (w 0x239c455803f0002 0x1fe40828b6d11c2 0x1eec46688f100a6 0x1c9c02c88c1006a) (w 0x8c4bd402f805e 0x41448389050992 0x26ac5d6405b8a2e 0x1a202ec4f30b2e)) (q (w 0x1c52032c71f0406 0x16421a802f15d6 0x41401a88e111e2 0x14c3fc85170f76) (w 0x1602017c8c1119a 0x3942cc806b8946 0xbc02d8659085e 0x1943b7805d0e1e))) (q (q (w 0xc400688e71156 0x41468a8b6d0a2e 0x23c402c80530ff2 0x23843dd88cd1182) (w 0xc402c81c9006a 0x14c3fc85170f76 0x172017c8c1119a 0xd628b8baf122a)) (q (w 0x3752029c0e51209 0x14c21785810946 0x2334072800d00b2 0x1b6a029c7bb0062) (w 0x86467a874b128a 0x42c082887b0ff2 0x1eec0e8805301fa 0xbc2838727115a)))) (q (q (q (w 0x58c3154053803e 0x10ec2748d6d0022 0x32e402f80a107aa 0x340e8864f1942) (w 0x16e10c802f0a0e 0xdbc2f489bf19f9 0xc9402d86070e7a 0x41443d87f90432)) (q (w 0x1eec0e880fd0216 0x160202dc02f0a0e 0x1a4c21787390d7e 0x14c02d84a9120a) (w 0xc4072800d00b2 0x1c9c45688cd0f76 0x207400f802f0a0e 0xbc018801d11c2))) (q (q (w 0x24dc47940538f76 0xba45218891069a 0x133c2ea85d1125e 0x13b42518581085e) (w 0x24a439c853f0a82 0x1a24349897f1216 0x233400680590d16 0xbc018801d11c2)) (q (w 0xf14505405b8f76 0xd6c44883250592 0xfbc1f0405d869a 0x23cc4a1849b1122) (w 0xce45218d4d179e 0x128c09a833d0662 0x10fc2a084dd0d36 0x252c37b815502b6))))) (q (q (q (q (w 0x1b4c4bf89290d3e 0x1e5402e82ed0d9a 0x21ec012802100ce 0x13ec09587f901fa) (w 0x74402d8ccb024a 0x3447388ab0846 0x207407280030c26 0x7447080530fba)) (q (w 0xc446687bb005e 0x24cc0ac400380b2 0xbb202dc53f00a7 0x7644bf890d02da) (w 0x2444697868b0d12 0x190c167810b013e 0xa2c32583cd10f6 0x181c3fc88e707be))) (q (q (w 0x1a4c02a405d91e6 0xbb202ac09f0d22 0x1a744bf81550052 0x9401089908053) (w 0x4b4014868b0256 0x15841ec85c1032e 0xd6c02a887b14a2 0x7c47388ab1122)) (q (w 0x164211805d01ca 0x1eec018801d01ca 0x1fe428685130a16 0x145447986070a2e) (w 0x8601788cd0006 0xa9425680b10f29 0x150c11f845f08e6 0x129c42680950036)))) (q (q (q (w 0x804103867b08d6 0xe7c1848cab098a 0xca4167810b1222 0x22ac21181d110f6) (w 0x400f800d11ce 0x1434289801d11c2 0x142c1fa85070e4e 0x1a2448685170ff2)) (q (w 0x1a4c39c868f0cfa 0x164345897f1062 0x2d9444886910dfa 0x145447980210fba) (w 0x394466802f0006 0x300a000c0310f76 0x50c014c73d0bd6 0xf641b785c1043e))) (q (q (w 0x181c0e88a510ac2 0xbc2838727115a 0x40858b8480bf 0x2d94448805f10f6) (w 0x1fe447980210fba 0xc28585170a2a 0x7c01788cd003a 0x230401887bb01ca)) (q (w 0x224402a887a8003 0x23cc30384690ac2 0x1c5428b85150ff2 0x239c455842f0932) (w 0x342c0400381c6 0x141c3ee80170006 0x238468a84ed039a 0x233401788c1003a))))))) (q (q (q (q (q (q (w 0xe3dd80590062 0x8628a85ad0fc5 0x38c00184a30c09 0x16427685070fba) (w 0x1eec0178031119a 0x1f740ba805c8007 0x108c1458b650232 0x2334460802f0062)) (q (w 0x17647980590f76 0x12dc32e86990261 0x319c1cc810d1956 0x3454167891100aa) (w 0x1a244858121121a 0x25fc34886fd1062 0xcba02ac1250d16 0x300c5b4824b0c6a))) (q (q (w 0xf642b080f50536 0x108c0e88a5106de 0x181c07e80030062 0x11b40d34065805e) (w 0x1f7403287f90b32 0x1a4c39c8d150c26 0x494344890b0242 0x224402a887b11e6)) (q (w 0x7447080fd00ba 0x233400088c1005e 0x1eec47380590062 0x28845cf40679156) (w 0x6741ad870f05da 0x174448883100ce 0x447388ab0a96 0x1a2c4bf88e11a2a)))) (q (q (q (w 0x1a4c39c86910dfa 0x494344890b0242 0x7407e88cd00b2 0x23043dd802f0062) (w 0x1a2448589290042 0x23844668059024a 0xbc01888c1003a 0xdd2010c0fd0f76)) (q (w 0x1c7c5d7877b1646 0x208c26887190e5a 0x17668a85150b5a 0x108c0e8863508bd) (w 0x128c284801b103a 0x1645dc85410f2a 0x230400e88e1119a 0x1cb43dd802f0062))) (q (q (w 0xec1ac878680cf 0x21ec08d803f0cbe 0x19c28b87f900ca 0x2da406f80010dea) (w 0x224425d84bd0846 0x12cc02e88f316ca 0x3f400180db1806 0x184c460801d11c2)) (q (w 0x22ac4738059119a 0x1eec01080e30fba 0x1c72038c02f0062 0x82c2c98795197a) (w 0x21ec3a880e7059e 0x1fe400d80651a3e 0x145c535865f08d6 0x134463684351866))))) (q (q (q (q (w 0x2434485812109a6 0x37c00081d100e2 0x224425d85e30bba 0x12cc02e88f316ca) (w 0x3f400180db1806 0x184c460801d11c2 0x22ac4738059119a 0x1eec01080e30fba)) (q (w 0x1fe2038c02f0062 0x134443d851700ca 0x2d94486890b184e 0x16ac32483970fba) (w 0x12cc02e88f300e2 0xc400e88e101c6 0xbc30988c10f76 0x22ac4738059119a))) (q (q (w 0x36c60185e30bba 0x19607e80030042 0x16845ae83d30ff1 0xf9c62288fb0b92) (w 0xe5c03286f50e5a 0x224403885ab0c92 0x12cc02e88f316ca 0x300c3ee85dd0bc6)) (q (w 0xc01080db01c6 0x239c45581d101fa 0x2384466861300b2 0x1eec0178031003a) (w 0x12b400d40219182 0x1e542cf858a80cb 0x31146a488fb054a 0x2244466805907ce)))) (q (q (q (w 0x141c39387bb0062 0x30ec2e74071805e 0x12ac15c80631a72 0x16ac0dc80670f2a) (w 0x2da42ee86491a56 0x4a406d80df1806 0x22ac2118d15024a 0x2384466800100b2)) (q (w 0x1a2401088c1003a 0xc444887450e5a 0xe5c28387270f76 0xbc1fa860700e2) (w 0x543ca40778dea 0x34ac13e81b9197a 0x197c43d85f106de 0x1dc08481010216))) (q (q (w 0x7443038071072e 0x7400088e71156 0x224437a80211182 0xfd428387bb0062) (w 0x16443ca4071805e 0x32e45dc887b04a6 0x23cc32785150626 0x238446681d100e2)) (q (w 0x1eec01888c1003a 0x141c448872d0042 0x135c0334071805e 0x345406d846d16d2) (w 0x145c2aa81a716ba 0x1c9c03887f9020a 0x22ac21181490a0e 0x2334309805911ce)))))) (q (q (q (q (q (w 0x2304017801d11c2 0xc4448872d0d12 0x42431e40678f76 0x4940958a21002a) (w 0x19c3ee80e306b6 0xc402c88ab1122 0x1bd446087bb0002 0x316409240678d12)) (q (w 0x23cc28a8071887e 0x38c27d887b0516 0xc402c88e71156 0x23043dd8001005e) (w 0x19c3968689119a 0x2641df87f880ef 0xb2c02e82af020a 0x6fc26b84b50036))) (q (q (w 0x1e54252846d0a12 0x145429f8bb90a82 0x1c9c5b2838711e6 0x19c03b87dd0a0e) (w 0x16447388ab0e5a 0x23844668613001a 0x1eec0178031003a 0xdba02ec0211182)) (q (w 0x65443d801b014a 0x42c2cf83f50376 0x31dc3fc85f9072e 0x2cbc5218c191046) (w 0xe1c47985150b5a 0x24a4485850716ca 0x13d423a815680cf 0x1a843a4870f0b9e)))) (q (q (q (w 0x1ce4399828311ee 0x8b453585d1067a 0x16b45918a43087e 0x1a5c14588f30a2a) (w 0x2432c887b0de2 0x42c0828c590cbe 0x239c45581090202 0x16b4411400987be)) (q (w 0xd340ea40778a2a 0x1dc47989370516 0x1f7407180090006 0x402c81d100ce) (w 0xc400e88e1119a 0x8446087bb005e 0x2602e89291216 0xbb40ce8b6b03c9))) (q (q (w 0xad4159897f0e72 0x31ac506868b0d26 0xa2033c0e306b6 0x17c1b780f50536) (w 0xc01081d10ac2 0x1f7403b88f30c0e 0x174485812100ce 0xbc00e88e11a2a)) (q (w 0x446080091122 0x239c02c8031119a 0xa62a588ab0f76 0xd642cd845d0c91) (w 0x177422a8a6b0566 0x83460186611666 0xe6406d80df072e 0x15449183090416))))) (q (q (q (q (w 0x166202acd15059e 0x12cc2538c0301b6 0x242410784d11866 0x21ec01487f90a2e) (w 0x1dc479860700aa 0x239c45580030242 0x2384466800100b2 0x2434460802f003a)) (q (w 0x24448805d1216 0x672001c7bb0062 0x1b2014c4f500a6 0x13c45358b210aea) (w 0x2a40148c2300b6 0x5743ee81c506b6 0x224447388ab01b6 0x2682014c12d0f76))) (q (q (w 0x1cf418c832f0466 0x108c6018b690bd6 0x732029c3d90be2 0x65c014805300fa) (w 0x15841ec85c11a56 0x3402c86070be2 0xc400e88e1119a 0x31640048021005e)) (q (w 0x1fe4085887b0cb2 0x404329866f020a 0xc08488ab0002 0x1bf2010c7bb1182) (w 0x16b40c48b23136a 0x8447985150053 0x4240808c590cbe 0x24a400488910006)))) (q (q (q (w 0x16447388ab00ba 0x7447088cd0002 0x1eec01780311182 0x23ec47488f68007) (w 0x140c2cf845500a6 0x21ec3fc8d0908d6 0x224407e810b020a 0x150439c866b0c0e)) (q (w 0x4107866114d6 0xc400e88e10406 0x1eec47388ab005e 0x142c46680591182) (w 0x141c60140098006 0x19c25980db0fba 0x2468a84d1024a 0x29ac2a087390d26))) (q (q (w 0x198402c88e70a96 0x80c4558001041e 0x142c017801d11c2 0x224446688c10006) (w 0x1b2004c7bb0062 0x1eb4590873917b2 0x23ec06d806b0a82 0x3424281859f00a6)) (q (w 0x42c3fc842f10f6 0x48429084cf01fa 0x23cc3038009096a 0x16447388910052) (w 0x197c3308929001a 0x410786530cde 0x238448582031156 0x142c0178031003a))))))))) (q (q (q (q (q (q (q (q (w 0x1eec46688c10006 0x13f419589268013 0x2d94325814b0a56 0xc941a584b08043) (w 0x15d4227884d0926 0x21ec217827d023a 0xe5c08584cf076e 0x306441185d10c06)) (q (w 0x14c42d68b2f1486 0x142c46088f3082e 0xa61ef89291216 0x21ec0108ccb0ff1) (w 0x10fc39c869309f6 0x240148b650fba 0x83c33086590dda 0x108c0e8890b0406))) (q (q (w 0x3402c88e71156 0x7447088cd0002 0x23043dd802f0062 0x1c2004c0030a16) (w 0x22ac5b287dd01c6 0x4017803111ce 0x2304004872d0d12 0x2334001850b0f76)) (q (w 0x135c00d402180b2 0x184c0a4850906ea 0x31ac62c843e8053 0x125c01487dd01c6) (w 0x22ac01088910b02 0xc4000800d11ce 0x2ebc29f8689005e 0x12942518bb90f2a)))) (q (q (q (w 0x1eec004872d0a82 0xc28580591182 0x3ec6014001919a 0x4c00580290022) (w 0x16042768091092e 0x128c2528001082e 0x2ebc5dc85410f2a 0x142c004872d0a7e)) (q (w 0xbc460801d0006 0x1640068031119a 0x645587bb11ce 0x30415282990fcd) (w 0x213c41e88450e6e 0x252c08940039096 0x1d5c3ae86ff1226 0x213c42685f70ebe))) (q (q (w 0x20f43e381af107e 0x52442784f7108a 0xddc0f984908013 0x179407a8949065e) (w 0x8943e189d70e1a 0x1f1c06c87ff0442 0x2134421802d0012 0x17c41ec82a1108a)) (q (w 0x1f12005c631004e 0x17941fb8949065e 0x1c32006c5050bc6 0x1a145748737015a) (w 0x6d406d87c501ea 0x17dc3ae894b0eca 0x141402986f28023 0x243e380d90022))))) (q (q (q (q (w 0x9c41e8191005a 0x211442688430c62 0x1b7404681848027 0x7c386821f06ee) (w 0x107425984cf1866 0x212c20f8b690026 0x17c41ec82a10ffe 0x242c107850508d6)) (q (w 0x252c29f84ef0eaa 0x6d428585f70eba 0x364008800d0eca 0x210c01680090f8e) (w 0x213442287a30322 0x21243188027107a 0x9dc1978144801b 0x10ac0c2848106ee))) (q (q (w 0x884112870d0116 0x15042518011001a 0x1f1c4a580d90a0a 0xb42fb80090eba) (w 0x1ffc28581911086 0x17c41ec82a1109a 0x20f442287a3036a 0x2122006c631004e)) (q (w 0x25ca005c00b0ae2 0xd741908703059a 0x9c41e883f065e 0x4642687a30c62) (w 0x96c2c185910f09 0x16cc0fe40138ffe 0x2e24322401d95ee 0x13b40a086510372)))) (q (q (q (w 0x74428825115ce 0xf9c14087c70f8a 0xf7c0da84190012 0x5d441f87ff1096) (w 0x244c3af86ff005a 0x17dc3aa89290eae 0x2e441e401d8eca 0x2124181801d0043)) (q (w 0x211200ec8470032 0x17dc3aa892912da 0x2122014c5ad0eca 0x6d40148541019a) (w 0x17dc3ae894b0a2a 0x8642280210eca 0x252c28984a50a81 0x20f40da85f70eba))) (q (q (w 0xa64228021004e 0x14e17f81f50db9 0x87c16c87c506ee 0x1c341508011108e) (w 0xf6406c800d0016 0x1f9c41d801f0be2 0x414084810b18b2 0x3641f87ff01fa)) (q (w 0x12a409480470cc1 0x13bc22a800d09aa 0x212c107853f175e 0x1a4c37f8765107e) (w 0x1d5c489875f0cd6 0x1d744a587551216 0x20f40da88510bee 0x8401380090f8e)))))) (q (q (q (q (q (w 0x46014802d108a 0x20401e82690529 0xc3868299084a 0x20ec19d81b901b2) (w 0xfc03184630f0a 0x1d54485875f0dc2 0x2dc41e81b50bee 0x1f1c00885170fce)) (q (w 0xb442280270012 0xe030802110a2 0x104201ec1f71ae1 0x178c2fc861909da) (w 0xf417f834d15fe 0x17dc3ab89130eca 0x17c4285802d004e 0x4428b87e707b2))) (q (q (w 0xb640108851108a 0x1560fa82fe807b 0x7410f834d00a5 0x4c00582a1108e) (w 0xb6401e8b5f0e1a 0x142c37f87650ffe 0x1d7c349812501b6 0x17c441e81b50bee)) (q (w 0x1f9c06c885107b2 0x243e380110a2e 0xb44228021004e 0x112c3728c788017) (w 0xa0432c866104a2 0xd74190873701be 0x212c41d800b0fde 0x19ac37f8765107e)))) (q (q (q (w 0x145c01487571226 0xc25481250022 0x17dc3af86930252 0x84013883d036a) (w 0x2974036400b908a 0x6d465587350cea 0x308c339806c8027 0x4c2c18ae509e6)) (q (w 0x2c12385b10616 0x212c25481290006 0x1a4c37f8765107e 0x252c3ab89130ebe) (w 0xb400485f70eba 0x84013883d036a 0x2114008850d0052 0xc00686a28007))) (q (q (w 0x20f400481b50f8e 0x212c0108851004e 0x1bfc0168765107e 0x1d5c489875f0cd6) (w 0x21142fb875d1296 0x2bdc04740038f46 0x229427984ef04c2 0x273c5a081b515b6)) (q (w 0x1d7c37f85fb06ba 0x1d744a587551252 0x147456640098bee 0x362828b268017) (w 0xe42680031085 0x2712008c25d1371 0x248a009c3b10412 0x318400ec9c50096))))) (q (q (q (q (w 0x24a414489c48043 0x260a013c3b1121a 0x35f200cc1e30032 0x18c44c181e30816) (w 0xf637380028053 0x78c6be81eb1745 0xa43df83d11306 0x1bfc06b40298f42)) (q (w 0x252c3ab89130ebe 0x904001404b8eba 0x1661bf830080a7 0x236202dc1ef0005) (w 0x13dc30d405d8002 0x8f4001405f86d2 0xe7c1cc8c5080c7 0xc1c14086d480cf))) (q (q (w 0x10c37f866b07ce 0x1a1457488a50ebe 0x10e071835b0bee 0x1ae14881fb017d) (w 0x1ec2038c00f0b85 0x1f64d287f3033e 0x2266ce8d8d0f61 0x22e3bf81b50f1d)) (q (w 0x2360d881b70f61 0x206c16c838d0b85 0x14f404d806a811f 0x2041e783170b86) (w 0x33bc07983fb068a 0x1ae40d82d9011e 0x3cc1fd87690de5 0x23e2f982d919de)))) (q (q (q (w 0x2ce467a83770dcd 0x1ac2f9808f12be 0x22c00c81b51036 0x1ae0cc807d011a) (w 0x1ac46681b50f75 0x1f740d487ba80d7 0x1ae035808880fb 0x1eea044c02d0fa5)) (q (w 0x202c6b740198032 0xc8c00c81b5119a 0xb4438401980d6 0x22e2f8824e80d7) (w 0x15f2046c58904f1 0xb64171408f8372 0x2560dc87168123 0x1cfa04bc0810d49))) (q (q (w 0xff402b409989de 0x2760de840e80af 0xd2050c4ab0f59 0xb0c00140358342) (w 0x29616280028147 0xa054c1e90005 0xaf400140ab83ce 0x2be1648002815b)) (q (w 0xa059c3250005 0xafc00140b5864e 0x1ee03d80028173 0xa03ac0750005) (w 0x1cc001406f80de 0x2f60f6800280e7 0xa05fc3230005 0x85400140c38426))))))) (q (q (q (q (q (q (w 0x33610b80028193 0xa067c21d0005 0x7ac00140d18436 0x35e0f8800281a7) (w 0xa03cc0790005 0x8e400140e78432 0x3ce11b800281df 0xa07dc23f0005)) (q (w 0x3fc00240038476 0x3de57980f6800b 0x3fe548825f07cd 0x15a2080c4ef0a21) (w 0xc52086c5f301a2 0x22089c0d10166 0x1c02004c5f70dae 0x1364025411584ca))) (q (q (w 0x150c24387571226 0xbaa025c75d1296 0x45e0728127004a 0x15fc068843d0e09) (w 0x95a08cc609113a 0x116c4c284bd0e12 0x35c06989ad055e 0x151c2b28ba30846)) (q (w 0x18242bf85f30e0a 0x32ba08dc89d1066 0x2cc03189bb0152 0x1d7c01288b48153) (w 0xd6c2fb80430d0a 0x46408d402581c6 0x6a4012404381a2 0x1f40718180804b)))) (q (q (q (w 0x1f61ae87bb0fba 0x4661ed85bb01a9 0x29ba08dc0d101f5 0xc5a08ec0d10166) (w 0x1f1402c41238166 0x49e01687bc80b3 0xc6c1cb85e90c71 0x3441f980fd062a)) (q (w 0x4ae494890b0be6 0x14ca096c02b03c9 0x2872098c43d019e 0x2a2099c54701ae) (w 0x2b40ff825905be 0x34407d80630146 0x4d605180fa8153 0x316c09bc68318e9))) (q (q (w 0x5f209dc59503c2 0x1234268413d86ae 0x17c41f8414189a6 0x9b406180908287) (w 0x34c2a9409186c2 0x2ac1c441458b42 0x11520a3c0bf06fa 0x40c07f41499b56)) (q (w 0x67c181886d0742 0x28c05686dc81ff 0x52e1e681bb0806 0x3ca0a6c4a50a35) (w 0xa079c31104d6 0x1ec029414f815e 0x2d40a54151815e 0x356c342414b86fe))))) (q (q (q (q (w 0x6ac0ce415395d2 0x4742f4810c82ab 0x5660a8878882af 0x56e0398079055d) (w 0x6e404280a5018d 0x4f42ca812c810b 0x1abc3648c8318a6 0x106435183210556)) (q (w 0x1d7c33586ff036a 0x1d744a587571226 0x1962052c35d0bee 0x11c2063c6b319ce) (w 0x32d4630412d81be 0x29540888c5b0ba2 0x1d7c335859503c2 0xd742fb87571226))) (q (q (w 0x446167860104e2 0xf6c04d80b90545 0x31a04dc5bb019a 0x4a425486c30b6e) (w 0x6c42c18ce305aa 0x1d7c34986e10dfe 0x26fa063c10b0bee 0xcd402a415d8a8e)) (q (w 0x57e2798aca80ab 0x129c5358c310801 0xf1c4494161894a 0xd5c56b416390fa) (w 0x59e1c086c282cb 0x1be0378075055d 0xd8c58d84f70095 0x1f2a025c75d1296)))) (q (q (q (w 0x14a0b4c87308ca 0x12a06bc07901ae 0x3fc3f9404b835e 0x5b637f88cb10e6) (w 0x285a0b4c1690f4d 0x19ac0e5417594be 0x1720bdc6ff0d26 0x5f6470805d8ade)) (q (w 0x23fa05cc0b9198d 0x24a41a48b250f9e 0x17ec397872d1226 0x20403a809c830f) (w 0x1d600781bb0596 0x24441ab83af0e69 0x40c22a85010302 0x14041b38180813b))) (q (q (w 0x2760818455013a 0x6261ab83670d85 0x24c20c7c00f04b1 0x3c4f04191801e) (w 0x656007837a8327 0xde20cbc00f0705 0x3c54a419b801e 0x6be0078cae833b)) (q (w 0x1b720d8c00f079d 0x3c53841b7801e 0x7060078d64837f 0x1cc20e2c00f1bb5) (w 0x3c13541c9801e 0x12600780488397 0x17f202bc00f00ad 0x3c0a541cd801e)))))) (q (q (q (q (q (w 0x3ce00780f28297 0x242054c00f0151 0x3c0a14091801e 0x50e0c88406801f) (w 0x2e40ca858d031d 0x6ec05181428173 0x1b4402f41438326 0x3940e941918cd2)) (q (w 0xd3456887e50ece 0x17ec23c83970812 0x5f20cac5950216 0x74646088f10176) (w 0x2a43968bb90f3d 0x428a80b30256 0x6520eac8c111e6 0x2ee40dd8795015e))) (q (q (w 0x21ec29c81870ff2 0x23640be855b03aa 0x13dc32687dd0002 0x22ac28a84ef09e6) (w 0x23cc30988c111ce 0x656309802e830f 0x74444881871199 0x35c2b341878f76)) (q (w 0x114c1e180ad150e 0x17cc06885470e9e 0x61c0ca8aa481af 0x1dcc466418783a2) (w 0x21ec0be819581a2 0x1dc43b386e11792 0xbc46c857b15a2 0x2304479835d0c26)))) (q (q (q (w 0x61e0c381d10f76 0x76e460862f1199 0x76c43d81d51199 0x236451b87670f76) (w 0x23cc2fd8613005e 0x184c01788d90af6 0x224447081d1030e 0x23fc146870083ab)) (q (w 0x147c48589290a42 0x75602e81d483b7 0xbc46c857b0329 0x21ec0be86131182) (w 0x1dc43b386e11792 0x7440ea835d139e 0x1eec46088f3030e 0x42c1678d36830f))) (q (q (w 0xc241a38c26832b 0x186c2bd87710dc2 0x7462ca810b059e 0x8043ca879f029d) (w 0x1b844a583091a72 0x26e43b8876f03b2 0x42c167861b0af6 0x53e2ca88c110f6)) (q (w 0x30c4023804f0cd9 0x4a44ef8c5a83ab 0x309c14280450772 0x77608582cf0612) (w 0x1b7c489871f014d 0x71c28081dd0db2 0x29e2ca810b059e 0xfc09480951b51))))) (q (q (q (q (w 0x1436f80690d22 0xd341ab8367032a 0x115437781d5014e 0x13b427985370d8a) (w 0x1f7408588e71156 0x21ec16785950322 0x145c3fc85130a1a 0x23c04a40699182)) (q (w 0x1e543dc84ff0ec6 0x65436f894b1a72 0x18c4473834d06ce 0x230443d87f9016e) (w 0x744365814e811f 0x145c2bd8069011e 0x238444886310a26 0x16540c887dd0216))) (q (q (w 0x1a643d88c1059e 0x2f84053c2850275 0x1d143358913186e 0x2520e3c74d0e8e) (w 0x6cc3ca809b032e 0x239c61881d5007e 0x17fc1dc41d191c2 0x1acc32b86ed0fca)) (q (w 0x309c261827f0d62 0x29520eec10b059e 0x1b7c489871f169a 0x165408581dd0db2) (w 0x12bc5dc879483bb 0x56c36f844f1296 0xd341b3872b032a 0x1d8c2e7841f03ba)))) (q (q (q (w 0x120c24784a50866 0x22ac217857b03a2 0x13cc27784ed0216 0x1fe405b88910376) (w 0xb3c2ca81910fba 0x2304318887b038e 0x29c61341c791ce 0x1c6c370866b1226)) (q (w 0x71c4ee84d50e42 0x21ec085863111ce 0x1b8437440a79182 0x1ce42cc86570af6) (w 0x7540a684a50866 0x71e0d0810b059e 0x132402284a50139 0x6840e389dd120e))) (q (q (w 0x22ac27784f3014e 0x230443d810b11ce 0x186c368814e813b 0x71c38a40a78b2a) (w 0x23c0d0803516da 0x1f74034809d014e 0xbc46c85950322 0x238444888e71156)) (q (w 0x21ec08582cf11e2 0x61c3dd88cd1182 0xd646088e10176 0x2cc034c15b0151) (w 0x25662f8094811f 0x23e08e82e1011d 0x22440c3802f154a 0x230401a88e10176)))))))) (q (q (q (q (w 0x122c1fb402f80ba 0x1cd412d819c806b 0x17bc28585130232 0x12bc20f8d96813b) (w 0x1ee40dc8763049a 0x13cc04e80a10f2a 0x230447388ab09da 0x23c41ae83df0ca2)) (q (w 0x129c04e40a7816e 0x16540538b5b13a2 0x1fe406d800111b2 0xb545b68181073e) (w 0xd74316810f00fa 0x22ac05d88f10ca2 0x6d41ef818711ce 0x1eec43d810b005e))) (q (q (w 0xd203ec17d1182 0x17842f187630e9e 0x2dc06a86430b72 0x142c28b87f907b2) (w 0x20a01ac5f11182 0x1d8c157824d095e 0x3643dc8c5f0372 0x11c68d4083816e)) (q (w 0x6d42a084c90e72 0x1744485804c814f 0x17341f589db0dea 0x26422a8501014e) (w 0x1361ae81b50456 0x29c39c8c0b1a35 0x1fe402684a5029a 0x36c07280df0106)))) (q (q (q (w 0x238447388ab0456 0x446c85950af6 0xd740508795036a 0x13646083df11e2) (w 0x1fe462f848b0105 0x2843ca804d020a 0x13cc27b87dd006a 0x194403e818709da)) (q (w 0x23c43dd835d07be 0x238401788c10176 0x1fe406c88be806b 0xfac3ee81a7054a) (w 0x1e5437f817b1296 0x128c25587710ede 0x34401a89d10c36 0x446c857b0b2a))) (w 0x238405d88f106ba 0x1eec01781b51182 0x1740c3807d0be2 0x3)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8053858357),(1,792724804889280552),(2,17614339893547377029035551396993376275),(4,2576175541247500678881636755349529),(5,1720444883153936415),(6,7564011834922329342097),(7,9408681751889541693606),(8,11363464595622852960301),(9,11437553313092724973575),(10,1441187618913198097),(11,3579078225696647258134),(12,100609676443681),(13,14631420108),(14,1396149973036736519),(16,421967749321867146498696024031951474458663),(18,36573917050359472051167257),(19,15237582629110666403887),(20,105015642365976),(22,16979533911),(24,15368912948),(25,77078356079860737182433332),(28,69824827285535),(29,122113314174702019414515744),(30,1031427681042202664),(32,12987070831176628543513),(33,9298199445277173030952),(36,77077544414123640489361580),(37,13909408034861166895133),(41,828759099466383400),(42,8449410521610939695156),(43,636364051456599902217600827444),(44,869295894159401012),(45,125905154768936),(47,14020088505352818434077),(49,828753601908244520),(50,119860794851473),(51,2150098845719631841347877252292612),(52,571997214042835696264789008424),(53,139100435718198),(55,80274080735272),(56,828760199649271860),(57,9195020328),(58,66498041238175718642327592),(59,15237582618668124790806),(60,9195003944),(61,9731907624),(66,62870525909568882736169000),(68,139098690887708),(69,1153061707037728927),(70,1711473419906539573),(71,77077544423121493894275112),(72,9076667382909312073768),(74,69823583496914612973183121),(75,66800272769640569601327237),(76,4612172460519565484064),(77,9408879905323732836392),(78,191585237866578502268691095040398377315874234834567214),(79,84628386433217747979804692),(81,106114751766568),(82,20771641868173960355900298108940386329),(84,571997214042835696264117919784),(85,95118829191208),(86,106114751782952),(87,106114751537192),(89,106115288719400),(90,106115287646248),(91,140202430685341),(92,42040324337338665733491438299640823848),(93,139103723774005),(94,90718635196456),(95,101717106917416),(96,37783396452457892075003929),(97,100617059360808),(99,170161290184093462635928095912288147677201),(100,96218475716648),(101,28412155085388391460806675),(102,127005338427432),(103,127004801294376),(104,127005875298344),(105,125905692565544),(107,76775312972721436296142888),(108,100615985537171),(115,100616522227752),(116,38386973832963681350492185),(117,19949194611137382822494212),(118,846777895552704564),(119,828759099600830504),(120,10000425012),(121,472950223541218124266982146088),(123,519972560685161018099072178292426002497566),(124,10000310324),(125,828759099600601128),(127,96718530158653470008401945),(128,12987070831177366765599),(134,1040455772025577512),(136,11419330881028863147321103617815279221758652383236),(137,8523265061247782141992),(138,34714098374253731756666083382361450205231007907860),(139,93097618525725993520513029),(140,9408879931164470927519),(141,8523224525002375233576),(143,17047003262),(144,1540284404982276118),(145,74356059205296692592427048),(147,68177841807384),(149,1022608294705032899583736995880),(150,1137427850138715038540824165224344636293718020),(152,130857386958888),(153,127008962027560),(154,7121271969902220083240),(155,311992928795602617047980539934),(157,517280375553557310835628768709763702046750),(158,1387177408666705940),(159,1540300897656692758),(160,1540278906820091926),(161,77378373745326614755123240),(162,1139536614974136360),(163,1139511322648936488),(164,262470492037476332793661702193),(165,9408708759741664755752),(166,1585320400450224159),(168,869295894159302696),(169,1012671525351515131394750840849),(170,1585320400315981849),(171,9408879917970398568488),(172,58337460017970278553681936),(173,9799016488),(174,139103724937421),(175,1585335794821341216),(176,465523892287833935297345225051994960478212),(177,9408974489709651165238),(178,1711436584052023349),(179,381133864561177880724290206187597267533828),(180,6715317473099743936565),(181,5111711971772292256281481385705525),(182,130872935299761706459734041),(183,12013690932),(186,983018085378830016879719030788),(188,114860939934234693262360653),(190,1884280),(194,67405731857672160349945996),(196,14610384314609596538926),(197,81922609283096),(198,1020090702294815356998461366294),(199,12483674284),(201,9445602261634255151261),(202,421971072473048146018559333621011958710297),(203,106115557081245),(205,139100905914420),(209,767599900499239650310750617625),(210,1585336894332592145),(214,1585320401322614801),(215,106115691372716),(216,105015642783903),(219,9408623198495705374772),(223,626464157218722868461999202452),(224,1148557008569901247),(226,1148557008704340161),(228,9445872497402972569652),(229,12819341489),(230,9445602261633114185780),(231,213861857525859),(233,8376949633909195151582347344945156),(235,299611715862578624195939508249),(237,562167574183387098432036920989952860586009),(239,71115847932763770206471923401461334045),(240,14020912673430744506413),(241,15436029976),(242,10773348923201055662084),(255,1026915284114505781),(273,9076838540037728886919),(293,950363987329343654),(294,623993416772075996859885322293),(306,114859316629765052390809620),(311,12617996332615759814681),(317,1540300898059345987),(323,1396146124410445839),(331,139654017433777),(340,20771337609743961784390301034488209425),(343,9798992004),(344,11806208974138261053457),(349,15237447501881062907935),(361,63144577096415980023006917350217949190),(362,4611978784842451255318),(364,12282388532),(365,12550823988),(366,68177841971287),(370,255944016192933682284735817875106930245337399871873046),(380,846777896962129972),(381,846777896961998900),(382,828760198978109492),(384,846777896022474804),(386,15436030048),(389,113944468511401040792485913),(390,15301812310),(399,38388007003771790749605943),(400,7708108024104677745792057365340192),(404,105565532897333),(411,991299),(415,130870721258093759498174490),(416,84629271732816998652125189),(417,314470019017608721424500105241),(419,3763487110844574400551),(420,1711436586065240109),(424,14905446628856040898589),(425,15089999660526313381934),(438,139100905775156),(440,1135013217291935796),(447,106115556941876),(450,8523224525002509697087),(452,846777897297674292),(458,77078282130749906077515828),(461,14352044306644888551455),(462,1711436585125773363),(466,68177841807427),(467,76473782489586229948162196),(468,11806488200064943775769),(477,1022612829911044034013405044761),(478,1026926830194466868),(480,4686017983607143129113),(484,28412966787176825497002004),(485,139103656943718),(494,29319845718411576177057817),(498,1720444882952609847),(500,139101174472756),(502,1031425481684066356),(511,37782953658532082238308398),(514,38388006895679900658098201),(518,4612230989720119058468),(522,8523224525002509770911),(524,4464548950739721256985),(532,168797668150216573936684183444274720972806),(536,8449491592452016078900),(539,1468229558850871302),(543,1010265461440143036156815343645),(545,53171269989667405922270528087676682269),(546,8080520668986331078804),(561,103374594950219900188172295),(562,4612231007312170688537),(563,1720444884831559711),(578,1139516820878950452),(581,10537312390),(596,1261025489527685125),(604,1751949738842415122),(623,1585320401255948368),(625,103374594981762691779411975),(626,4686036004055584063548),(629,232759023920552554471440326663),(638,16980353230),(639,14832746653),(640,15089733919008555704326),(656,1540281106178498585),(660,38388006895679900456771609),(662,9408911459111648346271),(674,66526292500535),(676,15436906723),(679,139100570230836),(683,1540298698364862486),(687,8376949632397779478530741355356181),(689,1148557007965921332),(699,103366367625806230646415382),(707,227056332455986),(718,37783433323428041827393568),(724,138554371571884),(728,4464404830053214715926),(731,1697904891965546503),(735,126456723087424),(738,855785096552194183),(739,8195039380925048233427537427439669),(747,1878068121400131634),(770,29319845686869884097708052),(772,138553901154425),(774,3925075450783618357533252707112160277534130180),(775,140200551833772),(776,8412548518521824772136),(782,125357211459648),(783,572025880273715260),(784,1135033015347060932),(787,14942295096402295488540),(799,10330469445491778330632),(800,9445881522749001294014),(803,14093884498192089202719),(813,4686036011199792324653),(815,1823994134176776196),(816,1842008532686258180),(818,572025880273846364),(819,1148524020133584948),(821,3547445),(824,85767678763029),(827,106115154288692),(831,3547409),(832,139103522725988),(835,140754468184116),(840,3514649),(841,3547417),(849,1010265462141159845005101645856),(851,3547423),(865,1783483730447679532),(867,1819512527466643500),(868,1842030525603495980),(871,16948995716527066676862577939511820292),(880,3547447),(881,14942340130748496445506),(895,3547457),(896,262462633466165444101101944862),(899,3318087),(901,3318109),(903,14610298737421724516418),(906,29319919527919614054105110),(913,12987079838375883300889),(914,71334740861516989099909253),(915,125908846616723),(917,8117414157133750182035),(922,262470492037476332793191841836),(923,4612230989719984799776),(928,563003284903133216),(929,4612235510914549817373),(932,3481969),(935,127008761110663),(953,124830114095222515898785879),(954,1134986279256858657),(956,7121271975399778410631),(968,14093884498192760496175),(971,103366442246196),(972,11843201538727830822919),(974,15237402456538739040278),(975,75324599894032),(981,11363757335096324431892),(987,1657421977034260560),(988,1148544912465322129),(992,2576140871672402891056360156561430),(993,77078319285472674836906174),(994,10537312308),(996,6936836650514047664979981656702980),(1000,983018085378861543177628884996),(1012,114859316620756203868667949),(1015,96718677692073663508422681),(1024,4686036001307275018300),(1030,1040445876286324871),(1042,11363649242107861958661),(1046,1540278906014343187),(1078,1491011),(1089,139653278580857),(1095,299612320325443395514253123604),(1100,125356540370998),(1102,138553766936697),(1151,1720444885033271358),(1156,12618009843414641926169),(1157,3383639),(1161,3416445),(1164,28318010464902690997973752619012672195767316824068),(1168,1540282755446104086),(1169,1396149973036736534),(1172,3383679),(1178,4686017978110256078873),(1183,38387896273767753061204000),(1189,3514721),(1203,544965795038658580),(1206,14093884498193632993367),(1211,2251609936497299083896645445173292),(1217,15301812248),(1218,1126035161940942995),(1231,309514328670826706480123846678),(1232,15369781412),(1238,1135033015347019972),(1244,1387141674270367780),(1245,8523251547150365376678),(1248,11806488200064608370720),(1254,11437553318590417379366),(1277,38386973832963681350451225),(1286,19647258394216945212899348),(1291,1396146124611698710),(1305,29319845686888028522807328),(1307,1711436586065633372),(1314,10604437637),(1322,1711436586065633340),(1327,14647012062339038109700),(1331,1396163716931960851),(1352,544971293200875552),(1359,38388006895683750760792096),(1362,1867817),(1364,869299739899117598),(1368,725166955476254736),(1371,14094708658021262041135),(1372,252559716987521837668862312452),(1383,11437260579116744433689),(1384,1711437685778587708),(1386,208915598762076),(1396,544953148775776276),(1400,1720444882952806479),(1401,210015244607582),(1404,11806479192865621934111),(1409,11437229051169768464409),(1420,122408425186410819356295234),(1431,115465033918161135172050969),(1440,14020088513050138124341),(1442,37783433354953239218593817),(1453,309514329740872988338164072470),(1458,140204712665245),(1460,124809335308436),(1462,4612122917624860639254),(1463,12617964804669589348377),(1465,15301812291),(1474,10330613566177009647636),(1480,140203236540623),(1484,1139548160517439645),(1485,10330568530181138620424),(1487,14647165178680061501444),(1488,62871263855893024783581320),(1489,15504023716),(1490,15839568036),(1491,11437553313092724842521),(1498,1387141674270367764),(1500,1585320401456799761),(1502,544953148775776264),(1505,90166799401046),(1506,11806488200064943972400),(1510,62871706577752443885592712),(1520,15237433991081979469849),(1524,15385147558008279416877),(1525,13909236889828251287559),(1538,208924121587804),(1539,12986944727638752878617),(1543,15906668685),(1544,138003474841748),(1555,11437373172956055117849),(1556,12618144951404268347417),(1560,32040297760945562395926534),(1563,15237433991081509568537),(1564,103367843486942513972305945),(1572,1711437685778645052),(1573,38387453493357689371549721),(1577,1387177408666705956),(1580,15089828501747556081668),(1583,1040432129908023431),(1584,262474118076930293647676858374),(1589,10330469431197724491796),(1592,115465033918169381509677135),(1599,55617340012335922936791142),(1610,1148522920622260288),(1618,11806335077677747380245),(1636,10330320810210796642311),(1647,11363649248705133297709),(1649,544971292731105312),(1655,824246153117728864),(1667,10330568524683647590420),(1694,10330568530181138620436),(1724,15301812320),(1730,130857387548838),(1731,76473782489603825087250604),(1733,15436906617),(1738,1148544913941913775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbe2a380d10ac9 0x233201ac0d30091 0x6cc66440018002 0x50c05681968093) (w 0x28c0c7404d8326 0xdc60883a680bb 0x361201bc1730266 0x1dc344407d8b72)) (q (w 0x39c3bc4083824a 0x25a050c0d9055e 0x284057807500de 0x157c447406f81b2) (w 0x1d600085f70eaa 0x21b43618c6102e9 0x2adc01040978606 0xe8c4e688bd1382))) (q (q (w 0x1d7c37086ff01d2 0x42fb87551252 0x297c34a4021836a 0xcfc2878923025e) (w 0x21b430183e50756 0xac1e086e10606 0xba406f80e31372 0xae00082cf0cd6)) (q (w 0x73c2eb84df0971 0x18ca051c1e50d52 0xba053c5af0a32 0x2cc037402f8be6) (w 0x1be3ec888b0f26 0x1f7a06ac3cb11c5 0x2d9444240898112 0x4dc3e840e99186)))) (q (q (q (w 0x244c0b28be90d86 0x4f40b3410f859e 0xc5a08ec66b0d26 0x2b402e41258186) (w 0x76c08482d280bb 0x17ec1a4890b027e 0x50e1ce82e8825f 0x1dca012c0250001)) (q (w 0x35403a887d01a2 0x53e00085f70eaa 0x39406f853b0145 0x17ec5da89b90c3e) (w 0x252c3af866b0eae 0x196c16785f70eba 0x25b446540a38002 0x30446441658b0a))) (q (q (w 0xd5c015416791be 0x5ee01688ce82eb 0x2f12035c06b10f9 0xba2008c3590022) (w 0x10fa0c0c2d106aa 0x60436486c71632 0x61e07181ab02aa 0x6460998727055d)) (q (w 0x20c9c07b0005 0x4c48c419d866e 0x6044b38341000a 0x1b8407181ab030e) (w 0x252c3af866b0d26 0xb3c00085f70eba 0x841a7802a800b 0x17dc3aa89290ebe))))) (q (q (q (q (w 0x177411140138002 0x132c0c881bf0036 0x36c28381bb088a 0x26e417587d3069a) (w 0x108c0a281d9000a 0x152c2a3815d1746 0x19ac45d88bd033a 0xb3c44285f70ebe)) (q (w 0xc3400083c10fe2 0x35c45c40058002 0x221443880b30af2 0x18c446188bb000a) (w 0x1d3c0c840058002 0x141c18680218a8e 0x4c01288710fa6 0x22ec45e819d000a))) (q (q (w 0x1645b80011186 0x13f445c81c10c81 0x221432581c50af2 0x6a009c8c50bde) (w 0x22e42a3815d1722 0x3fc3f880b70af2 0x943af87d30dfe 0x4c46288bd0bee)) (q (w 0x261415740138002 0x22e42a381330e9e 0x231430385ef0af2 0xac00988708057) (w 0x67445d88c3000a 0x53c0bd40058002 0x2bc0c940138002 0x26e40bd81d90eea)))) (q (q (q (w 0x2ef426a8177032a 0xa1455c8463009e 0x39406f8a170402 0xb74447810b184e) (w 0x1d7c33586e1074a 0x4c2fb87551216 0x4002802d1126 0x365401a8ba281ff)) (q (w 0x2cc047824b0a8e 0x3fc035816301a2 0x35400988f51126 0xd60008005005a) (w 0x118c5de81b502f5 0x37c50b839f1572 0x223c0858c2701ca 0x1d54485875f0dc2))) (q (q (w 0x3fe00083a50bee 0x151c0108b9109fd 0x2e442dc852c8043 0x10e021806a8267) (w 0x35401a80ff0002 0x160008005005a 0x44b382631769 0x3fe0d78122806b)) (q (w 0x7fc2de815d0035 0x56c15780030262 0xdc39580ad019a 0x6ec1c381bf088a) (w 0x2e9c00887f1110a 0x2f0a001c50704b6 0xde4dc801183b2 0x2314074835919be)))))) (q (q (q (q (q (w 0xd406d86710006 0x1d7c37f86e10cd6 0x35405d80050bee 0x1a2001c001059e) (w 0x2cc07f80d705c2 0x21c42f980d1110a 0x20407a80b8806b 0x317c0dc80d9055e)) (q (w 0x1f4c3c687f100f6 0x1bfc01282b10752 0x92412d85f70ebe 0x18c401a83590002) (w 0xac05d887104b6 0x2ec0ce800310e2 0xe00080d5000a 0xfc27f81911139))) (q (q (w 0x2241008ab900fa 0x39407180df142e 0x22bc121888f0216 0x1b8406a801311ea) (w 0x446185f70ebe 0x3c6ca818e8027 0x3e06880b3011e 0x35400180130085)) (q (w 0x2001c001000a 0x192001c0030afe 0x15cc0004005895e 0x1822001c0030027) (w 0x2cc050402b8ab6 0x297c0228a16806b 0x4f43708097023a 0x10e3358bb50312)))) (q (q (q (w 0x22f402188251785 0x1d5c4898265033a 0x9c3af866b059e 0xc2fb87550bf6) (w 0x10e000896703b2 0x221443880b30099 0x1963f8864d0fa6 0x119402186310c26)) (q (w 0x28a021c0030002 0x1934204834d15a2 0x1d5c48986310c26 0x1e3405780010bee) (w 0x741cb8049110a 0x285c02281290332 0x17dc3af86930dc2 0x22f404b8001020e))) (q (q (w 0x24a40ba865b0dc2 0x1d542fd80270ebe 0x10c07280010bee 0x119430980650006) (w 0x10e31880030002 0xd240af81010e69 0x2c0a68467117a 0x17ec0ce80430342)) (q (w 0x1d5449487571226 0xc2fb875d1296 0x4f408a400b8002 0x2b445cf8c528087) (w 0x4bc07b87010e1e 0x242c13d8349014e 0x1d744a585fb02f2 0x145447f804301ca))))) (q (q (q (q (w 0x1d5449481650f22 0x1d7c33587571226 0x30403a80010bee 0x1d54494800b02ca) (w 0x2e00080030bee 0xf7c046819d0011 0x17dc3ab89130016 0x2f0a004c0010006)) (q (w 0x44b381d90af2 0x4dc00e80968017 0x17fc52a8010803b 0x1d7c335835718a6) (w 0xda008c7571226 0x2c201bc36703c2 0x1fc0d984ab055a 0x65c00681730f1a))) (q (q (w 0xdc00e827d050e 0x19fc33588bd0022 0x13fc0dd87571226 0xb3c0d181330036) (w 0x17dc3af86e1110a 0x1fc446280b71176 0x39400084650fa6 0x24001800b01b6)) (q (w 0x2ba409681288017 0x40c5818acf0682 0x1b84349800b0342 0x416785f70ebe) (w 0x84047400b833a 0x2c43888c5001b 0x243e988bb110a 0x2e000800308ca)))) (q (q (q (w 0x1fbc1a080670251 0x14c37f869300c2 0x7643af82a504ba 0x10342fb83290832) (w 0xd741ef80010606 0xc32008c1b50006 0x4443888c50042 0x22ec45e87d30016)) (q (w 0x40018465033a 0x2b54087400b8012 0x138c09485170a6e 0x285c1428ab908c6) (w 0x309c08580e501be 0x1b84167888f0a8a 0x1d5c489875f0d26 0x42fb87551216))) (q (q (w 0x54c02485008023 0x1bc0d986a318b2 0x1fdc43b8035003e 0x237c45187d91116) (w 0x252c3af869308ca 0x4400085f70eba 0x23c0698ba2803b 0x5a43e6800f801e)) (q (w 0x2f3200fc0010fc2 0xd6057807b000a 0xde0d981530d45 0x6ec00d80350f12) (w 0x21ac1e680b70266 0x1d744a5886d10fe 0x18a021c0010bee 0x11644a811f0166))))))) (q (q (q (q (q (q (w 0xd3404a80370f15 0x13fc5b985950286 0xf64099808f1112 0x3640ad80450042) (w 0x1d7c335804301a2 0x1d5c3ae894b1226 0x1faa01bc0010bee 0x10e3fd87ed001a)) (q (w 0x1a8c62c80490cc1 0x6c01a87890366 0x2dc55481bb0266 0xd6436887f10d6) (w 0x2ee43928ab10499 0x43428582af088e 0x30445b487c30e9e 0x23c27f801b083e))) (q (q (w 0x2dc01083d900fa 0x34406c815b008a 0x36c07280df006a 0x1a4c2328613006e) (w 0x17dc3ae894b0ebe 0x23b2010c0430002 0x840468879001a 0x1d5c0088913003e)) (q (w 0x7400084650bee 0x3600180090016 0x21e4476842f02ad 0x3040b38909011a) (w 0x242c4898011001a 0xc2fb87570eaa 0x2600080090016 0xf7c04683370149)))) (q (q (q (w 0x42fb87571226 0x4cc05b801a801b 0x2c00680088023 0x45a004c0130006) (w 0x2445b400b9242 0x2a403c8cee801b 0xf14059811301ae 0x232444387f310e6)) (q (w 0x444786310037 0x23440078872803b 0x74007c8c9110e 0x64200ec001111e) (w 0xffc6bc866509da 0x4fc04b8523007e 0x42c01383ab03a6 0x226c00d87d5184e))) (q (q (w 0x242c3af86e11192 0x7407180e50eaa 0x244c2fd83490c62 0x3400085f70eae) (w 0x1ab200dc0030012 0x185c0f285970c4e 0x17441a481951372 0x4ec0878beb09b6)) (q (w 0x42c50b82851572 0x1b841678545184e 0x1d5c489875f0cd6 0x6c00780010bee) (w 0x7406f80e301ca 0x4c0018009001a 0x231a00dc0091196 0x15e44648873005e))))) (q (q (q (q (w 0x1fa4363865f086a 0x2bcc137800b0b56 0x104c25b83ad076a 0x149c01c8b2f0baa) (w 0x4142fd8c290c8e 0x24a43ab89130cd6 0x1d54485875f0d26 0x3a005c0010bee)) (q (w 0x4a2005c00b0026 0x414231804f0aee 0x1514367888e801f 0xebc00785730002) (w 0xb3c6138b03022e 0x19ac37081050016 0x1d7c34987551216 0x6c00680010bee))) (q (q (w 0x2d02005c0090006 0x13542ab852507fe 0x19bc0368007008e 0xc841f382ab0736) (w 0x41429080230e6e 0x2e6c0cf8af91a7a 0x1d54485866b0d26 0xf7c3ab8913011a)) (q (w 0x17dc3af86ff002a 0x10da003c35d0002 0x12d409f84cf0212 0x1c2c27c84510a3e) (w 0x171c0eb85970e0e 0xd7430f8ad11892 0x24a4485875f0dfe 0x1d5c489808d0eaa)))) (q (q (q (w 0x3e00083df0bee 0x122c0dc808702d5 0x1f54008808509fe 0x1ec3dc8c5f000a) (w 0x1e3c01283d90116 0x1fcc46888730ca2 0x184c00788c91136 0xf7c3ab8913011a)) (q (w 0x17dc3af86ff002a 0x15cc003835d0002 0x17445f540078002 0x2340888ab90692) (w 0xb3c1ef87571226 0x15cc1cf80010a8a 0x1eac50b811701be 0x1c1678c270216))) (q (q (w 0x1d7c33586930dc2 0x2400580010bee 0x31c2001c00d0006 0xa003c52315e2) (w 0x1ebc001c0010afe 0x2e00187b08013 0x1e6c0c880731019 0x18842c9847b00be)) (q (w 0x151c2118551135a 0x2c2fb87571226 0x260c00186130002 0xc0f180010006) (w 0xc00481270002 0x6000857f0002 0x2e62001c64d0099 0x352004c00106da)))))) (q (q (q (q (q (w 0x402d802b1746 0x15cc5e1400b8afe 0xb4006c05b0a96 0xc42bf80010016) (w 0x1a4427a81de8017 0x6d4085809f0c0a 0x2e000800a801f 0x4e3dd831f0f51)) (q (w 0x16c2b98ba30f69 0x1eec2bf87bb0002 0x36000800c802b 0x6e0b780f105f9) (w 0x7600080b500b1 0x14a461c8347186d 0x242c003851500ee 0xea003c10b1252))) (q (q (w 0x50435186e306a6 0x3ac16b84b70b0e 0x57c5de84a908c6 0x6d40258b8519c6) (w 0x1b8437f830310da 0x1d744a5875f0d26 0x17dc3aa890b0242 0x16a200fc0010216)) (q (w 0x1f1402a8b690a0a 0x42f4800b0c26 0x16c5d185be8043 0x8e000800b003e) (w 0x1e0406d81b31a0d 0x2d421181510862 0x96000805b003a 0x301406e84630c19)))) (q (q (q (w 0x55404f80e1177a 0x21b430981ab09ee 0x1d7c34986e10606 0x1d5448587571226) (w 0x42c2fb875d1296 0x9401140278002 0x9c2fb875f0d26 0x3600a800d0016)) (q (w 0x402d8ba30609 0x400d400d801a 0x40068030802b 0x3600080310afe) (w 0x21ac0d680b502b1 0x843e5804b09ee 0x2c2118ba51342 0x1d744a5805b10da))) (q (q (w 0x3443985f70002 0x72c2e2400b8afe 0x39c05f80ef00c6 0x541f682af0002) (w 0xb6402d80bf007a 0xc4005857f0002 0x417c400b8002 0x6e00082fc801b)) (q (w 0xc02010c00105f5 0x43e240238002 0xae00080f0804b 0x5ba017c00101f1) (w 0x416c40318002 0xde00082da806b 0xdb201cc00107d1 0x41c4403b8002))))) (q (q (q (q (w 0x10e000819a807b 0x1212022c0010729 0x42b140478002 0x12e00080ea8093) (w 0x1842026c00100e1 0x4343404f8002 0x15600081b680a7 0x72202cc00101d9)) (q (w 0x43cb405b8002 0x18e000866680bf 0xdc2032c0010315 0x41de40678002) (w 0x15e000805680d3 0x19da019c0010065 0x42a7406d8002 0x1c600081cc80df))) (q (q (w 0x2d203ac00106fd 0x405e40778002 0x66000801880f3 0x2aa03ec001017d) (w 0x40a5407f8002 0x21e00081468103 0x82000c0010121 0xbc157408980ea)) (q (w 0x1e400d402b8056 0xc34460401b805e 0xe46c3408b8016 0x1dc09a408d8016) (w 0xbc03c8022811f 0x1dc0014023855e 0xbe01280888007 0xc32011c05f0045)))) (q (q (q (w 0x2bc5d0405f8016 0x69404984a30f2a 0x1a9c4a5817f0e46 0xecc31b877d0ef6) (w 0x8a03cc7bb0206 0x1f406180e70086 0x224401688928087 0x24609387ba8113)) (q (w 0x23c2049c06711e1 0x1ac43d40958bee 0xccc1b5897680d7 0x167454f893f0e2a) (w 0x6ac27b801716b6 0x22a04bc5fb0a2a 0x1f04625409f8122 0x14540da810b13f6))) (q (q (w 0x22404f83a30116 0x1a0446d40a18116 0x352051c00b11b2 0x2542b987550256) (w 0x31204ac07d11e2 0x16c149829d0f3e 0x70c3ca84ed0946 0x6c45dc853f0a82)) (q (w 0x238409589bb0e5a 0x14c02180870ade 0x1f404f8095005a 0xd4318864f0a2a) (w 0x1ac04480190146 0x2a92029c08b0142 0x14e029805b8016 0x101444485791121)))))))) (q (q (q (q (q (q (w 0x2c029808b0026 0x22600587b28027 0x22604485790f75 0x1f5c026841511a5) (w 0x1d0c01a85730fea 0x222443a804f126a 0x2c2fd851511b2 0x13941c288e0809f)) (q (w 0x30c010834d1002 0x1f43ee804d004a 0x224443d8743006a 0x22402785950af2) (w 0x17ec04585150026 0x4e0058aa500a6 0x115c30584ed0119 0x16ac14b805d0686))) (q (q (w 0x1cc09880fb011e 0x238406780770c62 0x1f7401c80230ade 0x86016807700de) (w 0x26ec082808311c1 0x1de40d780db0ff2 0xd40218087008e 0x1f740d5802100d6)) (q (w 0xe4016806f0046 0x22c04880a30126 0x8602d801300ee 0x1e2fb80070ea9) (w 0x1fe40ad81a100f1 0x1f7403a800300b2 0x1c47388d9012e 0x17ec30985150c62)))) (q (q (q (w 0x22c01080890216 0x4c03b830310da 0xe0058aa50016 0x2c46c806910e9) (w 0x1b45a287dc800f 0x1c2ca857910f6 0x22c28a80890006 0xe01085fb0026)) (q (w 0xc466800b1af2 0x184152811a8007 0x3f400c8bbd1522 0x34418b83970636) (w 0x1e01a807d0be6 0xe9a009cc310f39 0x8a00cc00b0076 0x362c46c40018002))) (q (q (w 0x862b7800b0ab6 0xaec1e486f51949 0xe61d0851707ba 0x1a2406584a90095) (w 0x145c01c82bb0792 0x261201cc1b50216 0x194021c2af008a 0xc5c06180e7009a)) (q (w 0x6c01487bf0be2 0x116001803500fa 0x1f401a83d70249 0xac02140478be2) (w 0x3cc01e402b8be2 0xc5c028860f00fe 0x13401580e70636 0x17c403e80350036))))) (q (q (q (q (w 0xc462402b808e 0x10e00187be807b 0xb447a801f11a1 0x21fc01e80430006) (w 0x21402a403d8006 0x1603d80050136 0x2322021c00b1305 0xd1a00fc0d5003e)) (q (w 0x12dc4168a670282 0x12a418585b70096 0x1b840da8b850252 0x1d54485875f0d26) (w 0x143c740478216 0x1f5446580c7016e 0x11c436817b02da 0x17dc3af886d003e))) (q (q (w 0x17543e48b6e803f 0x3742db8ab90612 0x31ac09485b10952 0x21b4085801f0352) (w 0x242c3af86930dc2 0x8444c85f70eaa 0x2c021803d00be 0x1eea01ec8c1003f)) (q (w 0x13ac31f4047803e 0x145c01c82bb0d12 0x2ee41dd872c8073 0x11ac20f809d16d2) (w 0xe7c099801109fe 0xb545b682a9072e 0x239c1ef88f10ca2 0x6d408588f30bde)))) (q (q (q (w 0xc01280390ff2 0x63c2d280108097 0x61409c81830232 0x242838c0f02e2) (w 0x12c303803b0032 0x2dc01280050f2a 0xe43fc88f307be 0x21b443d803d008e)) (q (w 0x2c010801f11c2 0xe7c04e40058006 0x13dc4cf874116b6 0x23c432882d506c6) (w 0x5c47988e707be 0x2f840c640098006 0x242c17240118216 0x1cb437f86e10d26))) (q (q (w 0x10a200cc10b0e72 0xd7c50680258f32 0x129436481490886 0xe6400c8541087e) (w 0x42c00b8011073e 0x3a008c4f5036a 0x14d42898443004a 0x42c00b84f50022)) (q (w 0xe7c5f0400f836a 0x6d429f872d0032 0x28cc15580188023 0x4a012c1b50a86) (w 0x129c22186f50f32 0x6d40858017004a 0x582009c0110a26 0x1e64506890b01c2)))))) (q (q (q (q (w 0x110c0a483510dea 0x640aa85430dc6 0x144c009839f0732 0x24309800f0022) (w 0x239c00287dd002e 0x6d4085802111c2 0xf402380390ff2 0x233400f886d10f6)) (q (w 0x15240224005803e 0xa44dd40098016 0x1f401a800901a2 0x152401588e48013) (w 0x24003800b0006 0x1e00283df0042 0x34157805101e5 0x2603e8035002a))) (q (q (w 0x183c1ec807f148a 0x23840688c7f1376 0xd403e800711e6 0x160018021000a) (w 0x23cc00580031105 0x1430e40038006 0x2043fa40078016 0x21d401380c10fae)) (q (w 0x10c2bc800b11aa 0x1c02f802d00ce 0x131c02440078006 0x1dc00188f10066) (w 0x3600580051122 0x1740c780c901f5 0xdc011807f02b6 0xbc03a801d0062)))) (q (q (q (w 0x3e002889100ee 0x1c41e680570805 0x1e7c3fc80af037a 0x6b460384a30f2a) (w 0x224403b80030082 0x4627b80050f76 0x16ac07d84a70f6d 0x1cc09880cf1862)) (q (w 0xd340a08023007e 0x15bc0be85d10aae 0x242c3a48a370c36 0x1cbc39687331226) (w 0x6ac27b80990022 0x342ca800f0fba 0x21ec03b88c10216 0x239c46c87bb1122))) (q (q (w 0x1e0058005000e 0x2332006c00b1af2 0x22003c00d000e 0x26ec18d8c9500fe) (w 0x6c2f8800501a2 0x2002c07d006a 0x142a4802b00c6 0xc003807d0be2)) (w 0x58aa50016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h52 h56 h58 h59 h64 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,Z1651,(R u57 Z3117 57)⟩,⟨⟨Z284,Z4065,Z284,Z284⟩,(R u21 Z1131 21),Z1957,Z3403⟩,⟨Z516,(R Z1340 u122 122),Z2365,Z3620⟩,⟨Z751,Z1539,(R u52 (R Z2671 u36 36) 52),Z3896⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,Z980,(R u100 Z1750 100),Z3199⟩,⟨⟨Z343,Z4088,Z343,Z343⟩,(R u85 Z1171 85),Z2009,Z3458⟩,⟨Z567,Z1421,Z2395,Z3724⟩,⟨Z784,Z1559,Z2797,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4021,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1041 u116 116),(R Z1817 u107 107),Z3259⟩,⟨⟨Z401,(R (R Z4130 u107 107) u124 124),Z401,Z401⟩,Z1216,(R u108 (R u106 Z2147 106) 108),Z3519⟩,⟨Z654,(R u85 Z1475 85),(R (R Z2460 u44 44) u64 64),Z3823⟩,⟨(R (R Z825 u76 76) u112 112),Z1583,(R Z2855 u120 120),Z3940⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1895 101),Z3327⟩,⟨⟨Z470,(R Z4151 u124 124),Z470,Z470⟩,(R u121 Z1277 121),(R u37 Z2296 37),Z3579⟩,⟨Z705,Z1515,(R Z2620 u59 59),Z3866⟩,⟨Z901,Z1608,(R u121 Z2939 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z953,Z1656,(R u121 Z3137 121)⟩,⟨⟨Z290,Z4071,Z290,Z290⟩,(R u21 Z1142 21),(R u37 Z1961 37),Z3432⟩,⟨Z521,(R (R Z1365 u28 28) u59 59),Z2375,Z3651⟩,⟨Z761,Z1543,(R u37 (R u21 Z2720 21) 37),Z3902⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4007,(R u1 Z41 1),(R u1 Z41 1)⟩,Z989,(R u106 Z1755 106),(R Z3206 u122 122)⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,Z1190,Z2026,Z3488⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1443 u76 76) u124 124),Z2406,Z3752⟩,⟨Z789,Z1563,(R Z2803 u120 120),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1048 21),(R u108 (R u100 Z1853 100) 108),Z3263⟩,⟨⟨Z406,(R Z4134 u112 112),Z406,Z406⟩,Z1225,(R u108 (R u106 Z2158 106) 108),Z3525⟩,⟨Z671,(R u85 Z1493 85),Z2537,Z3829⟩,⟨(R u21 (R u1 Z836 1) 21),Z1587,(R u56 Z2869 56),Z3944⟩⟩,⟨⟨⟨Z155,Z4049,Z155,Z155⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z3337⟩,⟨⟨(R Z481 u42 42),(R Z4157 u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3606⟩,⟨Z718,Z1519,(R Z2644 u116 116),Z3874⟩,⟨Z921,(R (R Z1631 u28 28) u64 64),(R u121 Z2943 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,(R u37 (R u1 Z1672 1) 37),Z3155⟩,⟨⟨(R Z298 u69 69),(R Z4076 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R u37 Z1973 37),Z3437⟩,⟨Z532,Z1384,Z2386,Z3666⟩,⟨Z773,Z1547,(R u101 (R u85 Z2746 85) 101),Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,Z1782,Z3211⟩,⟨⟨Z377,Z4100,Z377,Z377⟩,Z1196,(R (R Z2061 u112 112) u120 120),Z3500⟩,⟨(R Z642 u5 5),Z1447,(R (R Z2431 u107 107) u112 112),Z3760⟩,⟨Z794,Z1571,(R u56 Z2815 56),(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨(R u65 Z437 65),(R Z4140 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z3566⟩,⟨Z690,Z1503,(R (R Z2588 u116 116) u122 122),Z3835⟩,⟨(R u85 (R u65 Z862 65) 85),Z1592,(R u57 Z2924 57),Z3948⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4055 u107 107),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u37 Z1913 37),Z3352⟩,⟨⟨(R u106 Z495 106),(R Z4165 u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1322,Z2333,Z3611⟩,⟨Z722,Z1527,(R u52 Z2649 52),Z3879⟩,⟨Z925,Z1640,(R u121 Z3038 121),(R Z3971 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3999 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u101 (R u65 Z1698 65) 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z333,(R Z4084 u107 107),Z333,Z333⟩,(R u85 Z1166 85),(R u101 Z1996 101),Z3447⟩,⟨(R (R Z561 u76 76) u107 107),Z1390,Z2390,Z3716⟩,⟨Z777,Z1554,(R u56 Z2768 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4017,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u116 116),(R u100 Z1797 100),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z382,(R Z4125 u107 107),Z382,Z382⟩,(R u56 Z1202 56),(R Z2086 u42 42),Z3506⟩,⟨Z647,(R u21 Z1461 21),Z2444,Z3764⟩,⟨Z805,Z1577,Z2849,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4037,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),Z3321⟩,⟨⟨Z455,(R Z4145 u124 124),Z455,Z455⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3574⟩,⟨Z694,Z1511,(R (R Z2593 u116 116) u122 122),Z3860⟩,⟨Z883,Z1598,(R u121 Z2935 121),Z3954⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4059,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z3384⟩,⟨(R u106 Z505 106),(R Z1336 u122 122),(R Z2351 u42 42),Z3616⟩,⟨Z745,Z1533,(R u56 (R u52 Z2658 52) 56),Z3883⟩,⟨Z930,Z1644,Z3105,(R Z3978 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,Z941,Z1653,(R u57 Z3118 57)⟩,⟨⟨Z286,Z4066,Z286,Z286⟩,(R u21 Z1133 21),Z1958,Z3408⟩,⟨Z518,Z1341,(R u106 Z2372 106),Z3644⟩,⟨Z753,Z1540,(R u37 (R u21 Z2710 21) 37),Z3897⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u106 (R u100 Z1752 100) 106),Z3200⟩,⟨⟨Z344,Z4089,Z344,Z344⟩,Z1180,Z2011,Z3460⟩,⟨Z576,Z1422,Z2399,Z3742⟩,⟨Z785,Z1560,Z2798,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4024 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),(R u108 (R u100 Z1846 100) 108),Z3260⟩,⟨⟨Z403,(R Z4131 u107 107),Z403,Z403⟩,Z1219,(R u106 Z2152 106),Z3521⟩,⟨Z656,(R u85 Z1481 85),(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨(R (R Z826 u76 76) u112 112),Z1584,(R Z2856 u120 120),Z3941⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,(R u21 Z1081 21),(R u101 Z1896 101),Z3328⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,Z1288,(R u101 Z2304 101),Z3596⟩,⟨Z709,Z1516,(R Z2641 u116 116),Z3868⟩,⟨Z903,Z1609,(R u121 Z2940 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,Z1657,(R u121 Z3138 121)⟩,⟨⟨Z291,Z4072,Z291,Z291⟩,(R u21 Z1143 21),(R u37 Z1962 37),Z3433⟩,⟨Z522,(R (R Z1366 u28 28) u59 59),Z2382,Z3661⟩,⟨Z762,Z1544,(R u101 (R u85 Z2736 85) 101),Z3903⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R u106 Z1756 106),(R Z3207 u122 122)⟩,⟨⟨Z359,(R Z4097 u124 124),Z359,Z359⟩,(R u56 Z1191 56),(R u56 Z2031 56),Z3491⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1444 u76 76) u124 124),Z2424,Z3756⟩,⟨Z790,Z1566,Z2806,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1049 21),(R u108 (R u100 Z1859 100) 108),Z3294⟩,⟨⟨(R u1 Z411 1),(R Z4135 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1230 u120 120),(R (R u106 Z2168 106) u122 122),Z3547⟩,⟨Z684,Z1496,Z2541,Z3830⟩,⟨(R u21 (R u1 Z842 1) 21),Z1588,(R u56 (R u52 Z2871 52) 56),Z3945⟩⟩,⟨⟨⟨Z158,Z4050,Z158,Z158⟩,(R u85 Z1104 85),Z1905,Z3339⟩,⟨⟨(R Z484 u42 42),Z4158,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1312 u28 28) u58 58),Z2325,Z3608⟩,⟨Z719,Z1520,(R Z2645 u116 116),Z3875⟩,⟨Z922,(R (R Z1632 u28 28) u64 64),(R u121 Z2944 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u37 (R u1 Z1677 1) 37),Z3158⟩,⟨⟨Z300,Z4077,Z300,Z300⟩,(R u85 Z1157 85),(R u101 Z1986 101),Z3439⟩,⟨Z550,Z1387,Z2387,Z3668⟩,⟨Z774,Z1548,Z2753,Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,Z1783,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z378,Z4101,Z378,Z378⟩,(R u56 Z1197 56),Z2064,Z3501⟩,⟨(R Z643 u5 5),(R u21 Z1449 21),(R (R Z2433 u107 107) u112 112),Z3761⟩,⟨Z795,Z1572,Z2823,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1882 37),Z3317⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3569⟩,⟨Z691,Z1504,(R (R Z2589 u116 116) u122 122),Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),Z1595,(R u57 Z2925 57),(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4056 u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1109 85),(R u37 Z1914 37),Z3353⟩,⟨⟨Z502,(R Z4166 u124 124),Z502,Z502⟩,Z1325,Z2343,Z3613⟩,⟨Z723,Z1529,(R u56 (R u52 Z2652 52) 56),Z3880⟩,⟨Z926,Z1641,(R u121 Z3040 121),(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4000 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,(R u101 (R u65 Z1703 65) 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z334,(R Z4085 u112 112),Z334,Z334⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z3449⟩,⟨(R (R Z562 u76 76) u107 107),Z1391,Z2391,Z3718⟩,⟨Z778,Z1556,(R u56 Z2769 56),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1038 u116 116),(R u100 Z1798 100),Z3245⟩,⟨⟨Z387,(R Z4126 u107 107),Z387,Z387⟩,Z1203,(R u121 (R u106 Z2096 106) 121),Z3512⟩,⟨Z648,(R u21 Z1462 21),Z2450,Z3765⟩,⟨Z806,Z1579,Z2850,(R (R Z3937 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u101 Z1891 101),Z3322⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,(R u121 Z1268 121),(R u37 Z2281 37),Z3575⟩,⟨Z697,Z1512,Z2594,Z3861⟩,⟨Z894,Z1599,(R u121 Z2936 121),Z3955⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4062 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1128,(R u101 Z1939 101),Z3388⟩,⟨(R Z506 u76 76),(R Z1337 u122 122),(R Z2354 u42 42),Z3617⟩,⟨Z746,Z1536,(R u56 (R u52 Z2660 52) 56),Z3885⟩,⟨Z932,Z1647,(R u57 Z3106 57),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3985,(R u1 Z9 1),(R u1 Z9 1)⟩,Z944,Z1654,Z3129⟩,⟨⟨Z287,(R Z4069 u107 107),Z287,Z287⟩,(R u21 Z1140 21),(R u37 Z1959 37),Z3412⟩,⟨Z519,(R (R Z1363 u28 28) u59 59),(R u106 Z2373 106),Z3645⟩,⟨Z754,Z1541,(R u37 (R u21 Z2716 21) 37),Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u106 (R u100 Z1753 100) 106),Z3204⟩,⟨⟨Z346,Z4090,Z346,Z346⟩,Z1182,(R u56 Z2019 56),Z3465⟩,⟨(R (R Z588 u28 28) u44 44),Z1425,Z2400,Z3746⟩,⟨Z786,Z1561,Z2799,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4025 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1045 21),(R u100 Z1848 100),Z3261⟩,⟨⟨Z404,(R Z4132 u107 107),Z404,Z404⟩,Z1220,(R u108 (R u106 Z2154 106) 108),Z3522⟩,⟨(R Z669 u69 69),(R u85 Z1482 85),Z2511,Z3826⟩,⟨(R (R Z829 u76 76) u112 112),Z1585,(R u56 Z2862 56),Z3942⟩⟩,⟨⟨⟨Z149,(R Z4047 u124 124),Z149,Z149⟩,(R u21 Z1083 21),(R u101 Z1898 101),Z3331⟩,⟨⟨Z473,Z4153,Z473,Z473⟩,Z1305,(R u101 Z2310 101),Z3598⟩,⟨Z714,Z1517,(R Z2642 u116 116),Z3870⟩,⟨Z906,(R (R Z1628 u28 28) u64 64),(R u121 Z2941 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,Z1658,(R u121 Z3143 121)⟩,⟨⟨Z293,Z4073,Z293,Z293⟩,(R u21 Z1144 21),(R u37 Z1969 37),Z3434⟩,⟨Z528,Z1369,Z2383,Z3663⟩,⟨Z763,Z1545,(R u101 (R u85 Z2742 85) 101),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4011 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R u106 Z1758 106),(R Z3209 u122 122)⟩,⟨⟨Z372,(R Z4098 u124 124),Z372,Z372⟩,(R u56 Z1192 56),(R u100 Z2044 100),Z3495⟩,⟨Z618,(R (R Z1445 u76 76) u124 124),Z2428,Z3758⟩,⟨Z792,Z1569,(R u56 Z2811 56),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4031 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1053 21),(R u108 (R u100 Z1862 100) 108),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨Z429,(R (R Z4138 u112 112) u124 124),Z429,Z429⟩,Z1235,Z2188,Z3563⟩,⟨Z688,Z1500,Z2574,Z3832⟩,⟨(R u21 (R u1 Z847 1) 21),Z1589,(R u56 (R u52 Z2878 52) 56),Z3946⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4051,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z3341⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3609⟩,⟨Z720,Z1521,Z2646,Z3876⟩,⟨Z923,Z1634,(R (R u121 Z2945 121) u122 122),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3997 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u37 (R u1 Z1678 1) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4078,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1158 85),(R u101 Z1987 101),Z3445⟩,⟨Z555,Z1388,Z2388,Z3670⟩,⟨Z775,Z1550,(R u56 Z2764 56),(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4015,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,Z1785,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z379,Z4102,Z379,Z379⟩,(R u56 Z1200 56),(R u57 Z2076 57),Z3503⟩,⟨(R Z644 u5 5),(R u21 Z1452 21),Z2437,Z3762⟩,⟨Z796,Z1573,Z2824,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),Z3318⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),Z3570⟩,⟨Z692,Z1506,(R (R Z2591 u116 116) u122 122),Z3858⟩,⟨(R u85 (R u65 Z873 65) 85),Z1596,(R u57 Z2928 57),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,(R u85 Z1110 85),(R u37 Z1915 37),Z3357⟩,⟨⟨(R u106 Z503 106),Z4167,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1328,Z2344,Z3614⟩,⟨Z724,Z1530,(R u56 (R u52 Z2654 52) 56),Z3881⟩,⟨Z927,Z1642,(R (R Z3050 u107 107) u124 124),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z972,(R u101 (R u65 Z1704 65) 101),Z3187⟩,⟨⟨Z335,(R Z4086 u112 112),Z335,Z335⟩,(R u85 Z1169 85),(R u101 Z1998 101),Z3452⟩,⟨(R (R Z563 u76 76) u107 107),Z1392,Z2392,Z3719⟩,⟨Z781,Z1557,Z2770,(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z87,Z4019,Z87,Z87⟩,(R Z1039 u116 116),(R u100 Z1801 100),Z3246⟩,⟨⟨Z391,(R Z4127 u107 107),Z391,Z391⟩,Z1213,(R u121 (R u106 Z2100 106) 121),Z3515⟩,⟨Z650,(R u21 Z1467 21),(R (R Z2456 u44 44) u64 64),Z3784⟩,⟨Z811,Z1580,Z2851,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4041 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1892 101),Z3323⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,(R u121 Z1271 121),(R u37 Z2285 37),Z3577⟩,⟨Z698,Z1513,(R u52 Z2604 52),Z3863⟩,⟨Z897,Z1603,(R u121 Z2937 121),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4063,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1129,(R u101 Z1940 101),Z3395⟩,⟨Z512,(R Z1338 u122 122),(R u106 Z2361 106),Z3618⟩,⟨Z747,Z1537,(R u52 Z2662 52),Z3886⟩,⟨Z933,Z1648,(R u57 Z3111 57),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3986,(R u1 Z11 1),(R u1 Z11 1)⟩,Z945,Z1655,(R u121 Z3132 121)⟩,⟨⟨Z288,(R Z4070 u112 112),Z288,Z288⟩,(R u21 Z1141 21),(R u37 Z1960 37),Z3417⟩,⟨Z520,(R (R Z1364 u28 28) u59 59),(R u106 Z2374 106),Z3649⟩,⟨Z757,Z1542,(R u37 (R u21 Z2719 21) 37),Z3901⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,Z983,(R u100 Z1754 100),(R Z3205 u122 122)⟩,⟨⟨(R Z349 u69 69),Z4091,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1187,(R u56 Z2025 56),Z3467⟩,⟨(R (R Z589 u28 28) u44 44),Z1431,Z2401,Z3747⟩,⟨Z787,Z1562,(R Z2802 u120 120),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),(R u108 (R u100 Z1849 100) 108),Z3262⟩,⟨⟨Z405,(R Z4133 u112 112),Z405,Z405⟩,Z1222,(R u108 (R u106 Z2156 106) 108),Z3524⟩,⟨(R Z670 u69 69),(R u85 Z1490 85),(R u121 Z2516 121),Z3827⟩,⟨Z830,Z1586,(R u56 Z2863 56),Z3943⟩⟩,⟨⟨⟨Z152,Z4048,Z152,Z152⟩,(R u21 Z1085 21),(R u101 Z1901 101),Z3333⟩,⟨⟨Z476,(R Z4156 u124 124),Z476,Z476⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),Z3603⟩,⟨Z717,Z1518,(R Z2643 u116 116),Z3873⟩,⟨Z920,(R (R Z1629 u28 28) u64 64),(R u121 Z2942 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,Z1659,(R u121 Z3144 121)⟩,⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1145 21),(R u37 Z1970 37),Z3436⟩,⟨Z531,Z1375,Z2385,Z3665⟩,⟨Z771,Z1546,(R u101 (R u85 Z2745 85) 101),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1010 u28 28),Z1765,(R Z3210 u122 122)⟩,⟨⟨Z375,Z4099,Z375,Z375⟩,Z1193,(R u100 Z2050 100),Z3496⟩,⟨(R Z640 u5 5),(R (R Z1446 u76 76) u124 124),(R (R Z2429 u107 107) u112 112),Z3759⟩,⟨Z793,Z1570,(R u56 Z2814 56),(R (R Z3930 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1057 21),(R (R u100 Z1867 100) u116 116),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4139 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),Z3564⟩,⟨Z689,Z1501,Z2586,Z3833⟩,⟨(R u21 (R u1 Z849 1) 21),Z1591,(R (R u56 Z2883 56) u64 64),Z3947⟩⟩,⟨⟨⟨Z173,Z4052,Z173,Z173⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z3351⟩,⟨⟨(R u106 Z492 106),Z4161,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1316,Z2332,Z3610⟩,⟨Z721,Z1524,(R u56 (R u52 Z2648 52) 56),Z3878⟩,⟨Z924,Z1635,(R u121 Z3036 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3998 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u101 (R u65 Z1692 65) 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z331,(R Z4083 u107 107),Z331,Z331⟩,(R u85 Z1159 85),(R u101 Z1995 101),Z3446⟩,⟨(R (R Z560 u76 76) u107 107),Z1389,Z2389,Z3697⟩,⟨Z776,Z1553,(R u56 Z2767 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1036,(R Z1788 u36 36),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z381,(R (R Z4124 u107 107) u112 112),Z381,Z381⟩,(R u56 Z1201 56),(R u57 Z2080 57),Z3505⟩,⟨Z645,(R u21 Z1456 21),Z2439,Z3763⟩,⟨Z797,Z1574,Z2832,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u101 Z1889 101),Z3319⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1251 57),Z2276,Z3572⟩,⟨Z693,Z1507,(R Z2592 u122 122),Z3859⟩,⟨(R u85 (R u65 Z875 65) 85),Z1597,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4058,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z3359⟩,⟨(R u106 Z504 106),Z1331,Z2345,Z3615⟩,⟨Z734,Z1532,(R u52 Z2656 52),Z3882⟩,⟨Z929,Z1643,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,Z979,(R u106 (R u100 Z1749 100) 106),Z3198⟩,⟨⟨Z336,Z4087,Z336,Z336⟩,(R u85 Z1170 85),(R u101 Z2000 101),Z3456⟩,⟨Z566,Z1393,Z2394,Z3722⟩,⟨Z783,Z1558,Z2796,(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R Z1040 u116 116),Z1810,Z3252⟩,⟨⟨Z400,(R Z4128 u107 107),Z400,Z400⟩,Z1214,(R u121 Z2109 121),Z3517⟩,⟨Z651,Z1470,(R (R Z2458 u44 44) u64 64),Z3795⟩,⟨Z817,Z1582,Z2852,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1894 101),Z3325⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,(R u121 Z1274 121),(R u37 Z2287 37),Z3578⟩,⟨Z700,Z1514,Z2613,Z3864⟩,⟨Z898,Z1606,(R u121 Z2938 121),Z3959⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z3399⟩,⟨Z515,(R Z1339 u122 122),(R u106 Z2362 106),Z3619⟩,⟨Z749,Z1538,(R u56 (R u52 Z2665 52) 56),(R Z3895 u76 76)⟩,⟨Z934,Z1650,(R u57 Z3112 57),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
