import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2651418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953610063926) (lf 57349) (lf 57349)) (lf 97318121824421) (lf 7315529805) (lf 3350935)) (node (node (lf 112710479126669) (lf 15436021862) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 68725987057755) (lf 3162439)) (node (lf 100615985488019) (lf 12685107355) (lf 909419) (lf 3359103)) (node (lf 53330676293649) (lf 1441187619047702560) (lf 2056439) (lf 12215148598))) (node (node (node (lf 1409359877) (lf 704579) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 7449731087) (lf 3244315)) (node (lf 82209907429028706310520840) (lf 132503030800529) (lf 14967062686) (lf 3359063)) (node (lf 120407194837147) (lf 68723570810925) (lf 139104396091565) (lf 9664380944)) (node (lf 811043) (lf 565315) (lf 8389615707) (lf 15436374118))) (node (node (node (lf 1543626759) (lf 786516) (lf 1543626759) (lf 1543626759)) (lf 12684992677) (lf 12396716465226540220432) (lf 3522857)) (node (lf 1220629) (lf 1482805) (lf 1099008066820260036) (lf 3342691)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 132507191861423) (lf 10469670940)) (node (lf 125906229469349) (lf 1630279) (lf 139105067180253) (lf 11274993704))) (node (node (node (lf 11342520455) (lf 15301640288) (lf 11342520455) (lf 11342520455)) (lf 91277957943850287122137102) (lf 1531274456545771540) (lf 3424567)) (node (lf 99516339626117) (lf 1396149973036711974) (lf 9076870067985174806694) (lf 3252619)) (node (lf 105014031999119) (lf 4228309023) (lf 141303419347121) (lf 13087522846)) (node (lf 100617059377319) (lf 647245) (lf 210014909087806) (lf 125356405981236)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 14832738501) (lf 3547567)) (node (node (lf 918828892453707908) (lf 983147) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 68725987057749) (lf 3162443)) (node (lf 1237141) (lf 9224227824150620029082) (lf 1958123) (lf 3506559)) (node (lf 106113677910173) (lf 106115691323553) (lf 2056419) (lf 1597475))) (node (node (node (lf 9463472261) (lf 15302418532) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 16040714439) (lf 3359007)) (node (lf 7674638256168252850312) (lf 1466419) (lf 193520556802080) (lf 3490135)) (node (lf 102815008776339) (lf 106115557187765) (lf 8855504637150434525356) (lf 15771762704)) (node (lf 1859747) (lf 1614019) (lf 8255135803) (lf 1925283))) (node (node (node (lf 4765048839) (lf 1925204) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 14027432081) (lf 3260715)) (node (lf 29139004465157) (lf 1387141674136125460) (lf 1099008066820014244) (lf 3178861)) (node (lf 8117414157133615890572) (lf 1564735) (lf 1974385) (lf 126454307012636)) (node (lf 125905692565637) (lf 15503843527) (lf 141304224653533) (lf 11275165736))) (node (node (node (lf 92918464454789) (lf 16107044960) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 188022327492630) (lf 3277117)) (node (lf 47830836371475) (lf 105015642742935) (lf 8121098343) (lf 3449251)) (node (lf 8191210140627843104910) (lf 106115691405471) (lf 1085498367919390896) (lf 125354929586206)) (node (lf 127005875314855) (lf 1695949) (lf 17249042672) (lf 131953475846196)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (lf 876591) (lf 15906480269) (lf 3391763)) (node (node (lf 96217938927759) (lf 16107110512) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 68725718556749) (lf 3293515)) (node (lf 1319049) (lf 33539064504349) (lf 68727060930661) (lf 9663963152)) (node (lf 10805813393) (lf 141300197728417) (lf 16980549861) (lf 1335380))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 3020201997) (lf 16040714383) (lf 3293473)) (node (lf 82814444134824463330082835) (lf 3959873587) (lf 6913040483) (lf 3178845)) (node (lf 33537319477275) (lf 139100906021045) (lf 7584211047) (lf 86871887822876)) (node (lf 55528894308389) (lf 1613893) (lf 2072701) (lf 1335416))) (node (node (node (lf 11208351879) (lf 786518) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 6107603027) (lf 3227955)) (node (lf 10182836931262867980292) (lf 103915996881045) (lf 6912794663) (lf 3244399)) (node (lf 34636696870935) (lf 35738356211743) (lf 62129856716849) (lf 10469965852)) (node (lf 8412526040113556504708) (lf 1630405) (lf 139104664527037) (lf 138549740404776))) (node (node (node (lf 11342520453) (lf 15301697636) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 12765696388745191374874) (lf 3408193)) (node (lf 47832446984199) (lf 1107986125593821334) (lf 7584129065) (lf 3187075)) (node (lf 35736342749213) (lf 105015911309471) (lf 1007667) (lf 131951999451166)) (node (lf 127005875298439) (lf 1695939) (lf 3187075) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 131954281152576) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 7449747535) (lf 3277079)) (node (lf 927828394321764486) (lf 132504104607917) (lf 139103053652125) (lf 3391829)) (node (lf 10404369013426501156891) (lf 68723839311925) (lf 139104396091621) (lf 100065222246416)) (node (lf 1335331) (lf 9445602264933595480224) (lf 16577781943) (lf 1335392))) (node (node (node (lf 13221798021) (lf 1597560) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 53331750412305) (lf 3211559)) (node (lf 12013723795) (lf 12550840499) (lf 7315693637) (lf 3440993)) (node (lf 51129505521685) (lf 139101174472885) (lf 7449927727) (lf 98966515908636)) (node (lf 99517413531813) (lf 15369609413) (lf 14020088513050138345532) (lf 100066832859176))) (node (node (node (lf 7305658333200028598407) (lf 1925206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 14698569875) (lf 3506485)) (node (lf 99516339626131) (lf 1098977826827436180) (lf 1108016365720846502) (lf 3482023)) (node (lf 10551816850933027094542) (lf 4362592287) (lf 141303419363537) (lf 92369580261406)) (node (lf 56628540153895) (lf 14027366537) (lf 9445872513899808129212) (lf 13087703092))) (node (node (node (lf 1384585) (lf 138553766936676) (lf 1384585) (lf 1384585)) (lf 35737416622097) (lf 14698569883) (lf 3547567)) (node (lf 12282159251) (lf 8254890043) (lf 1621357445350457384) (lf 3416479)) (node (lf 53330676293663) (lf 860289795624386718) (lf 2056437) (lf 11275624488)) (node (lf 1384489) (lf 1925339) (lf 3260675) (lf 125356540198966))))) (node (node (node (node (node (lf 155653) (lf 12214796342) (lf 155653) (lf 155653)) (lf 97318121824393) (lf 6241755205) (lf 3416479)) (node (node (lf 112710479093893) (lf 138553901154406) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446953) (lf 53332555816989) (lf 3211591)) (node (lf 100615985488007) (lf 16845873339) (lf 876643) (lf 3383707)) (node (lf 10625612834976808796176) (lf 11806208975238779502624) (lf 2023651) (lf 12885426211))) (node (node (node (lf 2483200005) (lf 1597526) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 14966989007) (lf 3277083)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 14966964382) (lf 3408215)) (node (lf 102814874558611) (lf 68723570810909) (lf 132507057627309) (lf 9664462864)) (node (lf 1351843) (lf 581699) (lf 8389615675) (lf 876579))) (node (node (node (lf 2617368583) (lf 15301640276) (lf 2617368583) (lf 2617368583)) (lf 11611185293) (lf 16174948559) (lf 3162411)) (node (lf 29139004465171) (lf 33538661834773) (lf 1099008066820260004) (lf 3178857)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 131407143362735) (lf 10469687324)) (node (lf 125905424130181) (lf 56630687948871) (lf 141304224719085) (lf 11275075624))) (node (node (node (lf 1122439) (lf 15435874400) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 1531270608053633044) (lf 3506487)) (node (lf 810733704834072708) (lf 1396149973036711958) (lf 7584145509) (lf 3375481)) (node (lf 7010483411371519295630) (lf 4228243487) (lf 141303419117745) (lf 10603888670)) (node (lf 96218610196615) (lf 745549) (lf 25636585534) (lf 126455917625396)))) (node (node (node (node (lf 1106053) (lf 12885590080) (lf 1106053) (lf 1106053)) (lf 92919873962120) (lf 15906480325) (lf 3383707)) (node (node (lf 17043571204103) (lf 1925240) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849705) (lf 53332555767837) (lf 3195211)) (node (lf 1319063) (lf 1548349) (lf 1925347) (lf 3539327)) (node (lf 10805829777) (lf 141300197744817) (lf 2056371) (lf 1335363))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 13893165199) (lf 3522847)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 1585320401323032608) (lf 3539287)) (node (lf 981886983818403986) (lf 106115557187741) (lf 9298240007368015970476) (lf 131951059927056)) (node (lf 1351717) (lf 1630403) (lf 16980599003) (lf 16107044899))) (node (node (node (lf 10134560903) (lf 16107044948) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 16174948497) (lf 3309867)) (node (lf 46731190509573) (lf 1387137825643986964) (lf 1892455) (lf 3244397)) (node (lf 1302559) (lf 35738356244535) (lf 7584211053) (lf 10469859356)) (node (lf 125906229436549) (lf 15503777927) (lf 141304224653501) (lf 15771959336))) (node (node (node (lf 9731907717) (lf 983136) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 1540278906820018198) (lf 3309887)) (node (lf 47832446984211) (lf 855784546461073558) (lf 7584145449) (lf 3473785)) (node (lf 8191210140627843072142) (lf 106115691372719) (lf 1153054011731607728) (lf 126454441230366)) (node (lf 127004935774343) (lf 1679555) (lf 17249042624) (lf 12080578612)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 483363) (lf 8707854109071898083468) (lf 3490067)) (node (node (lf 113810124972175) (lf 138554572243056) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766697) (lf 68725718556701) (lf 3342667)) (node (lf 87970997764232) (lf 68723570860085) (lf 68726792429645) (lf 10939924496)) (node (lf 12953329821) (lf 869299194305052832) (lf 16980549813) (lf 704547))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 8781650092566125265038) (lf 3178789)) (node (lf 10134659219) (lf 3691405331) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 51129237069845) (lf 139100906021021) (lf 7584211023) (lf 10469269532)) (node (lf 55528894341157) (lf 55531042086981) (lf 1711436586065690716) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 15301640278) (lf 11208417415) (lf 11208417415)) (lf 3288719375) (lf 5704933395) (lf 3375413)) (node (lf 10182981046450943836164) (lf 846776247694688404) (lf 61029808136231) (lf 3285391)) (node (lf 10551681742394114621454) (lf 4362592311) (lf 13577312605488510795824) (lf 138548935098396)) (node (lf 1368103) (lf 1712327) (lf 9445872513900345131228) (lf 100067638165556))) (node (node (node (lf 11342585993) (lf 15772450916) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 16846135515) (lf 3440961)) (node (lf 10256632915856606773254) (lf 1107989974220062870) (lf 8120999977) (lf 3219847)) (node (lf 53328528793629) (lf 105015642808479) (lf 679987) (lf 10604183582)) (node (lf 6715398561535624495238) (lf 1794255) (lf 3195139) (lf 12214501430)))) (node (node (node (node (lf 1597587) (lf 12885884992) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 5436465167) (lf 3293463)) (node (lf 927837190414786694) (lf 132503030833297) (lf 138553297944780) (lf 3424597)) (node (lf 10404369013426366930962) (lf 68723839311917) (lf 132507057823949) (lf 105562780467216)) (node (lf 303139) (lf 1153027620231053472) (lf 3080313) (lf 15301640227))) (node (node (node (lf 7231862348606289805445) (lf 16912449603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 62128917192781) (lf 3309863)) (node (lf 14161207443) (lf 12148170899) (lf 6778560549) (lf 3490145)) (node (lf 51131384569877) (lf 106115557073053) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 95119098552453) (lf 13758931077) (lf 1711436585126035516) (lf 105564391079976))) (node (node (node (lf 1188972292462395396) (lf 16107044950) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 4228243471) (lf 119860928987282) (lf 3522869)) (node (lf 10537312389) (lf 9002857884217955877012) (lf 1071983720075411622) (lf 3359091)) (node (lf 10551816850382935736334) (lf 4228341815) (lf 141303419363505) (lf 98966650126366)) (node (lf 56628540203047) (lf 1613961) (lf 9335178535360133824700) (lf 12080283700))) (node (node (node (lf 86321394720901) (lf 15435915366) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446959) (lf 9224371956933029675162) (lf 3178821)) (node (lf 10671546503) (lf 4228341811) (lf 1621361844068073512) (lf 3441021)) (node (lf 35736342732817) (lf 1581121) (lf 2007267) (lf 12080021539)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 3293443) (lf 126456051843126))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 7315497029) (lf 3449251)) (node (node (lf 112711552966797) (lf 16107044971) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 68725718605909) (lf 3227975)) (node (lf 819742003734659206) (lf 12819325083) (lf 1007723) (lf 3408255)) (node (lf 10805829789) (lf 1441187619047604256) (lf 2023635) (lf 12886237248))) (node (node (node (lf 4630683653) (lf 786499) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 16040730831) (lf 3293467)) (node (lf 7674566190327676371080) (lf 7084346957107568115856) (lf 193520556802128) (lf 3424599)) (node (lf 120407060603027) (lf 95507501207548606221221916) (lf 139104127590605) (lf 125353990062096)) (node (lf 1368227) (lf 680003) (lf 1007707) (lf 1925155))) (node (node (node (lf 2617434119) (lf 15435874388) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14027448465) (lf 3195179)) (node (lf 46731190509587) (lf 33538661720085) (lf 1062975421309026468) (lf 3211625)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1080995317913600174) (lf 10469769244)) (node (lf 99517413499013) (lf 56630687883271) (lf 141304224719069) (lf 125355600674856))) (node (node (node (lf 11342520455) (lf 876640) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 1531274456545656852) (lf 3522871)) (node (lf 1237015) (lf 1396146124410372118) (lf 8121016421) (lf 3408249)) (node (lf 8191075032088930599054) (lf 96111964126363120197550110) (lf 1153054011731837136) (lf 10603905054)) (node (lf 127005338443943) (lf 745551) (lf 25636487230) (lf 12080472116)))) (node (node (node (node (lf 1204357) (lf 12885606464) (lf 1204357) (lf 1204357)) (lf 96768366002312) (lf 13758931085) (lf 3211529)) (node (node (lf 25840603766799) (lf 16912449643) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783057) (lf 68725987057741) (lf 3244363)) (node (lf 1319061) (lf 35738222026805) (lf 2056427) (lf 85771570872336)) (node (lf 12953329823) (lf 141300197744801) (lf 1859763) (lf 1597603))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 16040845519) (lf 3211553)) (node (lf 1204243) (lf 3959857203) (lf 193520556703776) (lf 3391835)) (node (lf 981886983952621714) (lf 139101174472891) (lf 9298226494919463764140) (lf 9664659472)) (node (lf 29140078370853) (lf 1728707) (lf 16980598971) (lf 16107462768))) (node (node (node (lf 11208302727) (lf 983124) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 1728595) (lf 3326251)) (node (lf 46732801187861) (lf 11363464594523139899412) (lf 7449927751) (lf 3309933)) (node (lf 34636831121435) (lf 4362592315) (lf 62129856946257) (lf 15771861020)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 141304224522429) (lf 131952670539816))) (node (node (node (lf 11342520453) (lf 16912449632) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 188022327394326) (lf 3350935)) (node (lf 47830836371463) (lf 1107989974220161190) (lf 8121016361) (lf 3506553)) (node (lf 8191210140077751713934) (lf 106115691372703) (lf 1153054011597390000) (lf 10604077086)) (node (lf 127005875364007) (lf 1794253) (lf 17248944320) (lf 138550545711156)))) (node (node (node (node (lf 1335431) (lf 12885778496) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 1695823) (lf 3178773)) (node (node (lf 96217938911367) (lf 16912449656) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833321) (lf 105181121517887267174711324) (lf 3178833)) (node (lf 1269787) (lf 35738221977645) (lf 68726792429613) (lf 92368640737296)) (node (lf 106113677893777) (lf 1153027620231151792) (lf 16443547829) (lf 1335382))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (lf 4094009357) (lf 1712209) (lf 3227941)) (node (lf 14161191059) (lf 92484965266054652776169490) (lf 15504023779) (lf 3375457)) (node (lf 51131384569883) (lf 106115557138605) (lf 7584210991) (lf 10940022812)) (node (lf 55528894275589) (lf 55531042021381) (lf 1711436586065690684) (lf 16912769148))) (node (node (node (lf 13355901063) (lf 15435874390) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 6107619411) (lf 3391797)) (node (lf 10537312403) (lf 1098981675319574692) (lf 131407143526599) (lf 3342703)) (node (lf 10551816850933027127318) (lf 35738356146207) (lf 141303419363565) (lf 10603487262)) (node (lf 30239724216359) (lf 1630345) (lf 9445872513900345131196) (lf 105565196386356))) (node (node (node (lf 1187977) (lf 131956697071716) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 14832853147) (lf 3506497)) (node (lf 10256777031044682629126) (lf 9076653868811560468630) (lf 8121098281) (lf 3375485)) (node (lf 35736342749201) (lf 864796144299327662) (lf 1666398938913718322) (lf 138549069316126)) (node (lf 8486285992611741450374) (lf 1925327) (lf 3227907) (lf 12214517814)))) (node (node (node (node (lf 873787397950718084) (lf 138551351017536) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 7449731143) (lf 3326231)) (node (lf 927837191354310790) (lf 106114751733905) (lf 121510666272924) (lf 3490133)) (node (lf 87421711769747) (lf 68723839311901) (lf 132507057823917) (lf 13087408144)) (node (lf 319523) (lf 1153027620096835744) (lf 2056315) (lf 15302156388))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 53331750395921) (lf 3326247)) (node (lf 14161240211) (lf 12550856883) (lf 59930162274341) (lf 3514795)) (node (lf 121506572230797) (lf 139101174472877) (lf 132507192058063) (lf 105563585773596)) (node (lf 125905692598437) (lf 15369543813) (lf 141304224768237) (lf 13087604776))) (node (node (node (lf 9731907719) (lf 983126) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 51132995510293) (lf 3359031)) (node (lf 12147990677) (lf 1098981675319459988) (lf 1108012517094375590) (lf 3391859)) (node (lf 88521357582479) (lf 4228341791) (lf 132507191877809) (lf 100066161770526)) (node (lf 56628540137479) (lf 1712265) (lf 9445872510601273245884) (lf 12080300084))) (node (node (node (lf 95117487743109) (lf 15772467302) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605737) (lf 1810525) (lf 3227973)) (node (lf 12282224791) (lf 12819341499) (lf 1925227) (lf 3506557)) (node (lf 53328528777233) (lf 35738356260897) (lf 2007251) (lf 12080930868)) (node (lf 2751782949) (lf 5436448837) (lf 3318163) (lf 12214689846))))) (node (node (node (node (node (lf 286739) (lf 12885450816) (lf 286739) (lf 286739)) (lf 96768366002340) (lf 14832771277) (lf 3514795)) (node (node (lf 918828891648401540) (lf 16108052592) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783081) (lf 53332555767885) (lf 3342663)) (node (lf 10805764245) (lf 16845889723) (lf 1941739) (lf 3441023)) (node (lf 88521357631633) (lf 1441187618913386528) (lf 2023603) (lf 548899))) (node (node (node (lf 4630814725) (lf 1597536) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 14966972615) (lf 3326235)) (node (lf 7674638256168252850316) (lf 8855301943827497320616) (lf 1585320401323032608) (lf 3473751)) (node (lf 120409073885339) (lf 95509714830349899919622172) (lf 139104127590573) (lf 126453501706256)) (node (lf 1466531) (lf 811075) (lf 1007675) (lf 1335403))) (node (node (node (lf 4764917767) (lf 876628) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 16174948557) (lf 3244331)) (node (lf 46732801122323) (lf 1387141674136125476) (lf 1099004218327990436) (lf 3342697)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1076488969238724782) (lf 125354795368476)) (node (lf 125906229502117) (lf 12027736546106338197510) (lf 141304224719037) (lf 126455112319016))) (node (node (node (lf 9731907717) (lf 1925216) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 188022327492678) (lf 3178813)) (node (lf 30238650327059) (lf 11437260579116744491030) (lf 6913040425) (lf 3424633)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 1153054011731837104) (lf 10603986974)) (node (lf 100616656707719) (lf 12175328519692063703106) (lf 141304224686273) (lf 15772057652)))) (node (node (node (node (lf 1335429) (lf 12885688384) (lf 1335429) (lf 1335429)) (lf 96768365985928) (lf 14832738445) (lf 3522833)) (node (node (lf 87420906365063) (lf 16913358972) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 68725987057693) (lf 3260747)) (node (lf 1220745) (lf 35738222026781) (lf 1941613) (lf 86871082516496)) (node (lf 106113677910161) (lf 141300197728433) (lf 9224480056518695862450) (lf 688163))) (node (node (node (lf 13221568645) (lf 1597547) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 14966972559) (lf 3244321)) (node (lf 1543675923) (lf 3557187603) (lf 1585320401323032608) (lf 3440987)) (node (lf 1286173) (lf 103916399665309) (lf 1957999) (lf 138548129792016)) (node (lf 29139809902597) (lf 1859779) (lf 1135045110511911098) (lf 983075))) (node (node (node (lf 10134610055) (lf 16912449620) (lf 10134610055) (lf 10134610055)) (lf 3288719399) (lf 5839167571) (lf 3457327)) (node (lf 46732801122309) (lf 1387141674136010772) (lf 7449927719) (lf 3211631)) (node (lf 34636831121431) (lf 35738356211759) (lf 7584211025) (lf 131951865233436)) (node (lf 8412490009117514285188) (lf 14027382981) (lf 139104664527069) (lf 11275272232))) (node (node (node (lf 1122437) (lf 126459138850916) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 1794139) (lf 3375425)) (node (lf 47832447049751) (lf 1107989974220161174) (lf 8121098341) (lf 3539321)) (node (lf 1318945) (lf 106115691307167) (lf 1007699) (lf 15771877406)) (node (lf 127005338427527) (lf 1925325) (lf 3162371) (lf 105565330604086)))) (node (node (node (node (lf 1597575) (lf 15772155968) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 5436465223) (lf 3211543)) (node (lf 783713206245908614) (lf 106114751766673) (lf 139103053766813) (lf 3375445)) (node (lf 10404224882845128286226) (lf 35738221977629) (lf 110016382146554406048989228) (lf 98965710602256)) (node (lf 12953329809) (lf 1153027620231151776) (lf 138554908639412) (lf 786467))) (node (node (node (lf 13221666949) (lf 983107) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 62128917192783) (lf 3309861)) (node (lf 10403111059) (lf 12282405043) (lf 1876069) (lf 3408225)) (node (lf 33537319477269) (lf 106115557138589) (lf 7449927759) (lf 92369446043676)) (node (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 1711436586065559612) (lf 98967321215016))) (node (node (node (lf 13356032135) (lf 876630) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 5839151123) (lf 3424565)) (node (lf 12147925139) (lf 1098981675319574676) (lf 1108016365720846534) (lf 3457393)) (node (lf 10551816850933027127310) (lf 4362592303) (lf 132507192107185) (lf 10940039198)) (node (lf 30239321546759) (lf 1712325) (lf 9445872513900345000124) (lf 12080144436))) (node (node (node (lf 11342585993) (lf 15301804132) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 14967070875) (lf 3522881)) (node (lf 10671546515) (lf 4228358203) (lf 1621361844068073572) (lf 3391869)) (node (lf 53328528793617) (lf 864796144299262110) (lf 2023669) (lf 11274616867)) (node (lf 8486322024707295297670) (lf 1794243) (lf 3252619) (lf 12214599734)))) (node (node (node (node (lf 1089541) (lf 1597524) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 5302181903) (lf 3162395)) (node (lf 44533509398543) (lf 132504104607913) (lf 14967062734) (lf 3539285)) (node (lf 102815008792731) (lf 33538661785629) (lf 139104396091597) (lf 9664364560)) (node (lf 417827) (lf 1597507) (lf 1024123) (lf 15435874339))) (node (node (node (lf 1543577607) (lf 704596) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 62128917192721) (lf 3375401)) (node (lf 7748434236364146507923) (lf 12282388627) (lf 130307497435301) (lf 3539297)) (node (lf 121506840682645) (lf 139101174472861) (lf 132507192058031) (lf 13087506460)) (node (lf 99517145063557) (lf 1026932878448541828) (lf 141304224768221) (lf 11274977320))) (node (node (node (lf 9731907719) (lf 16912449622) (lf 9731907719) (lf 9731907719)) (lf 7449468943) (lf 1531274456545771588) (lf 3408183)) (node (lf 12147925125) (lf 1499191) (lf 1108016365720617126) (lf 3506547)) (node (lf 105014032031895) (lf 4228309039) (lf 141303419347153) (lf 105563719991326)) (node (lf 88859811084653856798556166) (lf 114362498449544) (lf 25636585582) (lf 12080382004))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 53332555817045) (lf 3293509)) (node (lf 12282159239) (lf 12685107379) (lf 893035) (lf 3539325)) (node (lf 53330676293661) (lf 1441187619047702576) (lf 2007219) (lf 12214255651)) (node (lf 10920688686960707141640) (lf 6241787981) (lf 3326211) (lf 15772074038))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200244bc3c308cd 0xbca44cc7fb09d2 0xb72175c2eb0b0e 0xd04169c2d30afe) (w 0xbba179c0e1038a 0x6fc169489b856e 0x167c2f140e181c2 0x11a244fc361113b)) (q (w 0x90c0a048a1889e 0x15bc22f48a38482 0x15bc2f148a58b66 0x22a62068086914f) (w 0x1762455c595077d 0xb5a2ecc5dd0af2 0x1c0c35045dd866e 0x1976381865c915b))) (q (q (w 0x1adc457c6f90ded 0x12a4459c5b31163 0x22de289848d116b 0x1316262857b0991) (w 0x8541af81d505c1 0x17dc3198647036e 0x242f785f50be2 0x161c2c684d88993)) (q (w 0x22ee29885e09173 0x22f62f1857105c5 0x181430387070cc6 0x11a245fc6a50d52) (w 0xaac17148c18ae6 0x231622784609187 0x1bd4463c7030e01 0x167c2db85e31193)))) (q (q (q (w 0x3dc07d801c9197 0x3bc45f8468919b 0x14643f048cf889e 0x210a468c7e90fda) (w 0x234e425884f0a32 0x89a46ac5931129 0x1b8a46bc36906de 0x23662cd87010e06)) (q (w 0x1a8446dc7030d2d 0x237e37c867091bb 0x1d9a345c6f30d15 0x1c0c35a48e1831a) (w 0x12b4472c70111c7 0x182c36d857491cf 0x182c38085e28db7 0x23ae374865691d3))) (q (q (w 0x177a476c6b50959 0x1a62477c60b0e02 0x23ce35b88f18df2 0x166a47ac5190981) (w 0x1a8247bc6050dce 0x23e623388e391c6 0x19d447dc6bd0d75 0x195247fc4ad11fb)) (q (w 0x167c2ef490191be 0x2416374869a9207 0x1a7430386590595 0x24262b785de920f) (w 0x1adc257490b88ce 0x1ae2486c6990c06 0x239c2f146b991ee 0x704439822691cf))))) (q (q (q (q (w 0x178a487c1a30372 0x244e2cf891186a6 0x180c48ac6e50b35 0x19ca48cc699122f) (w 0x23de1c2867391ee 0xe1248dc4e510c1 0x2476380860b0cde 0x3ca48fc1930e61)) (q (w 0x6140b149218c2e 0x24962c382d69247 0x1952493c293044d 0x24a61658917922e) (w 0x95c170492b8556 0xd4c1c2425784b6 0xa7c1ce425b8ce6 0x24be0c28164925b))) (q (q (w 0xb2a498c4110bb5 0x14642ec49338556 0x17f62fe861a926b 0xf9c32586b30d21) (w 0x164c3f5461b842a 0x24e615d82d6926f 0x107e20f84211215 0x175a210c29f0729)) (q (w 0x1932485c5930672 0x119a326c2150c02 0x79c175493b914e 0x175a49fc36d127b) (w 0x89a4a0c3450b26 0x3743ed49438b5a 0x14c42f249458e82 0x1876300861c928f)))) (q (q (q (w 0x19524a4c239044d 0x20e400e46558df2 0x147c2ec48398f62 0x1af432c494b8932) (w 0x241c231494d8d3a 0xafc00e494f8556 0x254e1a282d692a3 0x17924aac1e105d5)) (q (w 0x6e4107491d923a 0x1af434e49578526 0x256e14f820e92b3 0x82a4aec1850ecd) (w 0x1b9a4afc1a3034a 0x23c437249618dd2 0x258e227859b08c6 0x178a4b2c5a50bc5))) (q (q (w 0x14642b349678ae2 0x192e325821492d3 0x151a4b5c1eb0419 0x2544178496d8852) (w 0x25460f485990796 0x49622c812508f5 0x25be2f185710595 0x1c044b8c8a708d1)) (q (w 0x12b435a860b0d42 0x1d5c3b0801c92e7 0x208c46687648ec3 0x164c4a948cd8f2a) (w 0xa7c1064953856e 0x64c19f839c92eb 0x23ae47586fa92ef 0x16da4bcc6e90df5)))))) (q (q (q (q (q (w 0xd4c1c0497b91d6 0x25fe24785b692fb 0x16da239c4730b1d 0x5f425549818b3e) (w 0x260e2cf85b48957 0xe4a4c2c35305c1 0x127a4c3c26904c6 0x58c213847788ee)) (q (w 0x1a84233442782d6 0x1a2c36749898c16 0x24ea345c53b07ce 0x181430387070d52) (w 0xd4c17086610cc6 0x24ee37486a48d9f 0x2444233898b8e0e 0x1b3e36785710ae6))) (q (q (w 0x26360bc83590709 0x198638386e90cc1 0x17d24c7c5e305c2 0x2432389918dc2) (w 0x131c122852a9327 0x91410749958982 0x89a4cbc52b047e 0x1a324ccc3310686)) (q (w 0x26461f380091322 0x16da459c8b30949 0x16da4cdc6030dee 0xaac16348b19162) (w 0x267e370868c933b 0x83a4d0c9890d2d 0x1494260406980d2 0x269615582e09347)))) (q (q (q (w 0x89a4d3c0810149 0x178a4d4c333068e 0xd6447349ab91ca 0x594182837491cf) (w 0x18042ff416582d6 0xdc412082268bff 0xadc44d82d905ae 0x26b615e858e8c03)) (q (w 0x227c38488fb0949 0x117c1d884c0935f 0x26ce45686f49363 0x198c4dac6bd0d51) (w 0x24e606c8938936f 0x89a4dcc59d0bc5 0xdf444e49bb857a 0x1bd438384a90b6e))) (q (q (w 0x1a9430586050d6a 0x167c22784670d42 0x167c2d9460b8912 0x26fe1a989a4937b) (w 0x270624580cd08c1 0xe024e1c367072d 0x12a247ec4a911fa 0x23cc25448f991f2)) (q (w 0x271e2278466938b 0xb24480c9010701 0x272e45884a89393 0x235a4dbc9b705c9) (w 0x6241ce839b0676 0x273e21f84ac939b 0x11824e8c9050df5 0x1bec34e85b70ade))))) (q (q (q (q (w 0x195c32c86050c0e 0x17dc2fa80088caf 0x181434d84608beb 0x16dc16486fb0ae6) (w 0x268423045f78cae 0x47c0b34605889e 0x117c25c85b28cb3 0x1a7632686d48d37)) (q (w 0xbba4d0c4050b65 0x26ee0d281ed1376 0xb524e9c0c108c9 0x182432049d5856e) (w 0x199630486648c83 0x196a4ebc1e5044d 0x264c10a46098c12 0x264e0e389d48cb7))) (q (q (w 0x15c44ecc6570591 0x191e323821493b7 0x27762d989d108c1 0x277e230856f0b65) (w 0x89a346c68d07cd 0xcbc11349e18652 0x15bc2db43418682 0x1a6437b845f13c7)) (q (w 0x1b6436b49e58c06 0x279e12082d68daf 0x130a4f4c5711221 0xec423149eb8a4e) (w 0x17c42f7800893db 0x180c34c84608bdf 0x27be24586048be3 0x12a24f8c48b08c1)))) (q (q (q (w 0xd242f149f38916 0x39423649f585de 0x180c37b898093ef 0x1bde1d8845e8c07) (w 0x1a624fcc6b50951 0xd3434e469991be 0x177c2f1825d0a76 0x27ee15582e491bf)) (q (w 0x181e30386bb0951 0x1aee16485710b6d 0x2fa30fc6f10c3d 0x7a43dd49fd823a) (w 0x167c2dc49ff8fde 0x28062b882c88b73 0x2924f7c0cd13dd 0x3940894a0380ce))) (q (q (w 0x18fe381863e940b 0x233a503c0730151 0x4840a148cf86c2 0x122c48689c09413) (w 0x3344ec490d889e 0xd444d249d98646 0x240648082c69417 0x283619181731395)) (q (w 0x15d429d81a10d39 0xc4c161841904ba 0x227427f82370a9a 0x16cc2db84a50bbe) (w 0x1bd435a87070dbe 0x1aa438186e90d7a 0x271c30286a10d4a 0x1a76244859f089e))))))) (q (q (q (q (q (q (w 0x280a051c26b0145 0x9ac04d46a580f6 0x1aa614083868137 0x278236fc56f08cd) (w 0x3bc3b146e9866a 0x280e1508a0693c3 0x130a503c17d1395 0x2762507c4c70816)) (q (w 0xd642f149d98926 0xc8c24985f69423 0x28564e885b69427 0x1ba250bc26b0139) (w 0x28661cd8397051a 0x17542c5823905a9 0x28542304a1b847e 0x2a250ec493142b))) (q (q (w 0x124c2304a1f8122 0x85c10d83769443 0x18fe31f86a09447 0x1a8645088dd08c1) (w 0xcae195833b044d 0x86c15c81cf05a9 0x15402b82f08677 0x2376214854480ab)) (q (w 0x289629b85390c35 0xcaa513c4b509b1 0x28a61cd839d06d6 0xa3c113832b1385) (w 0x1c024e1ca290532 0xa6446b470191b6 0xe6a46dc397073a 0xcd437488d704c6)))) (q (q (q (w 0xe7414b88d69457 0x2441394a2d872e 0x1ba451588d7051a 0xbba515ca2d066a) (w 0x162c16b4a2f81ca 0x11f406085d71463 0x89a519c45f08c6 0xe741b3836b0532)) (q (w 0x7b41764a35872e 0x16dc4bc86e6946f 0x25e645686e28dcf 0xc2251cc367044d) (w 0x262c4504a3b823e 0xac01682d2947b 0x28fe29784d68057 0x223a520c5190ba9))) (q (q (w 0x113c42a4a438baa 0x9944a44a45908a 0x3bc51e889e9293 0xb7415c8948948f) (w 0x287a16ec39d05ae 0x163416a4a49871e 0x29362618a4b8af6 0x293e2bd858d05b1)) (q (w 0x222528c2670735 0x17fc0044a538822 0x295614786e88bff 0x295e27a84f310e9) (w 0x1ba252cc1f105e1 0x296e1ce839b06d6 0x297640080ef0ee1 0xdda52fc08f0151))))) (q (q (q (q (w 0x72c16c437785fa 0x9b41764a618b2a 0x226c13482f094c7 0x166451b4a65856e) (w 0x299e2cc889a946f 0xdde44d8a6506ed 0x4124f3c9e705b1 0x19da006c00d0016)) (q (w 0x98c17546778cf2 0x262e4c5846894d3 0xb5c532860106ed 0xee42604377856e) (w 0xcb411346018a36 0xf0451f4a6b867a 0x2882536c5df147f 0x13ac4404a6f819a))) (q (q (w 0xdac534839a94e3 0x1a8622786a094d3 0x2842315c6790c55 0xd6447b4a738b3e) (w 0xf9c4cf867c94eb 0x3bc402467d876e 0x295451a499f8eea 0x141c2ea4a5594b6)) (q (w 0xe5c16b82dd0b16 0xaec08242dd8672 0x90c0e74a5b856e 0xcc4544a778062) (w 0x285e0288a169153 0x29da04dc0510135 0x14342d74a778346 0x151e28485468b5f)))) (q (q (q (w 0x116a1e6c3ab0799 0xea41df43ad875a 0x116e1d488aa877f 0x7da0f9c1a503e5) (w 0x6940fa41f7834a 0x1516284854483eb 0x14aa294c5070a51 0x141c296452b8a0e)) (q (w 0x73e0d181ce8a5b 0x7420e6c1a30399 0x14244b641d18346 0x25260d189489157) (w 0x177246ec50911b9 0x13fc28b45dd81ba 0x77e0ce81de8a2f 0xeda15ac19f0569))) (q (q (w 0xe8c1e343b78742 0x14ee280853a878f 0x6da259c5030965 0x40c49f41b78336) (w 0x24fe032896a8207 0x1a924b5c59113d5 0xd0c50d46a58322 0x25b62cc89ba8687)) (q (w 0x284a4cbc507132d 0x88c19d49bb819a 0xcee0c78a2c8447 0x28324a8c3ab12a1) (w 0x140451249eb891e 0x284e0c78a2a941b 0x132250dc5931465 0x17ec00444c98336)))))) (q (q (q (q (q (w 0x17ce2f980088bf7 0x2c2004c5f90011 0x184c05845f98c22 0x184632182148163) (w 0x852309c6450429 0x193c13042158c92 0xad632882b484c3 0xf9a321c68907cd)) (q (w 0x1a441f346458d1e 0xf9e34983e68c93 0x11c2327c6ad08e1 0x1b0425944718d5e) (w 0x15d636e85748967 0x17e2314c7030c51 0x1be432745f98df2 0x15d637c85748c9f))) (q (q (w 0x2c2130c6d904c1 0x19e430740b18d7a 0x194637886808c1f 0x190a308c6f10c21) (w 0x1bcc2f946438de2 0x184e37986128be7 0x1a1231ac6e10c69 0x1b8415a46798dc2)) (q (w 0x263698008856b 0x191210ac6d30429 0x1acc31246458da6 0x18c635986308c4b) (w 0x17ea33fc6b30cfd 0x1acc32445fb8d66 0x189e33686268c93 0x7231ec66d0c79)))) (q (q (q (w 0xfc400e466d9062 0xea61d4801c87e3 0x72340c7890039 0xe7c00e4685905e) (w 0xeae1d5801c873f 0x721d7c3af0039 0xfdc00e43eb87d6 0x1a263de801c87ef)) (q (w 0x72347c8290039 0x202400e4691903e 0x1ab641e801c8d27 0x72357c8350039) (w 0x1fc400e46b39046 0x1b06415801c8d7b 0x72369c8270039 0x1c7400e46d98fb2))) (q (q (w 0x7639f801c8dbb 0xfea00dc01b07f5 0x441fd46e18f1a 0x5e00b83fa8023) (w 0x19b21fdc7a90dc1 0x664340466d8f52 0x1a163d386848d03 0xeba1cfc78b073d)) (q (w 0x68425943af8352 0x1a263bc86888967 0x1a42347c79d0d1d 0x1e1434946918f22) (w 0x1ab63da86ac8d27 0x1aca357c7ad0d5d 0x1e0435e46b38f2a 0x1b063d086c08d7b))))) (q (q (q (q (w 0x1b62369c7990da5 0x1c4c36e46d98efa 0x7639a801c8dbb 0xbaa1a1c5930685) (w 0x5e447346e192da 0x3fc07c86928de3 0xabc156865a8de7 0xabe16782c9035e)) (q (w 0x4400b801b1071 0x3e41d4465b9116 0x3e441c46f981fe 0x3bc171470381fe) (w 0x166426e471386a2 0xb8a39fc1e90e3b 0x1e2638587818cca 0x3bc1558361113e))) (q (q (w 0x82c11c81d08f17 0xb623c6c1eb127e 0xb623d4c1c10576 0x164c3dec2b7037e) (w 0x1fa427787e08fb3 0x1fe427788008fe3 0x21e427788929013 0x210c277884a903f)) (q (w 0x1394277887e9047 0x20a645f88a0904f 0x20ae07f80f90db1 0x28e2417c1e909b1) (w 0xe741cb828d052e 0x20d61b5839a9063 0xae441ec03505a9 0x99411382238446)))) (q (q (q (w 0xb741ce83970686 0xb4c53b814891cf 0x114c228899092db 0x175c11f89429323) (w 0x276c2fb49438bb2 0xce42c988e68bef 0xd412281ce91cf 0x175c2c582d505ae)) (q (w 0x88c16b49db8bb2 0xa3411342238572 0xd241c94297852e 0x10dc21d83e6944b) (w 0x15462a885e49457 0x1ec444582970e59 0x28ce47284a8945b 0xb8a51cc47f12ca))) (q (q (w 0x3042314a798566 0x13d4278887694f7 0x29fe23f845e94fb 0x1182540c47f0951) (w 0x1ad447888c7114e 0x12a2541c4a90d6e 0x8e40e744838906 0x2a1e2068088950b)) (q (w 0x1a4a544c3610bc9 0x2a2e00880170036 0xb92546c57105c1 0x1ac0554a8f83ae) (w 0x17c52f406b80f6 0x297e1b6839280bf 0xc92548c35d0bc5 0x14142d943258cce)))))))) (q (q (q (q (q (q (q (w 0x1ac02f88388ccf 0x2a5645789bc9527 0x178254bc5111379 0x179254cc25104aa) (w 0x2a6212ac25104aa 0x946128824f151a 0x110622086430d29 0xb5a34ac8851066)) (q (w 0xad43234a8d856e 0x9b44cc42b585f6 0x199a17dc1a50a12 0xcdc3a9466789fe) (w 0xce45464a998672 0x46c0ab4a9b8b26 0x164c19c89d4953b 0x1fbc2f38800953f))) (q (q (w 0x162c2eb4aa1900a 0x14042ef4aa385b6 0x169c2f14aa58a0a 0x2a8a554c34d154f) (w 0x112c1ef4aa38b26 0x12b420c85de9557 0x2abe01c83a8955b 0x1a3a129c2531539)) (q (w 0x2a76008801b002e 0x2a2a557c1a3155d 0xd541c24a8b902e 0xff420088a486ab) (w 0x2ac636a853a914b 0x181e2cd86070dd9 0x2ace13b827d0c95 0x2ad629f81ed09b1)))) (q (q (q (w 0x6c00880170d65 0x61c5494ab790b2 0x2ae620481489527 0x186a55dc6770701) (w 0x114422f4abd9552 0x126424b865a957f 0x2b0e2d685da9583 0x197446389e905c5)) (q (w 0x2b161c2866f13d3 0x137426b826d044d 0x175c29085890b5a 0xd241ca4ac78bb2) (w 0x110c223865a9593 0x2b3627388809597 0x1752567c3030445 0x28cc44e4ad18b5a))) (q (q (w 0x266429085d49467 0x167c4e54ad3844e 0x2b5e00b8aae95ab 0x1ba253fc45114fd) (w 0xcec5098a1904de 0x1224254433b831e 0xa6414782269427 0x69c0d182d495b3)) (q (w 0x2b7656c839495b7 0x201256fc1950739 0xcec38f4ae18912 0x2b8e3c888490ec6) (w 0x2b9639a833715b5 0x7ca4f4c35313d1 0x2b9e26e84d704da 0x2472562c3531589))))) (q (q (q (q (w 0x23cc2304ae986b2 0xb5a576c4a915d7 0x23942ef483d907a 0x88c56e48e58952) (w 0x2bbe212854495bb 0x1b321aac27906a9 0x19fe28b83b70cfe 0x1b362308237004a)) (q (w 0x2bc60548029014d 0x16d2579c1e105d9 0x23ec37645b58632 0x2a4014808895eb) (w 0x5fc4f94029814e 0xb762c982dc95ef 0x20d22e9c5190ba5 0x28d41968a6b15b2))) (q (q (w 0x2be638485e4946b 0x11a257dc59914b1 0x12a435a8afd915a 0x1f1427787cc95ff) (w 0x27ae2cf89ea9603 0x232e24783231195 0x131a51ac5e71469 0x19ec1db4a4f949e)) (q (w 0x279c0e743b78bde 0x169c30d467b85b2 0x17942f1841d0a6a 0x2c0e45688c708ce) (w 0x2c1604884350151 0x2be2583c8ad1141 0x5e42564b09936a 0x2c3625a84c29617)))) (q (q (q (w 0x2bf2531c26f14c5 0x12b437886b50ade 0x2c4602981f4961f 0x177a4d5c9ab0951) (w 0xa5c1c94b138a66 0x23642f04297831e 0x67c1704b158b3e 0x25e42cd4b17833a)) (q (w 0x2c6648c845e92f3 0xe741cb83051291 0x166c32e86e29637 0x2c7e15582c8963b) (w 0x15d2590c35305c5 0xaec5574b238b3e 0x22fa592c2d305ae 0x25341644b2786a6))) (q (q (w 0x166c4c486e29653 0x2cb60bb89ce9657 0x3bc597c17315fd 0x2cce371859a9663) (w 0xb4a59ac3c909ad 0xe8c5954b378382 0x1bbc2cd4b2b874a 0x180e30186e49673)) (q (w 0x1ea259dc0cd0591 0xcdc09547a98b2a 0x25e423543018602 0x2c6e58d82d2967b) (w 0x1752301c6030b35 0x24645104b3f867a 0x1e063c086aa9683 0x12b25a1c8ad138d)))))) (q (q (q (q (q (w 0x1ad438483850aa2 0x1aac45689b50cee 0x9d41074551938e 0x2d1e1408384968b) (w 0xb2a5a4c2ab0ae9 0x5e41c24b4b8c12 0x14642614b4d86a2 0x1b3e0ec86ce969f)) (q (w 0x2d461d283a308cd 0xe4a595cb2b106d 0xc8c1644b5391ae 0x174e2c885d296ab) (w 0x24425aac2ab16a9 0x2b625abc59f11b2 0x19cc1c34b598b5a 0x2b4628c8ad096b7))) (q (q (w 0x29025aec4b5098d 0xd4c1bf4a418b22 0x2d861558b2096bf 0x25aa4ddc59f1375) (w 0x2040554b638472 0x15b4212856696cb 0x2da625a84c096cf 0x159a5b5c1ab0989)) (q (w 0xd844664b6d8a82 0x280e04e8a0296df 0x2dc60c980dd0285 0x20825b9c1eb0415) (w 0xafc1784b2b9656 0x2dde0f4820a96eb 0x2de625a81c3098d 0xbc247ac59111e9)))) (q (q (q (w 0x16341784b7b83d2 0x2dfe23e85da96fb 0x2e0615b859505b1 0xb625c1c3db0225) (w 0x2e162ca81c101ae 0x2e025c3c2430399 0x1c41054b898382 0x2e3646082e49717)) (q (w 0x5c008801b0d21 0x37c3484b8f9092 0x36c3484b9181ae 0x99c2a24b9381aa) (w 0x70415c82d4972b 0x2e661e189c6972f 0x832493c287124d 0xbb25cdc1e50516))) (q (q (w 0x113c59e4b9d8b32 0xde01b83be967b 0x122c4e081731389 0x26b62cc89ac938b) (w 0x2e7e1ad835f0c35 0x22d6244859f1169 0x1cf25d0c0390399 0x12d439f4ba3868a)) (q (w 0x12242cf88e4974b 0x6040bc870e974f 0x89c4d48ac29753 0x31c06785fe9587) (w 0x279624489e49757 0x25fe2cf832312fd 0x44a5d6c3210b6d 0x2a3c0db4baf80ea))))) (q (q (q (q (w 0x191c2fd863501e2 0x8cc2dd46358c96 0x22bc32a8321058e 0xb94024846a9763) (w 0x1bbc3718665115a 0x105c1e3446b81e2 0x2ed61a989709767 0x2ede33189b51141)) (q (w 0x55a539c8c714e5 0x29d41ac811b013e 0x19140c886230e22 0x2a0420b83ff0e66) (w 0x119c58584a913e6 0x1bb431588ad11f6 0x113c2cd86ef0dc6 0x1e8c3c38213000e))) (q (q (w 0x1ddc5c4879a800f 0x272a04fc4ed09ca 0x2982109c48f063a 0x3e4340864581be) (w 0x2bca388c2b701fe 0x79c340478786d6 0x2e245c282f101be 0x1f62388c2b70e22)) (q (w 0x3e434047a381be 0x13943cd47d981fe 0x79c030820b0382 0x1ebc06b80df0d02) (w 0x1ebc04f85990f3e 0x1e7a04fc5990f3e 0x1b45bb868189ca 0x1c443cd87d9037e)))) (q (q (q (w 0x1a023ecc7af013e 0xadc3ec82f103d2 0x1ebc04f87110f36 0x2fe2be80be813f) (w 0x1dda340c1ed144d 0x1c463d7809f09da 0x1eac3cd853f0d01 0x1e7c2cc84f509e6)) (q (w 0x27c3bb87af0e22 0x1b4633c86d08e23 0x16742ba844f0f1d 0x2c8a3ecc1a1033e) (w 0x67c3ec858f089a 0x1e7c25a85990342 0x1e6c2ca879309da 0x1ebc04f877709e6))) (q (q (w 0x2dfc22f444d856e 0x89c3c785ad089e 0x130c26081c70762 0x11343d989990a32) (w 0x166c37288f10f26 0x165438887a50332 0x1e7c279879b096a 0x1ddc27a87ab09da)) (q (w 0x11a204fc7af013e 0x2c744c2444d9212 0x2612388c19f033a 0x81a3ecc19f033a) (w 0x2e5c113892703ca 0x13a43bb879f0382 0x146429387ab09ea 0xce42c987a50332))))))) (q (q (q (q (q (q (w 0x26de4db84689213 0xe5a513c1c712d5 0xa7c56e4a61831a 0x66419c83951482) (w 0x1eba53ac5930f4a 0x2d641ca4add8b36 0xce43d2819914ea 0x6641a48b168333)) (q (w 0x1bbc33287d90f06 0x66604f877f15ba 0x1752388c7110f05 0x70416a858b1212) (w 0x1e9619c87af0b26 0x1eac3d284ef0f35 0x1dda3d2c7af0332 0x6643d587a509ea))) (q (q (w 0x27c3bf87110f5e 0x70452641998f5e 0x1e960be89ce8e23 0x2b723ecc1b9040d) (w 0x6744c2865d0dc6 0x27e04f877f033e 0x1ddc3cd89090e21 0x1eac3d784f509de)) (q (w 0x6642c983390bce 0x66404f87828333 0x67c2278574813f 0x122446241998342) (w 0x166c47786e2833b 0x6662cf81988343 0x27c3d986e50f1e 0x1b9204fcadd0f26)))) (q (q (q (w 0x2d4a0ccc59b0332 0xca45cb4711831a 0x6643c7477f8b2a 0x231615e82ec8333) (w 0x1bda0ccc1990f5d 0x92c294490988fa 0x3944504a4d8822 0x1e456ec11314eb)) (q (w 0x2c5e03c811295e7 0x146425a83db0981 0x1e6c3d5879f0b22 0x2b7427984f509da) (w 0x6643d98af30eee 0x14642ed41998f5e 0xcc20683bf0b22 0xec422f847d0292))) (q (q (w 0x1dde1e083de87b7 0x1d520ccc8ad0331 0x64c0c28783000e 0x67c494400782de) (w 0x30404f877b0336 0x270439980070332 0x27c3bd844f0f2e 0x24643d78b330f5e)) (q (w 0xe02003c78f0f5e 0x245c163409f86b2 0x66e1ff84948333 0x2ab40cfc4170dbd) (w 0x1a062cc8680892b 0x151a36fc94d08c1 0x10962b3856d084a 0x12ca003c0070f25))))) (q (q (q (q (w 0x102401b43a7874e 0x12ce2c88ad0806f 0x2e5a399c33716e1 0x15dc49247558b2a) (w 0xd560ba83548ef7 0x276a3c1c00b0f19 0x5e4574478d8b26 0x1e4e2c98ad28f1f)) (q (w 0x128625083f30945 0x128e26d858309bd 0x1e0a26dc2bb1709 0x124445244df80ca) (w 0x13b4279886e8f07 0x1c9427287268f2f 0x1e7e0dc8a9e8f37 0x1eae23f848707cd))) (q (q (w 0x5223d7c01b15ad 0x6d416547b3949a 0xede00383b6914b 0x245e2d584971281) (w 0x2e32492c40b0bb1 0x2882494c65d115a 0x15c42b985b713a2 0x276e4398a9c93a3)) (q (w 0x288603081e70415 0x5ac0b681850255 0xf9c242845e949b 0x2a7600385ff076e) (w 0xace07582b305c9 0x23c424889a108bd 0x18540684ad1915e 0x2b52068c0070bde)))) (q (q (q (w 0x13bc4434ad3891e 0x2b4e0b98ad295af 0x25c256ec0ef15fd 0x832574c0ef06c2) (w 0x5f43984b1d80f2 0x5dc3864b238e1e 0x2282591cb2302e6 0x122425288e391c6)) (q (w 0x3ac07880d096a7 0x2dc61b682ea96b3 0x166a5c2c56f1625 0x11407a46e78dce) (w 0x177a5c6c2e305c2 0x1a1c1e34b978b4a 0x12b41ff84a89773 0x237e00388de9777))) (q (q (w 0xaba506c0071419 0x1c2f742af800e 0x2600380088bdf 0x26422f9c0070be5) (w 0x1c2ff4991800e 0x17d600385f48bff 0x192a2fdc0070bf5 0x1c326464b800e)) (q (w 0x191e00386468c9b 0x184a308c0070c21 0x1c10a4613800e 0x2af60038abc842b) (w 0xad230dc0070c35 0x1c55942b5800e 0x2c0e0038b029567 0x2eaa5cfc007173d)))))) (q (q (q (q (q (w 0x1c31a4bab800e 0x18d621a856c800f 0x20e25dec3191301 0x79c1064bbf81aa) (w 0x36c41c4bc180c2 0x5e44e44bc381aa 0x77a4e4c35912ce 0x1fea31dc5fb0c76)) (q (w 0x17fa5e2c7f909ca 0x30c0aa81570082 0x55a099c0c90266 0x2eac08d81550082) (w 0x1ac4099819b018e 0x10641f386430c4e 0x140425484ad1776 0x19d447d866f0c52))) (q (q (w 0x4ce2fd864a8083 0x556220827f0c35 0x1020cdc0ed08d1 0x169c4e483811656) (w 0x5e444e89650bc6 0xbc2020c3590bca 0x12d4417427f9172 0x19d603c820e8c87)) (q (w 0xd640208abb0e15 0x784178404182f2 0x176c56185810b16 0x91411c85688d63) (w 0x6dc2fd8636848b 0x192c31082528c6f 0x2bb2129c5fb0bea 0x5c36949c988fe)))) (q (q (q (w 0x2aee433801b0022 0x105c5e3c5ff07cd 0x941d980af008e 0x117c23388a1094a) (w 0x23c449d88fb08c2 0x113c38287070e12 0x2f2e28c856c9793 0x1272204c4091249)) (q (w 0x24962ea85d90b56 0x2f36106802d040d 0x2f3e12582490291 0x128c4ebc1a513ad) (w 0xb24011863697a3 0x17cc4904637858e 0x2f4e05780d09243 0x195424980cd0d75))) (q (q (w 0xc5c59d46bb915e 0x2dee2cc8b7a97ab 0x13cc443829f0f95 0x16643214bd789de) (w 0x2f6e1a4889c97b3 0x135c10083d10989 0x142c283850909b2 0x8041e884a297bb)) (q (w 0x2f742bb84c30982 0x2f7628585070a12 0xf4c260857709ad 0x13d4443856507ae) (w 0x2f5c4398bdd0f96 0xf4e28585070a12 0xf4a1ebc599105d 0x128a1e9c88b0716))))) (q (q (q (q (w 0x15c26b482f8782 0x2f7e285850909b2 0x19e63468679078d 0x2f862bb85871079) (w 0xfd41f784e513b5 0x13a44434be387f2 0x2f9627687cb053e 0x26925f3c4ed1115)) (q (w 0x2f944454be983b2 0xf4e1e9887d17cb 0x1ffa45dc59f1175 0x2c441774beb85da) (w 0x2c441764bed85da 0x2122588c2b71136 0x1b8c4568bef938e 0x135c1e08bf18b36))) (q (q (w 0x142c42c888b0b32 0x2fce5f2887d0a12 0x2fd62c3857705b1 0x27da5dcc5ff1771) (w 0x21f24fbc2f50782 0x222a5eecbe517ba 0x2e842604bf78b36 0x141c10e8bf98986)) (q (w 0x28bc59e4bfb8a16 0x135c5ef83c103e6 0x2fec2bb857f09b2 0x21645eb88731092) (w 0xb041e98221053e 0x142c5f2887d1116 0x2f743e54a2f8a12 0x222c5eb84f510e6)))) (q (q (q (w 0x44a517ca2f110e 0x3ac2344b3d81b6 0x2f761e08bee97af 0x22b4284850b09ae) (w 0x2f9443e8bf70dc6 0x35c06f866c97bf 0x14c0288a4c97df 0x35c1804bfb8026)) (q (w 0x26c5fa82d502d2 0x2fec0f9829d0402 0xfe41fa82250442 0x2fcc51787e707a6) (w 0xc062c38577031a 0x1dbc1808bdd0945 0x231c3ff850915d2 0x2fdc37188ad17e6))) (q (q (w 0x127c5ef8be510fa 0xc061fc83f510b2 0x223a1e9c18d0edd 0x2d62517c47d0bb6) (w 0x2162574c45f004a 0x222c5eec3c117e2 0x3bc0bc8ac497bf 0x5b40c3812a958b)) (q (w 0x144562876f02d6 0x216424f801300a6 0x16643ff837503e6 0x89428484d70946) (w 0x9d428583f907ea 0x88410e82a510ce 0x1465ef8301102e 0x884439890f0985))))))))) (q (q (q (q (q (q (q (q (w 0x4ae2858507044a 0x5b6285850907ad 0x14244458bdd0945 0x231c4b382e08443) (w 0x89637786e30cca 0xd4c11081d30b36 0x222c028816d0ffe 0x290a028c301102e)) (q (w 0xa8444385ed1176 0x143443381810e52 0x21f418088170a0e 0xe14185822180a2) (w 0x205c13a835316be 0x19dc46385770602 0x227451743758dde 0xc2c43382210952))) (q (q (w 0xdfc2bb85070a1a 0x231c180881704ea 0x1bb447d86ef0cee 0xf5e07e82ea8443) (w 0x8841a483590ede 0xc0440b83750ffe 0x176a110c59b0dc6 0x164422784c11212)) (q (w 0xc2c18c888f1092 0xdd628585070a1a 0xb1c15482ab17d5 0x279443343f58356) (w 0x16441d88849111e 0xd241fa84c3098a 0x142c283837506fe 0x182433b822104ea)))) (q (q (q (w 0x166c37288f10dde 0x2f8c42c8301102e 0xbb2110c05110fa 0x165409543f5856e) (w 0x1f9c272812b90e6 0x222c028887d0442 0x22ee2ff86868443 0x1f2c0288be710f9)) (q (w 0x35433642218442 0x168424285b28cdb 0x15dc2c382d49213 0x13410181f4921f) (w 0x141c10084c28407 0x1312285c2210a16 0x12245de42018402 0x223c18c89e4945f))) (q (q (w 0x8043f385910762 0x13b43e5812b0a16 0x141c25b859b0dca 0x2124028887d0442) (w 0x2f8c180881710ce 0x146445805110fa 0xb3a100c4811419 0xd241eb42218356)) (q (w 0x142e46087888603 0x177a3c4c1b1058d 0x184436445378a6e 0x2eac33e84628d93) (w 0x105c5c284669487 0x191c0eb85f4958b 0x2ef62c885da970b 0x2f760ef86130c71))))) (q (q (q (q (w 0x2f7e1ab834d0c95 0x2b425f1c36d0735 0x15fc1774be5889e 0x12b40c0872897cf) (w 0x2fae43384350896 0x186a5f8c0dd162d 0x1b459e4bf38832 0x3bc460871297eb)) (q (w 0x2fee07885f497ef 0xdfc4d281fb058d 0x7ee33b86650c12 0x18665c680090c31) (w 0x5bc0c989f30e99 0xd4c5f44bfd90ce 0xc8c5de888e97ff 0xfbc286874d093a))) (q (q (w 0xfbe185850707f2 0x27f21fcc0db0cd9 0x6045a3449d857e 0x2f542b989c08a1b) (w 0x1bb447d8bea8cdb 0x13d444385690b36 0x14428385090f96 0x60425649fd9116)) (q (w 0x112c376872911f6 0x221c2b4859b086a 0x14240b6887d09d2 0x219c44580510a0e) (w 0xdd4439472993fa 0xaac49582c90976 0x30406e84630fce 0x1b9447886ef0c12)))) (q (q (q (w 0x2c5c227888b0b36 0x2fdc3b789fd030a 0x22b4377866510b2 0x1ca43ff859b0dc6) (w 0x15a456b43759116 0x12bc3f384350256 0x14240bf848b0cda 0x219c44580510a0e)) (q (w 0x33c2fa472993fa 0x1ca41ba874c90e7 0x1b9447886ed11f6 0x222c2cd86ef0c12) (w 0x11c20e8a9c86eb 0x119c48180af004a 0x22b4463845f08c2 0x1adc35a88f117ca))) (q (q (w 0x167c24484a516a6 0x159c21a85e7111e 0x13d427988870ad2 0x20b428384fd0a12) (w 0x113c445886700a2 0x1ffc0d5892a89fb 0xfe40308bc1041e 0x2c5c44580510182)) (q (w 0x1f2c0c98bf10fce 0xdd440b885909fa 0x2c5c52383d287f3 0x179c3ff8bef111e) (w 0x21f42b3816d127e 0x4ac27784e5110e 0x222c02885070a12 0x205c42c84fd0f96)))))) (q (q (q (q (q (w 0x179c443412b86ea 0x13a43b78be3111e 0x21f44e28bfd13a2 0x1ffc1f7816d059a) (w 0x6ac01a893303a2 0x13f43e58051043a 0x1a7c30480cd0916 0x1f9c4e088f10d6e)) (q (w 0x219c227874d1116 0x13f43e580510cea 0x44c0b789f280a3 0x1f9c4e088f10d6e) (w 0x144433844f0e9a 0x205c42c83f90256 0x13f43e5807906ea 0x1461ba881710b2))) (q (q (w 0x3942cd8afd0dc5 0x2164445844f00a2 0x4dc1bf40519092 0x5b645d8bb28257) (w 0x119c10ec41d1205 0x10ac04783cc86eb 0x119a1e6c3df0152 0x168437343d39766)) (q (w 0xecc22f43ef890a 0x10ae19c8ba287f3 0x13f62ed859d0bbd 0x141e3fc8a9b10f1) (w 0x13fc28285b51029 0xc9c10a86688a13 0xc9e1be8966842b 0x19a606e833712d9)))) (q (q (q (w 0x1b6a33ac0dd12a5 0xc07942f985f2 0x2cac3d5867d0c3a 0x19e2079c47f0806) (w 0x64c334461d883a 0x1ca620e84fc8cd3 0x13723a6c5ff0f55 0x16744fa476f83e2)) (q (w 0x69411347cb8b02 0xbbc178836706d6 0x140c36d47e780a2 0xc5416747ff8a0a) (w 0x169c5484817835a 0x10742d283e6905b 0xe5a424c5e50bc6 0xd6c553485986da))) (q (q (w 0xaac0d684c890cf 0xbdc2f144c98362 0x146426245a78b4e 0x191c2d486da90fb) (w 0x118c20183b68b53 0xf841db46db88c2 0x222e2f3880e910f 0x2c2447c031170d)) (q (w 0x162426040b181d6 0x27460758a789177 0x7324fac0251771 0x4e41c049fd8a4e) (w 0x14411341398276 0x89e02888d68277 0x2732370c0510dc1 0x1444d448d780a2))))) (q (q (q (q (w 0xd0602883409353 0x1ba24cac0511329 0x14419546e980a2 0x27360288a288657) (w 0x295246dc05111b5 0x1444a44a2980a2 0x29560288a6a9293 0xdda4ccc0511331)) (q (w 0x14450c437780a2 0x4602880109433 0x20c2473c05111cd 0x1444a1483180a2) (w 0x5e02880169287 0x2b1a00dc0510035 0x1443c94a6b80a2 0xcee028833a8f27))) (q (q (w 0x28d253cc05115b1 0x1444e14a3580a2 0xa5e02882969387 0x249a548c0511635) (w 0x144561492780a2 0x1c4602887109587 0x1ac23d7c0510f5d 0x1445e846b180a2)) (q (w 0x14602889d6958f 0x2482158c2b105f1 0x1ab217ccb2b015e 0x16542ee49d781ee) (w 0xd3e1a7864a95af 0x239a192c6110649 0x6c35648e795b6 0x2bf6155846a95b3)))) (q (q (q (w 0x16545274b1b9756 0x7843744a4f8382 0x89c4938392968f 0x2e1e493839a96a7) (w 0x83a48fc18d123d 0x249a5d1c711037a 0x2ef61ce839706ce 0xcb452a89271069)) (q (w 0x113c58d4835977a 0x2f4622580aa9637 0xb1a2ddc3190b75 0x19341d34beb8ae2) (w 0x4400b8ad897df 0x18dc115837e95b3 0xc543254bfd858e 0x2fac2db4c01861a))) (q (q (w 0x69c0d182d897d7 0x1fc04085289807 0x1d12294c1490bb6 0xa84106495d92ba) (w 0x301e05b8142980b 0x1b4a49ec0ff1279 0x4ea604c0d501b6 0x824605c28b052a)) (q (w 0x247c0c2875e981b 0x8c411580a0981f 0x16540e089d48463 0xdcc1b8813a93ab) (w 0x162c0e085289823 0x164c1a282d705a6 0x304e07286a08a53 0x129260ac0cf05f1))))))) (q (q (q (q (q (q (w 0x1e41ef4c17887e 0x306621a83b10782 0x2fc260dc4971515 0x25402c4bf1830a) (w 0x2f3e5e785da983b 0x4400d80170039 0x52414489a8983f 0x308622480810156)) (q (w 0x193a611c2410bb1 0x6cc163464f8b42 0xafc5bd41b3862a 0x309e1b3813a984b) (w 0x1cfa614c2b716f5 0x24c2615cb7b0b1a 0x14a40dc80870b16 0x164c169814905ae))) (q (q (w 0x1cfc360452981c2 0x30b60f48b9c9263 0x5a60b4804f02cd 0x5a25a9c11f16a5) (w 0x50a0b4cb53044e 0xe4c1498c2f96a6 0x103c14e80869863 0x89c61781410726)) (q (w 0x78409d4c2f96a6 0x2dc61138b710612 0x30ce0d18a9f0f69 0x164c19c8a311215) (w 0x28c60e982e69217 0x7043bf8927041d 0x18407d8112986b 0x7840f48202986f)))) (q (q (q (w 0x3f41eb83930226 0xa4c113420386da 0x309a530ca61073a 0x9640ef4c2786d6) (w 0x77e31e81de9873 0x1d2231ec3af1261 0xf5a498c88312a6 0x237432149539822)) (q (w 0x44a321c599174a 0x30ee06080cd12ba 0x196660886590275 0xdcc60889a9179d) (w 0x16242bd858d05ea 0x14642c888ba979f 0x7441034c3d8ba6 0x25446154c3f979a))) (q (q (w 0x31061b8894892a3 0x310e49e8a211782 0x1792622c0d50d59 0x212261cc9a51872) (w 0x17fc2fa864706be 0x100c2d38027045e 0xaac23182cb0592 0x257458b4c479656)) (q (w 0x8d411680a092bb 0x28411882c68143 0xd6c25686470306 0x212420b841f06be) (w 0x2cac15584870f56 0x2572050c62f138e 0xcaa118c0cd0182 0x64c5de89cd050e))))) (q (q (q (q (w 0x107e46e84d8846b 0x23724aec3b107bd 0x2dec45c82eb04de 0xdda46ec1e91856) (w 0x312615b89e70fce 0x2baa192c2370649 0x2bae2278af70916 0x28762cf831d1439)) (q (w 0x25aa625c01f0bf5 0x3ec41c4c4d837a 0x14fc26c4c4f81ee 0x314e14e872c98a3) (w 0x2bfa62ac0ef1141 0x2fc16b4c5782f2 0x2fe15d80d9023a 0xa2c06cc1e30419))) (q (q (w 0x316e598877298b3 0x2c5c16981bf189d 0x2c9e59388a098bb 0x11f424589410ea1) (w 0x250438489b89283 0x5bc4508aff136a 0x179c1ca892d0692 0x250619c844f053e)) (q (w 0xce406e81930a51 0xb9c0ef87aa8a53 0x259c4a385330a6a 0x14a43a841df8bca) (w 0x14a64a0847d0916 0x18402780a90e59 0x296c21a843f124e 0x317458b84a50572)))) (q (q (q (w 0x3040b786b505ae 0x22843508aff115a 0xce44dcc7b1089e 0x235429489411122) (w 0x14a644a886b1036 0x1d54525896b0275 0x82c10782631332 0x23560e080790eab)) (q (w 0x1ab24a0c0f70d79 0xb4a52dc06d00c2 0x135a62ec0dd0682 0x257c3aa4c5f972a) (w 0xefc1ef47558382 0x99c5ca8aef07d2 0x7ac49f83cb0946 0x6e409d426780ca))) (q (q (w 0x318616b82d30572 0x156c25143418682 0x318e0f5893f0796 0x22022f0c2590bc1) (w 0x2662417c52f105e 0x1841d74c6594ca 0x136c3aa8b4f00da 0xee42624c678382)) (q (w 0x6d44a74c698a36 0x275e07d89d698d7 0x2e52636c52f0945 0x13125cac20d0792) (w 0x70c1de820f0ac2 0xef4262407180e2 0x47441c4c6f8386 0x19dc3048bfc98e3)))))) (q (q (q (q (q (w 0x15dc2c184c698e7 0x250263ac1c3077a 0x26cc450494181f6 0xeaa4d9c4891302) (w 0x334575405580aa 0x27044a68bd498ef 0x6145fa494d8556 0x7de13181f697ab)) (q (w 0x50a63cc20f0416 0x5a20afcc3102be 0x5120b4c293071e 0x516149838f16a6) (w 0x124624884850c35 0x145a618c0c1162d 0x15344ee46c98d92 0x1224227859f1206))) (q (q (w 0x23c446386b7094a 0x122422784610d2e 0x249c1c588c48a9b 0x26044648912918b) (w 0xf4e1e984a49193 0x2f8a4c0c37305e9 0x23cc2524be3831a 0x5f44864c7b88c2)) (q (w 0x31f6223856c921b 0x17c2583cb070d2d 0x69410345f188fa 0xf0c5e34c7f8346) (w 0xf0463643c3878a 0x190c13782ea978f 0x20e2640c1e917b2 0x2c5c5fa80d51886)))) (q (q (q (w 0x2af2621c0fd030a 0x5642f2841b04be 0x1aac4da862b0e12 0x2c3c62b88a107fe) (w 0xd640bc8a39089e 0x1cb414e8a9282b3 0x11f42528435087e 0x313c07b80db02be)) (q (w 0x200a0afc1930f62 0x17b40388703164e 0x2572038c0e51036 0x11f424b845f1596) (w 0x1ac42c48c4c87ff 0xffa20dc5910bb6 0x23e41e086b711e2 0xc2c20d847d0952))) (q (q (w 0x310c3b981790082 0x146403c87b1089e 0x106e4358c770ea2 0xb2c36d802708c5) (w 0x2f02358c65511e2 0x2efa36dc93d0716 0x2c3e0c98b1717ea 0xfb424b80870289)) (q (w 0x2d4c491842f093e 0xa4c14e838b02d2 0x64c5fa833f1746 0x199438481de828b) (w 0x228435086ab136a 0x5143b980ef06c2 0x2c3c58b803d0182 0x1ec441b81f90326))))) (q (q (q (q (w 0x5a62f3889110d6 0x31e2389cbb70e25 0xe125dbc4c7096a 0x1c4a142c181050a) (w 0x121c33e471381de 0x118c23080031783 0x18ca62bc8f10d62 0x6dc23f81190c3e)) (q (w 0x3ac2fc8315061a 0xb2416584610006 0xaac32a88f10d62 0x220208cc44f129a) (w 0x74c41745f998da 0xed4635461f8bca 0x60008bc0905f 0xa123c0c7811141))) (q (q (w 0x16a2142c18111fe 0x6cc1e984b103b6 0x182445686b705c2 0x1a7c34b88f10cca) (w 0x10fc14245a98556 0x17942698c38850b 0x23fe45688c7138e 0x18e447f4bc1937e)) (q (w 0x6d433285f3137e 0x118c4a7869f0d2e 0x3ac0788353089e 0x16a423041b5964e) (w 0x2316462820c8b53 0x23fe0a580fd1875 0x253e3b980ef1005 0x566020831502b1)))) (q (q (q (w 0x1d4441b81850ee6 0x2cb43b94c3998ee 0xa7c530872d1122 0x64c4bb833f053a) (w 0x23c435a89c10ea2 0x113c45086a3115a 0x18a40ab4c3b8f62 0xd540abc11b0cde)) (q (w 0x17d43258621011a 0xc541868a390bf6 0x1dcc020835901da 0x5bc0c881850e5a) (w 0x31c63b8751106e 0x1264610408d819e 0xd2e1a5834e86ab 0x2c5c5ea84df177d))) (q (q (w 0x2c5c0c98750869f 0x2e1a310c0c1019a 0x298419e832d044e 0xef45db4629831a) (w 0x19325c3c1c300da 0x1bc409d8a2b049a 0x16742d688910a4e 0x20dc2eb89350bb2)) (q (w 0x2c5a378c5910f62 0x302c5b6408d811a 0x2c0a515c3331352 0x2db64b284a50876) (w 0x10fc448829f1795 0x23c435b84a7086a 0x65c4e0848b0e5a 0x8d441a875102de)))))))) (q (q (q (q (q (q (q (w 0x30ea5dbc7b1089e 0x4ea5dfc77301de 0xbd42c682bd18a2 0x1d425e5c5991822) (w 0x11f45764c2198ee 0xbdc117821498d7 0x14846138394845f 0x6044e74c6d853e)) (q (w 0x3dc07d8692939f 0x189c08d815a98f3 0x77c3d580050086 0xd84416853305ce) (w 0x2d72002c47f1512 0xe9a021c1ab0762 0x16a41f3411b8bfe 0x17d41d986830f56))) (q (q (w 0x20bc0da85f30bfe 0x3ac0788353089e 0x2f24424415b964e 0xe9e24c8c1a83bf) (w 0xf9e0d18b4f0f59 0x16a6077898b1511 0xe6c2b5826f14a9 0x12940b78435073a)) (q (w 0x6bc264462795da 0xe5c13289428993 0x199415884c88d07 0x1182158c69f0d2e) (w 0x46c158498b920e 0x182416482cb035e 0x59208dc2ab0d3e 0x5962a1842d0862)))) (q (q (q (w 0xac61cd816f094d 0x241e06689071381 0x228a3c0c3610f01 0x14f425148a3823a) (w 0x28ec09d4b5d8792 0x2f2e0f68bca9793 0x19662a2842d0cb1 0x15aa60dc4bb08c5)) (q (w 0x2b2c53c8c838a7a 0x1ec42d585ad0cb6 0x2b2c29e8564990b 0x125c2e78c878cb6) (w 0x60c35a8c168b9f 0x271c47c862d115a 0x2cac2278bb90be6 0x33c36f88a48c5b))) (q (q (w 0x31c0eb862c8dbf 0x3c4075862c982f 0x26dc60b86a08c5b 0x18b631682ab089e) (w 0x126436f865b082a 0x241c3a8847d092e 0x305e22781b10556 0x2eac59587ab0c59)) (q (w 0x4ea316cb2b019e 0x20c1f58a4d012a 0x48432d849f010a 0x50c0a4811f023a) (w 0x321459f40958f62 0x130426183b91742 0x293625a85910a32 0x1a8402380eb0235))))) (q (q (q (q (w 0x3344e0848b13de 0xc42e48148967f 0x2525d0c4c70982 0x256060862d082a) (w 0x1e0259fc44f167d 0x75c4db478181de 0x305c2ec41d781e2 0x236c1138891047e)) (q (w 0x25dc3d887810ee6 0x1d4419f8193072e 0x113c0d882ab120e 0x21660c68858920f) (w 0x11f447883f91605 0x12b42ec86b70d6a 0x10fc114823f1472 0x1cb41a48c2702ee))) (q (q (w 0x28d441883971122 0x1ec4227819312ee 0x1d4211fc8590ee6 0x8fc1fcc773138a) (w 0x304a11fc44f10b2 0x1d4437080cd0916 0x8fc19e833f184e 0x8fe40188810f62)) (q (w 0x1e4c1ca826f0ad5 0x10d421f889114f2 0x1ad416b84a70b16 0x228435088ad0182) (w 0x1e4e19c87b101de 0x25da609c2ab0f01 0x309a341c33f0d06 0x37416e4b6396c6)))) (q (q (q (w 0x89c62d4c178326 0x1ec41cb839d0686 0xee44924c5b8672 0x1dca642c5910982) (w 0x1d4462d8b31031a 0x1f9a644c7b1182e 0x2d8c1ce4c8b8e06 0x29443404b63872e)) (q (w 0x2d8c19e8a55184e 0x1bc59e4a51896a 0x7c415f8839167b 0x2d8e2cc82eb05de) (w 0x77a596cb2d0e59 0x2eac5dc83e107ca 0x6341fc41df819e 0x36c5d043e58326))) (q (q (w 0x2db21fcc591077a 0x1a5c47888c70d6e 0x44a5b6c44f08be 0x20e46278ba180c6) (w 0x37449c82f3191b 0x18c0f78c1c85e7 0x20e409d8c4f0796 0x24e417983f90572)) (q (w 0x12d419c87b115ae 0x307613184a285e7 0x28b4077817715fd 0x2b5c33a82b91006) (w 0x200c0728a66945b 0x22e2647cb31165e 0x2b5c33282a91462 0x228429787510d56)))))) (q (q (q (q (q (w 0x1dcc07785a91662 0xd2461382271006 0x1372518c7b1089e 0x7be09d83cb03de) (w 0x1d443b9848b191d 0xe360c9818d071a 0x18b435a84370949 0x304c45086a1115a)) (q (w 0x10de22782ab03ae 0x117c06788870c59 0x75c60988f10d62 0x10dc075844f0556) (w 0x19e221bcb2b167e 0x10ec562854f172e 0x1c14233843b894a 0x2cac21b86a30d6e))) (q (q (w 0x13c422782ab03ae 0xaac0eb8094886f 0x1d446098773089e 0x1aac0fe8b4a812b) (w 0xaac22788a1136e 0x13044fe84c683fb 0x1f3c3148bbe8c5b 0x241e3d88907110f)) (q (w 0x253a11fcb2b047e 0x29343148c3b176e 0x22043d8823f10ee 0x20d4401423f8582) (w 0x1ec427889070f9e 0x1a0a483c44f07ca 0x2cfc21b875108fa 0x294440185911656)))) (q (q (q (w 0x22441f2890710ee 0x1ec4440844f047e 0x21dc5288803110e 0x8fc44883e5120e) (w 0x8fe44087b1089e 0xd3c07288e302bd 0x231c35b843a82bf 0x23c4023834f915a)) (q (w 0x27044f786a10d2e 0x1dca21dc44f019a 0x113c1f2815f1826 0x1f3c16084b71006) (w 0x10ec3a8833f09e2 0x35460346839102 0xcfc587815f020a 0x1a0c23e848b0ea2))) (q (q (w 0x1f3c26f844f07ca 0x220416084b709e2 0x16640f488c4820b 0x1f3c03c810502bf) (w 0x224444087b109e2 0xd2404a41058bce 0x10dc23e81fd1052 0x7f62c8862c812b)) (q (w 0x2e0c060811b08c5 0x25407581fd0762 0x1dcc19f83f9189e 0x2cfc60981d70ea2) (w 0x113c1f282c10f9e 0x21dc25a85e71122 0x2204595823f020a 0x129204ac8030556))))) (q (q (q (q (w 0x1ad4384854f000a 0x26d42d486650c56 0x22843b986ab115a 0x5a41fc80e5189e) (w 0x179c448844f025e 0x10ea002c07903f2 0x1404a411b8916 0x113c1f288030556)) (q (w 0x22040828877096a 0x224408d8751067e 0x16595823f0bce 0x121c23f8b030d2d) (w 0x8a40608b6d08c6 0xd2461383b11706 0x1c0c46e8b6303fa 0x1d4419f83f9000a))) (q (q (w 0x41443b84b50236 0x8fc2f383e51122 0x22043d88b2b089e 0x200a002c86b0582) (w 0x2563d88a2918b6 0x1e4c401810d1535 0x1d4424583390446 0x1dcc0b787b1182e)) (q (w 0x4160cb872d031a 0x8fe25a85191909 0x122c22781050129 0x1ec460b823f0ea2) (w 0x2cc440140958672 0xe5421bcc27020b 0x1e414f877312ae 0x113c24580950c52)))) (q (q (q (w 0x1ec460b87510672 0x41c528409590d6 0x200c5188a9b14ce 0x113c25a8c89144e) (w 0x1ec460b87510916 0x1dcc61481048877 0x1f3c4dc862901ca 0x113c245843b14fa)) (q (w 0x1ec460b87510672 0x25604a889110d6 0x1dca082c07912ad 0xbce43582f3145a) (w 0x30421dcbaf0e59 0x2bfc350817d0a9f 0x20e2316c86b089e 0x72c15d868380c6))) (q (q (w 0x1e4e16982d70226 0x118434b88f1069d 0x3c43c980c10c0a 0xd3e435844f0c5a) (w 0x18b61de81cb098d 0x2cc43b98c4f069d 0x12d4316886b089e 0x299a1a7ca7d1102)) (q (w 0x1d441a788030e06 0x113c518839305e6 0x18b4513886b0672 0x224453e8881096a) (w 0x14c26e42f38bce 0x161c3c988390796 0x1d442ee80dd1272 0x21ac19c82f30916))))))) (q (q (q (q (q (q (w 0x29f444084b50c5a 0xe32179c5e71122 0x99c41c434f889e 0x1e4e06f80d7071b) (w 0x1e4c58b80e50a51 0xd3c17987cf11aa 0x16c404a85e710d6 0x24dc44087b11656)) (q (w 0x1a1a002c0050fd6 0x113c23083d31756 0x15dc2bd84d6812b 0x5bc1cc85d70aae) (w 0x177c25683490b3a 0x19e420e84170bca 0x11f4243847f0bb2 0x22841e08047012a))) (q (q (w 0x22b446388fb08ce 0x1b9437186ed11e2 0x1f0a179c44f0b36 0x1eba1a7c86109e6) (w 0x16ac53c83b916ce 0x12cc294c4c30982 0x164425a85191482 0x2cac1798799069e)) (q (w 0x14fc4b44557800a 0x1cd42798a550e8e 0x27023c9c33f0e6e 0x14641a747af9232) (w 0x8fc1a748878ace 0x16445a7423f92ee 0x1de4279879d118b 0x221a471c1a30352)))) (q (q (q (w 0x29e429f87930f5e 0x238c2ab832d14aa 0x317a2abc005089e 0x175c1cc85770af6) (w 0x12b41a4859d02de 0x107420b85e50bbe 0x121c23f8679082a 0xf04023809508fa)) (q (w 0x231c47d84671142 0x1b8c37688f1115a 0x1e4e227859b0dca 0x1f0a443ca571601) (w 0x1fda483c86909ea 0x25a6470894f9826 0x155c5958793120d 0x13d43a749b7800a))) (q (q (w 0x88426349b98e6e 0x258c37783b10c12 0xcfc4dc80cd0b36 0x164425a89b70616) (w 0x8860028557110e 0x155e39d89c50eb9 0x25a24dbc1e91639 0x2cac1ce89b705e6)) (q (w 0x14640e842f3853e 0x14fc1038bcd0ace 0xcf41968a5500a2 0xb0414f8c7f05e6) (w 0x25a60728c3085e7 0x5dc23e89731506 0x164438c8943087e 0x1d741a4829d050e))))) (q (q (q (q (w 0xe5c1ce88011012 0x2e724b9c629177a 0x249c1c489fd857a 0x64c2ab81e9041a) (w 0x113c4af862912e6 0x257c31487668713 0x257c5de894f00f2 0x42c46e455780f2)) (q (w 0x155c4708c130fee 0xbcc59587930aaf 0x832179c0050442 0x1e43c9c95f124e) (w 0xcf419688e180a2 0x88611082f3129f 0x290425985890a51 0x218a179c5190b22))) (q (q (w 0xbcc19f87490f5e 0x1f1c3cb84f510fe 0x271443145298f42 0x304c3fd82350e92) (w 0x1e8429486290ed6 0x886002844f0442 0x14a643484ef10c1 0x1eda4afc07912bd)) (q (w 0x27d24b9c7e109e6 0x179450d89f5883a 0x11c05788f1118e 0x23e457686b70d6a) (w 0x28b62278aff0952 0x11f41ca8349047e 0x88c3c6816f14f2 0x238c4b9859311ce)))) (q (q (q (w 0x1459588e305e6 0x13d43db423f8442 0x297435048e78fd2 0xe5c52880c1044e) (w 0xb7625a8a2705ba 0x2974518c0c11535 0x5bc0c68aff15da 0x2ee216ec44f05ba)) (q (w 0x940578047158a 0x118423388a1094a 0x22b446388fb1436 0x1b9437186ed11e2) (w 0x113c24582dd0b36 0x241c60b89b9110e 0x221c2c888e715b6 0x8840028b2b047e))) (q (q (w 0x29e429f8566847f 0x239c52a851905bb 0xcb419c877d12e6 0x8fe1108005047e) (w 0x286e2458b310fa5 0x1d6c39c87df136e 0xa7c227862912ee 0x11f4086890a949b)) (q (w 0xb5a086c16f145a 0x6fc15c86d301ae 0x24fc5cd820f06f2 0x18a44db810d00f2) (w 0x164c49683950692 0xa7c1108b2b149a 0x8fc14f8c7f047e 0x1f4c23e8adc821b)))))) (q (q (q (q (q (w 0x1c5c321894302ee 0xde62c8829d050e 0xe5439c8c271435 0x1d6c227837912ee) (w 0x12d462687df0c52 0x14410343798fe2 0x1dfc0e08c4d124e 0x28c4400490b896a)) (q (w 0x122c0b98b3115da 0x24b622787710e9e 0x2bb4283c0c10a0d 0x1d1c24581731662) (w 0x113c49684ef0ed2 0x305c294892d8b62 0x4341bc890b0c52 0x8fc4af8221000a))) (q (q (w 0x21fa086c23f129e 0x1e843cb84f505e6 0xa7c5648a2c847f 0x1dac496848b02e6) (w 0x1f1c31488d510c6 0x305c19c8749047e 0x2cac08687a10fc6 0x1b82086c221000a)) (q (w 0x2e0a110cc2701f2 0xfe40fe83b114f6 0x1d3c0fec0e50326 0x113c43487af1142) (w 0x1b9447882c10bce 0x8fe2cd86e3115a 0x1ebc45081fd0e6d 0x22b411f84f50f86)))) (q (q (q (w 0x166c37286e311e2 0x179c443844f0582 0xae40f786ae83fb 0x7be2ee89390b0e) (w 0x2bc065804702d9 0x118423388a1094a 0x1bb447888ad11f6 0x122c22786e50dc6)) (q (w 0x26e411fc59b02db 0x18b4513886903de 0x179c4438591096a 0x3945d0868883df) (w 0x22840c980dd1272 0x1b8c0b688ad0e6e 0x7ba1bcc7c30b36 0x18b41bc8adb09ea))) (q (q (w 0x164425a81fd11ce 0x21fa0f7c5e7110e 0x2fe20fec7c709ea 0x7bc19e83390b96) (w 0x221c2c881fd096a 0x4342f380051656 0xde61de8b7883df 0x3dc4048c130ee1)) (q (w 0xfe606a8b1701f2 0x2fd407289791141 0xfe60c983f90d5e 0x21a41fc87af0e9d) (w 0x30c462343f9889e 0x228404a80e501d6 0x22b446388fb08ce 0x1b8c376860911e2))))) (q (q (q (q (w 0x166c23586ef0dca 0x20222e5c44f0556 0x1d1c0c985cb02be 0xfe427788610236) (w 0x1aba0afc4df00f2 0x247a1fcc6db0442 0x2a8460985cb0f5e 0x113c434837907f2)) (q (w 0x51607d814487f3 0x172c3b38c2f1812 0x2c2496cc130326 0x118435882c9026a) (w 0x23c4155844f019a 0x1d1448f85ca8163 0x1bb4304892d0162 0x166c23586ef0dca))) (q (q (w 0x12dc22782ab1826 0x3945bf8afe826b 0xf7c02c8177097e 0x151421885810e32) (w 0xa74143875d15de 0x24fc0a284a309ba 0x179c5b983cb03d6 0x12fe03c84b50b22)) (q (w 0x11f42e488f11361 0x2dc45081430d46 0x113c06a8b1701ca 0x12fc35e40b78b22) (w 0x2e9225fc59106f2 0x2dc25f86db0756 0x16441bc84b5089e 0x88436944bf8326)))) (q (q (q (w 0x7238cc7f70db6 0x12fc39d86db0442 0xde409a87190236 0x12d4626859100f2) (w 0x164425a8c4d07f2 0x4d62f385b102be 0x128c3ad852f0b51 0x1b641e581eb028a)) (q (w 0x113c0c984bf016e 0xde43ef84b500f2 0x25a457640b78b22 0xa7438b817d15fe) (w 0x122c227818d1746 0x39446e415f8fbe 0x1d6c5988b2f0fa6 0x2dc39c848b02be))) (q (q (w 0x4d43f887df00f2 0x1a3a05bc5e7089e 0x99c06b86af09de 0x1e4a09ac83d05ae) (w 0x255c09a82b900a2 0x2dc2c9890b00f2 0x4342f380051656 0x2c5a05bc1ef12be)) (q (w 0x23b209ac0d501f2 0x1c9c456843f02ee 0x3f414e88a10ed6 0x70c5fa820f01ca) (w 0x1fec36d81350d82 0x46c3a481930b96 0x1e44378c350fc6 0x2cac43f882710c6)))))))))) (q (q (q (q (w 0x14458e411b92be 0x2dc19e838f065a 0x179c00281ef0236 0x1adc2524005821a) (w 0x21c41798884816f 0x4363d384f309ea 0x25d40f485a90ff9 0x18a43b680790a02)) (q (w 0x304c1c4411b8f4e 0x21c448587e50aae 0x1db408d888509de 0x4343e480790c52) (w 0x222443d87a7089e 0x12fc3a5410d800a 0x15d43f289c10556 0x21c4382890b11e2))) (q (q (w 0x13d42778aa50f92 0x4342f3888510ca 0x140c28287a7089e 0x436002888910f6) (w 0x221428c85e705b9 0x1f2427984f510e2 0xcf41968a5511c2 0x222443d87a7021a)) (q (w 0xbcc43b4005800a 0x1ec427584e71122 0x129c6368634821b 0x23c407786b71006) (w 0x1dcc22789c11876 0xe740b787b10c52 0xa7c4bb87510916 0x1fac4ab84368237)))) (w 0x46c24587b1089e 0xa7c4bb83950ea2 0x18a43b9807910d6 0x11b8f62)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17614299425298978950484433854215503879),(2,9334921752106047807552),(3,28317776298909169624835092882556359134184931999748),(4,1805979735667294212),(6,100066162565253),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,515044718053547161499015979150),(21,103366240837765),(27,125359158239381),(32,436884902009806879),(33,1099005318039904293),(40,1040433780048076967),(42,74356280534697629862477956),(47,7674638256169192398983),(52,792726454156796037),(53,7674638256169058181253),(56,636370398280169314481076887637),(70,1884617163289142292183836057717133461097209877),(74,479174404017772996039425965158122784202758),(77,113260906021007),(79,1441187618913255455),(80,1375120204160838341932346339936502684820947310191001641632858938507272),(81,53199193175658590463164552),(88,583993833892840464272870324305195291615238),(91,228704928890960),(95,6936791010669057196179),(104,19949194611137382822494212),(108,792729753027149959),(112,846776247090651269),(121,144296340892049234050952912657769606340614),(129,869295344739147911),(130,106115020202153),(134,77380587377135654443737129),(140,38091501592240599280787141565140540733572335697926),(141,5192923329039607952713101681025109),(146,9224371956933029240979),(149,96716463925149483609071637),(153,262463237744553761983627837444),(154,824251651280052371),(156,11806335077677747380245),(157,102266259734690),(162,42706581381255021188881799702733979783),(170,152464114477142015958780054190553332850734),(171,53340993193225926732863732435355058190),(172,2150175604651971249095767331430422),(173,1182076985717013314641638093337423558260097044),(178,591805161882311353947127013526),(180,23478191405625961400568017050955932254064949764151),(182,113945022071366834780127261),(204,544968543817842724),(205,1540278906819698695),(206,12544348973408069525524),(207,1540298698364952655),(208,8188272750),(217,11363649248705133297709),(218,16783268226890441443448524921289113620),(219,10773348923201055662084),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(235,3210102794234831904775),(239,79327935060480425054902456136682021246383909473763334),(249,819750800968704134),(250,1035923583082487942),(251,1035927981732978822),(253,1072075721353374567144484126761),(254,1080990365681393766),(256,2535576054278599099717986134999084),(257,58337607596429223751049364),(265,4612235510912603389981),(266,307041168638452088749129302044),(270,210015110160455),(273,9003038032051945513128),(274,207262103035942),(275,869299742987010207),(279,307041168638461097597651427356),(280,51082650334332492525584405),(282,9445602261084029599901),(287,36573769616030567598931997),(290,1085498366040055973),(296,1720545485649223727),(297,214020291209609472131673714381322180278170208276889604),(298,25635987503),(299,1396146124410445839),(301,544971292731113504),(304,128452426897000134244352014),(319,9076870067982288863382),(322,508960088569397265),(331,58337681405932862709162129),(343,51177427936563469212387987541813526534),(344,871587166030662042940785524816),(345,1396163716931960851),(346,262462330902642123870004674578),(361,103366241058964),(373,104465886920854),(377,77380587593330981445533858),(380,1992383480595245744132),(381,1139542110049312935),(384,100616455315519),(402,269902967459890680502558244892),(403,1720410795877490721),(405,869298643609600157),(413,9445602259984048185489),(416,73751153501566317282697364),(417,1153060604975915181),(421,14905446628856175190060),(423,125355600846944),(426,5131957236223072967631589717713032),(442,14094852772111974023247),(443,609140250887777570182977994900),(444,1099005318040723589),(454,72544072599553437867212920),(463,80273342496835),(467,9335047910077265846336),(468,887298196832829572),(469,896305396087570564),(470,14631461010),(471,124804368744580),(475,30225949706249592599789572),(479,125358017388676),(481,2150190460839210870385628521054212),(483,1468229558850871302),(486,569515289445811285570845024392),(489,7140255030003477060620525169688582),(491,104465886920863),(493,462826060919042155833056520739263953412178),(498,58336611188482879458525237),(499,9335151505515360837744),(501,923326993851793540),(503,563016479982395452),(504,932334193106534532),(506,1107989974220185766),(507,986377388634980484),(509,119860593524899),(511,56497321867242547863733852585094455378),(516,1153060606586691772),(525,344405802962487681988867748593159241211957),(527,74357793383910846921818278),(528,9445818439365111021737),(530,9445818463007295275182),(531,7342659913237203697806),(533,1139514621720789020),(541,720658413684457488),(544,277330608654923736974124138512),(550,1720563081526566934),(557,1103494072113733764),(565,13909236889828251287559),(568,15495814511654205014042),(569,74357940935342691024781490),(571,14966964379),(577,1585320401255530525),(584,2535563671855448907461402672087084),(586,945892588104166460805685567520),(590,63475357754257671850197139),(592,1826974),(593,130857387475110),(597,12986944727638283100177),(601,9445872508951535780027),(610,129757741613220),(612,51509734935509093791522631834990166022),(621,125906229469331),(623,1040456870329131143),(638,115461750924706449433526382),(643,68915892976466023831486485),(644,1711473419906539573),(645,14131746239366994255894),(646,11806353092076256960529),(651,13429734148748914294828),(660,131956697145440),(661,1135039063399170220),(662,1135037413527748780),(667,210014909030479),(669,13503521126143398363182),(674,131957436039342),(675,131407076245678),(678,4612194978517433884692),(679,720658411804598288),(680,279803768539737910165746728992),(698,1878068121400131634),(723,25636085819),(724,495443793269940255),(727,138555311210682),(730,14020088513050138124341),(732,1711436585126035516),(733,14020088505352482988085),(743,5192923330250304853442183889657976),(745,9445872513900143747292),(748,1153060608667254972),(750,1098984424098644125),(752,1720442132025958439),(759,1751936540138848260),(760,1878122546353291284),(761,1769950938648330244),(762,1787965337157812228),(763,4612100396326377136148),(764,891803993738436710),(765,1823994134176776196),(766,3318039),(767,1842008532686258180),(768,1099010815599329485),(769,68727597662268),(770,414379000178720788),(771,66526963793952),(772,3547445),(773,4612122915425703477313),(775,3547409),(776,1751958533056086060),(777,1769972931565568044),(780,51509329287318229683920250671667920900),(781,262470492037476332793191841836),(782,274854729019115365490154291206),(783,14093852960349240148007),(784,58336906471508692015947797),(786,3318043),(787,3925279646126840619207371322141000748365398036),(788,9445872482559229968543),(789,3547423),(790,1099004218327867525),(792,3318049),(795,51177306242105847302383458256748167174),(797,252559716987521837668862312452),(798,59848580340443732211957862),(799,2810153),(800,3547433),(801,8855477612800871088297),(802,125906229543045),(803,1783483730447679532),(804,14942340130748496445506),(805,1819512527466643500),(806,1842030525603495980),(807,15385147558010829815834),(808,3187015),(810,3416373),(811,11400650838089163833364),(812,39881687822581397934357584650968473750),(813,119860593524856),(814,3383607),(816,3137847),(818,3547447),(819,208915598762076),(820,8412706195644597207197),(822,102770058298488782395449373),(825,2629753),(826,139100503318685),(827,3547457),(828,262474119257666047147430658054),(829,73752887527039391577047172),(830,262473514794756239832709087236),(831,33853944789819434383802372),(832,1071983720276615343),(833,80273543823480),(834,80273342496875),(836,756685010740740136),(837,2271904730338006202848682145497134),(838,14610298737421724516418),(839,1026900988382969956),(840,80273342496852),(841,864771401797632064),(842,72539681652918763341316112),(844,2793793),(845,940937193163791765516623454290),(846,37782695435645196773670965),(848,414379000178327572),(850,936835043887792261),(852,11806208974137992675345),(854,1134987379439861884),(855,1080944183911415920),(856,69288037731723697135179020372218626054),(857,80273342496854),(860,2891897),(861,15385147554160458506269),(862,819735405523927094),(864,1035908187637710950),(868,277331515939669825596911108140),(870,56494461720635688689786308427396980797),(871,3800421130839018364969),(872,3006791),(873,80273342496864),(875,3481969),(876,810728206269186100),(877,1157531219388604551),(878,657604719426961424),(879,30528771529030001079238661),(880,1040435979809554582),(883,563017031751532604),(884,869298644079460514),(888,23386847553297266497940222446833837899619116613663),(889,864791743903596608),(891,1531332181376016466),(892,887309742778802308),(896,3137877),(897,100615448461432),(904,7121289985950399873183),(905,3210116310531607773215),(910,1040455772025577638),(916,945862663575195233759447867463),(921,990898033041580186),(927,1040455772025577641),(934,2150175606465360032561454028734468),(938,1139536611954204808),(944,711649014467035166),(951,9076838540037124972679),(955,114362363740231),(957,135802303979668),(959,1031430430090764457),(960,391859900516810783),(961,14021056788617746849869),(963,9076667379610442653865),(964,11363649245956354228265),(965,562997785868541983),(966,77380587534779238151790760),(967,495449289687171103),(969,869296994006646920),(971,126459139006505),(973,1035953268285448208),(975,9334921796642577686697),(977,1139511323186765957),(978,1585329197751181329),(980,1031423831812767891),(981,123314344747336099095494722),(983,4464548961736313970717),(985,594282856124500891624589729940),(990,9002835366219214913669),(997,1720513058647195798),(1004,815248301188522150),(1011,9076667379610442629270),(1016,1080989266975072308),(1023,227056332455986),(1028,1080989267109290038),(1035,11363487112520941248532),(1039,1135039062794535033),(1041,131956697145428),(1043,131956831363173),(1044,391859900986613782),(1045,824257697989820468),(1046,25636069407),(1047,30528513261087326856183813),(1048,77378373745326065200660625),(1050,77380587377132908953485472),(1052,80273342496888),(1054,1098981675319574661),(1060,123324527390587836625862718),(1068,1153027620096893087),(1075,25636069431),(1081,119989023840511190087385094),(1086,1139543212245418148),(1091,131956697530489),(1093,1157564208629153856),(1095,98967322140813),(1099,1540287703248683087),(1100,1080990366620917814),(1101,1107989974220185750),(1102,25636610110),(1103,210015109963807),(1104,188022327517206),(1105,52292129844540398049067155),(1106,11363649242107861958661),(1107,25636266046),(1108,108313439240333),(1109,131407076188334),(1110,3383639),(1111,3416445),(1112,1589839396126556220),(1113,4612235516962065317968),(1114,563009333559468064),(1115,4612235513113774497824),(1116,130857387319462),(1117,1130537662728151236),(1118,1720545486119034902),(1119,188570405363734),(1120,188022327238678),(1121,1396149973036736534),(1122,1139543212245663908),(1123,3383679),(1124,563000535318757431),(1125,563003283896442909),(1126,83021986971678),(1127,47834460512287),(1128,8744567407048492089396),(1129,1067421288924741716),(1130,1139536611954204834),(1131,9445602257235269116061),(1132,3137657),(1133,77380144655277888233537695),(1134,1080990916444233878),(1135,945823066384076886364528320556),(1136,1040437629278322857),(1137,1139543208151507065),(1138,549499634189041696),(1139,1080962877890699316),(1140,27716960318),(1141,3121461),(1143,27716960366),(1144,3416405),(1145,2892117),(1146,1139543212245663940),(1147,544971293200875552),(1148,3579082729299630407712),(1149,3514721),(1150,3579082717203660242976),(1151,55314222924527055965429781),(1152,19647332235247982129479712),(1153,25636610158),(1154,3449173),(1155,131952670613600),(1156,1711436585126027349),(1158,29319661241973535297216529),(1159,135802303979684),(1160,210014908719159),(1161,210015110045751),(1162,3407993),(1163,1153060607526084765),(1164,2793593),(1165,125352446582880),(1166,495431697299800096),(1167,106113676853276),(1168,19949268407121976427069444),(1169,7010478906672380297358),(1170,77380587606845629356540060),(1171,869296994543542434),(1172,1860034478551121942),(1173,544965795038658580),(1175,8191070527389791600782),(1176,69519986951405059978346524),(1177,1387138925356941332),(1178,9445872508951536042172),(1179,139104663568436),(1180,1098981675319402643),(1181,3449175),(1182,104465886945415),(1183,127005405552775),(1184,819742553490358326),(1185,633901773675207329297907171490),(1186,81919253839900),(1187,210014305050686),(1188,105015844151461),(1189,9445872508949925167261),(1190,29319587441478195374104605),(1192,8523220013705227059332),(1193,824253300950188191),(1194,855784546259771542),(1195,869294245496037512),(1196,3514709),(1197,1085473624411111560),(1198,114362497957957),(1199,1384611),(1200,3449209),(1201,544983389372448788),(1202,25636331582),(1203,25636094003),(1205,1139536614974136484),(1206,564567155771003225575670390932),(1207,14094699615087745073172),(1208,1720563079982858262),(1209,1026919682362253364),(1210,1085473624411127944),(1211,1153060605781213341),(1212,2809977),(1213,1391681012522254396),(1214,1441187618913443872),(1215,1711436584387518493),(1216,74355690216367624021074070),(1217,208915598770236),(1218,1396151622304153638),(1219,869298093920936096),(1220,227054990278726),(1221,27808430166953311500271636),(1222,1441205211434975263),(1223,549473243091058726),(1224,262468981064678267941168398340),(1225,9003042535651304448173),(1226,76171329727819428086251716),(1227,9298240007366002417800),(1228,1139514621721690274),(1229,1878069772278267964),(1230,1387141674270367780),(1231,9297978755151536250903),(1232,14020088513049064480837),(1233,9335151505515361181892),(1234,1396149973036736550),(1235,62871706505693199774892168),(1236,1139514621251829917),(1237,549492487027671072),(1238,75566866777478066511241399),(1239,4612122918174146879519),(1240,841872979896949730667626405970),(1241,4612122915425703395350),(1242,3514711),(1245,68725181423645),(1246,208915598770268),(1247,1396151622304178214),(1248,12544222866021097578525),(1249,77380144655275139454468253),(1250,3579051201351513268253),(1251,188022327517254),(1252,3579078224600491098132),(1253,4612235510914415558688),(1254,77378373722804218773110941),(1255,1585329197751476241),(1256,1396163717401862163),(1257,1531305793096949828),(1258,1031427681043259561),(1259,1134994527406293116),(1260,562996686222671901),(1261,1026940575633997924),(1262,37783433354950489835978772),(1263,114860497212369227316109332),(1264,711616575517941783),(1265,1711436584052219964),(1266,15385147560759206117436),(1267,1098977826827509908),(1268,227053513662486),(1269,563003283292282909),(1270,1531332180906229780),(1271,3579060210201176481821),(1272,12544222866021097381908),(1273,1585320400852877341),(1274,274853518949503037197898629126),(1275,846825343151766333608108015703),(1276,226505905635360),(1277,1396146124611698710),(1278,1040435980078080166),(1279,8523260544995784310824),(1280,1387176309222187028),(1281,4888575759802495228653007577161862),(1282,87970863448087),(1283,37783433305410892256747537),(1284,66499000599473590939918484),(1285,11437274089915827929119),(1286,33551491928950896100589612),(1287,1099004218328064164),(1288,210014908719135),(1289,1585335794821406752),(1290,37783433282889047305846804),(1291,113260906135695),(1292,77378373754332164943773841),(1294,4612068869480053448724),(1295,62870636662092569238446216),(1296,100616656683143),(1297,105565935476894),(1298,869298093987987519),(1299,1139536614974202029),(1300,77380144655275140729553056),(1301,5192923329041194458282832027730077),(1303,14020088499304699273269),(1305,563003285909782560),(1306,9335137974922383736992),(1307,1040435979809603759),(1308,436899197338763296),(1309,75564874335441879278280861),(1310,210562315886614),(1311,1108012517093662791),(1312,9445872513900143747260),(1313,37363426875251296802568313486484655337975377346564),(1314,15435874387),(1315,562997787881824287),(1316,5213094309532466471032427897823368),(1317,124807187701924),(1319,1031432078955454612),(1321,1067447680156934276),(1322,1139516821281816738),(1323,131956697145385),(1324,9076838516396282527879),(1325,1135000024628928636),(1327,7121289989798958989471),(1328,77378373745318368619266207),(1329,1108016912255041711),(1330,1107986125795221654),(1331,1040435979809628310),(1332,9445602261084432236694),(1333,42540427923887284501313768215067197602),(1334,14094420484831191187527),(1335,12544348966810663952413),(1336,126451891183657),(1337,227057540276255),(1338,188026622500949),(1339,125355601207437),(1340,1085473625552068770),(1342,15301746729),(1343,1531277205727518788),(1344,1585320401255964704),(1345,3579082728198776291348),(1346,1026918033095172228),(1347,887303695062114436),(1348,210014103330847),(1349,981897982156210240),(1350,1098981675453816980),(1351,11437229051169969717255),(1352,77378373745324965554774164),(1353,62870636590033325060661368),(1354,229256563884124),(1355,1711436585461653596),(1356,869298644079050780),(1357,1139516820879220884),(1358,3791296842547965798877896812522907600360095748),(1359,1139516820879220900),(1360,9482446177196128600118),(1361,77380587498732848476881044),(1362,3129451),(1363,25636094011),(1364,25636118587),(1365,1085476375001964680),(1366,14094897806459651350560),(1367,108312969494662),(1368,15053047628335000698926),(1369,14905446628855839596585),(1370,9076883578784056795311),(1371,119860593524822),(1372,61964717119179488180207756),(1373,119860593524832),(1374,7748142939086975578280643652861996),(1375,1531274456948449348),(1376,1139532215585316984),(1377,626471413061253001856599474333),(1379,8781690619463803961513),(1381,132505782591608),(1382,126451891085353),(1383,9261364528668149719208),(1384,15385147574503101579341),(1385,563003283762044957),(1386,563003285909766176),(1387,1031430429688086685),(1388,1135026966690889852),(1389,134153036538019),(1391,9445602263833278390417),(1392,9297978721614351212598),(1393,9445602259978812637200),(1394,1098984424098521116),(1395,74357461319984127709347974),(1396,462799306899207946952516221462738133770261),(1397,3579060210200840740884),(1398,3579082728200118468628),(1400,7674638256168252850309),(1401,12618334142725221965909),(1402,3088737),(1403,1585320400853147677),(1404,28723494974),(1405,1040432131183132807),(1406,13909236889828251312135),(1407,3579082729299630096406),(1410,53199193144132843315724369),(1411,187472571703318),(1412,23019241534),(1413,1585320400517603359),(1414,1099008066954502308),(1415,7121204407110642745464),(1416,74357424264358147300638888),(1417,210014909112399),(1418,68727597809726),(1419,92919471194260),(1420,544986138151632964),(1421,1012748896604056054748563283989),(1423,1387141674270367764),(1424,1396151622304153622),(1425,711654512695975969),(1426,9002898420463094104198),(1427,391859901187940374),(1428,1535760461839351828),(1429,67),(1430,12987156412216147451935),(1431,29319845718422569682706454),(1432,29319845718422571293335581),(1433,3375225),(1434,1108016365720846543),(1435,1031427680908943508),(1436,3539065),(1437,11363577188362316300317),(1438,87971467542661),(1440,4612231000717047078932),(1441,227054990303302),(1442,92919739514929),(1443,58337644489923968843964578),(1444,15385134050509878386741),(1446,11806353092075787255839),(1448,22951944259),(1449,3914970570949589667402261145559195),(1450,11363757329598631878676),(1451,68727597441079),(1452,215421516141055859897210675204),(1453,544971293066657824),(1454,132506654990502),(1455,1441187618913443888),(1456,1396151622304178198),(1457,69822476669739547745239160),(1458,62871706577752443885592712),(1460,1099008066954502340),(1461,129757741613093),(1462,18777495616068099907162435118158037036),(1463,680116117272256567),(1464,340314438359882919903246314669556295221398),(1466,1107986124788383891),(1467,1040432130579267720),(1469,1040432131183288470),(1470,1108010315185176726),(1472,1031424932129833108),(1473,108312633983124),(1474,17613609726801645310645872814238875652),(1475,9003042532351829655685),(1476,1031424932129874068),(1477,92919873962117),(1478,767606847874518221259964399634),(1479,119860593524820),(1480,99515802632276),(1481,86321663098964),(1482,72544367760985910320349320),(1483,25636487259),(1484,1540287703248707663),(1485,1085494515534733448),(1486,1040435979809603750),(1487,262470492037476332793527459884),(1488,87970997764231),(1489,567034875600269069930292568200),(1490,1040457421293019305),(1491,563010433071095840),(1492,711647912471830561),(1493,15089819494550180372486),(1494,14020088513049064284205),(1495,87970997764241),(1496,15385147558008279416877),(1497,1468229559052197894),(1498,14094852751219776479254),(1499,348491185207557383956964652129929629704245),(1500,30830486412040401280090116),(1501,193520556679200),(1502,77378373745326065670439072),(1504,562197983701470857864068657603060502429702),(1505,86321663099000),(1506,1035953270835585078),(1507,127004733988935),(1508,5071072874953927396989990335668381),(1509,596756921153932592817575813270),(1511,2821379143184480994498338360671455288979800212),(1512,8892123365033083240584),(1513,19949194611138482535448580),(1514,761195758737342597),(1515,1540278906819895315),(1516,1071983720276615337),(1517,25637150845),(1518,262474118076930293647676858374),(1519,1819512527936544812),(1520,135802303979653),(1521,1153027619761291423),(1522,15385147574503235821645),(1523,1108020211259728022),(1524,11437445230550093045801),(1525,114859316620739711664037924),(1526,74357424264358147099312296),(1527,32040297805993102333558828),(1528,815244451958202518),(1529,2251609936497483573855380341899308),(1530,761196308493156485),(1531,12618969110134936494111),(1532,73753182891143742128226472),(1533,119989097627488584571437060),(1534,3568538476257635046128936893837132156448686086),(1535,11437445232199360487465),(1536,14905446628856040955950),(1537,134152566628500),(1538,1085460430070096008),(1541,1085469776657326242),(1542,72844643581776435227148424),(1543,725165855964643356),(1544,860288145685758111),(1545,391859900516835359),(1546,25691666153878105062809606),(1548,92914168946757),(1549,12544240880419606929428),(1550,1071983718196191407),(1551,981897982155915292),(1552,47152534620445226421461045),(1553,9445872506202152607909),(1554,1040432130579153043),(1555,869299743725289634),(1556,1040432131384615062),(1557,1040440377856041110),(1558,1040435979809603753),(1559,32071438917219038555359323304420868228),(1561,869295345544487036),(1562,8449478080004202184840),(1563,761196308627357831),(1564,3265765083837460709519357217513494),(1565,42540427792642968513230063465847496726),(1566,9445872508951536042180),(1567,8412526042313049579686),(1568,860288146021327007),(1569,824251651212943480),(1570,9297866160213721120892),(1572,74357940741665912989597844),(1573,1824030971037630470),(1574,1139536614974136489),(1575,87421308928120),(1576,9076883578784056729766),(1577,869292046203944976),(1578,1540278907021221919),(1579,38091568498561244912161653757231522440353801207814),(1580,1085463728806232199),(1582,815247201072857245),(1584,73751411787511295856885908),(1585,1157557610888896647),(1586,76473634739990507434557590),(1587,9335151512112632078505),(1588,132506520756388),(1589,8153897776478224121876),(1591,129757741392005),(1592,5866771765802279403640),(1593,589385676195812714953657517110199597547526),(1594,135805055344773),(1595,3579060210200840937501),(1596,864778549764063296),(1597,3579082728200118861844),(1598,1153054011597365424),(1599,11812544675),(1600,8855477612800871047318),(1601,9445818460257040064688),(1603,77380144848956315468923000),(1605,74356059173768746018832504),(1606,5903674257301467857016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2651418,get4 s2651418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2651418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a43b98c130fd5 0x2edc435415f8f62 0x23543f5815f1006 0x46c44884e310ee) (w 0x1ec4002810d0f9e 0x143c23e8ac2821b 0x27042a984a50ea2 0x22b447886d70d6a)) (q (w 0x46e3d886a30d4e 0x3940b4890d0ea1 0x1cb421f811b08d2 0x9d414e82870526) (w 0x113c2d487731746 0x179c44887b11112 0x2cb208dc59110d6 0x310c1c98773053a))) (q (q (w 0x27044a387510692 0x26d447886b50e12 0x21ac1f286a3115a 0x314c5d1415f889e) (w 0x2714576877302fa 0x188458787510916 0x1b6c0af846901ca 0x23543f5811b1006)) (q (w 0x138c3e7887700f2 0x2244435853109d6 0x113c3d8810d0bce 0xbcc3e2410d800a) (w 0x1da208dc7790f9a 0x101c2b6415f85e6 0x164428c8935124a 0x2bb428387e082d3)))) (q (q (q (w 0x218424589c51662 0x5bc0af81690e8e 0x113c14f8977073a 0x21a20afc6290b62) (w 0x200411a874f138a 0x1dc446a87e91826 0x18a4227815f10ea 0x30ba08dc11b12be)) (q (w 0x2e1c14986af01aa 0x1d3c48f8ba3028a 0xb7c60987af0ee2 0x179c43487ad089e) (w 0x31d407141458b22 0x2dc41778b530252 0x249c14985ad057a 0x80c07e836d1746))) (q (q (w 0x38e46a8079031a 0x10543d5808b1485 0x2a042548bbb02a6 0x4431588f10d6a) (w 0x1aac35188ad02ee 0x22843958115024e 0x39403d89270286 0xec10785c90a4a)) (q (w 0x70c6378bf501b6 0x4d4357801f077a 0x1dc44e2874f0326 0x51455086db01c6) (w 0x21a403c88d50fd2 0x22143e687ad10ea 0x13a4272811b0bce 0x16c4227810d09da))))) (q (q (q (q (w 0x29a201dc0051656 0xac2045c18d01fa 0x23c413784350d6e 0x122c4e085670ada) (w 0x21dc53c886b0a32 0x113c27584e71122 0x30ec43540e38f62 0x1e4c0f0880301de)) (q (w 0x1f3c31480790ee6 0xcb400287b101c6 0xcfc3a887b114aa 0x38e01d83390fd6) (w 0x1cb425280751609 0x2bb4478817d0d6e 0x271424589c10ee6 0x38c1c7839110d6))) (q (q (w 0x1d443f58a55019a 0xce419f844f0f62 0x9b42b340e38076 0x295428c810d8f26) (w 0x1cd43a3892700f2 0xcfc19687370e9e 0x27044798626822b 0x46e066844f0916)) (q (w 0x9b42b3851910c1 0x46c3e180790f26 0x304c44c411b94f2 0x18a43c9877103c2) (w 0x295408d87cd00f2 0x257c3bc411b865a 0x132c08a811b0253 0x139427484ed0076)))) (q (q (q (w 0x43208ac00501c6 0x234403c8a55124e 0x4543be87b70fd2 0xec19c832d0b62) (w 0x38c27284e909da 0x1ebc434410d800a 0x4342f3874f0fd2 0xcfc19c80e309d2)) (q (w 0x16002844f0076 0x290423e85891361 0xee2c88519126a 0x2242071c41f09b9) (w 0x7b45e4410d94fa 0x2a4a08ac59905ea 0x474040865b088a 0x46e0a181490242))) (q (q (w 0x1eb20a2c79f184d 0x54e27a81f911c6 0x57e49584bb12c5 0x30f20f7c1e1187d) (w 0x166c1d886e50be2 0x21ba101c44f12c6 0x2952110c87509d2 0x29e2133c5670a7e)) (q (w 0x14f454542b18966 0x102452085670b56 0x2fe426082410472 0x164428c84b50986) (w 0x13b440888191026 0xb760fc84f309ea 0x183402dc05b0141 0x23ec2f985f5012a)))))) (q (q (q (q (q (w 0x183c47888ad118e 0x1bb457e8b1b0c12 0x166c37786e50dc6 0x33406780c7101e) (w 0xb7440a8807089e 0x1440d87d51826 0x1394196c15f0143 0x1b94478803b1022)) (q (w 0x206c3ea844f0b36 0x16c1e9403b800a 0x17cc2fa86870c1a 0x33c0638b1b0462) (w 0x18242278afd1826 0x231c45686ef0c1e 0x166c37688fb0dc6 0x258c021892a80b7))) (q (q (w 0x2c463c805b0087 0x1bb457e83790c12 0x204c2c886ef0dca 0x13bc27488110b36) (w 0x304c3af803b1032 0x1f5440a8807089e 0x1440d82dd0f76 0x2bfc23e81468077)) (q (w 0x203c4e281770e7a 0x2dec5ce80e5060a 0xaf401880350ebe 0x302c38d81d112a6) (w 0x2ddc1068c05052a 0x12dc272881303d2 0x1e43ea8785089e 0x110c1d340359032)))) (q (q (q (w 0x24d4605856d02d2 0xd440884b30a32 0x1fbc3dd87851032 0x1440d82dd0076) (w 0x2e945ca8bd882d3 0x13a4408881303d2 0x1fbc0b4854909de 0xb743dd80790076)) (q (w 0x1f5201dc0051036 0x1440d84e5065a 0xbfc17e8b9c82d3 0x1fbc4ff820d1816) (w 0x1eec3c2807902d2 0x13bc40c803b05ba 0x1440d84e51026 0x1eac37b8c3c82d3))) (q (q (w 0xe9c47888ad1732 0x1b8c0508b1b1456 0x166c101873d0dca 0x201c227880f0f5e) (w 0x1eec3ea8785102a 0x146401d881b05ba 0x28600281691022 0xa2c101c1e10419)) (q (w 0xa842b642319352 0x5f4252871b086a 0x122c4788aed0d6e 0x1cf4066880f1382) (w 0x146405087ef0462 0xec3ea8785089e 0x1eec03c81691022 0x286002881b05ba))))) (q (q (q (q (w 0x1824058805b0591 0x1b943768afd18f2 0xaac2cd875f0dde 0x2054403844f1826) (w 0x2372058c7bb1036 0xde405887ef0de6 0x28440c84e91026 0x206c16e87bb0faa)) (q (w 0x20442c8803b0616 0x268a01dc00502d2 0xdc1ef40a18772 0x24fc251855d1286) (w 0x35c34983cb03d6 0x1e45cd8c6101be 0xde3dd85930f0a 0xda058c4431905))) (q (q (w 0x13cc2728813096e 0xde002881b0076 0xdc215823f101d 0x206c272803b100e) (w 0x110c2b24037800a 0x16ac09d8a8b0a7e 0x14643c28a410966 0x159c1e78c1c82d3)) (q (w 0x5a44cc853f0aca 0x12d451384c10772 0x164c3c284ed1026 0xf6460641698a32) (w 0xa2c2b3856d05f6 0x162452089990662 0x1eec0e0887d0986 0xdc408851902d2)))) (q (q (q (w 0x164c002881b0f0a 0x150c26c40378076 0x16b4545813b00a2 0x1463c285810b56) (w 0x5a63dd878511a9 0x204214ac47d1631 0x13d416ec4ef02d2 0x206c01d80371032)) (q (w 0x22b453a4037800a 0x166c11f86e300b6 0xee27284f302be 0x201c01d80350fdd) (w 0x1eec27787d5102a 0x1d7a01ac81b09e6 0x90439e8953138a 0x27fc5cd8b771352))) (q (q (w 0xec01a80790fde 0x1eec40c88131116 0x113c27984ef09ca 0x206c3c28815100e) (w 0xd600287d5006e 0x121c023861d09f9 0x29fc23388a108fa 0x231c1d8834708be)) (q (w 0x13045fc88f1115a 0x12d437286e30e7a 0x13b4409859b047e 0x2054403844f03f2) (w 0x204428c85911036 0xdc4458005006a 0x228402383d28077 0x23c445686b708ce))))))) (q (q (q (q (q (q (w 0x16e227845f0d2e 0xa2c2b483cf158d 0x1cf44d483330a7e 0x16c23e848b0bb6) (w 0xec41dc865100a2 0x13e462684c10d86 0x16443c284cb096a 0x152440885191116)) (q (w 0x14600287bb006e 0x11f422f8c190949 0x23ec23384cd09fa 0x1bb447888ad118e) (w 0x222c22786e50dc6 0x164440d859b006e 0x204c3dd88110a32 0x1401a803b00a2))) (q (q (w 0x21f43d586f680b7 0x2c7c44b81ab1636 0x182447888ad058e 0x166c37786e50dc6) (w 0x2054403844f0556 0xc2c02888131022 0xd4445803b00b6 0x1440d80370faa)) (q (w 0xf7c1238a8680a3 0x1c6c150844b0156 0x2bb41e0816f02fa 0x1cf4066848b13de) (w 0x16c02887ef0462 0x1e142278c6f00f2 0xd440885190faa 0xec3dd80371116)))) (q (q (q (w 0xdc00285ed000a 0x16042ce8a6c806b 0x231c60783db08ce 0x10ac06088f1115a) (w 0x258c37286e30e7a 0x113c467859b047e 0xec401b888b100e 0x13d440c85190982)) (q (w 0x20442768813096a 0x164c002881b09e6 0x7c4349403b806a 0x1bcc16b82f101ae) (w 0x1bcc6328599056e 0x18b401d87ef0b32 0x13b44088813096a 0x1440d878509e6))) (q (q (w 0x1a4a01dc0350b26 0x318406f80d718c6 0x1eec3c280791736 0x206c40884e51026) (w 0x14411f842a80a3 0x206c403881109ca 0x222c01d80350b26 0xd40b48005006e)) (q (w 0x206201bc0050076 0xd401d803705ba 0x119a002c0051036 0xf2453540359092) (w 0x1ec42d585c10cb6 0x176424b8c86806f 0x16b424b85d68077 0x14fc29e813b0cb6))))) (q (q (q (q (w 0xda028c94b0f62 0x24c3b940378b02 0xefc33b86a5131a 0x1d41ff83df0d3e) (w 0xf2413a8263054a 0x2b2c32d856b16ba 0x14401b85d7092e 0xec4a5837b0a42)) (q (w 0x113c63b87511296 0xde3f5886b000a 0x192a01dcc110229 0xb1c0d981d50b4e) (w 0x19943048709137e 0x77c23386ab136a 0x6c436f85fb1316 0x113c15581d706a6))) (q (q (w 0x2f2a028cb2701d6 0x1dcc4d4834701fa 0x1463b80410ea2 0x287a02dc7b10616) (w 0x1cb403a844b0522 0xaac1a989010302 0x1dcc40189a9030a 0x31dc020805b0ea2)) (q (w 0x1ec43f581b110d6 0xdc43b830b000a 0x155429f8ac2806f 0xfc403d8096822b) (w 0x196c0f883c90866 0xc14091812705ea 0x16643d8813b057a 0x7c0928838812f)))) (q (q (q (w 0x128c2fd865b0796 0x9340f6864b16ba 0x16f42af851f012e 0x2ad204bc8371112) (w 0x16642ed8ac30b12 0x50c04b81488247 0x6146088b62812f 0x26220b4c7b101fa)) (q (w 0x14341ef866f0782 0x644088872d1152 0x7c45e18097028e 0x21ac15e830505e2) (w 0x1dcc1ac84a10b32 0x25e2af86e102d2 0x4ea088c59904fd 0x48c08881ed012e))) (q (q (w 0x3b4074847d022a 0xc541868a8301ca 0xd64020817902b2 0x222422781690ee6) (w 0x31dc3a887b1106e 0x55a04bc00510d6 0x188c3c7898d04be 0x17ec0048ab30c96)) (q (w 0xc541868a3901da 0xd64020817902b2 0x2606380cf18ee 0x25c00481690ee5) (w 0x31dc3a888371112 0x196a04bc00510d6 0x50c0a48121010a 0x31aa091cac1022b)))))) (q (q (q (q (q (w 0x8f439681490302 0x110c29e85690536 0x51e29081850246 0x263423183b504a5) (w 0x1c1433b862b11e2 0x176c2ce8a110e16 0xc3407680e908fa 0x5e40ac8a391506)) (q (w 0x51c3b983590082 0x1d4441b8889089e 0x1484114800518ee 0x2bfc0238bb8828f) (w 0x5240c0847d11f2 0x15a414d823d0e5a 0x48c20a84430a7a 0x31c0048773030a))) (q (q (w 0x132c2278147019e 0x31dc3a888371112 0x1372091c521000a 0x1c0c1e581f116fa) (w 0x25c09180db1786 0x21ac63b87510b32 0xd204bc00510ee 0x17fc32988ad118e)) (q (w 0xaac227882f0596 0xd61a9882901d6 0x474091c06f0d05 0x3040a18113023b) (w 0x51e2438185006a 0x75c3b980e508fa 0xd4c609882900a2 0x113c04b88030556)))) (q (q (q (w 0x6c441b88890996 0x21dc4358c770ea2 0xde01b80050fd6 0x121c0c0854f0069) (w 0x6140eb890101ca 0xaac1a9882900a2 0x16c02088030ee6 0x31dc3a880370616)) (q (w 0x1fac43b886b0362 0x142278889106e 0x49c23d40378996 0x2cd202dc57d0af2) (w 0xdc425040978a7a 0x4ec093805b0612 0x173c32d85d90a42 0x1463b87511296))) (q (q (w 0x1ec449b857f0af2 0x15dc2bd8ab5012e 0x304504412790d6 0x252c0c280350cb6) (w 0x75c3a8847d090e 0x1dcc4358c7700a2 0x49c40182ab1826 0x20dc44484cb089e)) (q (w 0x25c49b81b1000a 0x159a093c5770af6 0x14fc628815784c6 0x21ac63b87511352) (w 0x15dc00281270ba2 0x49e49b87b10af6 0xec08a8a591785 0xee3d880fd030a))))) (q (q (q (q (w 0x1cb403a819116c9 0x14bc2ad878f0502 0x1d40c889a6822b 0x13642b48a17054a) (w 0x16c565865b022a 0x25c3d8837b0276 0x16e3b985770af6 0x1cb41fb819100d5)) (q (w 0x1e3c32d8281024a 0x14bc2ac855b022a 0x1c244b741158f62 0x119c35589b50c12) (w 0x7c408a84d70782 0x39402d8a2305ea 0x12841ac800902b2 0x113c55a803b0ee6))) (q (q (w 0x22242bf857906f6 0x15ec04b81b1106e 0x21ac63b87510aee 0x3940a3403b90ee) (w 0x2c9c02881d70ee6 0xec40182ab1826 0x170c4358c770ea2 0x6c409385c50b8e)) (q (w 0x24dc444883710ee 0x1422784cb006e 0xee2a08564806f 0x21da028c26d02ad) (w 0x15b201bc037159a 0x113c576405b8472 0x2fe402d84c2822b 0x175424b85891596)))) (q (q (q (w 0x16e28c85910bb2 0x160c2c68c1105d9 0x1045fc80510ee6 0x16c18583471352) (w 0x16440028c770ea2 0x4963f587b10a32 0x49e5fc82390985 0x21aa0a3c0fd05e9)) (q (w 0x196a092c037024a 0x126424b8acb0076 0x26a45fc85890ba6 0x14642c8805b068e) (w 0x2534435403b8f62 0x494401803b0ea2 0x1fac01b8005089e 0x16ac24b85da8077))) (q (q (w 0x4ec608830880b7 0xa4414d813d0b1a 0x1d405480a5024e 0x5e439687730126) (w 0x2bb432d816f0302 0x1ec423e85bf0932 0x146402d8acb10d6 0x23bc34b41258b22)) (q (w 0xec412284630a5e 0x16745fc84c10986 0x2b2c09285db0b12 0x49628c859100b6) (w 0x248c2b481211595 0x49e131826b04da 0x163460880fd05ea 0x1045fc87730b06)))))))) (q (q (q (q (q (q (q (w 0x49418583471352 0x1ec428c8591089e 0x21ac0028c770ea2 0x2e0c26041258fd6) (w 0x14640c280fd02af 0x98c2b441698b22 0xbd451d813b0a82 0x2c1c1ff41df9822)) (q (w 0xf4031805705f2 0xffa0fac44f03ea 0x14bc45585e50e02 0xf6c34c850c8463) (w 0x91414d84c50e5a 0x24ba11cc5190ad2 0x10c42168231023a 0x7d417a83490472))) (q (q (w 0x126432d81df042e 0x16242c684b50bb6 0x16c56581690b06 0x1ec428c8591089e) (w 0x3f406780c105be 0x1dcc63b8751030a 0x1fac43581250012 0x4760028889106e)) (q (w 0x30442c18127179d 0x17341a389a917f2 0x1dcc07e8185023a 0x164409280c10012) (w 0x1ec441b88890a32 0x21ac0028c770ea2 0x74c5e340098fd6 0x269430f8466823b)))) (q (q (q (w 0x197c351870517d2 0x228c0e6412586a6 0x1bc031887d1072 0x3040c281131706) (w 0x39407581250d62 0x233c59381d70ee6 0x1d4400488030556 0x1fac01d886b18ee)) (q (w 0x113c01b84b7106e 0x2832004c7cf000a 0xde2f185df069a 0x261429781d30945) (w 0x119c4b385e50782 0x1a5c33288ad118e 0x4ea01dc3530d3e 0x4962c485ad156a))) (q (q (w 0x1a5c463832715d9 0x262c093c44f08c2 0x118434f8609059e 0x11140524169889e) (w 0x7d660886e083bf 0x8c630d84390959 0xd211cc5fb1801 0x118a01ac3e10976)) (q (w 0x23c462b84610002 0x1ffc26489208003 0x6bc02381790cca 0x1a84093869f0d2e) (w 0x11840b4860515da 0xc2c18685d708fa 0x16745958005089e 0x19c4382837f1222))))) (q (q (q (q (w 0x2c9c07880eb0d62 0x1422782ab06a6 0x2f7c58441279656 0x113c60a85fb08d2) (w 0x8f659580c7019e 0x119c11fc63f03fd 0xfe0238045007e 0x26fa11ec78f0479)) (q (w 0x14d40ea85e50cc2 0x132416342459802 0x300429a823c849b 0x2cac06380cf0bf6) (w 0x17ec122823d862a 0xa0c59580c7019e 0x94e0f68980848b 0x97e2938c2312d5))) (q (q (w 0x126422480810825 0xb1a040c5250772 0x28fc48e426b835a 0x11144ae427f8aa2) (w 0x2b045b682a58792 0xb7641b888908fa 0x97e25a825f03e9 0x135c4b585430cb1)) (q (w 0x2b040b483c90356 0x61407e825f08fa 0x1d441bd85ed0f62 0x166425a800518ee) (w 0x5e41ac827e82d3 0x200c2cc81690ee6 0x21dc2c884b5024e 0x17b4448828309e2)))) (q (q (q (w 0x2244538800506f6 0x243f587cf10d6 0xb741be84a8824f 0x3f403a825f08fa) (w 0x26344e787730e5a 0x1aac45686770d6a 0xb7c11e803f08d2 0xa0c3d88889089e)) (q (w 0xc5416280cd0ea2 0x75c122403f800a 0xb0c01f880306a6 0xfe0028889089e) (w 0x7b432c852702ad 0x2b041e484dd09ae 0x1ec42cc80fd04be 0x55e0c284b50b22))) (q (q (w 0xa140b4c0e50875 0x55c4018353164e 0xfc0208773030a 0x17b406687510182) (w 0x49c278887706f6 0x1fac00488910f9e 0x22443e78a71000a 0x94a004c86b0012)) (q (w 0x11e41d6403f8b32 0xaf44d68309017a 0xce0198a86817b 0x303a093c2b70c89) (w 0x3f44a04157825e 0x9160d483e6847b 0x2ad2129c5950c59 0xe944c8425f8b32)))))) (q (q (q (q (q (w 0x34659580d084ff 0x2482161c3a1076d 0x2cac5e942c59656 0xbb61d18bb885bb) (w 0x318217dcc030681 0xe8433e42ff95b6 0xc261d18678860b 0xf0a193c18d14c1)) (q (w 0x300c1bb432d8746 0xd0622a89c88667 0xd521a3c58b0f95 0xe8c424434d80ee) (w 0x46e0c3811a86ab 0x2a721b8caa511bd 0xd1449c427f84fe 0x164412243778b26))) (q (q (w 0xde62c88c66848b 0xd521c4c3230d75 0x2bac3a44355954a 0x6143b0438f90c6) (w 0xe860e18b8a8723 0x2cac0ad80350369 0xb2a01acb2701e2 0x182447886b11836)) (q (w 0x2be20adc6ab0d46 0x271c30989b506ae 0x13641e086c50a5e 0x132c0f4873f09f6) (w 0x6d62a481f91112 0x1fac4358c431841 0xd21d2c009000a 0x21ac444800903f2)))) (q (q (q (w 0x1fac00283a51006 0x74c26885f8806b 0x119c4df85e50782 0x4640ad865f0e0a) (w 0xd4c1558837089e 0x7e459380eb01e2 0x1fac4358035000a 0xe94401814b0012)) (q (w 0x6d426a8110806b 0x4462cc81e91856 0x118c23383b50659 0x1c1438388f11276) (w 0x4444408a0d0bca 0x20dc0ac80e501d2 0xc541a083591112 0x2bb42438041061a))) (q (q (w 0x1eca088c44f02f2 0x23745e180e51872 0x138c2ec888109be 0x11f408888910bda) (w 0x10457687510616 0x113c435817918ee 0x2224002837b0fd6 0x200c25b80350ee6)) (q (w 0x1c420d41118012 0xc5423e86f10bda 0x28e4541830b061a 0x222443581790082) (w 0x24401835906f6 0x1dcc609811110ee 0xd63f58005006a 0x11f41d888bb0bb5))))) (q (q (q (q (w 0x446576846300e3 0x19d40adcaeb0ea1 0x200c4358005006a 0x119c1d88776836b) (w 0x113c34f86ab08c6 0x14cc29882ec865b 0x4ec2d680bc8683 0xfc51389991822)) (q (w 0xfe15b8593096a 0x21c20a801f0e99 0x148428f811b0cb6 0x2a8c2c585db0ac2) (w 0x50c53b812105b6 0x20dc444847d0292 0x14ea05ec3450b26 0x9642698bb30da2))) (q (q (w 0x179425282e1083a 0x199446386b712ce 0x118434f869711e2 0x3740c280bd0c0a) (w 0x3ac07887510ee6 0x113c5938aeb119e 0x224425b8353006a 0xe964358005036a)) (q (w 0x24e417f8c591071 0x3741d3c34501c2 0x1e44358aeb0ea2 0x164c0028891074a) (w 0x13c43e743a5806a 0x24e41c643ad874a 0x3862c9834501c2 0x3843a88aeb10d5)))) (q (q (q (w 0x15241d684e31102 0x1401a84b7074a 0xec4f684c0871b 0x24421d2c44f096a) (w 0x1a5c2ed88c70b3a 0x113c541811108fa 0x259a088c00506a6 0xec417084630e02)) (q (w 0x1d419683df0cca 0xf0408881810e5a 0xe9444081d90d9e 0x23543e78353089e) (w 0x2b2c00281b50f62 0x21dc28c859300b6 0x56c01a8345071a 0x118a088c86b000a))) (q (q (w 0x20401d865b054a 0x13ac3a88881122e 0x1d42f6844f15d6 0x44444882850e5a) (w 0xe3443b88d50f9e 0xd4c1bd87b1006a 0xd64358005036a 0x1792088c1af0595)) (q (w 0xf841aa415b947e 0x1ad447c88c705da 0x5fc24585ff09ce 0xe120dac0cb15ee) (w 0x2acc1c1412b8256 0xb142fd8359105a 0x2bfc33b88c7008e 0xc2c35f86b511f2))))))) (q (q (q (q (q (q (w 0x31457b817f0916 0xadc3a882d70196 0x30422782df0cea 0x1441b8889006a) (w 0xec44042a58b26 0x2f41da845f09ce 0x113c097818505ba 0x2416087cf0182)) (q (w 0x20a40788035015e 0x14467877306a6 0x6d43a8403b90ee 0x2bc41b844f0076) (w 0xd4c41480f1006a 0x241528803000a 0x43443588770f9e 0x9d411f403b8f9e))) (q (q (w 0xf1c2b481d308ce 0x194420a816516ba 0x13dc05086c30cb6 0x152425b84cb096a) (w 0x46a05ecacb0a32 0x1cb413a807507fe 0x1904478850d03fe 0x179438587050cee)) (q (w 0x76436784cd0782 0x30422780bd1102 0x20a407880e5006a 0x233c3b9818506a6) (w 0x16c002837b1006 0xb7401180210a32 0xb0401a812f068a 0xd4c41480f10b26)))) (q (q (q (w 0x8600282a51006 0x19dc1878ab30255 0x122c2fd86bf11fa 0x2f60658af702fe) (w 0x2bc05e80210ea1 0xd40788889106e 0xa9440183531052 0x1646384021800a)) (q (w 0x994131842702c6 0x294054807f054e 0x20432d8093088a 0x245c396818500ea) (w 0x8444885ed050a 0x2f43a882dd003e 0x2bc07887730076 0xd4c41488cf01ca))) (q (q (w 0x2416082a51006 0x1f3c435800506f6 0x2601a8889106e 0x7e2c983310445) (w 0x1d22010c09303bd 0xf3201dc7e3019a 0x1dc1a6806b077e 0xea202cc44b030e)) (q (w 0x1ea43aa83bd00ca 0x3940464065949e 0x1de43588890182 0x310c3328b611005) (w 0x56423487730d56 0x1441b844f00ee 0x1d4443588890012 0x1de01a87eb019a))))) (q (q (q (q (w 0xcc44cc8c0b0405 0xe9a046c593151a 0xecc1aa40a58b26 0x231c078845f0bfe) (w 0x1ad447c8aff11e2 0x2bdc0bf848b0d6e 0x2943a880cb018a 0x1e4046880306a6)) (q (w 0x304227806510ee 0x143d88837006a 0x29603b886b0012 0x2f63d8806501c1) (w 0x200c070c3530bc9 0x11c4638c290682 0x23e457f86b501ca 0x122c0bf844f15ee))) (q (q (w 0x46e4cc82fe821b 0x1d4406580c50219 0x21dc2718881017a 0x1dc052889100ca) (w 0x143d880350182 0x2ff2004c86b0012 0x197c32e86550cde 0xaac31d8c01137e)) (q (w 0x1a3a01ac5fb06a6 0x13cc3b4407789e6 0x13943e340a58eb2 0x118205ec7970f8a) (w 0x23c4227896300e2 0x1c6004859b0dca 0x4363e184ed10c5 0x2bdc39b84f30e8d)))) (q (q (q (w 0x166c37688fb069e 0x1cdc27687488257 0x13a427687cc82b3 0x1dc427a875882cb) (w 0x54e0a98778830f 0x179460a837d1401 0x107458584ad0bbe 0x231c3778609082e)) (q (w 0x119c02386ed11f6 0x166c37188ad08d2 0x11fc18441b5889e 0x11a40238095090e) (w 0x119c0da8095889e 0x22b437288f1089e 0x166c37688fb0dc6 0x89408e85e483b3))) (q (q (w 0x1b8c46388ad08ce 0x1fe40ffc35303bf 0x13f420e83708407 0x1674002844f08ce) (w 0x28455d423f8bb6 0xa1625a8591012e 0x14642c882950bb5 0x15c460a8000852b)) (q (w 0x2e5c2f285df06b2 0x6d44508047099a 0x22b4372844f08ce 0x62cd86e3118e) (w 0x167414a89f500e1 0x244407583450bca 0x16443fd874906a6 0x1bb447d8af70a32)))))) (q (q (q (q (q (w 0x11a42338047118e 0x142cd86e3115a 0x762152c009089e 0x166c37188c7154a) (w 0xb1627a8800854f 0x77c2cd42dd8f72 0x13cc3fc430f86a6 0x25ca198c7b9065b)) (q (w 0x7fc0ec83310cea 0x4ac2338aa50746 0x2f4265844f069e 0x166c37188c7115a) (w 0xa52095c009000a 0xec45138999024a 0x166428c85910982 0xb0a092c4b504be))) (q (q (w 0x90411f433187fa 0x231c45685490452 0x11f458684cb0dc6 0x12d426083b108be) (w 0x113c09585190b22 0x242cd86e511e2 0xc241a28728847f 0x2a9423480470e76)) (q (w 0x7fc0b68a7f090e 0x1b8c46388ad08ce 0x113c22f847d0996 0x142cd86e511e2) (w 0xa120b6cb2b0012 0x1d141a2805b0ef6 0x5b43fb83530272 0x23c422f86ef0cee)))) (q (q (q (w 0x258c060859b0dca 0x2fe409284c10762 0x14642c884b5047e 0x2400281530256) (w 0x2543f14125889e 0x2561d1841d099a 0x4e62c1858d05dd 0x2fe41d882410529)) (q (w 0xd1c09c84c10986 0x1b8c46385190b22 0x13b43dc416d8b36 0xd240b683530ff6) (w 0x23c409580950bca 0x119c37688fb0dca 0x11a407288c7154a 0x1b8c4568125021a))) (q (q (w 0x2422780050b36 0x304168807082db 0x21f426085831892 0x4ac28c859102a6) (w 0x1b8c456846901ca 0x5b4004844f0b36 0x24c42768736847f 0x258c14a80c1068a)) (q (w 0x16c41a3823f0762 0x23ec57b88c70256 0x43423480e50dda 0x166c37188ad024a) (w 0x5b4004844f000a 0x133407087b8847f 0x5b411f82a509da 0x49408684670746))))) (q (q (q (q (w 0x166c37188ad118e 0x4ac0048005089e 0x2c341208bf881c3 0x7fc1534125896a) (w 0x4ae595859b089e 0x239c0b281fd120e 0x5b600480e1000a 0x56e1ac815b08cd)) (q (w 0x3942cc803f030e 0x113c0ff846905ba 0x5940fe84b502a6 0x22b40b680e1110e) (w 0x142cd86e3118e 0x13943f1403f8012 0xa8402c40e18fc2 0x93c47b81810f36))) (q (q (w 0x17ec1a589a50c76 0xec06380cf0366 0x57c57e82ab0182 0x1e8443d87fb10c6) (w 0xfc0fc844f09ca 0x1bbc30486651656 0x2400280e10b36 0x2eec20b83088077)) (q (w 0x2c2c54084670336 0x21ec431876b02f2 0x218a02cc44f09ca 0xd242f2416d9236) (w 0x128c2c6852f05ea 0x11a41e080e509ba 0x166445688c708ce 0x66e2278b33030f)))) (q (q (q (w 0x9642f241b383d2 0x2744067863b047f 0xd4c4df815f15fa 0x132c227812b0fee) (w 0x231c37786651656 0x1f4a142c59b0dc6 0xa14101429583fe 0x6cc227859b052a)) (q (w 0x24002803f03f2 0x218c16f81d88367 0x2cac272803b10f6 0x2400281b301c2) (w 0x119c26889be8077 0x21bc43888610002 0x1bbc3328b2b089e 0x7662cd86e3115a))) (q (q (w 0x22b40ec803b00b1 0x166c37688fb0dc6 0x2400281b301c2 0x1b1c58d87f68077) (w 0x166c26584f90256 0xa542cd40599656 0x1640f4818681c3 0x113c2cd89630dc6)) (q (w 0x1be44a8405983f2 0x14227805901c2 0x70c2a48245096e 0x13041d8803f161a) (w 0xec2c88519096a 0x3cc23140598012 0x3860238c1508c2 0x3841ac80950bc9))))))))) (q (q (q (q (q (q (q (q (w 0x119c0da8aa508d2 0x1b9447884b7089e 0x23ec37188c7115a 0x24002859b0dda) (w 0xb3c0d5887c812b 0x1c4231830b0762 0x182428c8591089e 0x166c37288f10dde)) (q (w 0x133423340718012 0x1d9c1ac85e501c3 0x254431807911fe 0x22b401f844f05be) (w 0x142cd86e3118e 0x96431d40f38012 0xd4c4df85e509a2 0x119c04a89e9008e))) (q (q (w 0x2cac01f81f9089e 0x231c45686ef0cca 0x24002859b0dc6 0x76c11c8c72812b) (w 0xd4c4df82ab15fa 0x25443188650fee 0x1c406380cf01e6 0x166c59586ef0cca)) (q (w 0x12dc01f81f9089e 0x2400280590076 0x61409a86d880e3 0xd241ac875b127a) (w 0x2bdc26687390bca 0x22b446388fb08ce 0x113c2cd86e30dda 0x1f8c63780050fbe)))) (q (q (q (w 0x1464038800900b2 0x119a01dc03f0076 0x1b8c11288ad09a2 0xec3e9859b06a6) (w 0x1422780710fc6 0xbea01dc0590012 0x46a02ccb9b01ba 0x66c00440718b26)) (q (w 0x16204ac03f03d2 0x166c0ff873b00f2 0xf7a02ccaeb089e 0x24fc1e589430ac6) (w 0x1c406f80d70da6 0x11f403c8b9b1332 0x1b941d888f108c2 0x1643cc859b12c6))) (q (q (w 0xec2c9803f089e 0x16604a8009000a 0x300c03880791735 0x30401d8593007e) (w 0x13943a3405980b2 0x145758675071e 0x232038c00902da 0x1c40608c0300f2)) (q (w 0x16401d8593007e 0x1d245f8876a80e3 0x23ec2338af709a2 0x39437186ed115a) (w 0x2c9c467859b044a 0x5b40388bc506a6 0x24002844f00b2 0xfc1bc803b007e))))) (q (q (q (q (w 0x209c110403b8076 0xb7c26582a680b3 0x2cac00287f10a52 0x1c6004803b00b2) (w 0x3e407f83ab0c79 0x257c0388c290f46 0xec02c84cb007e 0x2bf408c40718012)) (q (w 0x166c389815f0dca 0x1d3a046c2ab089e 0xc3a079c74709de 0x1c44048059089e) (w 0x1c600480050076 0x4663d684ef0f39 0x208dc26f0c85 0x12dc15384e9110a))) (q (q (w 0xec59582df00e2 0x1f8a000c009000a 0x409ac7e909d2 0x6004803b012a) (w 0x57e43184e910d1 0x2401d80950002 0x132c09580048003 0x113c14a40958012)) (q (w 0x2400280010b36 0xd429a85e48257 0x231c01f81f906a6 0x2bf443288690dc6) (w 0xec2cd8071096e 0x33c2278009000a 0x2543fb8043018e 0x1c42c884cb0256)))) (q (q (q (w 0xd600480011656 0x17cc31c83531781 0x199404680c7019e 0x166c3718afd0dde) (w 0x4d444c815f089e 0x140008b2b006a 0xec01f81f90012 0x1c446a803e8003)) (q (w 0xec426381a90002 0x7042c8800912c6 0x1601f80710002 0x14060895f00c9) (w 0x601f80710002 0x160d381a505e1 0x210a004c4950959 0x140fa403589e6))) (q (q (w 0x108c054403b8b32 0x4ea01fc09302d6 0x22e44fb404384ca 0x177c1a4852f0946) (w 0x1960c3856f114e 0x1b8c46388ad0b32 0xeac39f40718b36 0x46c5ec408d875e)) (q (w 0x25627787688127 0x46e22a85a508e1 0x4ae188831f0c95 0xb22038c1e900e1) (w 0x16345ce4135855a 0xf04297834909c2 0x11a4236844d114e 0x57e2cc88ad118e)))))) (q (q (q (q (q (w 0x7fa08ec11d0899 0x1b8c4638353114e 0x229c0ef41878b36 0x11b20cdc6e3118e) (w 0x12607882e50092 0x21320afc0e502bd 0x1c2c5da41b389ea 0x2d843318665136a)) (q (w 0x6c40d68006836b 0x34a003cb2b0556 0x34e59585ef0c2a 0x11a20d6c45717ad) (w 0x6c606982f908ae 0x7661af81d51349 0x13220efc0f91849 0x1b8c4568665035a))) (q (q (w 0x7d6495859b0dde 0x7d40ffc0f1151d 0x166c37786650556 0x80e3268ab083eb) (w 0x17ea110cc270dc1 0x4ae09580c30192 0x25d211cc5911619 0x1464092425980f2)) (q (w 0x58c23b816a824b 0x2fda01fc091007e 0xb52132c65d115a 0xa160d181a70672) (w 0x192a14ac28f14a9 0x9dc1c242a586b6 0x22fc285897084ef 0x9da153c36101de)))) (q (q (q (w 0xd6c126427786ae 0x93615581ff035a 0xb1c0ff8aa70991 0x2a9415581ad049a) (w 0x29c1238028849b 0x29e148813a8053 0x2e72123c1ad01a5 0x2b6c3be42ad83e2)) (q (w 0x17602e811285bb 0x2646388ad0011 0xbe62ef825d0a75 0x119c23480470611) (w 0xfe148803e8613 0x1082148c0eb17f5 0x51619c81450bce 0x166a028c05112e9))) (q (q (w 0x3845cb430f8336 0x1394408431188aa 0x27f21a3c813063f 0x17ea1a5c79306ce) (w 0x1b8a1a6c64b078a 0x16641fa435591d2 0x2bc069437183d2 0x5fc0c0870c81a7)) (q (w 0xa24051820486f3 0x3c03d81bf18ba 0x2a9203dc0730322 0x22242cd86e3118e) (w 0x64628888b48147 0x81624783231395 0x7ca0eac1d51709 0x15e26c84d700ae))))) (q (q (q (q (w 0x7ce2c085871475 0xa260668b2914dd 0xe0e2bb85831329 0xe1642984ef10b5) (w 0x1f721c6c4f50f81 0x21521c7c7db0002 0x13b442a43a389ca 0x211427687be874b)) (q (w 0xeb60008690874f 0x1efa1d9c4f310b9 0x13cc42643b5806a 0xece1d98852876f) (w 0x45c743bf8f82 0xa6c05543c3956e 0x3dc36e43c58896 0xf1e03a806f0e1e))) (q (q (w 0x9aa1e4c33d044d 0x91c0d8426b8642 0x9e413d84408363 0x1fd400087f284f3) (w 0xf3607e8a6684f7 0x265a020c3190081 0x1b4046402f805e 0x77c0f4820b1442)) (q (w 0x77e0008840811b 0xbfa0ccc3190331 0x6a426e42ff8dd2 0xa7c63f43cf834a) (w 0x8e628c823887b3 0x1af43ab8599028d 0x641a4835306b2 0x69400a800f034e)))) (q (q (q (w 0x643498b15028f 0x69e3d08015001e 0xf6e3da83ad0f29 0x3c00c852f034e) (w 0xc3c35e41a7802a 0x640a384d90b32 0x6a40d28015001e 0x1a4c0d387a10f2a)) (q (w 0x51e00a800f0032 0x51c0d3c4ed0251 0x33c30c41478f62 0x8221f0c2ab018e) (w 0x21ca104c77900f2 0x114c23043e5818e 0x164c16e43e7818e 0x20e216ec77d0672))) (q (q (w 0x540078019034e 0xfd65b782e2834f 0x14ac0d481a3141d 0x6a40d182190986) (w 0xfce1f985ae8433 0x277a1fcca950dc9 0x166c37288f1115e 0x46610c811887fb)) (q (w 0x1e842bb841f079d 0x6942a484e90232 0x3c41c821f0352 0x3c1d680150032) (w 0x5435980150032 0x276a08cc019001e 0x137436041a9932a 0x4641d583af09d2))))))) (q (q (q (q (q (q (w 0x135c13685448433 0x25241ce421f89ba 0x13bc0d4426d872e 0x16544ed41a98a92) (w 0x20e21e7c4ef0352 0x61458b43ff89ea 0x3bc35887610182 0x199417282b301ca)) (q (w 0x11ac60f86ef0dca 0x1af415589d90b36 0x13a410c863d03a6 0x15244ed83831072) (w 0x1a241d583a9073e 0x2adc348844f07fe 0xfac1fb83c30d5a 0x6a210cc11907e2))) (q (q (w 0xea41d788390b2e 0xfc41f583f70786 0xb0410c84b70232 0x20e41d683ce8353) (w 0xfdc55b83a9075e 0x1b6408c83eb07e2 0x37c35941a98352 0x3fc359421981ae)) (q (w 0x1b435942b381f2 0x15cc50a438380c2 0xb3632b82cd0ae2 0x2faa1d6c1810d51) (w 0xa221e7c655115e 0xa3419542898646 0x1f9c15e813a87ff 0x1e4c15e8c2c880f)))) (q (q (q (w 0x11d4096440983d2 0x106e18981d4825b 0xca0ccc2ab0331 0x29e42f440338486) (w 0x17741c983970572 0x1ae42574243866e 0x108e2918c7c883f 0x1a204ec2710139)) (q (w 0x102c0174069853a 0xbe0e184c3098e 0x129208ac4890229 0x109e244840b9162) (w 0x20c2215c30b15a9 0x119a1ffc9cd07fe 0xac2216c903147e 0x502158c28f14aa))) (q (q (w 0x29cc3714433823e 0x276218809c886f 0x10ee21a86b90949 0x110e22f84b91379) (w 0xbca21fc43f0955 0x1792222c5e714aa 0x179c158444986b2 0xc1601283048563)) (q (w 0xa340c780910051 0xeec04184128053 0x63e17c85e28107 0x18414f80d90655) (w 0x65c15180aa81b3 0x186c18d8364832f 0x178c481825d0b4e 0xa36324866b0b3e))))) (q (q (q (q (w 0x81217cc32b0725 0x63458b42058b3e 0x3fc07c869086cb 0x113627288428777) (w 0x10e17e823b0085 0x1a6a109c17f0425 0x1394426844f0912 0x1c1445788f10b3e)) (q (w 0x16641e5876e8477 0x115e22c84728797 0x224c3e884f51129 0x130c124851d13aa) (w 0x11662ca84b5038e 0x7b4340826f05e9 0xbf4546426f8b32 0xbf405d8a6685fb))) (q (q (w 0x299a17ec595016a 0xc0c1838a8d0166 0x12d42cc82fd0b1e 0x87a17ec595056e) (w 0x2d42c783f307a2 0x130c124851d05b6 0x4ec0e38a27098e 0xadc25a859903da)) (q (w 0x2d617e80190b2a 0x2d415b80b305e1 0x92416d40b38b32 0x9262ca81c70986) (w 0xc0e05085ab0035 0x16bc1f683d11329 0x9bc05d858f0606 0x2cc124813b18a2)))) (q (q (q (w 0x2d438e84d90852 0x12d42cc801905fa 0xfc2059c595056e 0x15426e821f03e2) (w 0xadc25a859904a6 0x12d41e540558166 0x46411c87ac816b 0xea426040bb8346)) (q (w 0x94c02a80b50a32 0x2cc2ca84b50176 0x1ab461382ac80ab 0x94c0598c3308b2) (w 0xeaa05dc4b5056e 0x135c0d281f104a6 0x2cc25a859909b2 0x167c0d08838843f))) (q (q (w 0x14bc05980b50d5a 0x12d41298055043e 0x2ce0d486ae80ab 0x1eb205ac3f90b35) (w 0x1ba44c941a18232 0x2bea10fc595184e 0x43e0424981fe 0x5d43b342538f7e)) (q (w 0x27643a141758e46 0x9be41f87dd10be 0xab6426800110b9 0xbf622884850c9d) (w 0x2522181c59f06a9 0xbac1068307857a 0x7a4046807916f6 0xc9617b8324811b)))))) (q (q (q (q (q (w 0x127a1aac2a70ec5 0xe4a1e8c3e907da 0x3ec02e43e9831a 0x46608c824480bb) (w 0x91644e825d1205 0xa120b2c16503f9 0xf640d041fd8b26 0xf661b58954850b)) (q (w 0x30da050c5910141 0x7f40a243ed831a 0x7f602583c6828b 0x87a1e3c579159d) (w 0x179c179421f86d6 0x4962c8812485e7 0x80a192c4ff0649 0x85c0f742038a02))) (q (q (w 0x554108827883df 0x84659583e082ab 0x203210bcaa50519 0x1da213cc7f516be) (w 0x21e2146c76b09ca 0x1f621f0c88309ca 0xdc41b38c27124e 0x22721b8c28503d2)) (q (w 0x13d444943f3947a 0x13a444143f98fa2 0xeac05c8b9c8853 0x32040f480930796) (w 0x2e60d084b5174a 0x2daa228c4050585 0x11742dd83cf0a1e 0xf3e18c88af0762)))) (q (q (q (w 0xc12214c4291125 0xc1622f84610cce 0xc2222cc50f16d1 0x1b3455f445d954a) (w 0xf8c24283ef1212 0x1b9445788f1089e 0x98c02b43e38b36 0xc1202bc56909b2)) (q (w 0x22bc45688c706ea 0x240a131cbe511e2 0x22b446380e181c2 0x118e2cd86e307df) (w 0x113c0704469889e 0xf8c25c8abe81c3 0x22bc47884851212 0x110a1f1c59b0dca))) (q (q (w 0xc1618288af11e2 0x110e43c84f30fa1 0xc1645788f10609 0x267208bc1170235) (w 0x182419089830466 0x46e37288af0dde 0x180a238c4890dcd 0x442144738616)) (q (w 0x104a23cc85308ef 0x131a042c0850a46 0x37c1694413877a 0x1216000884488f7) (w 0x166a24ac4191205 0x249c10344978236 0xf8224cc1c10efe 0x1fc1e2449f86e2))))) (q (q (q (q (w 0x24e0498408878b 0x2c7c45080c11409 0xc9c30488ad0616 0x1dd437786e3031a) (w 0x24c4028c130b36 0x207c3da8c350fda 0x22541fc80790852 0x7a41d080b88127)) (q (w 0x24c40e8187100a 0x225440f842907f2 0x1c603888948127 0xd5c004837d055d) (w 0x11fc24385e508ba 0x135c23088170a5e 0x56c1e08047182a 0x231c47d89c71142))) (q (q (w 0x1bb430488f1115a 0x1fb437786e50dc6 0x110c25a80550b36 0x132c2cc80710fa2) (w 0x2254227883b111a 0x2c5a038c2df10da 0x6145ea893d188a 0x11242f287750692)) (q (w 0x2bdc26680e50ea6 0x231c47d89c71142 0x21b437186ed115a 0x166c44a84ed0fa2) (w 0x1c644a80711106 0x1b8c44184d11685 0xd4c2cd8187044a 0x1c644a8071100a)))) (q (q (q (w 0x1e043a988d70ee9 0x1fb449582ab019a 0x1e41078c350356 0xf8427687d1053e) (w 0x2e644a87b51106 0x1fb20adc29f0735 0xc2c53c824d0652 0x1ed441d83970736)) (q (w 0xd240c6815b0fa2 0x199430488ad118e 0x1bbc371819b0eea 0x2e444a859b054e) (w 0x3045c440b9900a 0x5cc3f68aed093e 0x1dd20adc48b138a 0x8d43a9815b17c6))) (q (q (w 0x270a11ac7b5053e 0x23c44e087530326 0x2ec3f6859b0dca 0x1f4422184ed1106) (w 0x1c440e80b9046a 0x225422787b50126 0x28942f2407190da 0xcac26b852f0ab6)) (q (w 0x271c3a983c10326 0x23c445688c71382 0x1fb42cd86e50dc6 0x1ed42cc80bb04be) (w 0x17a42f5886d089e 0x13b444184b500e2 0x24e44a84430fa2 0x223c0908c6915b1)))))))) (q (q (q (q (q (w 0xf4c23e81490286 0xc2c1768687082a 0x93406080cf1756 0x20ec44687ed03ea) (w 0x199422185e9089e 0x23ec46386ef0c12 0x220c0cd835b0dda 0xa9c3ba818d09da)) (q (w 0x11c0d680710bd6 0x1b8c45688a1138e 0x1f4404988050b36 0x90a05cc89510da) (w 0x110c3da80b90b2a 0x220c2cd819b0692 0xa9c3ba818d09da 0x24c40288950fa2))) (q (q (w 0xcc205cc0710bd6 0x27c422f84a50196 0x11c05c87530916 0x23ec4e388a1035a) (w 0x1b8c37688f1115a 0x24c402859b0dca 0x225422787d109e6 0x56c4cf409390da)) (q (w 0x21b444a844f0eea 0x2e604980710bd6 0x65c107803307bd 0x1cbc2528073086a) (w 0x2bb4478817d0d6e 0x2e41b280c113e2 0x271c45083c101ca 0x24c2f4829f089e)))) (q (q (q (w 0x1d4c24580710bd6 0x6fc034403390da 0x2c5c3ba872f13ae 0x3040b7817302fa) (w 0x27044f889f30fda 0x1a8c45688f10d6a 0x21b422787530066 0xce03885eb0126)) (q (w 0xf82034c9791129 0x7ac06c899f1746 0x296c356820d03ce 0x3945fa8b1701aa) (w 0xcc0c980691142 0x17ac2f48093053e 0xce44a87b500e2 0x1a64ce812b1265))) (q (q (w 0x1c642f8033109d 0x27ca02ec18b00b9 0xd8445e409382e6 0x28d40b784a88173) (w 0x3660f4834a8177 0x56e12584110a59 0x29a0faca6317d9 0x5e44d540a78536)) (q (w 0x113c22f423586b2 0x13345d342438912 0xc942db424d8c16 0x10b214dc59f137a) (w 0x166425a87dd089e 0x1b8c46388ad0fb6 0xe3c3f687eb0b36 0xabe3f581f912e6))))) (q (q (q (w 0x1f541ac83f30fb5 0x1b43ad87ed01b2 0x20ac07e87dd071e 0x23415787b701ca) (w 0xabe3be82af0f6e 0x123425284010b65 0xf8c3c18440864f 0x13a4252889702ee)) (q (w 0x1f6c244844f1426 0x22bc47887d70fca 0x166c37188ad0dca 0x1f8c3f5838f0fda) (w 0x3843ed4331855e 0xabc3f1838f0fda 0xcc435a88ad118e 0x112c02f43318fba))) (q (q (w 0x12243ed405f8546 0x85a1a5c38f0fda 0x167c19385b70622 0x1f8c16f87d7092a) (w 0x1b944578331055e 0x1fb437188c7115a 0x1bb447d84a5071e 0x1fac2cd87dd0696)) (w 0x2af8fbe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,135252212474006),(3,421967749017621098016838501415330152333316),(4,15238595925285077114912),(6,100066162565253),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,1139536062601142440),(16,7637672709877039988872),(20,515044718680813029445344657553),(21,103366240837765),(23,76171329727819428085964933),(25,138546787311701),(26,125352446427177),(27,945823066051963421149261996076),(29,1040432130780553366),(31,596744529369066076547140690056),(32,563003284097769503),(33,105016045478050),(36,12618969110134265364487),(40,77380144848935421862027400),(42,127008962437301),(43,4990069521537040648312524694274216),(44,131956832239737),(45,9335151509363181977757),(46,87421107708039),(47,8892199926227688104071),(50,1022653937484178263084402786391),(52,6247244621162348395399592877989894),(53,7674638256169058181253),(56,2064508),(59,8412372896833290051625),(61,815244451823886469),(64,1139536613564719249),(65,8707854109071897763973),(66,72845898136035275568423069),(69,1153027619761283231),(70,1040432130579251350),(73,1585320400852869149),(74,1026907584580165662),(75,1108018014988288207),(77,113260906021007),(78,131402243891334),(79,1441187618913255455),(80,139103590695117),(81,107),(82,1026913084621398046),(83,1085469776657268881),(88,1153054011261837488),(89,131951194325124),(90,68727597793372),(91,228704928890960),(92,1720545485649076246),(93,871586261107198277696556376156),(94,126459139391609),(95,6936791010669057196179),(104,1918587496001439842308),(105,3099179117818564100100),(108,1040437629076971656),(112,14094852772113047806037),(113,9076879075184429351078),(121,1080989265364459548),(129,869295344739147911),(130,106115020202153),(134,126455112474720),(136,11363433067675876753413),(138,4612122915425703165972),(139,8519310259524510082935830234759186),(140,16980418723),(141,1697925782686834733),(142,115465034386522850961186838),(145,9799016568),(146,76473450461726243993059496),(147,125906363785349),(148,1335336),(149,262463237855265752723526688774),(150,995397782834733202),(153,262463237744553761983627837444),(154,1387141674538803220),(156,124807321936022),(157,102266259734690),(162,9335137974922383892649),(163,1573027),(169,139099496538233),(170,18611342099260499994968268333807779889),(171,88521222651934),(172,1035920283741921308),(173,138554371768461),(175,15238051037014467469399),(178,131956831748217),(180,720657312292986896),(182,126459139006560),(186,711647912404721697),(195,1040398040215068727),(199,14094960856855441358926),(200,4612194980717128228896),(203,8892267498363100954760),(204,4612230989720119058468),(205,1697984058950664247),(206,12544348973408069525524),(207,1540298698364952655),(208,1966243),(211,1335399),(212,80273342496881),(214,188022327271443),(216,846777284106964853982148739076),(217,7583989801),(218,391848905400557590),(219,10773348923201055662084),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(234,2150098843603716459575852614696964),(235,3210102794234831904775),(236,1396146124611772457),(239,16979329111),(247,8412539555311223431337),(249,9113547359708362563741),(250,74357756485899307592335528),(251,1035927981732978822),(253,1072075721353374567144484126761),(254,83022322057232),(255,11437373169107428777991),(256,2535576054278599099717986134999084),(257,33854018585804027250196524),(258,563003283292291101),(260,792724804889501736),(264,6287759928510736227634059071889414),(265,563017030140698653),(266,307041168638452088749129302044),(267,7748189980808468422731089551212574),(268,99515802632278),(270,210015110160455),(271,8449478085502700003490),(272,8523265057398753345686),(273,9003038032051945513128),(274,207262103035942),(275,869299742987010207),(279,307041168638461097597651427356),(280,479135186863242090425056626409597661610001),(282,549492487027695647),(284,1139543212379906212),(285,14130768967046565470295),(286,87421308928054),(287,210010882039847),(289,12544348973408069525572),(290,25636610095),(291,846777284107077443972833001476),(292,127005875388551),(294,37782732329133344192733216),(296,1720545485649223727),(297,16979918888),(298,25635987503),(299,1396146124410445839),(300,132504104542374),(301,544971292731113504),(303,1085494518957400239),(304,128452426897000134244352014),(305,69294386224976933763602543537994506322),(306,1860034479222349855),(307,5192923329041194566371423450169506),(309,11363757328498919055401),(310,9445602263833949544608),(311,1135006072613552178),(315,1441187618040913952),(316,11806780998363898150960),(317,16980033590),(319,462804790350093481308189430282135533568004),(322,12953395363),(324,4612068869479248314397),(326,1035953269224972318),(328,14647106643980540108804),(330,9335137974922786513058),(331,58337681405932862709162129),(333,940872212183241140661859500060),(338,14905446627756126617644),(339,5838921759),(342,2072696),(343,12282396724),(344,9335137994714264248482),(345,100615448461398),(346,262462330902642123870004674578),(353,3689691126247949647876),(354,1080963974247661609),(358,37782326446705681499455508),(361,103366241058964),(366,139101174259764),(373,104465886920854),(374,3763487110841554223108),(377,9335137994714264338594),(380,58337681351883070110957725),(381,9002826355171669549204),(382,1878069770197835802),(383,73751596254952032952402068),(384,100616455315519),(385,25301065790),(386,1032479775090476386691347759180),(387,860288146155643045),(388,846783027168961058541601931340),(391,1040398040215044151),(399,1026926276277755968),(402,32945590051500394952376348),(403,14021110831815758454861),(405,869298643609600157),(406,1026920778719215657),(409,74357940782199410422628500),(413,9445602259984048185489),(416,4169464099250867585028),(417,1153060604975915181),(419,1035953271506673728),(422,17614360247762339142214889415664353284),(423,125355600846944),(426,86867257753655),(434,869287647486591124),(440,1040437629077069993),(442,14094852772111974023247),(443,139100368904339),(444,702640713217089569),(449,92918531563606),(450,131956697145430),(452,1878069769794920477),(454,92367097831510),(455,16980017204),(456,5940558737149315285022),(463,80273342496835),(465,126451958194262),(466,126451958071337),(467,126455112474708),(468,887298196832829572),(469,896305396087570564),(470,11806353092076122742801),(471,124804368744580),(473,15301525545),(474,125355600846932),(475,6778683433),(477,100615448461396),(479,15302197334),(481,139102852333772),(482,8892109854235006476424),(483,1130528863346401448),(484,9334921801041160978591),(485,127008761110663),(486,1040435979809628319),(487,1032511208379248949119349596181),(488,1827021),(491,104465886920863),(492,869295345141883030),(493,734167012603887740),(497,4612231015561058508885),(498,14647097636781151133702),(499,1531274456545533971),(500,869299194305052831),(501,923326993851793540),(502,869287647486574727),(503,1860055372493676626),(504,932334193106534532),(506,93697322531366454828613654),(507,986377388634980484),(509,119860593524899),(510,4612231013362102345748),(511,77378373722796522057474193),(515,74356059173766546995822742),(517,4612235510914415722556),(521,1099004218327728261),(525,170158797070203461017491916287379673071620),(527,544988887400448032),(528,9445818439365111021737),(529,1153054009516753069),(530,9445818463007295275182),(531,4612235510913945960508),(533,851249055560073248),(537,56826413324834500674486412),(539,207266330976287),(541,114907086069852),(543,12987016787981905403921),(546,9335137994714264223906),(548,210014103412767),(550,125352446582868),(552,4021840605965778468868),(555,74357940935342691024519315),(556,1099005318040944749),(557,1103494072113733764),(561,563016480787718226),(564,563016480787718229),(565,13909236889828251287559),(568,4612235524108890841148),(569,103912238424156),(571,139103522553943),(572,16980410468),(573,103366241058949),(577,1585320401255530525),(578,139103656788055),(584,2535563671855448907461402672087084),(586,210015110176847),(587,563016477566214189),(588,8449478080004202217634),(590,63475357754257671850197139),(610,129757741613220),(612,51509734935509093791522631834990166022),(621,125906229469331),(644,1711473419906539573),(651,13429734148748914294828),(660,131956697145440),(667,210014909030479),(675,131407076245678),(678,4612194978517433884692),(698,1878068121400131634),(730,14020088513050138124341),(732,1711436585126035516),(748,1153060608667254972),(750,1098984424098644125),(752,1720442132025958439),(761,1769950938648330244),(762,1787965337157812228),(763,4612100396326377136148),(766,3318039),(768,1099010815599329485),(769,68727597662268),(771,66526963793952),(772,3547445),(773,4612122915425703477313),(776,1751958533056086060),(781,262470492037476332793191841836),(786,3318043),(792,3318049),(795,51177306242105847302383458256748167174),(803,1783483730447679532),(805,1819512527466643500),(806,1842030525603495980),(814,3383607),(816,3137847),(818,3547447),(820,8412706195644597207197),(822,102770058298488782395449373),(825,2629753),(827,3547457),(829,73752887527039391577047172),(831,33853944789819434383802372),(834,80273342496875),(837,2271904730338006202848682145497134),(838,14610298737421724516418),(839,1026900988382969956),(840,80273342496852),(841,864771401797632064),(842,72539681652918763341316112),(846,37782695435645196773670965),(848,414379000178327572),(854,1134987379439861884),(857,80273342496854),(860,2891897),(862,819735405523927094),(864,1035908187637710950),(868,277331515939669825596911108140),(873,80273342496864),(878,657604719426961424),(880,1040435979809554582),(883,563017031751532604),(884,869298644079460514),(889,864791743903596608),(897,100615448461432),(904,7121289985950399873183),(921,990898033041580186),(938,1139536611954204808),(944,711649014467035166),(957,135802303979668),(961,14021056788617746849869),(963,9076667379610442653865),(964,11363649245956354228265),(965,562997785868541983),(966,77380587534779238151790760),(978,1585329197751181329),(990,9002835366219214913669),(1028,1080989267109290038),(1041,131956697145428),(1046,25636069407),(1050,77380587377132908953485472),(1052,80273342496888),(1054,1098981675319574661),(1068,1153027620096893087),(1075,25636069431),(1091,131956697530489),(1100,1080990366620917814),(1101,1107989974220185750),(1102,25636610110),(1103,210015109963807),(1104,188022327517206),(1106,11363649242107861958661),(1107,25636266046),(1110,3383639),(1111,3416445),(1113,4612235516962065317968),(1114,563009333559468064),(1115,4612235513113774497824),(1120,188022327238678),(1121,1396149973036736534),(1122,1139543212245663908),(1123,3383679),(1124,563000535318757431),(1125,563003283896442909),(1126,83021986971678),(1127,47834460512287),(1129,1067421288924741716),(1131,9445602257235269116061),(1132,3137657),(1133,77380144655277888233537695),(1136,1040437629278322857),(1138,549499634189041696),(1141,3121461),(1144,3416405),(1146,1139543212245663940),(1147,544971293200875552),(1148,3579082729299630407712),(1149,3514721),(1153,25636610158),(1154,3449173),(1159,135802303979684),(1160,210014908719159),(1161,210015110045751),(1162,3407993),(1164,2793593),(1167,106113676853276),(1169,7010478906672380297358),(1170,77380587606845629356540060),(1172,1860034478551121942),(1173,544965795038658580),(1177,1387138925356941332),(1178,9445872508951536042172),(1181,3449175),(1182,104465886945415),(1183,127005405552775),(1186,81919253839900),(1188,105015844151461),(1195,869294245496037512),(1196,3514709),(1197,1085473624411111560),(1199,1384611),(1200,3449209),(1202,25636331582),(1206,564567155771003225575670390932),(1208,1720563079982858262),(1210,1085473624411127944),(1211,1153060605781213341),(1213,1391681012522254396),(1214,1441187618913443872),(1215,1711436584387518493),(1217,208915598770236),(1218,1396151622304153638),(1219,869298093920936096),(1223,549473243091058726),(1228,1139514621721690274),(1229,1878069772278267964),(1230,1387141674270367780),(1232,14020088513049064480837),(1234,1396149973036736550),(1236,1139514621251829917),(1237,549492487027671072),(1239,4612122918174146879519),(1241,4612122915425703395350),(1242,3514711),(1245,68725181423645),(1246,208915598770268),(1247,1396151622304178214),(1251,188022327517254),(1253,4612235510914415558688),(1257,1531305793096949828),(1258,1031427681043259561),(1262,37783433354950489835978772),(1264,711616575517941783),(1265,1711436584052219964),(1266,15385147560759206117436),(1267,1098977826827509908),(1269,563003283292282909),(1276,226505905635360),(1277,1396146124611698710),(1281,4888575759802495228653007577161862),(1283,37783433305410892256747537),(1285,11437274089915827929119),(1288,210014908719135),(1289,1585335794821406752),(1292,77378373754332164943773841),(1294,4612068869480053448724),(1298,869298093987987519),(1300,77380144655275140729553056),(1303,14020088499304699273269),(1305,563003285909782560),(1306,9335137974922383736992),(1307,1040435979809603759),(1309,75564874335441879278280861),(1312,9445872513900143747260),(1314,15435874387),(1315,562997787881824287),(1316,5213094309532466471032427897823368),(1317,124807187701924),(1321,1067447680156934276),(1322,1139516821281816738),(1323,131956697145385),(1327,7121289989798958989471),(1330,1107986125795221654),(1332,9445602261084432236694),(1339,125355601207437),(1340,1085473625552068770),(1344,1585320401255964704),(1345,3579082728198776291348),(1346,1026918033095172228),(1348,210014103330847),(1349,981897982156210240),(1350,1098981675453816980),(1352,77378373745324965554774164),(1355,1711436585461653596),(1356,869298644079050780),(1357,1139516820879220884),(1359,1139516820879220900),(1362,3129451),(1364,25636118587),(1365,1085476375001964680),(1366,14094897806459651350560),(1367,108312969494662),(1372,61964717119179488180207756),(1374,7748142939086975578280643652861996),(1377,626471413061253001856599474333),(1384,15385147574503101579341),(1385,563003283762044957),(1386,563003285909766176),(1387,1031430429688086685),(1388,1135026966690889852),(1391,9445602263833278390417),(1392,9297978721614351212598),(1393,9445602259978812637200),(1394,1098984424098521116),(1395,74357461319984127709347974),(1396,462799306899207946952516221462738133770261),(1400,7674638256168252850309),(1401,12618334142725221965909),(1402,3088737),(1403,1585320400853147677),(1405,1040432131183132807),(1406,13909236889828251312135),(1407,3579082729299630096406),(1416,74357424264358147300638888),(1417,210014909112399),(1419,92919471194260),(1420,544986138151632964),(1423,1387141674270367764),(1424,1396151622304153622),(1425,711654512695975969),(1426,9002898420463094104198),(1427,391859901187940374),(1429,67),(1431,29319845718422569682706454),(1432,29319845718422571293335581),(1435,1031427680908943508),(1436,3539065),(1437,11363577188362316300317),(1438,87971467542661),(1440,4612231000717047078932),(1442,92919739514929),(1443,58337644489923968843964578),(1444,15385134050509878386741),(1446,11806353092075787255839),(1448,22951944259),(1450,11363757329598631878676),(1451,68727597441079),(1452,215421516141055859897210675204),(1453,544971293066657824),(1454,132506654990502),(1455,1441187618913443888),(1456,1396151622304178198),(1466,1107986124788383891),(1472,1031424932129833108),(1476,1031424932129874068),(1478,767606847874518221259964399634),(1480,99515802632276),(1481,86321663098964),(1486,1040435979809603750),(1487,262470492037476332793527459884),(1488,87970997764231),(1491,563010433071095840),(1492,711647912471830561),(1494,14020088513049064284205),(1495,87970997764241),(1496,15385147558008279416877),(1501,193520556679200),(1502,77378373745326065670439072),(1505,86321663099000),(1506,1035953270835585078),(1512,8892123365033083240584),(1517,25637150845),(1518,262474118076930293647676858374),(1520,135802303979653),(1522,15385147574503235821645),(1523,1108020211259728022),(1524,11437445230550093045801),(1527,32040297805993102333558828),(1529,2251609936497483573855380341899308),(1532,73753182891143742128226472),(1535,11437445232199360487465),(1536,14905446628856040955950),(1544,860288145685758111),(1545,391859900516835359),(1546,25691666153878105062809606),(1551,981897982155915292),(1555,869299743725289634),(1562,8449478080004202184840),(1568,860288146021327007),(1573,1824030971037630470),(1575,87421308928120),(1578,1540278907021221919),(1582,815247201072857245),(1588,132506520756388),(1594,135805055344773),(1597,3579082728200118861844),(1605,74356059173768746018832504),(1606,5903674257301467857016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2651418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd456883e30611 0x24ec46082e68623 0xb9e38587070cca 0xa6c30d813105f9) (w 0x2274252841906be 0xc9c48988671206 0x231c3eb87e50c0e 0x8dc37688fb0dc6)) (q (w 0x166c37288af137a 0x1f4c2cf84710912 0x1fb43ed87eb055e 0x294a098c7df071e) (w 0x24c3b2424b8496 0x2ebc06b86b28127 0x2ac0b0808f00fa 0xcec1c582270152))) (q (q (w 0xa741c6407d8f2a 0x23c02f80a910b6 0x10d406b80df0d66 0x2924374416180ea) (w 0x72c15183848537 0x233414d82d30726 0x10d403a8161175e 0x1f43b287950676)) (q (w 0x10d4390876500ea 0x20340b7817d02e6 0x23ec57b84a9094a 0x1f642887430916) (w 0x164c158822314f1 0xeca0b0c29f0672 0x30416b858b1482 0x5bc1a485931506)))) (q (q (q (w 0x5841ca8851073a 0x1f043ca85e70672 0x24d43c642af907e 0xcc423e82ae8663) (w 0xbfa157c3390bce 0x30403c897504d2 0xabc41f848b1506 0xe743a1834902de)) (q (w 0x5844288977072a 0x1e542c983390bce 0xca447083a284d3 0x24e35c8092855f) (w 0x25c21a8a030e41 0x28cc2bd89af02ee 0x14c1a482fb0fea 0xe4c4c3885505d2))) (q (q (w 0x64c272877b162e 0x1d94049874301ba 0x25d44ab82af0e22 0x217414f879500f2) (w 0x9a4038883f0912 0xe0c107405390a2 0x14c42984db0382 0x11c44284053853e)) (q (w 0x12b41168bf28127 0x9544b2882d1776 0x231c47d809f0892 0x1bbc37186ed0cee) (w 0x27e1ac817911ee 0x4c212ac0cd16a9 0xce409842698dd2 0xbee20189a0855f))))) (q (q (q (q (w 0x89c37481c705a5 0x122454c42ff86de 0x122c427434b8e82 0xd2e1a5848f06af) (w 0xcce2be85850665 0x221a1b7c0490361 0xc22046c059011a 0x3dc059430986ea)) (q (w 0xce40b0839c86fb 0xe2e1228324870b 0x11821c6c97f0e9d 0x23ac5d6438f8912) (w 0x182408843a184d6 0x674350869f0522 0x113c0eb848907ca 0x100428b41118556))) (q (q (w 0xe8e2448c7b13ba 0x145c5f28401016d 0x241413f40b78912 0x60c37d8439087a) (w 0x2dc45a85b31166 0x1b2c1d180c7019e 0xe840eb81110c5e 0xa24595859f1826)) (q (w 0x2de24482ab089e 0x15b421283dd00a1 0x11c0994051853e 0x26ac190831304ba) (w 0x2e9c57f80c7019e 0x45447c859f15aa 0x2b52088c489089e 0x1c418583370696)))) (q (q (q (w 0x9fe0b288908267 0x14e40ed825104c1 0x212a0edc35f04ae 0x168c37342518002) (w 0x8c0d842578626 0x22b4024899d0592 0x1b8c24786650c12 0x166c15386e70dde)) (q (w 0x216c2cf84710556 0x101433f41b19126 0x6c60d8889084c3 0xdec27980b710b5) (w 0x22444258893110a 0x394450885a816f 0x2dc3e680790226 0x6c4191874f0326))) (q (q (w 0x166c37188ad1126 0xb0a05bc8911096 0x101401384bd007a 0xff423280b308a6) (w 0x35406d892b071e 0x1b9447884890182 0x12f433f403d8b36 0x24ac1fe8465004e)) (q (w 0x36e2cd86e511e2 0x1d3c425803d016d 0x224444981b10646 0xf4128885a807b) (w 0xc8c249897a807b 0xf443440b784aa 0x105c0be8694807b 0x181c4e38b590f06)))))) (q (q (q (q (q (w 0xf8c41988a1094a 0x23ec37188ad115e 0x23c40ce80250dda 0x113c58c859b0dca) (w 0xf412888930912 0xf642d889110d2 0x6fc1b283ed06f9 0xf442541b185a6)) (q (w 0x116c2068ab8807b 0xe61698039164a 0x9fa12ac0791869 0x2d1c24c427f80aa) (w 0x68413f828993aa 0x1661b8805884ff 0xf4400813104fe 0x4c413f88871122))) (q (q (w 0x9fe01e88011122 0xca161c2bf0165 0x33442d8251022a 0x64c3a7816f10d2) (w 0x212a1a5c27f1096 0xffc39581770222 0x6842f489eb0e9e 0x224c4348833110a)) (q (w 0xf4400885b04a2 0x87c52b434b8696 0x1ba45de83970f9a 0x216c12885e914d2) (w 0x221a10fc8910342 0xd2c13f405980b2 0x2360d0808c84ff 0xba0d0c0d50719)))) (q (q (q (w 0x6840598c7517ce 0x3040ce89590dfa 0xdb409c8b170206 0x4c4128889310d2) (w 0x216c425808d043e 0xbe44880fd031a 0x7c459e82c305dd 0x26ec0b2874f0b32)) (q (w 0x4c4449884b005e 0x216c10f82eb04a2 0xdb4448818d01fa 0x58a017c7711002) (w 0xba046c167085e 0xbaa017c03d04fe 0x80a01ec04d0096 0x113c597404b843a))) (q (q (w 0xec14c83928207 0xcc20b1c36d01fa 0x5962f381450672 0xc844c18233059d) (w 0xcdc0c48a5e82cf 0x29e40f98b108343 0xdb419b81a1051e 0x1542ca8ae502b2)) (q (w 0x71423d41598262 0xcdc58b896c8343 0x25143a0819315ae 0x4c423e8489091e) (w 0x1c94279871483e7 0x2c8c56b80a502ee 0x5bc15b8b17175e 0x10c457d8546843f))))) (q (q (q (q (w 0x92c2b48271013a 0xa8c22581970152 0x37c06e810f1646 0x7cc303816f043e) (w 0xfa204ec131056e 0xa8c22580750536 0x13b4393410f831a 0x73c0ac817d0e2a)) (q (w 0x243c5f08299053e 0xdb444d84730726 0xf34303802f0262 0x7cc0c68a29021e) (w 0x2741b682eb034a 0x27609882b7005e 0xba4374810b0725 0xa7c4af825903c2))) (q (q (w 0x742448102821f 0x39415983bb0ec2 0x40e07c80ff01fa 0x56657f844f0769) (w 0x65e244848f0e81 0x16540cb8159077d 0x41c0998159951a 0x41e072816f0326)) (q (w 0xc2c19b81970dcd 0xa8c59141338b3e 0x71461381590726 0x40c00780df08f6) (w 0x2272081c0fd01ca 0x1c244de85b70716 0x11b435189b5115e 0xf7c1e083bf0b3e)))) (q (q (q (w 0x126c0e7844700de 0x50409684750436 0xe4169847d14ee 0x4bc56b80dd0cd2) (w 0x43c08381330206 0x39407e80ff01f2 0xbc1bd8071013a 0x43201cc131056e)) (q (w 0x5b204ec34f00aa 0x1e6404e837104aa 0x434144816c813b 0x272081c1310f32) (w 0x249201cc1310072 0x4fc0e785210846 0x5840b2883d05e6 0xce454f8a9b070a))) (q (q (w 0xb742f38593028a 0xbc09882b70072 0x166c57a80ba8073 0xdac222834f08fa) (w 0x309c29085d9005e 0x36204ec02f0bce 0x148404e842500f2 0xbc2f38c2714f2)) (q (w 0x54a04ec36b06ce 0x295404e40bb850a 0x215204ec36b0176 0x77c42840d9890a) (w 0x27421080bc820f 0x43601782f30bce 0xe5414c810b0dc1 0x27408685e7146a))))))) (q (q (q (q (q (q (w 0x112c04c410b805e 0x15ac17a815d009e 0x7b4058858d04e6 0x13e2cc825f0a7e) (w 0x2f414785e7146a 0xbc0858a55013a 0x160c2c681f48133 0x14640928bf90ace)) (q (w 0xe416080990b22 0xa3c19e809d0bce 0x266017810b14aa 0x7bc027851900a1) (w 0x29541478099106a 0x179c01c82c10216 0x13e05d809d005e 0x1d0a028c48d0401))) (q (q (w 0x1c204cc7410002 0x276185833915aa 0x2062058c36b146d 0x11c1a040bb805e) (w 0x42e4e389031142 0x1a8a086c17d0409 0x84c39d410f9336 0x4b60238c14824b)) (q (w 0x4be000819d0065 0x6b422f80250215 0x1bec45688c7120a 0x153422784890dea) (w 0x4ce02282108217 0x18245b089bf0596 0x4fe15583530cca 0x23c45938ae90339)))) (q (q (q (w 0x244c46487050632 0x516244844f1656 0xb820a9c31d1191 0x4ce15582e30266) (w 0x7ea073c0e703a9 0x1c2c48941598556 0x106a0acc31902b2 0x5761638b2b0642)) (q (w 0x5861b081731355 0x42e244810b152d 0x2820acc35302b1 0xc743a140a1896a) (w 0x44064165901a 0xc345ee419d9016 0x18240ae82e4838b 0x2b7a0aec2ab0cca))) (q (q (w 0xfbc34b41cf853a 0x29e0538af083ab 0x28ea0efc3370261 0x7b619b82b906d2) (w 0x1a320f7c0c10a99 0x11ac2fa86370a26 0x15bc2d080c30192 0x2ec43738b1f0b72)) (q (w 0x1bbc30482ab0646 0x181a061c6e5115e 0x1b9a064c48f02e6 0x22b419180c3033e) (w 0xf8c18240c38dc6 0x67e244859f17ca 0x12540f9c2fd0c35 0xc9c11b8363029a))))) (q (q (q (q (w 0x227437384a9094a 0x22bc244859f137a 0x20b437688fb0dca 0x5362cd86e3118e) (w 0x7d61cd8295072d 0x113c3e8821d033d 0x231c3e08253138e 0x166c37286e3115a)) (q (w 0x67e3e787c30a92 0x7ee44e8b9f042d 0x4c2100c3cf13c9 0xc642fb40dd81ba) (w 0x85e15d81308423 0x89c4b889e10fe5 0x22b43c88349184e 0x134c233421d918e))) (q (q (w 0x2a2a10fc5e5114e 0x8ce60f8ad9063a 0x4c20dcc1b90261 0xb54098424b8bba) (w 0x9ce16c813084e3 0x4c213fc2d70261 0xcd409842858652 0xa3e16d81308513)) (q (w 0x4c214ac2d30261 0x37c09840d781ae 0xa662c9813081bf 0x4c215dc5950261) (w 0xadc09841bf837e 0xae615c8130856f 0x4c2167c32f0261 0x71c09841c18382)))) (q (q (q (w 0x72e0e58130838f 0x7420e6c2c10399 0xb4409841d18582 0xb4e1a2813085a3) (w 0x4c2015c02b0261 0x279c09842d58686 0xb664cc813085af 0x4c216dca650261)) (q (w 0x292c09842dd9432 0x88e111813085cb 0x4c2174ca9b0261 0x2b8c09842f5951a) (w 0xc1619d813085fb 0x4c218ecb370261 0x2e4409843299522 0xcc63998130865f))) (q (q (w 0x4c219acb890261 0x136c09843379702 0x49e09381308673 0x4c219dcad70261) (w 0x275409840bf817e 0xd063bd8130867b 0x4c21a1cc5d0261 0xddc09843458eaa)) (q (w 0x7e00f81308697 0x4c203dc07b0261 0x19ec0984365879a 0xda61e3813086cf) (w 0x4c2137c2c104dd 0x11ec098405580aa 0xdc63de81308583 0x4c20d8c1b10261)))))) (q (q (q (q (q (w 0x864098407d80fa 0x14e02981308433 0x4c202cc0590261 0xccc098429b8536) (w 0xbfe17f81308667 0x4c20d0c1a10261 0x9540984105820a 0x27604e813084ab)) (q (w 0x180a098c1ed0261 0xaac59d41ed8926 0xdf625a841286ef 0x24aa1c2c3030b35) (w 0x13221c5c0cf035e 0x30c252435b86b6 0x1b9c376850511f6 0xc8c595848f0b36))) (q (q (w 0x1d8c00087648187 0xae4167828e871b 0xa60148268859f 0x22b4494811d08d9) (w 0x874371411d918e 0x179c2cd8105072a 0xabc3c882551046 0x13bc421421d909a)) (q (w 0x1e4412a88228737 0xa7c10e43a1909a 0x89210ec83f0742 0x10841a4825903a6) (w 0xd21d0c5e7055e 0x1efc157879105e6 0x212a01ac59b0742 0x87610e87bf0366)))) (q (q (q (w 0x77c3a08197140d 0x17a417e83970616 0x213c44e859f0692 0x23643b1818d043a) (w 0x20fc1538841109a 0xbf6274884a843b 0x9ca019c0010065 0x36a1d0c5770b0e)) (q (w 0x167c244846505f6 0x14e029885a81b7 0xbd43a881730139 0x27615b82bb0676) (w 0x214217dcbc30225 0xf2446d43a38912 0xaca0fac5e703ea 0xc6410042b3824e))) (q (q (w 0xe92100c4890422 0x27c2cd43b380aa 0x208442b8851076b 0x85c13f43c790ba) (w 0xf3647b885c8793 0x217a1e7c17910a1 0xe0c1a280dd02ca 0x596185831d0672)) (q (w 0xd4c3fa83650749 0xf1c3b2885d0692 0xd960bf8850868b 0x3743a18345079a) (w 0x44c0b7825a868b 0x23343fa86b300c6 0x9fc0e582b7042e 0x217415d8345052a))))) (q (q (q (q (w 0x233212dc3c70616 0x86414a81130396 0x62c03a80a9011e 0xa0442d87210896) (w 0xc2c12d82750506 0x1f02047c3c70eca 0x23e1bd808f02ca 0xdfc1a4893d04f1)) (q (w 0x1bbc33b8b4506f6 0x23c42e82190b36 0x2a619c83830382 0x70419c83831689) (w 0xdec33b827882cb 0xcdc047885d1672 0x2a60b281c10152 0xe020b2c67310b9))) (q (q (w 0xd440b2818b879e 0x2c82005c00b119a 0x3942cd86ef0cca 0x2c10c82730552) (w 0xaec42e808f0fea 0x23341a8818a8017 0x1fd4047800b0396 0x2e42e86730566)) (q (w 0x1d0a0b2c08f12f9 0x17602e80dd06ca 0x2e005816f175d 0x1d0c02e81710ec9) (w 0x59400580dd0432 0x1c8414082788017 0x1f04047837b0016 0x217433982df0152)))) (q (q (q (w 0x2c1d987f48017 0x2e42e80a90f82 0xfd202ec4f50071 0x1acc031811301ca) (w 0xaa410b82950396 0xaec06e824b03be 0x2172031c00b101a 0x18c047c6ed00fa)) (q (w 0x166c41f86ef0cca 0x13a401c406390ba 0x2c406805510aa 0x23c2cd40a990ba) (w 0x18c0c9885d107e 0x2c40680a90fea 0x18e24786e68017 0x59a047c15b0155))) (q (q (w 0x143c05a40a98182 0x1b8c4638bda82b7 0xe1a0b3c59b02cb 0x1204254415582aa) (w 0x4d618681348317 0x177a10cc22b1339 0x1b8c05a88c70a96 0x167c3e1859b0912)) (q (w 0x67c3e682530fa2 0x24520cfc7bf0f9e 0x114461422b8402 0x15c45d84045934a) (w 0x5160a280328497 0xa52129c9d3051d 0x17844d2425b837e 0x9d61af865d118e)))))))) (q (q (q (q (q (q (q (w 0x67a13cc4f5033d 0xcf40cf428189d6 0xa3e1a983028507 0xa961af84970549) (w 0x1d4a154cae10fe5 0x248a159c19706ae 0x26e0c2808d0136 0xcde38f80010e41)) (q (w 0x21742778053077d 0x67a029c00b10a6 0x77c14a420f841e 0x15ec2c6827e8673) (w 0x7060e0819e867b 0x9ca19cc0dd0671 0x68210bc0d7042e 0x5843b841a18512))) (q (q (w 0xb021a2c8010e9e 0xae44a441cb8396 0xce419d839d072e 0x35c1e442c18326) (w 0xa8c00f85e88673 0xc141138711052e 0xa5e1218032803f 0x5a21abc1ef00a5)) (q (w 0x454350816f02fa 0x9740f941698912 0x8dc1ae8151083a 0x2b5445b87730d6e) (w 0x26ac4728aff11f2 0x5bc0c68a13116a 0x113c24488371112 0xd3410141518b3e)))) (q (q (q (w 0x8dc17b841d04ba 0x239447c8ad50a22 0x113c24488b51356 0xa7438841f38b3e) (w 0x7f414d401f803e 0xc1421a801f175e 0x4dc3b9872d084e 0x5440f9817302fa)) (q (w 0x20dc3d88889096e 0x5a406280cb0b3e 0xf44627816a803f 0xa140ef8029014e) (w 0xb742f482690122 0xa6157818d0f62 0x1d440be848f0855 0x246157889503be))) (q (q (w 0x1cb401484350815 0x89c2cf848f0122 0x77c14488950ea2 0xa63d8830b055e) (w 0x2132048cc4f175d 0x23c404880c1025e 0x6841a485e30e0a 0x225438883930b3e)) (q (w 0x14c0c685e70546 0x17a2048c7b1060a 0x1ec41828091055a 0x442640918052) (w 0x63464640a780a6 0x3ee07d8ba0818b 0x1de0c6819f00ee 0x6e40d8829f0e21))))) (q (q (q (q (w 0x13020b5c2950346 0xea438883970ac2 0xaec0e382ff0166 0xcf40c6807701f6) (w 0x1de14a81a302d6 0xf5452f8ae70179 0x3dc15d8113150a 0x63403b80130672)) (q (w 0x5ac19e8341052a 0x158402b80bc8027 0xa642f485630ab6 0x9ea02bc18d072e) (w 0x29e42f48001043a 0xe5c02980570446 0x1c4408980fd031a 0x6840e5802b044e))) (q (q (w 0xcf41a0818d0026 0x4e14a81a302d6 0x1d4453c83690261 0x21dc1cb801f0bd2) (w 0x6840e582270e22 0xa540d1816b031a 0x2134053807100a6 0x7ca00fc01310d6)) (q (w 0x5f40b4802b8196 0x2fc15d875110ee 0x31462780ad0672 0x1cb4038884d003e) (w 0x22244358091014e 0x4e0298b2b0026 0xacc59880950175 0x16429480f31012)))) (q (q (q (w 0x7e1bd8823089e 0x1d443b984891661 0x113c019886b1006 0xba410e87f280af) (w 0x1de03880530066 0x1d3c2cf848f0689 0x15c426409590d2 0x5cc0c8405780a6)) (q (w 0x1dcc3a8884d10ee 0xbd415d886b1122 0x7a02bc07700ae 0x15c02982f50576) (w 0x15a053c0770b62 0x14c03b85b1003e 0x7c18e8278803f 0x1dc02b80a7012a))) (q (q (w 0x103c0e78086803f 0xcc40a0803114ee 0xb0413683290436 0x7c2f48193052a) (w 0x15e1aa87f2803f 0x14c00f800105d2 0xa9c3fb401f8026 0x123c0b040778ece)) (q (w 0x167c40187730ea2 0x21340a88876812b 0x1dc02940a790d6 0xd8407782e680ef) (w 0x2f63b187f3113e 0x1c1c0b7893b15e5 0x12242cf85e31466 0x2b4015891e817f)))))) (q (q (q (q (q (w 0x1da4146893f0ec2 0x454595876d0ee6 0x80a015c05302de 0x8dc17b841d099a) (w 0x2b5447c802b06c6 0xe4c0b788b5174e 0x113c24480bf0692 0x96414f81d3017a)) (q (w 0x14c2a4831d04b6 0xae00f801300ee 0xbdc20e83ef0405 0x23e411b825d0d6a) (w 0x22d45d38a1315aa 0x1224227816f1466 0x191c06585f4815b 0x97417b8325008e))) (q (q (w 0x2bfc05784ff046e 0x22d45d38ad511f2 0x12242278a33022a 0x2a140068b3c817b) (w 0xa8c15c8b230676 0x342006c1a314f2 0x2bc0128137008e 0x90c2db88a1138e)) (q (w 0x23c4457893b025e 0xd242f187050e0e 0x2b405e800d0726 0x14c595837b0912) (w 0xac02b859f0a92 0x7c0098077052a 0x1ac381400d80a6 0x1cb41518baf0896)))) (q (q (q (w 0x2f40b981770ea2 0x21ac3b980a7109a 0x3417a80390576 0x14c2a48b2b06f6) (w 0x9ea006c01f0026 0xcc17482ad006a 0x7c029800d00e2 0x4e014886a801b)) (q (w 0xabc03881df0129 0x1cc200fc077001a 0xa630182a7091e 0xa439d8ad30eb9) (w 0xc2c0298077003e 0x34157807103be 0x77c0cb8472803f 0x4c00682af00e2))) (q (q (w 0x210200fc00d003e 0x7c3a2886b03da 0xabc03881df0616 0x40c435401f801a) (w 0x343cc82690162 0x2b52014c01f056e 0x44c07e877302e6 0x7c15780710616)) (q (w 0x29c00681df0ea2 0xa40cb805300de 0x340ef82af00e2 0xd9c2bb8c8a8057) (w 0xadc00682890056 0x4c3b9402b803e 0xa40cb801f013a 0x340ef82af00e2))))) (q (q (q (q (w 0xdc438140138056 0x4c3c383d90aee 0xadc00687b104d2 0x152401c400d803e) (w 0x4e00f833500b2 0x34009805d033d 0x2443b9400d803e 0x4540be81730e5a)) (q (w 0xab43a8884d00e2 0x304029803910d6 0x452009c00d01ba 0x63402f872d02fa) (w 0x22b462a801f8ee6 0x200c41c812f0d2e 0x37c060886b0ea2 0x2ec00680d701ba))) (q (q (w 0x14c019801306f6 0xa040cf84ed0053 0xac1d3884c8057 0x1134426402b8996) (w 0xe601581a704aa 0xa45e28a470519 0xb4438880390066 0x4c082829f12b6)) (q (w 0x34029837b0176 0xac12a80790996 0x138c43b4029834e 0x69c015825509d2) (w 0x246409740298052 0xac5a087448057 0xcc00680dd0182 0x67a015c053089e)))) (q (q (q (w 0xd5c019403980c2 0x7a023c00d00a6 0x2ec00988031662 0x113c060837b008e) (w 0x124c06b80df1072 0x3406e802b0ea2 0xac43580530066 0x7e15b82488027)) (q (w 0xe6a015c0130365 0x1e44015819f04aa 0x12a2015c013109a 0x63402f871f02fa) (w 0x324376876311f6 0xd403882b30b36 0x1fcc015884b1082 0xcbc4268845003e))) (q (q (w 0x3406e8013128a 0x82c0cf400d8052 0xa64ba819e8027 0x1d82015c02301a5) (w 0x1d1201ac73100f6 0x5fc00e404780f6 0x113c50e401d8da6 0xbc42bb82d680a7)) (q (w 0xadc01e804d1822 0x1dcc0bc886a80af 0x5e43b0405981fa 0x2ea40ba405d8da6) (w 0x5e4023834e80bf 0x17c02c812702e2 0x3f407f80f900ba 0x5fc01a80a4808f))))))) (q (q (q (q (q (q (w 0x17c02c80470ece 0x3fc07c805d024e 0x5ec3a2403581fa 0xb6c1a183790e46) (w 0x44c033802d0742 0xdec0a3816f01be 0x1274369402d806a 0x374089833300ae)) (q (w 0x2ebc3914047828e 0xb4023874502f6 0x1661bd816f006a 0x41c428805300e1) (w 0x1d1402c80c11082 0xdec0b78767008e 0x4ba023c02d006a 0x3043a1844f03aa))) (q (q (w 0xadc57d8749128a 0x7404c807101ba 0xb401a80dd01ae 0x1d41bc401d82fe) (w 0x11c00e816f0226 0x127436e4053806a 0x14c5d7805f00ae 0x60400e81130666)) (q (w 0xdec0a3816f008e 0x2eba00ec02d006a 0x5e402f874501ba 0xd400e814b02e2) (w 0x13cc41c401d82de 0x1a3c1d4895f033e 0x2ab40c58abc805b 0x1bf41938308806b)))) (q (q (q (w 0x256445688c70d6e 0x113c237869711e2 0x31a43ca83fb052e 0x69427687a116ba) (w 0x1a4441c81290b3e 0x1b4c1d483b10d0a 0x2abc01688c50d5a 0xf0a016c0b3075e)) (q (w 0xf6c1f883eb07ee 0xcc42340478d5a 0x15e305803280a7 0x127202cc11905e5) (w 0x454019405d8202 0x186006833280bf 0xca033c69d0065 0x6541ff406b9426))) (q (q (w 0x1de0c6816280df 0xca002c005080d 0x13fc364407b8216 0x2561f180328123) (w 0xca04ec5010d15 0x6bc00340a58222 0x29e149819e800f 0x67a056c1bb033d)) (q (w 0xa1c0cf40b18372 0x2fe14e819e817b 0x67a062c29f033d 0xa2c0cf40c98542) (w 0x1ce039819e8197 0x67a03cc079033d 0x6fc0cf406d80da 0x34e0f0819e81a3))))) (q (q (q (q (w 0x67a06bc1e3033d 0x7ac0cf40f383ca 0x40e0f4819e8203 0x67a082c1bd033d) (w 0x79c0cf410b8386 0x456103819e8223 0x73208cc20d033d 0x2a940fd412983f2)) (q (w 0x4de0398aaa8263 0x8220a0c23d0225 0xbe20a8c1a3034a 0x1a4a0b0c193184e) (w 0x3140a841638456 0x8d41c84151828e 0x4dc04381490b3e 0x8cc06e82950162))) (q (q (w 0x1a4c01680b30616 0xfac24d83f10756 0x16c4006814707ee 0x2b52043c6d3008e) (w 0x2cc09b86dd0302 0xeac3498047005a 0x343698087028e 0x21c24486d2810f)) (q (w 0x21e27980470d22 0x1b4c244815b0981 0x11c043868f0576 0x21e34883af005a) (w 0x21c3488163008d 0x191c14886b2826f 0x76406780c702ba 0x131435e80db0356)))) (q (q (q (w 0x1dc33288f1115e 0x1d8437786e50a1e 0x2d418583210626 0x4dc301814d0b36) (w 0x1a141cf84ed0d82 0x21c01680b30352 0x11c34884890d1e 0xf7a043c4f30da6)) (q (w 0xeac01680790876 0x2cc0a880470912 0x20e43698691010e 0x21e0a98144805b) (w 0x309a059c0790025 0x2b60098b9d015a 0x3d43198003036d 0xc3418a85fd0c22))) (q (q (w 0x77416482cb1802 0xaac170813305c6 0x2c7a001c6090cca 0x40c03240db8632) (w 0x19646388ad0b32 0xb207ac0390059 0x40c01440f781ee 0x2184279852902da)) (q (w 0x4ec15e80ac826f 0x4c05380bd03a2 0xa52056c1030232 0x4a06fc0df01a2) (w 0x4620a3c20f03ee 0x52617582f1060e 0x113c083846310d9 0x4a0a8c86b1082)))))) (q (q (q (q (q (w 0x3e436981370216 0x218c081886b01fe 0xc043b340ff82a2 0x40c2cd84370606) (w 0x29c08c413790c6 0x40c3cc80ff0442 0x54409b880f10c6 0x3fe435810710da)) (q (w 0x1b401680f916e9 0x166408180ff0072 0xbaa07cc15110c6 0x3fe083886d02ce) (w 0x3e643584f301f1 0x166c371815f01fd 0x2284420413790c6 0x21ac2cd86e3115a))) (q (q (w 0x192c62586d282a7 0x8841778229057e 0x54c07280ed01d2 0x203c1a4813703e2) (w 0x284444e8245105a 0x167c4328799104a 0x166c37188c70b32 0x41c436815110c6)) (q (w 0x7241be40e990d6 0x21842bf82bf0da6 0x3fc0f8803b01f2 0x21ac074876701fa) (w 0xbba01dc15110c6 0x1d9c07e803b02ca 0x218c2cd859901d2 0x21ac083886d02a2)))) (q (q (q (w 0x34488880e8077 0x1b8c463859f01d3 0x21b401d87f70b36 0x2fba076c86b020e) (w 0x125c13a8b4910ce 0x12dc420844f01da 0x1b940a8859f10ca 0x1fdc2cd86e3118e)) (q (w 0x21ac083886d0076 0x167c288818e81db 0x210207cc64d0daa 0x219407c85b30922) (w 0x218446386e5115e 0x1b8c13a849701da 0x544412859b0b3e 0x1fdc435810710da))) (q (q (w 0x113c42040ed8076 0x231c45680ed06ea 0x41c436859b0dc6 0x1b8c463886710d6) (w 0x21ac01d87f70b36 0x166c37188c701d2 0x21b42cf803b0fee 0x24ca01dc86b020e)) (q (w 0x1a012c027004a 0x19944958b1f0626 0x9e2cd86ef0c12 0x23d2074c1490025) (w 0x44401440ed896a 0x2c410740f98072 0x13606b804d0276 0xac428c826700b1))))) (q (q (q (q (w 0x136026811480b3 0x6c00b80110059 0x5e036802c8023 0x214200dc2bf0072) (w 0x5c107403b8076 0xd0c16780cb009a 0x70415d821701ba 0x23ec0cb84a8802f)) (q (w 0x202c3a0817f0dda 0x22b4332836e809b 0x66401182ab0dc6 0x166c377860901b6) (w 0xec42c682528163 0x143c15d84c50986 0x22bc4f1838e81ff 0x216a09bc48911e2))) (q (q (w 0x600080d909d2 0x83a0a4c0cb041d 0x3fa039c0bf00e6 0x8b40e240bf8616) (w 0x2d341278381008a 0x3fe505817906a2 0x31e06380cf08a1 0x4620a8c2b904e1)) (q (w 0x11c2065c0cb01e6 0x191a0a9c3130b46 0x2cac1f385f504ae 0x9f418d8b5a82b7) (w 0x20e041812882bb 0x6400780150059 0x1b4085820e801f 0x661918062802b)))) (q (q (q (w 0x18e007818d03e9 0x185c23280250be5 0x2cac0228b8d0266 0x83a012c3e70556) (w 0x47c04d4105820a 0x42e0c983928137 0x47e13587890121 0x57e164822f0595)) (q (w 0xee463480850105 0x203c244881c8107 0x212a0b1c80b010b 0x21120b2c8930912) (w 0x4ea0b3c8830912 0x3c113413b801e 0x5ae00788d682d3 0xcaa0b6c00f1351))) (q (q (w 0x3c16c4171801e 0x5d60078a7882e7 0x309a0bdc00f1585 0x3c608418b801e) (w 0x6460078342831f 0xac2037c00f00dd 0x3c0214195801e 0x5e00780168087)) (q (w 0x2b20b0c00f02c1 0x3c02c40ad801e 0x1660b48396801f 0x5c20b4c4330275) (w 0x1de25a807704be 0x5ac0c480a700b1 0x28dc00a82c280b3 0xf2c071836b017a))))))))) (q (q (q (q (q (q (q (q (w 0x38e2cc8103096a 0x5c20c4c2ad1129 0x1660b58059017a 0x6ac21f80730e59) (w 0x33409b82cd0d6e 0x228209bc84d0912 0x167c4268489021e 0x5ae4f58750821f)) (q (w 0x43e0c4810f10b9 0x22e42c808b02e1 0x44a0b8c4891099 0x21343a8819303de) (w 0x1e4072885d026e 0x30416641378312 0x63442681710226 0x5ac0c982fa832f))) (q (q (w 0x1dcc077880301f2 0x31410781ab032e 0x1e40c481371122 0x43c072881b10ba) (w 0x219c00382c681df 0x4b2003c2ab01d6 0x29409789c7029e 0x22741228007109a)) (q (w 0x182445688c7120a 0x1bfc37a86fb0cca 0x6242cf81710b6e 0x43c42e8889106e) (w 0x19840ec40eb81de 0x62c1c940ef848a 0x5d203fc2a300fe 0xbac1c982a30136)))) (q (q (q (w 0x26e0c9836d01fa 0x113c2a681d707c9 0x3bc323884d0556 0x17a4045880300b2) (w 0x21744488889106e 0xc8418985b11036 0x3ac0c483230ea2 0x23ec035884c8117)) (q (w 0xd240bb889d0e12 0x200c03783970e5a 0x217418585e90f16 0x64c2d8808b0ee6) (w 0x3ac0c483230ea2 0x74c4c7406f9036 0x1e408581190692 0x1d44037830b018a))) (q (q (w 0x167c40d80eb0646 0x2292045c2ab0312 0x1a7c21e80910c12 0x4bc63d89dd0522) (w 0x75c0c183e50d42 0x21342278489014a 0x1bc2a488370296 0x191c155859f0646)) (q (w 0x22c077864b0c62 0xc4c444832110ba 0x1dca045c0eb0312 0x62442e808b0f16) (w 0xa8c03f80aa8117 0x5dc39680750896 0x26c3b9884d014a 0x222441b808b1006))))) (q (q (q (q (w 0x64c037830b10ba 0x3ac0c483230ea2 0x3c4015406f9036 0x18240da80db058e) (w 0x244c465870b028a 0xaac1a981890632 0x3a2015c85d00de 0x166408182f10036)) (q (w 0xfe1b9803e8037 0x1dcc0bc80a51099 0x26cc096821080ff 0xcc02b83190912) (w 0xac42e814b109a 0x222441b807f00de 0xae435806f10ba 0x15e163812b0595))) (q (q (w 0x1be3ba82a71009 0x220a022c04517b9 0x1404481407f81b2 0x26e13d88048117) (w 0x29618a821916bd 0x1161a98045137d 0x215a055c43d083d 0x92c5d6405380a6)) (q (w 0x38401940db915e 0x40c1eb876481c3 0xc0c3fa834906b2 0x6a074c855051e) (w 0x30c058401b81fa 0xac2cd86e304ca 0x3fc01d40b18076 0x1994024824681d7)))) (q (q (q (w 0xb1c01186e3115a 0x1bbc30482ab0592 0x17a2011c02b0b36 0xc2c1c98397018a) (w 0x2274011891f0692 0x1b8c46382a70186 0x1a2061c02b0b36 0x1cc0cd81ab06be)) (q (w 0x199402486091656 0x2a9445682ab0dde 0xac2cd86e3118e 0x203422783108093) (w 0x22b42cf828f1016 0x22bc28486e3118e 0x1a6015859b0dca 0xf9c57e80cf05d9))) (q (q (w 0x20342278067025e 0xa3c589880b02c6 0x23c42d880690b3e 0x166c37188c70dca) (w 0x8fc02240698056 0x66c41f8133026a 0x3ac1a980a5130a 0x1a40388053033a)) (q (w 0x19dc3328609118e 0xec2cd86ef0dc6 0x11601582ab0996 0x30c433804b138d) (w 0x231c456803b1206 0x167c13a84970b62 0x12e015859b0dc6 0x29613780590ec9)))))) (q (q (q (q (q (w 0x179c4bf806f0ec9 0xe4c1ca891f031a 0x2694185834906c2 0x4640d581d3133a) (w 0x199416f80c5041e 0x1b9445786ef0c12 0x56a037c02b0b36 0x3c40978489019e)) (q (w 0x11404580c3023a 0x16c446386e511e2 0x1b8c2cf8275092e 0x294015803b0b36) (w 0xaac2d8889f0bd2 0x1bc2cd86e3118e 0xec022802b00f2 0x1243d28336814b))) (q (q (w 0x63408980c102be 0x4743b1835f01ca 0xaac01982a70336 0x1bbc30486e306f6) (w 0xbc2cd86ed11f6 0x11401d807900de 0xac052805300e2 0x6ac08080128093)) (q (w 0x30406a82cb0352 0x18241558113167a 0x1bc017859b0dde 0x11401d802b00f2) (w 0x29c018816881d7 0x74c0858013017a 0x233446189fb0692 0xcfc07580e50212)))) (q (q (q (w 0xac2cd86ef0cca 0xe340c6804900f2 0xc602280a500e2 0x10fc0d58073066d) (w 0xaac066848b0596 0x1bb447d86ef0c12 0x1e4037802f0b36 0x1c4022803b0056)) (q (w 0x126024883f014a 0x3ac01880e50171 0x1c402480990326 0x1b8c33288c7014a) (w 0x114015859b0dde 0x1fbc51787f28063 0x1b9437188af00ca 0xac2cd803b0062))) (q (q (w 0x2034074859a808b 0x116265802b008a 0x166c04f801b0719 0x1c4051809b033a) (w 0xec0188b2b008a 0xa4071401b8056 0x11603c8103015a 0x22b4097812d1141)) (q (w 0x53437286e311e2 0x126595802b0b36 0x1fcc03387fd00e2 0xec022807384f6) (w 0x27e00d80310996 0x6c04f80450fe9 0x2c4409401b8062 0x45a018c01b1106))))) (q (q (q (q (w 0x14dc02881310c4a 0x6b40118867054a 0x2cac018878b092e 0x167c01585e31206) (w 0x1fec14788128047 0x38401187f28063 0x23ec28483270062 0x258445788ad118e)) (q (w 0x166c37286e30dda 0x16c4015801b0032 0x87a00cc03b0b3e 0x1b8c11288ad118e) (w 0xd4c015859b0047 0x1c403f809b033a 0x2d200cc01b0032 0x153457e8b19018e))) (q (q (w 0x29140b3859b00f6 0x6c3fd804b108a 0xc601585b10032 0xac2d884690185) (w 0x11423487f2808b 0xec00c802b0062 0xe3403182fc8063 0x1fc019809b054e)) (q (w 0xac00c803100e2 0xc8c16640198036 0x11602480668063 0x12e43d8049908a) (w 0x14601584691015 0x3f401b80a90225 0x182445788c7030a 0x1343b1848d0902)))) (q (q (q (w 0x180c37786e50dc6 0xc642cd804108e2 0x2cac025807900a2 0x6416f802b0036) (w 0x46201bc03b0b3e 0x10617580131882 0x12e0c28b930225 0x242568bbb02a9)) (q (w 0x1d040bf8483062e 0x1e402081110096 0x231c47d80fd1552 0x1b8c376838d0cee) (w 0x166c1da84e90dde 0x6c03f80191656 0x1c40ce803300a6 0x1c4083802b006e))) (q (q (w 0x12401d4037806e 0x6416f801b10f6 0x5bc5e8871e8093 0x1804102810d0112) (w 0x1409c87410aee 0x4141dd818b02c2 0x34c2728843002a 0xbc06280790052)) (q (w 0x124015801909d2 0x1240158469006e 0x13a402740058076 0x14038807f002b) (w 0xac00d8019006e 0xd4c1c2802a800b 0x940628a248033 0x199430488f10bd2))))))) (q (q (q (q (q (q (w 0xc2c37786e500b2 0x534238859b0eca 0x203401d83a30326 0x2cac05b87430032) (w 0x167c2d88857107e 0x24a00cc02b000a 0xac2cf883f0632 0x3340184025800a)) (q (w 0x34c0d581610e86 0x314014820f020a 0x1394274885310b6 0x9440683a300f2) (w 0x20fc01580190fea 0x6600d800510aa 0x13942678a890005 0x199446389bf03b6))) (q (q (w 0x166c37786e30dd6 0xaac42a8857107e 0xac00d800506a6 0x44406a80468007) (w 0x6140208113167a 0x19b41c6809901fa 0x23c401d8079076a 0x166c37786e50c12)) (q (w 0x1442b883f1656 0x64001809b00e2 0x1e403740038056 0x67441f801b0002) (w 0xc00c885100e2 0x26a000c02b000a 0xc0ce8001002a 0x1442a801900e2)))) (q (q (q (w 0x8c2000c01b0056 0x6ac11c4003862a 0x45ff813f01b2 0x1d0a002c83f0cca) (w 0xe64185833f06ee 0x3c03f8be90692 0x6740c685e7032a 0x18243328001000a)) (q (w 0x1641f8071071a 0xc3400184870155 0x6041d68a8104ee 0xac01d80011656) (w 0x23409e80208007 0xf141e1818f02f6 0x1d401f816d00b6 0x3f428c85910102))) (q (q (w 0xe340018337030a 0xec42b8b2b076a 0x8a407340038056 0xef409489a51186) (w 0x8e41c58361105a 0x216c41f800501da 0x1fc02984f51656 0x231c377866509da)) (q (w 0x4038859b0dc6 0x8a410a40058056 0xef4094800700ae 0x219c08e835306b6) (w 0x7fc0768239035a 0x76400282510336 0x199430488ad118e 0x2cac2cd86ef0dc6))))) (q (q (q (q (w 0x13b403f805309ea 0xaac01580710002 0x7fc0ad40058136 0xaac08d838b01de) (w 0x211442a887b02ce 0x19942d884ed0ff6 0x166c37288f10dde 0x242007c02b0002)) (q (w 0x125c0ec89bd064e 0x1fd424481530b3e 0x199427984f5107e 0x23ec37288af0dde) (w 0xac000859b0dda 0x146c2238082802b 0x11f40a181210022 0xc2c4de87630e82))) (q (q (w 0x24420a80c107ca 0x80c0138647000e 0x6b4433811d064e 0x1a40ff80bb123e) (w 0x7644bf89030556 0x167c0ac878b092e 0x13d4595808b00e6 0x182433284ed09e6)) (q (w 0x22b437288af0dde 0x1bb447d86e3118e 0x3c01580010b36 0x1601d8005002a) (w 0x3bc24488f102b5 0x125c57e803b0dca 0x113c1c580710b36 0x21c423c88530ff2)))) (q (q (q (w 0x427980051086 0x19b43a140058056 0x67442d883f0006 0x19dc27a8005009e) (w 0x1b9447886ef0c12 0x42cd86ed11f6 0x115c2ed40038056 0xf0c12082bf0b56)) (q (w 0x25c1de8129155e 0x94446980ed0472 0x164427984f50066 0xf2c2cc80710142) (w 0x13b403f8005096a 0xea003c02b0002 0xe03880070006 0x1d9440680770e85))) (q (q (w 0x20fc0a682010712 0x2cac42b885b10aa 0xc00284ed09ea 0xac000859b0dca) (w 0x16d4554811e800f 0x1d8c03b880b0632 0x115404e8009029e 0xf04233846d0ae6)) (q (w 0x2274193852f09ae 0x240c25a85990e82 0x21142cf897f048a 0x13b427a8b2b1096) (w 0x1bbc3048003000a 0x231c45686e5115e 0x166c37688fb0dc6 0x26003802b0002)))))) (q (q (q (q (q (w 0x36c06782611379 0x24244812f052e 0x1b9447888af000e 0x427984f50b36) (w 0xe01d80030056 0x214c03880450075 0xc421887108f2 0x13cc276800505be)) (q (w 0x2c000c02b0002 0x4c021803c8007 0x51a002c111022a 0x4ea003c02d00da) (w 0xb5406b817302a2 0x401c820f0026 0x4c07981728013 0xb4003806d01be))) (q (q (w 0x2600082170012 0x58c23880bf0169 0x1b94478859f1016 0x206a005c0010b36) (w 0x5240b9400f801a 0x231400382e50072 0x70415d82170472 0x167c09240078002)) (q (w 0x1c038801196ae 0x1212003c001002e 0x1c41a984ed061e 0x254131401596ae) (w 0x167c2cd86e50dc6 0x26c13d82a9089e 0x152425b80150fe6 0x1c2003c003000e)))) (q (q (q (w 0x40e082bb0012 0x64407980128013 0x2d5c00880791132 0x2600081c10012) (w 0x2d5c03884f504a1 0x1c2f68009058a 0x21a003c37b0006 0x200c004c0330912)) (q (w 0x1e0018007109a 0xcc0ce81c10015 0x2e000800d1016 0x2d440983b108b1) (w 0xaec00584ed1632 0x202c0428033089e 0xc000800d033a 0x4003800f000e))) (q (q (w 0x2e0008272800f 0xa62007c00104fd 0x415d40138002 0x5e00082b6802b) (w 0xad200cc00105a5 0x4093401b8002 0x9600081908043 0x152013c0010695)) (q (w 0x403e40298002 0xbe00080608057 0x372018c001065d 0x40e040378002) (w 0x36000800c8073 0x34200fc001003d 0x400e403d8002 0xfe0008216803b))))) (q (q (q (q (w 0x37a020c0010505 0x13b440d40018002 0x1e003803a8087 0x54010803f0059) (w 0xe400280070072 0x2132002c0070082 0x3a010c84509da 0x12007c0c10616)) (q (w 0x8600380290042 0x17c244800f1395 0x167c0038017002a 0x28743a8400f8066) (w 0xea00ac0c1006e 0x84003801d001e 0x10c40940038006 0x140038029001a))) (q (q (w 0xd1c40d40038006 0x233407a8112800b 0xdc00c80270002 0x44668112800f) (w 0x167c238830b00f2 0xdc0c2800700e2 0x20841da802b0eca 0x21442cd86ed10ae)) (q (w 0x20fc406885309e6 0x6006800310ba 0x204423b8b5700e1 0x8a003c00310ee) (w 0x21340ce859b06a6 0x403880330002 0x411d8912801f 0xc26580048033)))) (q (q (q (w 0x4003800f0032 0x6740c38844800b 0x1c40028001109a 0x3da007c0010066) (w 0x9407d8113007a 0x6603c803702ae 0x324225808f0ad9 0x181c0b7817d0e36)) (q (w 0x32c3af80190e7a 0x202c0b18079119e 0x16c40008b571026 0x2442640198006) (w 0x17ac00080191036 0x2d5c40c40198b62 0x1400780191122 0xc2728476800b))) (q (q (w 0x2c01e83ba801f 0x40c2cc803105e2 0x5c007807f003e 0x1c400980330136) (w 0x140008033109a 0x7412688428017 0x3e00184e50ff2 0x940c2803d0281)) (q (w 0x1e411a80cb0eba 0x167c2d887fb0552 0x1ae40354013806e 0xf40594019908a) (w 0xbc403583bb003f 0x19408185990d6a 0x6600b801d0032 0x4600c80130021)))))))) (q (q (q (q (w 0x594032801d13f1 0x16c4008887f1002 0xc18f400f801e 0xbc400f86f28023) (w 0x4440981030b32 0x3e00787ef002e 0x14e428a801b0ae9 0x28cc57f80af0d6e)) (q (w 0x17c0358ba7116a 0x12c4426844f0912 0x7443b88890b3e 0x46001881b1006) (w 0x1664178801f0e05 0x5c00888810206 0x4005800f1006 0xedc23c4005800a))) (q (q (w 0x4002803300e2 0x57401a400b8006 0xc9c37188c7048a 0x22bc2cf86ed11f6) (w 0x206a007c59b0dca 0x3a008c81109e6 0x22b44638b510116 0x3e000859b0dc6)) (q (w 0x2d5c007801d0659 0x174091400f8006 0x61407e802f0226 0x84c40187730ea2) (w 0x12240048015046a 0x4007884d089e 0xc00840098b3e 0x34002800b0012)))) (q (q (w 0x141cd884c800b 0x2600180010066 0x2e4058b571099 0x1e005807b000d) (w 0x2134401801d1169 0x152c45a400b9036 0x210c3fc801d174e 0xe00180071022)) (w 0xc28884ef0015 0x140008009000e 0x3b001a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h28 h44 h47 h52 h58 h59 h63 h64 h76 h92 h100 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2651418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4061,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1016,(R u37 Z1908 37),Z3328⟩,⟨⟨Z288,(R Z4151 u124 124),Z288,Z288⟩,Z1199,Z2332,Z3642⟩,⟨Z550,(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨Z797,(R (R Z1629 u28 28) u64 64),(R u121 Z2935 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4083 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R u37 Z1974 37),Z3445⟩,⟨Z376,Z1227,(R (R (R Z2431 u107 107) u112 112) u127 127),Z3716⟩,⟨Z648,Z1518,Z2794,(R Z3908 u107 107)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),(R u57 Z3111 57),Z4004⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4115 u106 106) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1107 85),(R Z2034 u36 36),Z3515⟩,⟨Z459,Z1288,(R Z2588 u116 116),Z3774⟩,⟨Z718,Z1543,Z2842,(R Z3950 u106 106)⟩,⟨Z924,Z1765,Z3192,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4133 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1154,(R (R Z2140 u44 44) u58 58),Z3575⟩,⟨Z502,(R (R Z1363 u28 28) u59 59),Z2646,Z3854⟩,⟨Z767,(R u63 Z1572 63),Z2900,Z3968⟩,⟨Z967,(R u37 Z1873 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1038 u116 116),(R u101 Z1936 101),Z3339⟩,⟨⟨(R Z298 u69 69),(R Z4156 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,Z2341,Z3661⟩,⟨(R u108 (R u76 Z595 76) 108),Z1496,(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨Z806,Z1640,(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u101 Z1996 101),Z3460⟩,⟨Z404,Z1235,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3722⟩,⟨Z656,Z1527,Z2802,Z3913⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),(R u57 Z3124 57),Z4008⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4119 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u100 Z2050 100),Z3522⟩,⟨Z476,(R (R Z1311 u28 28) u58 58),(R Z2593 u116 116),Z3810⟩,⟨Z723,Z1553,Z2859,Z3954⟩,⟨Z928,(R u100 Z1797 100),Z3198,Z4028⟩⟩,⟨⟨⟨Z179,(R Z4137 u112 112),Z179,Z179⟩,(R u85 Z1166 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3602⟩,⟨Z525,Z1384,(R u52 Z2652 52),Z3861⟩,⟨Z774,Z1582,(R Z2908 u116 116),Z3973⟩,⟨Z971,(R u101 Z1889 101),(R (R (R Z3311 u112 112) u124 124) u127 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),(R u101 Z1941 101),Z3403⟩,⟨⟨Z334,(R Z4162 u124 124),Z334,Z334⟩,Z1218,Z2346,Z3668⟩,⟨(R u108 (R u76 Z609 76) 108),Z1506,Z2764,Z3898⟩,⟨(R u76 Z814 76),Z1648,(R u121 Z2977 121),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1082 21),(R u101 Z2000 101),Z3473⟩,⟨Z429,(R u57 Z1248 57),(R u57 Z2490 57),Z3742⟩,⟨Z674,Z1533,(R u63 Z2811 63),Z3940⟩,⟨Z898,Z1712,Z3158,(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4124 u107 107) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),(R u57 Z2070 57),Z3557⟩,⟨(R Z480 u12 12),Z1331,(R u52 Z2604 52),Z3821⟩,⟨Z736,Z1559,Z2869,(R Z3958 u124 124)⟩,⟨Z934,(R u108 (R u100 Z1846 100) 108),Z3202,Z4032⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4142,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1171 85),(R Z2299 u47 47),Z3615⟩,⟨Z532,(R Z1391 u92 92),(R u52 Z2660 52),Z3866⟩,⟨Z780,Z1591,(R u57 Z2925 57),Z3977⟩,⟨Z982,(R u101 Z1894 101),Z3318,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4075,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u37 Z1961 37),Z3427⟩,⟨(R Z348 u69 69),Z1223,Z2375,Z3708⟩,⟨(R Z642 u5 5),Z1513,Z2790,Z3902⟩,⟨Z830,Z1656,(R u121 Z3040 121),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4098 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),Z2020,Z3500⟩,⟨(R u65 Z446 65),(R u121 Z1268 121),(R u52 Z2553 52),Z3760⟩,⟨Z684,Z1539,(R u63 Z2824 63),Z3944⟩,⟨Z920,(R u100 Z1750 100),(R Z3182 u64 64),Z4018⟩⟩,⟨⟨⟨Z139,(R Z4128 u107 107),Z139,Z139⟩,(R u21 Z1142 21),(R u121 Z2109 121),Z3569⟩,⟨Z491,(R Z1338 u92 92),(R Z2642 u116 116),Z3830⟩,⟨(R Z749 u47 47),(R u63 Z1563 63),Z2893,Z3963⟩,⟨Z945,(R u100 Z1857 100),Z3208,Z4037⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4146,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1190,(R u101 Z2320 101),Z3620⟩,⟨(R u76 Z541 76),(R u21 Z1456 21),(R u52 (R Z2670 u36 36) 52),Z3875⟩,⟨Z787,(R Z1605 u127 127),(R u121 Z2931 121),Z3982⟩,⟨Z989,(R u101 Z1901 101),Z3323,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4062 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1021,(R u37 Z1910 37),Z3331⟩,⟨⟨Z291,Z4152,Z291,Z291⟩,Z1200,Z2333,Z3644⟩,⟨Z555,(R u85 Z1482 85),(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨(R Z798 u12 12),(R Z1630 u64 64),(R u121 Z2936 121),Z3987⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4084 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z3446⟩,⟨Z400,Z1228,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3718⟩,⟨Z650,Z1519,Z2795,(R Z3909 u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),(R u57 Z3112 57),Z4005⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4116 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1108 85),(R u100 Z2043 100),Z3517⟩,⟨Z465,Z1294,(R Z2589 u116 116),Z3793⟩,⟨Z720,Z1544,Z2851,(R Z3951 u107 107)⟩,⟨Z925,Z1782,Z3195,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4134 u112 112),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),Z3578⟩,⟨(R Z510 u106 106),(R (R Z1364 u28 28) u59 59),(R u52 Z2648 52),Z3858⟩,⟨Z771,(R u63 Z1573 63),Z2905,(R Z3970 u106 106)⟩,⟨Z968,(R u37 Z1875 37),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4068 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1937 101),Z3341⟩,⟨⟨Z305,(R Z4157 u124 124),Z305,Z305⟩,Z1215,Z2342,Z3663⟩,⟨(R u108 (R u76 Z598 76) 108),Z1500,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨(R u76 Z808 76),Z1641,(R u121 Z2941 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u101 Z1997 101),Z3467⟩,⟨Z405,(R u57 Z1239 57),(R (R Z2459 u47 47) u64 64),Z3724⟩,⟨(R Z669 u69 69),Z1529,Z2803,Z3914⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u121 Z3137 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4120 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u100 Z2056 100),Z3524⟩,⟨Z477,(R (R Z1312 u28 28) u58 58),Z2594,Z3813⟩,⟨Z724,Z1554,(R u52 Z2860 52),Z3955⟩,⟨Z929,(R u100 Z1801 100),Z3199,Z4029⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4138 u112 112) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),Z3611⟩,⟨Z528,(R Z1388 u92 92),(R u52 Z2654 52),Z3862⟩,⟨Z775,Z1584,(R Z2910 u116 116),Z3974⟩,⟨Z972,(R u101 Z1890 101),(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1053 21),Z1957,Z3408⟩,⟨⟨Z335,Z4163,Z335,Z335⟩,Z1219,Z2348,Z3670⟩,⟨(R (R u76 Z612 76) u92 92),Z1507,Z2770,Z3899⟩,⟨(R u76 Z815 76),(R Z1653 u92 92),(R u121 Z2979 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),Z2009,Z3488⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),Z2511,Z3756⟩,⟨Z678,Z1536,(R u63 Z2814 63),Z3941⟩,⟨Z901,Z1729,(R (R Z3179 u58 58) u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4125 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1132 21),(R u57 Z2074 57),Z3563⟩,⟨(R Z481 u12 12),(R Z1335 u92 92),Z2613,Z3823⟩,⟨(R Z746 u47 47),(R u63 Z1560 63),(R Z2883 u64 64),Z3959⟩,⟨Z936,(R u108 (R u100 Z1849 100) 108),Z3205,Z4034⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4143,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1180,(R u101 Z2310 101),Z3616⟩,⟨(R Z533 u12 12),(R Z1392 u92 92),(R u52 Z2662 52),Z3868⟩,⟨Z781,Z1596,(R u57 Z2928 57),(R Z3978 u124 124)⟩,⟨Z983,(R u101 Z1895 101),Z3319,(R Z4054 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4076 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u37 Z1962 37),Z3428⟩,⟨(R Z349 u69 69),Z1224,(R (R Z2376 u106 106) u112 112),Z3710⟩,⟨(R Z643 u5 5),Z1515,Z2791,Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1657 u92 92),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4001⟩⟩,⟨⟨⟨Z87,Z4099,Z87,Z87⟩,(R u85 Z1104 85),Z2025,Z3505⟩,⟨(R u65 Z447 65),(R u121 Z1271 121),(R u52 Z2557 52),Z3762⟩,⟨Z690,Z1540,Z2829,Z3945⟩,⟨Z921,(R u100 Z1751 100),(R (R Z3184 u58 58) u64 64),Z4019⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4129 u107 107),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u21 Z1143 21),(R (R Z2112 u106 106) u107 107),Z3570⟩,⟨(R u76 Z496 76),Z1339,(R Z2643 u116 116),Z3833⟩,⟨(R Z750 u47 47),(R u63 Z1566 63),Z2894,Z3964⟩,⟨Z954,(R u108 (R u100 Z1859 100) 108),Z3209,(R Z4039 u106 106)⟩⟩,⟨⟨⟨Z284,Z4148,Z284,Z284⟩,Z1191,Z2325,Z3632⟩,⟨(R u76 Z543 76),(R u21 Z1458 21),(R u52 (R Z2672 u36 36) 52),Z3876⟩,⟨Z791,Z1606,(R u121 Z2932 121),Z3983⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),Z3325,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1036 u92 92),(R u37 Z1911 37),Z3333⟩,⟨⟨Z293,Z4154,Z293,Z293⟩,Z1202,Z2335,Z3645⟩,⟨(R Z564 u107 107),(R u85 Z1487 85),(R u37 (R u21 Z2720 21) 37),Z3882⟩,⟨(R u76 Z804 76),(R (R Z1631 u28 28) u64 64),(R u121 Z2937 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4085 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u101 Z1987 101),Z3447⟩,⟨Z401,Z1229,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3719⟩,⟨Z651,Z1521,Z2796,Z3910⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),(R u63 (R u57 Z3117 57) 63),Z4006⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4117 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u100 Z2044 100),Z3519⟩,⟨Z466,Z1305,(R Z2590 u116 116),Z3794⟩,⟨Z721,Z1545,(R Z2856 u127 127),(R Z3952 u112 112)⟩,⟨Z926,Z1785,Z3196,Z4026⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4135 u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),Z3579⟩,⟨Z512,(R (R Z1365 u28 28) u59 59),(R u52 Z2649 52),Z3859⟩,⟨Z772,Z1574,(R Z2906 u116 116),(R Z3971 u107 107)⟩,⟨Z969,(R u37 Z1879 37),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4069 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1938 101),Z3352⟩,⟨⟨Z308,Z4158,Z308,Z308⟩,Z1216,Z2343,Z3665⟩,⟨(R u108 (R u76 Z604 76) 108),Z1501,(R u101 (R u85 Z2746 85) 101),Z3896⟩,⟨(R u76 Z809 76),Z1642,(R u121 Z2943 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u101 Z1998 101),Z3470⟩,⟨Z406,(R u57 Z1242 57),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3735⟩,⟨(R Z670 u69 69),Z1530,Z2804,(R Z3915 u124 124)⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R u121 Z3138 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4121 u106 106) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2064,Z3525⟩,⟨Z478,(R Z1313 u58 58),(R u52 Z2600 52),Z3816⟩,⟨Z727,(R u63 Z1557 63),Z2862,Z3956⟩,⟨Z930,(R Z1817 u107 107),Z3200,Z4030⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4139 u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3613⟩,⟨Z530,(R Z1389 u92 92),(R u52 Z2656 52),Z3863⟩,⟨Z776,Z1585,(R Z2911 u116 116),Z3975⟩,⟨Z980,(R u101 Z1891 101),(R (R (R Z3315 u112 112) u124 124) u127 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,Z3412⟩,⟨⟨Z343,(R Z4165 u124 124),Z343,Z343⟩,Z1221,Z2354,Z3689⟩,⟨Z618,Z1511,Z2771,Z3900⟩,⟨Z817,(R Z1654 u92 92),(R u121 Z2981 121),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1084 21),Z2011,Z3491⟩,⟨(R u65 Z441 65),Z1256,(R u121 Z2516 121),Z3758⟩,⟨Z681,Z1537,(R u63 Z2815 63),Z3942⟩,⟨Z903,Z1732,(R (R Z3180 u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4126 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u57 Z2076 57),Z3564⟩,⟨(R u76 Z486 76),(R Z1336 u92 92),Z2632,Z3825⟩,⟨(R Z747 u47 47),Z1561,Z2887,Z3961⟩,⟨Z941,(R u108 (R u100 Z1853 100) 108),Z3206,Z4035⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4144,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1182,(R u101 Z2311 101),Z3618⟩,⟨(R Z534 u12 12),Z1393,(R u52 Z2665 52),Z3873⟩,⟨Z785,(R Z1601 u127 127),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3979⟩,⟨Z985,(R u101 Z1896 101),Z3321,(R Z4055 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4077,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u37 Z1970 37),Z3430⟩,⟨(R Z352 u69 69),Z1225,(R (R Z2377 u106 106) u112 112),Z3713⟩,⟨Z645,Z1516,Z2792,Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1658 u92 92),Z3105,Z4002⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,(R u85 Z1105 85),Z2026,Z3506⟩,⟨(R u65 Z450 65),(R u121 Z1274 121),Z2560,Z3763⟩,⟨Z706,Z1541,Z2838,Z3946⟩,⟨Z922,(R u100 Z1754 100),Z3186,Z4021⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4130 u107 107) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1144 21),Z2135,Z3572⟩,⟨(R u76 Z497 76),(R Z1340 u92 92),(R Z2644 u116 116),Z3835⟩,⟨Z755,(R u63 Z1569 63),Z2895,Z3965⟩,⟨Z956,(R u108 (R u100 Z1862 100) 108),Z3210,(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z285,Z4149,Z285,Z285⟩,Z1193,Z2329,Z3635⟩,⟨(R u76 Z544 76),(R u85 Z1475 85),Z2700,Z3878⟩,⟨Z792,Z1609,(R u121 Z2933 121),Z3984⟩,⟨(R u52 Z993 52),(R u37 Z1906 37),Z3326,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4065,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1933 101),Z3337⟩,⟨⟨(R Z296 u69 69),Z4155,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1213,Z2340,Z3651⟩,⟨(R u76 Z592 76),(R u85 Z1488 85),(R u101 (R u85 Z2736 85) 101),Z3883⟩,⟨Z805,(R (R Z1632 u28 28) u64 64),(R u121 Z2938 121),Z3989⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4086 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3449⟩,⟨Z403,Z1230,(R (R Z2457 u44 44) u47 47),Z3721⟩,⟨Z654,Z1524,Z2797,Z3911⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),(R u63 (R u57 Z3118 57) 63),Z4007⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4118 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u100 Z2049 100),Z3521⟩,⟨Z469,(R (R Z1310 u28 28) u58 58),(R Z2591 u116 116),Z3800⟩,⟨Z722,Z1546,(R Z2858 u127 127),Z3953⟩,⟨Z927,(R Z1788 u36 36),Z3197,Z4027⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4136 u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1159 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3598⟩,⟨Z524,(R Z1367 u59 59),(R u52 Z2651 52),Z3860⟩,⟨Z773,Z1580,(R Z2907 u116 116),(R Z3972 u112 112)⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),Z3305,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4070 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1940 101),Z3399⟩,⟨⟨Z331,Z4159,Z331,Z331⟩,Z1217,Z2345,Z3666⟩,⟨(R u108 (R u76 Z606 76) 108),Z1503,Z2753,Z3897⟩,⟨Z811,Z1647,(R u121 Z2945 121),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u101 Z1999 101),Z3471⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R (R Z2461 u44 44) u64 64),Z3737⟩,⟨Z671,Z1532,Z2806,Z3916⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R Z3155 u127 127),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4122 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1130 21),(R u57 Z2067 57),Z3540⟩,⟨Z479,(R (R Z1314 u28 28) u58 58),(R u52 Z2601 52),Z3820⟩,⟨Z730,Z1558,(R u52 Z2865 52),Z3957⟩,⟨Z932,(R u100 Z1845 100),Z3201,(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4141,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1170 85),Z2276,Z3614⟩,⟨Z531,(R Z1390 u92 92),(R u52 Z2658 52),Z3864⟩,⟨Z777,Z1587,(R u57 Z2924 57),Z3976⟩,⟨Z981,(R u101 Z1892 101),Z3317,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),Z3424⟩,⟨(R Z347 u69 69),Z1222,Z2365,Z3707⟩,⟨(R Z639 u5 5),Z1512,Z2776,Z3901⟩,⟨(R u76 Z820 76),(R Z1655 u92 92),(R (R Z2998 u106 106) u124 124),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4097 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),Z2019,Z3495⟩,⟨(R u65 Z443 65),(R u121 Z1265 121),Z2541,Z3759⟩,⟨Z683,Z1538,(R u63 Z2823 63),Z3943⟩,⟨Z906,(R Z1735 u36 36),(R (R Z3181 u58 58) u64 64),Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4127 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u57 Z2080 57),Z3566⟩,⟨(R u76 Z488 76),(R Z1337 u92 92),(R Z2641 u116 116),Z3829⟩,⟨(R Z748 u47 47),(R u63 Z1562 63),Z2889,Z3962⟩,⟨Z944,(R u108 (R u100 Z1855 100) 108),Z3207,Z4036⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4145 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1187,(R u101 Z2317 101),Z3619⟩,⟨(R u76 Z539 76),(R u21 Z1449 21),(R u52 (R Z2668 u36 36) 52),Z3874⟩,⟨Z786,(R Z1603 u127 127),(R u121 Z2930 121),Z3981⟩,⟨Z988,(R u101 Z1898 101),Z3322,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4082 u106 106),Z35,Z35⟩,(R u85 Z1065 85),(R u37 Z1971 37),Z3441⟩,⟨Z363,Z1226,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3715⟩,⟨Z647,Z1517,Z2793,(R Z3907 u106 106)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,(R u63 (R u57 Z3106 57) 63),Z4003⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4114 u106 106) u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),Z2031,Z3508⟩,⟨Z455,(R u121 Z1277 121),Z2586,Z3764⟩,⟨Z710,Z1542,Z2839,Z3948⟩,⟨Z923,(R Z1763 u106 106),Z3187,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4131 u107 107),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1145 21),(R (R Z2138 u44 44) u58 58),Z3574⟩,⟨(R u76 Z499 76),Z1341,(R Z2645 u116 116),Z3840⟩,⟨Z762,(R u63 Z1571 63),Z2899,Z3966⟩,⟨Z959,(R (R u100 Z1867 100) u116 116),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,Z1196,Z2330,Z3639⟩,⟨(R u76 Z546 76),(R u85 Z1478 85),(R u37 (R u21 Z2710 21) 37),Z3879⟩,⟨Z793,(R (R Z1628 u28 28) u64 64),(R u121 Z2934 121),Z3985⟩,⟨(R Z1010 u28 28),(R u37 Z1907 37),Z3327,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
