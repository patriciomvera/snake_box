import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652204838996) (lf 57349) (lf 57349)) (lf 16040583343) (lf 14698602707) (lf 17114783959)) (node (lf 9887797121271134789636) (lf 1548349) (lf 68725718605909) (lf 3227913)) (node (lf 10805780631) (lf 55531042086981) (lf 53332622835744) (lf 3342661)) (node (lf 3691323431) (lf 6241755205) (lf 1941613) (lf 125354526933016))) (node (node (lf 13221601413) (lf 11879686289) (lf 51682885648454) (lf 17114816699)) (node (lf 2951695242168969052172) (lf 12953559197) (lf 123709890978005) (lf 3227927)) (node (lf 6241361933) (lf 1026937276964839556) (lf 59930162520133) (lf 3293521)) (node (lf 468396903785332744) (lf 6375989319) (lf 8523735087) (lf 1490998))) (node (node (lf 11208417415) (lf 30239992635415) (lf 123709622509721) (lf 1139548161054572732)) (node (lf 5704458259) (lf 96114251527134608856891438) (lf 8265136760400524181660) (lf 3162411)) (node (lf 53330676293661) (lf 117661570228358) (lf 9003056068993060733092) (lf 3195245)) (node (lf 3288703013) (lf 53331750412361) (lf 811091) (lf 125355600674856))) (node (node (lf 79791760533807327459983364) (lf 2039961) (lf 6376104027) (lf 1148555359906676926)) (node (lf 10256632912558071889926) (lf 35738221944865) (lf 123710025162959) (lf 3309875)) (node (lf 1351717) (lf 8560226109437932765320) (lf 7047258153) (lf 1179664)) (node (lf 3288719399) (lf 123709085556881) (lf 1859795) (lf 125357211287616)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 35737416622097) (lf 6241820755) (lf 1121531563521933528)) (node (lf 112710479126669) (lf 35738221912093) (lf 68725987057749) (lf 3244301)) (node (lf 1270064574820999186) (lf 11953940565911115702276) (lf 123709890961569) (lf 3293511)) (node (lf 10846928735012546469894) (lf 6241755149) (lf 1639378441399271468) (lf 1277980))) (node (node (lf 4764803079) (lf 7084346957107568115856) (lf 9076798002144061571270) (lf 68727731888189)) (node (lf 7674638256168252850316) (lf 12684992669) (lf 121510733455517) (lf 3195163)) (node (lf 103914654638221) (lf 5839069255) (lf 59930162274341) (lf 3342675)) (node (lf 11342749833) (lf 7449731087) (lf 16040714415) (lf 1753174))) (node (node (lf 22541129293831) (lf 30239925518358) (lf 136904298930389) (lf 2089087)) (node (lf 5704458245) (lf 11732696719070832541742) (lf 53332690034775) (lf 3309867)) (node (lf 53330676293649) (lf 44535120453641) (lf 7047012391) (lf 3162479)) (node (lf 7315234853) (lf 53331750363153) (lf 2023669) (lf 109963377180726))) (node (node (lf 110511187370119) (lf 4228358203) (lf 6376087579) (lf 3187075)) (node (lf 118207768879239) (lf 292768064666468384) (lf 140202699579599) (lf 3277117)) (node (lf 11611218085) (lf 647245) (lf 66527500738633) (lf 117657408552976)) (node (lf 7449468967) (lf 14027399313) (lf 16980582645) (lf 116561655005256)))) (node (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 35737416572945) (lf 9003002018649834406084) (lf 8389615675)) (node (lf 113809185431687) (lf 11658630518499585654812) (lf 68725987057693) (lf 3178773)) (node (lf 119859250946194) (lf 125908377215173) (lf 1013431976714764448) (lf 3244363)) (node (lf 1384489) (lf 15906480325) (lf 16980484301) (lf 109961632350236))) (node (node (lf 4765048839) (lf 1378133375436873746) (lf 9076798002144061472918) (lf 68727664771132)) (node (lf 188435) (lf 1564735) (lf 123709890928797) (lf 3178789)) (node (lf 990895282651873420) (lf 5839052807) (lf 486445941139210276) (lf 3293533)) (node (lf 483373) (lf 16040730831) (lf 130857723297968) (lf 2064508))) (node (node (lf 13745036271621) (lf 1499305) (lf 136903762026649) (lf 69827176546398)) (node (lf 1237015) (lf 140200551866551) (lf 69825498701903) (lf 3244337)) (node (lf 106113677893777) (lf 468414498119122952) (lf 7449665575) (lf 3309935)) (node (lf 15906250925) (lf 123709085573321) (lf 2007219) (lf 125356540198966))) (node (node (lf 110510650499205) (lf 4228341787) (lf 14832853147) (lf 3252619)) (node (lf 819738705199775878) (lf 12953460897) (lf 1144036915530088654) (lf 3277119)) (node (lf 15369347237) (lf 1695949) (lf 16712016101) (lf 1245208)) (node (lf 11879702695) (lf 6107603027) (lf 16980549861) (lf 136352864600136)))) (node (node (node (node (lf 4630814725) (lf 138555109113976) (lf 4630814725) (lf 4630814725)) (lf 12953460911) (lf 1098999269653364932) (lf 17114833147)) (node (lf 44533509398537) (lf 12685107357) (lf 68725718491165) (lf 3293461)) (node (lf 4093878299) (lf 125908377182341) (lf 1859683) (lf 3178833)) (node (lf 26940786647049) (lf 1695823) (lf 130307497500845) (lf 125354795368476))) (node (node (lf 13355786375) (lf 1548453) (lf 136903762043093) (lf 139105067049149)) (node (lf 3422740499) (lf 69823350956087) (lf 139103053717709) (lf 3309861)) (node (lf 35736342732825) (lf 118210990497927) (lf 130307497435301) (lf 3293535)) (node (lf 1532077) (lf 16040845519) (lf 129757943038128) (lf 109962437656616))) (node (node (lf 22541666230281) (lf 1581209) (lf 9150593986187843240088) (lf 140203773386943)) (node (lf 47830433718279) (lf 1581121) (lf 12913288357932669026382) (lf 3162419)) (node (lf 123708011454617) (lf 128106595147973) (lf 60480119423014) (lf 3219847)) (node (lf 15906349229) (lf 14027448465) (lf 2023603) (lf 109964048269376))) (node (node (lf 110512261243017) (lf 12685107355) (lf 1810525) (lf 3326211)) (node (lf 1677910025) (lf 55530505183301) (lf 53332555735073) (lf 3195205)) (node (lf 30239724216359) (lf 1679437) (lf 128108474212521) (lf 109961363914776)) (node (lf 12819226791) (lf 12470404365078758055954) (lf 2007269) (lf 123159530176596))))) (node (node (node (node (node (lf 155655) (lf 123159664394326) (lf 155655) (lf 155655)) (lf 1450033) (lf 14430134419) (lf 17114783927)) (node (lf 86321394720901) (lf 35738222026781) (lf 51133398294557) (lf 3293449)) (node (lf 14563942553) (lf 55531042021381) (lf 53332488618016) (lf 3162439)) (node (lf 2751782919) (lf 7315497029) (lf 68726792429645) (lf 136349643374616))) (node (node (lf 13221798021) (lf 12953460905) (lf 51682885648406) (lf 16846119099)) (node (lf 114910844559501) (lf 16980123837) (lf 139103322218715) (lf 3277079)) (node (lf 6241624093) (lf 1630279) (lf 59930162520101) (lf 3342673)) (node (lf 468400752277372936) (lf 7449731143) (lf 1648386740299874350) (lf 1572928))) (node (node (lf 13355901063) (lf 34638307581975) (lf 136903762043081) (lf 1139548160517701820)) (node (lf 5704491027) (lf 11732696719620923932726) (lf 9298167940976811278492) (lf 3195179)) (node (lf 35736342700049) (lf 1646665) (lf 9003074083391570215076) (lf 3244397)) (node (lf 4094042157) (lf 53331750412305) (lf 811059) (lf 138549740404776))) (node (node (lf 79791760605864921497911300) (lf 12953395353) (lf 6241869907) (lf 1148553160883421374)) (node (lf 10256777027746147745798) (lf 292768064666468384) (lf 140202833862871) (lf 3178813)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 8121032777) (lf 100065222246416)) (node (lf 4228259887) (lf 14027432081) (lf 1859763) (lf 136352327729216)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 6241820741) (lf 2056315)) (node (lf 112711552966797) (lf 68723839311917) (lf 53332555767837) (lf 3260685)) (node (lf 1270064576834265106) (lf 117111747322053) (lf 123709622460577) (lf 3342663)) (node (lf 96218610196615) (lf 14027432133) (lf 16980484325) (lf 92369446043676))) (node (node (lf 1543626759) (lf 1466419) (lf 8191327264458147414166) (lf 68726792364093)) (node (lf 7674638256168252850312) (lf 16980091053) (lf 139103053766813) (lf 3244315)) (node (lf 846764701413228684) (lf 47833655336967) (lf 486445941139456068) (lf 3178845)) (node (lf 15637749925) (lf 4058707078566841466894) (lf 139654017433774) (lf 1835104))) (node (node (lf 22541666164743) (lf 34088551759894) (lf 123709622493337) (lf 69827243663423)) (node (lf 5704491013) (lf 140200686117051) (lf 69825498701915) (lf 3326251)) (node (lf 10625612834976674545680) (lf 57729796874309) (lf 7449894983) (lf 3211631)) (node (lf 7315365933) (lf 12396644407632502292552) (lf 2056437) (lf 116560447045686))) (node (node (lf 110512261111943) (lf 4094124083) (lf 4501428942933745877018) (lf 3195139)) (node (lf 118209782161559) (lf 35738289045536) (lf 1008928926708973774) (lf 3309885)) (node (lf 125905692598437) (lf 745549) (lf 66527500738601) (lf 138548129792016)) (node (lf 4228243471) (lf 15101206673) (lf 16712114405) (lf 117661166649416)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 11215841098488869093392) (lf 990910679573217476) (lf 8523833435)) (node (lf 113261375774854) (lf 11658900734477227884572) (lf 68725718556749) (lf 3195157)) (node (lf 1286173) (lf 117111478853765) (lf 1013431976714698912) (lf 3260747)) (node (lf 26940786663461) (lf 13758931085) (lf 16980484269) (lf 116558702215196))) (node (node (lf 9597689991) (lf 1499315) (lf 9076798001593970114710) (lf 563017030879117372)) (node (lf 417811) (lf 35738356244535) (lf 139103322218701) (lf 3195173)) (node (lf 990895282853224588) (lf 12027664488512367419398) (lf 130307497681061) (lf 3162463)) (node (lf 483375) (lf 14966972615) (lf 1071986469257216176) (lf 2080894))) (node (node (lf 22541666164741) (lf 1499289) (lf 136904298930377) (lf 69827176546366)) (node (lf 30238247673875) (lf 140200551833775) (lf 69825364451415) (lf 3260721)) (node (lf 123705863938193) (lf 468418346611163144) (lf 60480119652422) (lf 3342703)) (node (lf 12684992677) (lf 14027448521) (lf 2056439) (lf 136351656640566))) (node (node (lf 110511187370117) (lf 8254906427) (lf 14967070875) (lf 3260675)) (node (lf 963853893275631750) (lf 869299194305052832) (lf 1843297) (lf 3309887)) (node (lf 15369281669) (lf 1794253) (lf 15638241481) (lf 92369177608216)) (node (lf 12819243183) (lf 5704933395) (lf 16980549845) (lf 138551887888456)))) (node (node (node (node (lf 11074084997) (lf 139654620758136) (lf 11074084997) (lf 11074084997)) (lf 11879702673) (lf 1098999269854716100) (lf 16980599003)) (node (lf 44533509529617) (lf 16980091067) (lf 105180088500219139439820828) (lf 3326229)) (node (lf 4093911069) (lf 954875284611965060) (lf 827491) (lf 3211601)) (node (lf 57727112224777) (lf 5436465223) (lf 1135037413527748780) (lf 138548935098396))) (node (node (lf 10134610055) (lf 134153036513444) (lf 119311441764505) (lf 139104127525053)) (node (lf 10403111059) (lf 69823350956079) (lf 121510330736797) (lf 3326245)) (node (lf 53328528777241) (lf 118211393151111) (lf 9003074085041039229124) (lf 3318163)) (node (lf 1532079) (lf 16040714383) (lf 1007715) (lf 116559507521576))) (node (node (lf 40133852274697) (lf 2040001) (lf 9150593986187843141784) (lf 1148555360443678942)) (node (lf 47832447000599) (lf 35738356260913) (lf 12913288357382577635406) (lf 3195187)) (node (lf 123708011454609) (lf 119311039013061) (lf 1908841) (lf 3309947)) (node (lf 15906218125) (lf 123709085556937) (lf 2056419) (lf 116561118134336))) (node (node (lf 6198790635083801870468) (lf 16845873339) (lf 53332555817045) (lf 3350935)) (node (lf 18143619768329) (lf 42336097181701) (lf 53332622934096) (lf 3227973)) (node (lf 25841275035655) (lf 5436448837) (lf 16712016073) (lf 116558433779736)) (node (lf 11745419407) (lf 14430150867) (lf 2007253) (lf 125358553464916))))) (node (node (node (node (node (lf 141838207991812) (lf 125358687682646) (lf 141838207991812) (lf 141838207991812)) (lf 35737416622121) (lf 14698569875) (lf 16577650871)) (node (lf 95117487743109) (lf 68723839311931) (lf 68725718605853) (lf 3326217)) (node (lf 972865490711134344) (lf 11953868503918762827780) (lf 123710025212065) (lf 3211591)) (node (lf 3691372583) (lf 5167947789) (lf 68726792429613) (lf 138548666662936))) (node (node (lf 1543577607) (lf 11879653521) (lf 47834259308566) (lf 2072701)) (node (lf 7674566190327676371080) (lf 139101174472877) (lf 123709890977949) (lf 3293463)) (node (lf 3394471143134332141580) (lf 47834058006599) (lf 55531981545509) (lf 3162451)) (node (lf 468400752277356552) (lf 5302181903) (lf 17114718415) (lf 1638472))) (node (node (lf 13356032135) (lf 34088551858214) (lf 119311441666201) (lf 9335178535360133824700)) (node (lf 1946361861) (lf 11732696719620923932718) (lf 9298154428528259072156) (lf 3244331)) (node (lf 53328528744465) (lf 44535120453701) (lf 9003074085041038983332) (lf 3309933)) (node (lf 7315267629) (lf 53331750395977) (lf 679987) (lf 139649252048936))) (node (node (lf 92918464454791) (lf 16711688345) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 10256777044238822162438) (lf 35738289143856) (lf 140202833862863) (lf 3195197)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 8121032745) (lf 105562780467216)) (node (lf 7449485359) (lf 15101206729) (lf 1728691) (lf 138551351017536)))) (node (node (node (node (lf 9798992004) (lf 125359358771296) (lf 9798992004) (lf 9798992004)) (lf 26941055115281) (lf 50583239802948) (lf 8523849851)) (node (lf 918828891648401540) (lf 68723839311901) (lf 68725987057741) (lf 3211535)) (node (lf 120407060603027) (lf 125907840344261) (lf 1013431976714764496) (lf 3162443)) (node (lf 95668787273862) (lf 14832771277) (lf 15906676941) (lf 100066027552796))) (node (node (lf 2617434119) (lf 3959873587) (lf 9076798002144061571222) (lf 68727664902236)) (node (lf 7674638256168252833928) (lf 16980091037) (lf 123709890928845) (lf 3326235)) (node (lf 990879889489084556) (lf 4899528711) (lf 486445941139456036) (lf 3244381)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 15906709713) (lf 1867876))) (node (node (lf 40133852209159) (lf 9076653868811560468630) (lf 136903762026697) (lf 69827243532351)) (node (lf 1243008891927805956) (lf 140200686117047) (lf 53332690001999) (lf 3178801)) (node (lf 88521223381137) (lf 44535120437257) (lf 7449894951) (lf 3244399)) (node (lf 12685025453) (lf 12396576851988690042896) (lf 2007267) (lf 117659958689846))) (node (node (lf 84122371432581) (lf 8254890043) (lf 14967087323) (lf 3219847)) (node (lf 118209782145171) (lf 35738154827808) (lf 1144037465621479638) (lf 3162431)) (node (lf 15369314469) (lf 745551) (lf 57731139051561) (lf 139647641436176)) (node (lf 7449600047) (lf 1728595) (lf 16712114389) (lf 123158724870216)))) (node (node (node (node (lf 303109) (lf 138553766936676) (lf 303109) (lf 303109)) (lf 11215908654132681342992) (lf 1098999269854716114) (lf 8523833403)) (node (lf 44533509398541) (lf 11658900736126696652828) (lf 51132995575837) (lf 3227925)) (node (lf 33537319477275) (lf 125907571875973) (lf 1013431976446263456) (lf 3293515)) (node (lf 22542605918217) (lf 15906611405) (lf 15906480301) (lf 117658213859356))) (node (node (lf 10134560903) (lf 1532083) (lf 123709622509781) (lf 68726725247036)) (node (lf 679955) (lf 69823350956091) (lf 123709890863261) (lf 3227941)) (node (lf 1318945) (lf 118211393167559) (lf 130307766132933) (lf 3211615)) (node (lf 163831125229612) (lf 16040714439) (lf 130857723101360) (lf 100066832859176))) (node (node (lf 40133852209157) (lf 2039991) (lf 123709622395033) (lf 69827176415294)) (node (lf 47830433718291) (lf 864796144299327662) (lf 69825364418639) (lf 3309873)) (node (lf 123708011454621) (lf 468418346611146760) (lf 60480119652390) (lf 3252619)) (node (lf 11611185293) (lf 15101206735) (lf 2023651) (lf 138550679928886))) (node (node (lf 110511187435657) (lf 4501284810151336230938) (lf 16846119067) (lf 3293443)) (node (lf 1253401) (lf 1613893) (lf 53332690051153) (lf 3350935)) (node (lf 1026915284316102788) (lf 1794255) (lf 15638241449) (lf 100065759117336)) (node (lf 11879702671) (lf 6107619411) (lf 2072821) (lf 139651399532616)))) (node (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 11879686313) (lf 1761367) (lf 16980598971)) (node (lf 1771031555610981269512) (lf 139100906021021) (lf 105181121531399715726917660) (lf 3162391)) (node (lf 6241394717) (lf 1026932878649892996) (lf 1868003) (lf 3244369)) (node (lf 216195324652584968) (lf 6376005711) (lf 1957999) (lf 139648446742556))) (node (node (lf 11208351879) (lf 1499191) (lf 123709622509769) (lf 1139548161054703836)) (node (lf 14161207443) (lf 69823216705591) (lf 139103053717661) (lf 3309863)) (node (lf 35736342732817) (lf 113263121064070) (lf 9003074085041039229092) (lf 3342687)) (node (lf 12483674284) (lf 8781650092566125265038) (lf 1007699) (lf 117659019165736))) (node (node (lf 40134926016521) (lf 1384601) (lf 9150593986187708924056) (lf 1148555360443678910)) (node (lf 47832446984211) (lf 35738356260897) (lf 123710025195735) (lf 3227955)) (node (lf 864779649611399312) (lf 8560262142083443769540) (lf 8121032805) (lf 83572547584016)) (node (lf 8707709976289488437388) (lf 14027432137) (lf 2056403) (lf 117660629778496))) (node (node (lf 7379454317793297612932) (lf 12819325083) (lf 68725987057755) (lf 3178761)) (node (lf 2214797321) (lf 55531042054213) (lf 436900847076114464) (lf 3260741)) (node (lf 3154452519) (lf 6241787981) (lf 15638012073) (lf 117657945423896)) (node (lf 16040452263) (lf 14698586323) (lf 17114800375) (lf 136353669906516))))) (node (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 26941189333009) (lf 1744981) (lf 2039929)) (node (lf 95118293082253) (lf 68723570860061) (lf 53332555767885) (lf 3178765)) (node (lf 50031738724379) (lf 11953940561512800755716) (lf 123709890961617) (lf 3227975)) (node (lf 3691307015) (lf 7315628109) (lf 1639370194458083372) (lf 139648178307096))) (node (node (lf 2617319431) (lf 12953460881) (lf 51682885550102) (lf 68727732019293)) (node (lf 7674638247921714299016) (lf 139101174472861) (lf 139103053766869) (lf 3326231)) (node (lf 103914654638235) (lf 5302198343) (lf 59930430971973) (lf 3277139)) (node (lf 11879653541) (lf 7449862223) (lf 17114718383) (lf 1736788))) (node (node (lf 1122313) (lf 34088551858198) (lf 123709622493385) (lf 1139544861982818492)) (node (lf 5704491033) (lf 11732696719620923899950) (lf 1826911) (lf 3260715)) (node (lf 53330676293657) (lf 40136939708425) (lf 7449944135) (lf 3342701)) (node (lf 4094009381) (lf 53331750395921) (lf 67076786634802) (lf 105565330604086))) (node (node (lf 110510650499207) (lf 1116998272919339160) (lf 8255168603) (lf 3162371)) (node (lf 118207768879251) (lf 35738289143840) (lf 140202699612375) (lf 3244349)) (node (lf 1315106069726666756) (lf 8560262142083443753096) (lf 7047028777) (lf 109960827043856)) (node (lf 4228243495) (lf 123709085524113) (lf 9224480056518695862450) (lf 139650862661696)))) (node (node (node (node (lf 73733) (lf 136354475212896) (lf 73733) (lf 73733)) (lf 35737416605713) (lf 121510599237843) (lf 8389615707)) (node (lf 1216014783430647814) (lf 68723570745373) (lf 53332555702301) (lf 3244303)) (node (lf 102265051635858) (lf 112713432342661) (lf 8302034753247350751392) (lf 3195211)) (node (lf 100067236438150) (lf 14832738501) (lf 15906676909) (lf 105563585773596))) (node (node (lf 4764917767) (lf 3691405331) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 1204243) (lf 139100905906333) (lf 139103322218709) (lf 3293473)) (node (lf 8117414157133615939724) (lf 5839118407) (lf 468429893160960036) (lf 3277149)) (node (lf 385069) (lf 14966989007) (lf 130857723298000) (lf 2031736))) (node (node (lf 40134925950983) (lf 1581239) (lf 119311307448473) (lf 69826438225983)) (node (lf 1243039678521819140) (lf 140200686117039) (lf 69825498701911) (lf 3211569)) (node (lf 123705863938201) (lf 468418346611163204) (lf 6644359207) (lf 3285391)) (node (lf 11879686285) (lf 12396644407632502292496) (lf 2007251) (lf 123157516910646))) (node (node (lf 92918464454789) (lf 4228341811) (lf 16846135515) (lf 3227907)) (node (lf 118209782145159) (lf 12953559201) (lf 1144037465621446862) (lf 3211583)) (node (lf 11611185285) (lf 181425459019852) (lf 66527500509225) (lf 85772107743256)) (node (lf 7449468943) (lf 5839167571) (lf 2040053) (lf 125357748158536)))) (node (node (node (node (lf 565253) (lf 139653278580836) (lf 565253) (lf 565253)) (lf 11879702697) (lf 1098997070630109380) (lf 13946306041455445753914)) (node (lf 26940249612297) (lf 139101174472891) (lf 68725718556701) (lf 3277077)) (node (lf 1946378253) (lf 125908377247941) (lf 1013430876934635680) (lf 3342667)) (node (lf 26940786663433) (lf 8707854109071898083468) (lf 139104127590573) (lf 123155772080156))) (node (node (lf 11208302727) (lf 1466515) (lf 119311441764553) (lf 139105067180253)) (node (lf 1812127763) (lf 35738356211759) (lf 139103322218653) (lf 3260709)) (node (lf 18143888220177) (lf 113812943986823) (lf 128108474179749) (lf 3244383)) (node (lf 1433773) (lf 13893165199) (lf 130857454665904) (lf 105564391079976))) (node (node (lf 40134925950981) (lf 1581225) (lf 136903761928345) (lf 69826371108926)) (node (lf 30238247673863) (lf 1144019321196298414) (lf 12913153249393756520526) (lf 3326257)) (node (lf 123705863905425) (lf 119310502125765) (lf 57181181886502) (lf 3187075)) (node (lf 15906218149) (lf 123709085573265) (lf 2023635) (lf 139650191573046))) (node (node (lf 110512261177481) (lf 12819341499) (lf 9224371956933029675162) (lf 3318163)) (node (lf 2214797335) (lf 46734412161093) (lf 53332690051105) (lf 3178821)) (node (lf 1368103) (lf 14631420108) (lf 136904835899593) (lf 105563317338136)) (node (lf 16040468655) (lf 5839151123) (lf 16443547861) (lf 117661971955796)))) (node (node (node (lf 11074117765) (lf 12953460909) (lf 52232641372183) (lf 17114816731)) (node (lf 2951623176328392572936) (lf 12953559213) (lf 105181121517887267174711324) (lf 3211543)) (node (lf 4093878285) (lf 1026937276696404100) (lf 1876069) (lf 3260753)) (node (lf 468400752277372964) (lf 7449747535) (lf 8523735119) (lf 1376296))) (node (node (lf 13355835527) (lf 34638307680279) (lf 136904298930391) (lf 1139548161054703804)) (node (lf 1946361875) (lf 69823216672815) (lf 139103053652125) (lf 3326247)) (node (lf 53328528777233) (lf 117661167575174) (lf 8707908163813707907236) (lf 3178861)) (node (lf 1417261) (lf 1712209) (lf 1007667) (lf 123156577386536))) (node (node (lf 40134926082057) (lf 2039977) (lf 1794139) (lf 1148555360443547838)) (node (lf 47832446984199) (lf 35738356162593) (lf 140202833862875) (lf 3277107)) (node (lf 1008911880453030032) (lf 7969930299079227113608) (lf 7047258185) (lf 85771570872336)) (node (lf 1433647) (lf 15101206733) (lf 2056371) (lf 123158187999296))) (node (node (lf 9887797121270329483268) (lf 16845856923) (lf 53332555816989) (lf 3211529)) (node (lf 17593863946248) (lf 55530236715013) (lf 53332622934048) (lf 3293509)) (node (lf 30239321546759) (lf 7315529805) (lf 1117020815994978472) (lf 123155503644696)) (node (lf 12819226767) (lf 14295916691) (lf 16712130775) (lf 138552693194836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108240fc3290841 0x1952410c32f099a 0xfbc21148238c1a 0x18b42de840c904b) (w 0xb2c16781bc904f 0xb3e2de86548597 0x20a603480730019 0x190e32385cb0c85)) (q (w 0x191e30084e90851 0x20ae2ab85c30491 0x12416c329084d 0x1512417c04b00a6) (w 0x196a29fc53f0b9a 0x10522a2c5d70bba 0x20ce1fe88318be6 0x4b409982790221))) (q (q (w 0x20de2df8246906b 0x104a41cc5c50845 0x1052209c41b0b9e 0x106e2f9863d0bba) (w 0x20ee2f986190c79 0x8ea41ec6010859 0x175c21841a98352 0x138419a842b8856)) (q (w 0x20fe18984168863 0x21063ff858b0ff5 0x1eda421c5d30c79 0x154a422c25d04b2) (w 0x115c3f448478a36 0x113c3fe484988a2 0x1dea424c8490fe2 0x21243c18779089a)))) (q (q (q (w 0x212e30c86409093 0x1f0c3e0858b1075 0x1c3a3ddc7bb0f8a 0x5643d5484d8eb2) (w 0x21461f2850c909f 0xa8c429c5f51095 0x215e2f6860890ab 0x1fe63f6844f0ff1)) (q (w 0x1fe422a844b0fd1 0x21662e0852e8ff3 0x1de43c085770f05 0x21762de865090b7) (w 0x95c3bb485f8842 0x211642288618ee6 0x1f7a431c30b0821 0x18fa432c7d908aa))) (q (q (w 0x17ec20a48678c32 0x21ae19c842a90d3 0x2032436c2b90ca9 0x1d64354486f8aba) (w 0x21c634f80e08d53 0x1e7a439c69f01c5 0xc2c209487584c6 0x21e61f2851690ef)) (q (w 0x21ee2fe85ff1015 0x1a9243ec58b0c85 0x177c31f46778cee 0x1cec38a45d18ba2) (w 0x1a960da836f0d92 0x217a43fc5a70379 0x321d2c3a50752 0xa8c32043a98672))))) (q (q (q (q (w 0x19ec365485f8bea 0x173c21746cb836a 0x220e1fd84149103 0x221615685f50c81) (w 0xbaa443c61d0379 0x1d5435048898562 0x20c625e88308d43 0x222e25484bb06ed)) (q (w 0x223612e82530f69 0x190a353c67b0d4d 0x224625f888f8b22 0x224e18584bb0825) (w 0x12f444ac6191109 0x226616881bc912f 0xc4411d85e50831 0x1e1244dc5fb02da))) (q (q (w 0x53c3d5489d8912 0x21ae26e886a913f 0x16ba450c6130ca9 0x186c23b48a38b16) (w 0x229e259850c914b 0x6d2454c4ab06ed 0x12dc44246c98d92 0x22b61da85aa9157)) (q (w 0xdda457c3910b5d 0x43423b48b1871e 0x174c320410d880a 0x11be23785e69167) (w 0x18c245ac89306ed 0x9843bd48b78c1a 0x98412a87749173 0x22f615c82ea9177)))) (q (q (q (w 0x150245fc2b90489 0x188c2f348c18622 0x230e2df886c8c47 0x196a462c4cf117e) (w 0x1743ae48c78c32 0x232e3aa866e9193 0x233614d82ab0379 0xdbc00288cb0e21)) (q (w 0x19ac33688709197 0x1d54388466d800a 0x233e2dd852c90e3 0x292468c4cf0841) (w 0xabc0de48d38112 0x12fc454429d853a 0x19e633d86789153 0xdbc34387570e19))) (q (q (w 0x1704295467b8102 0xbd429d48d5881a 0x186c2f348d7881a 0x236e2c8837691b3) (w 0x51c27f48dd8c36 0x16dc0e885ae91bf 0x17b421c860891c3 0x16bc470859a91c7)) (q (w 0x239631081bc91c3 0x239e26780db084d 0x23a62db820305d9 0x3fa475c2030b6d) (w 0xbf420648ed81a2 0x23c61df850291df 0x18b2479c60d0c59 0x1b140da48f58b02)))))) (q (q (q (q (q (w 0x1433786710d8b 0x19c4337800491ef 0x23ee2f5853a91f3 0x23f602f856d06a1) (w 0x15b447fc2fd06a1 0x16407f490180be 0x188e20086229207 0x24163e882fd0f91)) (q (w 0x16ca483c3830c59 0xac43294909877e 0x24361e485029217 0x14aa487c5c30489) (w 0x17c1a849118b76 0x1c46388836e9227 0x245615482990379 0x16f431849178f1e))) (q (q (w 0x6e416a4919881a 0x24762c5853c9237 0x8ea48fc0c70f21 0x19bc41749218456) (w 0x165c29e466f8ce2 0x20be063878e8ce3 0x1e3a491c0c70f19 0x1952492c1470276)) (q (w 0x24a645f89278b7e 0x199e33486670009 0x122c27f466981ae 0x24b609d84fe9257) (w 0xfbc497c0db0849 0x24ce17a840c9263 0x197249ac0d701fd 0x122c3c649378c32)))) (q (q (q (w 0x24ee02380fe9273 0x92249ec4790829 0x3fa49fc4250b8a 0x131c216494180be) (w 0x24fa4a1c4ff01a2 0x884054493f81b6 0x1e9402f879e928b 0x1ef426787c4928f)) (q (w 0x252e26784fe9293 0x2924a6c73f0b11 0xfec216406d80da 0xdbc4268734929f) (w 0x1b24a8c4db109b 0x844176406d8106 0x11e409a851292a7 0x255e1fd841692ab))) (q (q (w 0x2566146813905d9 0x256e21285c10aa5 0x3ce004800701e5 0x257620084dd0851) (w 0x18140768403085d 0x2586076800c92bf 0x258e02f80590ecd 0x1be24b2c2f50a85)) (q (w 0x259e38d86f98eb2 0x25a62cf85a10d49 0xd9a4b5c5c10aad 0xf6c28b496d87ca) (w 0x14524b8c4b312df 0x10924b9c3d509c2 0xc8c2ab497592d6 0x25e621a894e92ef))))) (q (q (q (q (w 0x10924bdc58b0c7d 0x17ec4ab497d8652 0x19e633c800492ff 0x22624c0c3290ab1) (w 0x146c2aa489985a6 0x20f6271883c9307 0xca44c2c51b0aad 0x26260eb8642930f)) (q (w 0x10524c5c8e50cb9 0xa5c0de498d895e 0x1834329498f854a 0x1f54146878c9323) (w 0x197c2d388e49327 0xa343c848e58cc6 0x21c437d49958fe6 0x150a438c30706de))) (q (q (w 0x174c33149978bb6 0xbf440a46618cc2 0x7540ba46638fe6 0x10f421841d5803e) (w 0x238e2ff88e28863 0x23024bfc43b12fd 0x17c433848c18bee 0x1b60a6806c8ce3)) (q (w 0x261a4ccc5fb082d 0x13541d249878abe 0x19d633a8004874b 0x12335c66b0009) (w 0x1b040da40058ce6 0x1b0636181b48ce7 0x8c20dac6c70369 0x1b7c11846c38dba)))) (q (q (q (w 0x1b6e36d82308d8f 0x8c236ec6e10461 0x1c341b742318db2 0x1b7e387836e8db3) (w 0xdba370c71306dd 0x1c5c1b7470d8e2a 0x1c3e39383f886df 0xfe2389c72907f1)) (q (w 0x1d6c30b43f98e4a 0x1bb63ab86ec8c2f 0x1c0a34ec7570d39 0x1d5c39947038eae) (w 0x1c5e3ab87488e2b 0x8c2339c7570ce5 0x1d5c36c42318eae 0xfe63ab83f88db3))) (q (q (w 0x1aca349c7590d25 0x1d6437246b38eb2 0x1c963ac87408dcb 0x1b02335c7590cd5) (w 0x1d6436d46c18eb2 0x1b7e3ac86de8db7 0x1a52340c7550d01 0x1d5435a46958eaa)) (q (w 0x1bee3aa86fa8d6b 0x1b0a383c7550e0d 0x1d3c35b46c38eaa 0x1bf63a786fc8d6f) (w 0x1b4a345c74f0d15 0x1d3c38f46d38e9e 0x163a780048e3f 0x1b820dac74f0369))))))) (q (q (q (q (q (q (w 0x1cec34146e18e9e 0x1a6639d86988d07 0x1bfa357c73b0d5d 0x1cec38446ff8e76) (w 0x1c8639d87208e13 0x1ce2393c73b0e61 0x1cec33a47298e76 0x1c3639d870c8ceb)) (q (w 0x1ab235dc6f50d75 0x1bd435f46ad8dea 0x1a1637a86848d7f 0x1b5a34dc6f50d35) (w 0x16941bb46d78dea 0xdda398c5450deb 0x1644398873389ca 0x12bc20a841b07fa))) (q (q (w 0xc4c00647318be6 0x105420983ff0e73 0x1fba39dc5f3095e 0xd9a3a0c56f0ad6) (w 0xd9a3a4c5730622 0x1d3e2b983e5062a 0x19023aac4df0e65 0x15f41b2475783b2)) (q (w 0xe0c352475987ca 0x1d6e296852f038a 0x231c32f820105a9 0x15a440b499b8c32) (w 0x15a43d2499d8fea 0xf54286499f8f5a 0x10624d1c4e51343 0x167432949a585ea)))) (q (q (q (w 0x26a61158246934f 0x26ae29685bb0c59 0x26b61f983f11195 0x190c32081d1110d) (w 0x5f40c188f683a3 0x26be30c865e910f 0x22824d8c0d311f1 0x2dc08448a18996)) (q (w 0x26ce2ee842e816f 0x68a4dac1811305 0x232a4dbc0ff0486 0x182c32049b981a6) (w 0x26f611688f69377 0x26fe0d0824502ca 0x5940bf80c111ed 0x27060d281a302c6))) (q (q (w 0x3944e1c0050d45 0x3044e3c02d138b 0x272607f81a30192 0x272e3b181510f19) (w 0x8ea4e6c0f7048d 0x5844d4c0f71352 0x19e24e7c5f5034a 0x32406089d181ae)) (q (w 0x12c33c49d381fe 0x275606089d300a6 0x34c4ebc22f048d 0x276e0bc86c493b3) (w 0x1e824eec47b0819 0x132c27f49df849e 0x26ba4f1c47b13c3 0x6cc16349e58c02))))) (q (q (q (q (w 0x14942e342c38586 0x1e8416687b2858f 0x279e27383768a4b 0x8ea4f4c5c5048d) (w 0x187432049eb82c2 0xa4c0da86e893db 0x27c6002869693df 0x271a4f0c47f13c1)) (q (w 0x3fc0d180bf018a 0x14b40b28304938f 0x27d62dd89f38a56 0xe4411d80230639) (w 0x105420c85df086e 0x17d425e86410c86 0x19bc36249f787f6 0xbac15982b7136e))) (q (q (w 0x19be05f82ed0512 0x191a4fcc1810aad 0x129c1bb49fb866a 0x27fe25c886293fb) (w 0x912500c0bf0ce9 0xbf41aa4a038b7e 0x26f2503c05f140b 0x92c12380c902fe)) (q (w 0x1c40564a0993b2 0xbcc3d140838106 0x283609d87889417 0x26c2507c9df0f45) (w 0x284612489b181ae 0x594508822f019d 0x2742508c6950342 0x274605f80ff018a)))) (q (q (q (w 0xa42509c4890a05 0x9b450ac6730dc6 0x32406088f8942f 0x184412486c502fe) (w 0x9a450a4a198b7e 0x28665048a190c62 0x6640c98a110d89 0x286e2dd86110a5a)) (q (w 0xb1450ec1b50de1 0x18b2510c269143f 0xc7250bc635142e 0x4cc20c83930042) (w 0x10dc20a4a238bf6 0xfec2fd87d9144b 0x18c43078950944f 0x14c1824a29916e))) (q (q (w 0x18c2515c1a50a62 0x28be1438a2d8c22 0x20fa518c6010cc9 0x3bc4b04a338bf6) (w 0x1b3c15e86c092c3 0x28260e282151412 0x28d60f181e50ca5 0x28d407b8a0913bd)) (q (w 0x18fa51bc145028e 0x28dc15685f50c16 0x79432b4a378b02 0x219c3d94a3983c6) (w 0x17d42c08a371477 0x28340a387a3055a 0x6840168666946f 0x324060852901fe)))))) (q (q (q (q (q (w 0xfc41e6840d00b2 0x1cfc3a286d90e42 0x13fc1bf839d0b12 0x28dc3d84a3d8a06) (w 0x28de1a181c5147a 0x26a251fc5bf1399 0x16742da859302ea 0xbcc1588a3f0ca6)) (q (w 0x283c3b083e90106 0xab409a85f50322 0x219a041c145028e 0x1ecc16589a98b26) (w 0x4d42fa80831416 0x51c3d182ad028e 0x194c2ce85b48107 0x20e0418a0c9417))) (q (q (w 0x278c3d089d506dd 0x164c16589e49483 0x29043d98a4390ce 0x131c2fa8301049e) (w 0x1c6a520c2ad073a 0x8cc4f54a458dbe 0x275401687c70342 0x3fc060836f0cf2)) (q (w 0x29141e680590422 0x8ec1198266948f 0x3fc01681a09493 0x90c13a4a4b8096) (w 0x68414a86c901ca 0x844106820701fe 0x1ba439183cd00b2 0x1433c86750d46)))) (q (q (q (w 0x58429685c31496 0x11a423380c11492 0x44c1568a41148e 0xc041a1819101ea) (w 0x17d451b88d50606 0x20c28184ff073a 0x31c3c442958406 0x290652283cc946f)) (q (w 0x28da523c211105d 0x1e9214ac7b1052a 0x1c943674a4d940e 0xdfc527c2150b12) (w 0xbf43d24a51838a 0x3dc1254a5391aa 0x29440f181e114ab 0x51c5268a0f14a6))) (q (q (w 0x1b644a64a4d828a 0x295e0e2837f129b 0x295c51e83f111dd 0x140c27f839d038a) (w 0xa5614a8a4d14a6 0x1e9a51ec0530341 0x2834526c2a313ee 0x2936526878894a7)) (q (w 0x1f6c49284bd144d 0x1ec41a18a53028e 0x12f41568a2294b3 0x294c3ed892507f6) (w 0x2532511c147026a 0x280c51a4a53838a 0x1d6a501c1e303c2 0x8540d881c10a36))))) (q (q (q (q (w 0x132c36f86cf1406 0x19cc3664a5b8742 0x14c252fc21514bb 0x288c3d84a61802e) (w 0x912511c29514b2 0x64c1224a59857a 0x298e29585310b86 0x14aa532c2bd14bd)) (q (w 0x7142c44a678a36 0x29a428d89f294d3 0xf3438d86f90e4a 0x299a535c343073a) (w 0x29ae535837b06fe 0x129c536c33506ed 0x10dc4ff84150856 0x27fe2fa87cb07f6))) (q (q (w 0x1c0252cc22d14b1 0x5c1828a6f8cf2 0x14c40b288ca94e3 0x2c406b894d14e2) (w 0x20c43ce4a738996 0x20044e883fb086e 0x16042c488670e8e 0x33a53ac2a30bea)) (q (w 0x199c2348691024a 0x298c0b28a2112a2 0x29cc53a8a710a62 0x2c412789ff01ae) (w 0x81c1e380ff01a2 0x29ac02c8095041a 0x13fc1ce84c705b2 0x10b204ac3430a06)))) (q (q (q (w 0x1e9c53ac3fb086e 0x29945314a778c0a 0x34453b89ff117e 0x6640c98a3501fe) (w 0x14c42e185bb0382 0x29041bd837f0a56 0x18144ff4a658686 0x1f6c0688a7314ea)) (q (w 0x84410683c701fe 0x131c2658a6500b2 0x9224ffc343073a 0x2982532c0ff032e) (w 0x35c3358a6182ca 0x27cc2e18a6501a6 0x1c6c37c872514d2 0x180453a4a77879a))) (q (q (w 0x3fc3ed87e701a2 0x27fc53580590422 0x131c2818295012a 0x23f204aca2309fe) (w 0xdbc52d867905fe 0x17c07f80b101ae 0x27fe265839d1482 0x1e844ff83c50f49)) (q (w 0x1f2252dc24f05b2 0x8341e380ff14e6 0x93c52d80590792 0x290c3eb4a5b873a) (w 0x17d4263824f14d7 0x59433c4a738546 0x16240f087470342 0x29e616c81c514a2)))))))) (q (q (q (q (q (q (q (w 0x171c490c1611241 0x19e43854a7b8a5a 0x119c28d8a7a94fb 0x35c53c895108ca) (w 0x29dc02f80ff0162 0x29e615185f5073a 0x298c3fa82b113c9 0x29e41bd837f078a)) (q (w 0x1fd2539c4c714e6 0x296c53983c91486 0x13fc26385030546 0x1a9c1b74a5b8bea) (w 0x1b2a539ca4b01ca 0x814173836f056a 0x1b340ef821494f3 0xa6c53c86d9037a))) (q (q (w 0x70452482810556 0x3fc0588a7302c2 0x3d43d2805f078a 0x132c2fa839d0322) (w 0xae41bd8a6294f3 0x29ee3ec8a4114ae 0xae453182ff1195 0x295c05880d713fe)) (q (w 0x29ec02f83c501fe 0x27fe265839d14f2 0x84452bc3c90fb1 0x8cc28e85e694f3) (w 0x29ee1fd86190c02 0x17d43f487f50f92 0xbc29488fc94ff 0x1cfc34e80e51496)))) (q (q (q (w 0x3fc05881c50b12 0x29ec3f34a8180be 0x29ee2fa87db0f8e 0x14c407282ff1385) (w 0x17c07f80b11496 0x9bc36186c49387 0xbc16388fc9507 0xa041738a83138a)) (q (w 0x270c0b081651492 0x82c4a8846508ce 0x2c45408a7b040a 0x29fc02f83c501fe) (w 0x17d41ce819101ea 0x298a163ca7913fe 0xdec1bf865f0562 0x1fd453b86190c02))) (q (q (w 0x77c48b88669387 0x17d452887e713a2 0x168c4da49178b02 0x1d1c38b8917040a) (w 0xe740e285890e7e 0x16744da491780be 0x27463f38601118e 0x1a5c3648283019d)) (q (w 0xbfc17380050cea 0x2c40d085310486 0x19d415986c894c7 0x298c0c98165137e) (w 0x245c4e882050416 0xf1407f80b101ae 0x27fc16389c300be 0xa5404a8a5b14f2))))) (q (q (q (q (w 0x140c27f839d098e 0x170c2ab40959446 0x29d45198960852b 0x1ec2163c3fb086e) (w 0x1b5c1b74095812a 0x28d40e18583042a 0x22dc26584d10c5a 0x51c50746d78c1a)) (q (w 0x78c0f0824a922f 0x71407b8a19137f 0x28fc0f18a169387 0x270c31a862d0386) (w 0x270e0a3813b122e 0x27324e8c26b0b8d 0x7145108a5f04d6 0x28660f1824493ff))) (q (q (w 0x70c2df8a1b0326 0x286e31a862d1356 0x297c30889ff0c61 0x23e437349ff838a) (w 0x68431881650522 0x91407d80d70b7e 0x78c0f089d90496 0x7144ff80fb8366)) (q (w 0x270c36b89171436 0x270e09d8147028a 0x28d436b82850d49 0x140c1ce88b70386) (w 0x183431685830996 0xbc29185569437 0x3040728a4b005a 0x1a8c50d805901fe)))) (q (q (q (w 0x18b42c184cb0dc2 0x2754281839d0c1a 0x132c281839d06de 0x288e306862d0b06) (w 0x43528287019d 0x1b8434886a301ca 0x16407f80b10db2 0x132c281839d1436)) (q (w 0x160c45b81c3146a 0x1a8e511860d0c5a 0x183410182db1415 0x28fe28d85c69437) (w 0x1b8438786a5045a 0x1b5c02c80ff0162 0x160c51186a31436 0x18b451a81c30b02))) (q (q (w 0xefc30688b70996 0xf32351c503073a 0x136c2c183f111de 0x184438a87210c5a) (w 0x85452f86cd0daa 0x70c31a46d7873a 0xf3250dc5850e1f 0x103437482fd0e3e)) (q (w 0x28a406383f10522 0x288e281839d12a2 0x296e2c1830111a9 0x286c36b81b31445) (w 0xf3236bca5b0a06 0x103436482fd0e42 0x254451483f1050a 0xa145164a23873a)))))) (q (q (q (q (q (w 0x8145118502945b 0x1b5e52d8a1b0dae 0x6844e282410b8d 0x103429485211496) (w 0x254450b860f07e2 0x3fc06480c70182 0x1b5c02c8211040e 0x140c1ce8a1b14b6)) (q (w 0x44da80e48daf 0x3fc0588a23819e 0x168c2c183cd00be 0x1a7438b87210c5a) (w 0x1b543088a2f0d26 0x85452f86cf0d9a 0x1c5e281839d1436 0x298e3e48a750f95))) (q (q (w 0xf3438d86db0b8d 0x148c4e2802f11fa 0x68405881650a52 0x2fc14846db81fe) (w 0xf3438d86e50cd6 0x23f602f80530096 0x18b447e89b50db5 0x2544514860f08ca)) (q (w 0x18b236dc503073a 0x23f62c1837b1222 0x6cc0f281e10db5 0x140c47e8a1b0e2e) (w 0xa3451146db9386 0x1a94058860f0c62 0xf342d1805f01fe 0x1a6433b87210ea6)))) (q (q (q (w 0x23f41ce86c90d96 0xf3238bca2d0a06 0x81438b496792ce 0x1b6e4e18a1b0db6) (w 0x33a291c5230b8d 0x11944a8471793e2 0x18c4135851b0b8e 0x1b1c29149f18c22)) (q (w 0x31447c80d71496 0x1194514862d0522 0x1ca437184db0c1e 0x1b2433981b50d8a) (w 0x81c07f80b113e2 0x23f436d80590422 0x140c1ce86a30dae 0x1a8e04a8a1b1386))) (q (q (w 0x208c51c826914bd 0x58452446c7916e 0x286c4ff8a168daf 0x1b6c50d80fa8db7) (w 0x245c0a281470276 0x13fc0a381450d8e 0x25604a8a1b0d46 0x260a07dc02f0aad)) (q (w 0x14b2351c1e503c2 0xa8c52146c78a36 0xe9c2a946db8bea 0x2c433c49c38742) (w 0x27c60cc816501fe 0x27fe15182a10f35 0x1b4207dc02d01f5 0x29343d84a1b91f2))))) (q (q (q (q (w 0x290e1bd83049447 0x14c4526c37f14d1 0x19e43a187011486 0xac4122474391f2) (w 0x199c4f88a3c94eb 0x8ea51ec73f0e8e 0x29de3f285f5119a 0xf3253dc233049e)) (q (w 0xdda53fc36d06d6 0x2a06236839509d2 0xa8c425886714d6 0x1f543e387d70bea) (w 0x121c24780ce94d7 0x85436786930dbe 0x29ec07f81df0162 0x5840e0819902ca))) (q (q (w 0xe041c3853094f7 0x30405f849e950b 0x1b8447c872f150f 0x294c3634a898e22) (w 0x118427b8a7b150a 0x48433d4a7b89a2 0x2714015809f0712 0x29ca33dc0b102ca)) (q (w 0x3fc058867b150a 0x134453d8059041a 0x19ee27b84f508c2 0x102423180b507f1) (w 0x118e12787a28813 0x28fa527c1c5149d 0x2c420486551506 0x297c07f86cd0c2a)))) (q (q (q (w 0x28e40e08199042a 0x140451c8a510d8e 0x1b361fd8a248813 0x29241568a470fb6) (w 0x93c3f28a790bea 0x19aa512c19101ea 0x1b3c51cc0d701a6 0x6640b2821501fe)) (q (w 0x26e45324a478382 0x14b429885c3002e 0x26e65258a8514a6 0x27c1c481210101) (w 0x199c3468687011e 0x3fc06b80d30cd6 0x7040cc8165148e 0x13d423084d11372))) (q (q (w 0x2824295412189ee 0x92450885c30816 0x85436881930332 0x8543678a390382) (w 0x1b1a1c4c1c102ca 0x5141c48a85149e 0x1b1a1c4ca030276 0x1b465018a51148e)) (q (w 0x27ce4f9840b0a55 0x1c045268a098a36 0xdf40c989f1147a 0x26e412188a093e3) (w 0x283a4dcc9f10342 0x1e821c4c0950712 0x280c090467b8cf6 0x1b4420441218cf6))))))) (q (q (q (q (q (q (w 0x177c32044098a02 0x17d4151867b8476 0x28943ea87c70da3 0x14c4205874293e3) (w 0x1a74072474394c2 0x292c3a18a4d0e7e 0xf2423c89f102c2 0x1a7602c80ff0162)) (q (w 0x2c434e80d71371 0x1641e483c301fe 0x25409085010812 0xe1c52941218712) (w 0x123c34b80ce8713 0xad435281b5090e 0x2c4524828105ce 0x5840cc816501fe))) (q (q (w 0x51c16c819101ea 0x11842fa820b040a 0x13441c486c709a2 0x1026090809508c2) (w 0x1a7653486cb0e8d 0x1d0e23d847f019d 0x27cc4dcc5bb0ca1 0x1d0c35283c1073e)) (q (w 0x6d436586970e02 0xa0417382b50d3a 0x59407f80b11492 0x64407a81610332) (w 0xdf4105820505b2 0x22824f8c1470a02 0x1b1c34e8389056a 0x16ec34e852c9423)))) (q (q (q (w 0xe7c32b8651056a 0x27c4508c37d1422 0x2542fa84090a02 0x4841058205028e) (w 0xbc1a98a088813 0x28263888a890df6 0xfec20a84370fe5 0xe043ff83550bf6)) (q (w 0x59407f8a09090e 0x13441c486c70332 0x51c23c84f508c2 0xad430a86548713) (w 0x14ac1cf89b889eb 0x102c27a869d0d4a 0x27c42fd87ff13c6 0xe24280837d1422))) (q (q (w 0x8140a380950812 0x2542090c1210416 0x102c538438988c2 0x1b3c51c82488813) (w 0x26e652f8215045a 0x14aa4f8ca270fb5 0x17d433d4a09870e 0x28462fd87fe8cf7)) (q (w 0x2fc37d872d093d 0x1bee2058409060a 0x1ffc396c5fb0d99 0x10242974a258fe6) (w 0x3fc2e1822f00be 0x10265428a4b14ca 0x17d4151884b0f65 0x4843d184790f62))))) (q (q (q (q (w 0x146c07d4a27812a 0x1a4c3a186de9473 0x1062349c3cd0e36 0x28e44e2474387f6) (w 0x66407f80b102ca 0xe22523ca27028e 0x29a42984389950a 0x1c6c37c8725060a)) (q (w 0x140434983cd0182 0x14c02f8a850712 0x1c9c543438981fe 0x14c45348745147a) (w 0x65c1c4836d0df6 0x292c07f805f00a6 0x29a43634197950a 0xe2605886790e8e))) (q (q (w 0xe22349c3a11309 0x8440cb8a851496 0x146c2974197828e 0x65c392c0170713) (w 0x289c0908095148e 0x65e11e82668243 0xb640c880f50242 0x17c1a94121944e)) (q (w 0x2c43928716944f 0x14041cf8650947b 0x70c3174a4789a2 0x1b643484a4d8b0a) (w 0x294615a82e6949f 0x51448b86a31371 0x26e60b281930382 0x27e04f83c30db1)))) (q (q (q (w 0x18ba291c6270a45 0xc1429186279222 0x24441e083529223 0x6cc36c82310522) (w 0x1b9c040809f042a 0xfe437e868b0da6 0x1a5406b802f0056 0x33c38b86910d2e)) (q (w 0x12344dc80ff0162 0x704244849108fa 0x148a015c1650332 0xa14173862704de) (w 0x122424683050ce6 0xd4c1e086d8813f 0xbc1fc86fd013e 0x33c38b86910d2e))) (q (q (w 0x51c10280ff0162 0x7040cc81650056 0x1224248847d091a 0x27e05887168057) (w 0x6ce3d2872d0f4d 0x28f2118c4790912 0x51c52584890922 0x1f2c39687c887f3)) (q (w 0x3fc02f82308c4f 0x484015814707f2 0x17c0d94231812a 0x292c51e80ff07f3) (w 0x1aa4084468b922e 0x297c10a82750d9e 0x90c2dd81c50c56 0x14bc29881e10482)))))) (q (q (q (q (q (w 0x27c02980170342 0xf241aa410981a6 0x16404f80170366 0x11f452584090212) (w 0x42623c84890922 0x8562c288cf1499 0x297c11681810491 0x51410a80f7137e)) (q (w 0xac118868b0212 0x11e409084890922 0x12c49a402b812a 0x4263058a46812b) (w 0x682015c02b0f59 0x31c3cc4121802a 0x8c60e2870e842b 0x1b043778a470591))) (q (q (w 0xbb417582690d4a 0x79c1fc81a28813 0xbb414582eb0812 0x11e4246847d0c52) (w 0x72c363440985da 0x1bbc360862982c6 0x17c4fa8a468d17 0x123c4e3870d0b12)) (q (w 0x1bdc39f829308fe 0xb2433986c90dc6 0xbac17682690d16 0x6922c4c2ed0c52) (w 0x1402029c16500a6 0x1402345c46114fe 0x127c1b4837d09b6 0x1c5438f87270d16)))) (q (q (q (w 0xa4c37186e90dd6 0x1ffc16387f28d53 0x48c35442c78c0a 0x79c0d1805f00b2) (w 0xbac13481af0576 0x1026204858905da 0x8bc06981950491 0x1b2437b86751456)) (q (w 0xa2c02f80530ce6 0x1bea2c4c48d0c56 0x28ac37c871b0d16 0x58c0e58531150a) (w 0x1aa2345c09500a6 0x1642c4868b0cde 0x26dc15b82b900be 0xbac1348409012a))) (q (q (w 0x18a44f7440985da 0x1626245848904d2 0x1b8c02580c10ccd 0x16240d782931392) (w 0x14c17682eb04d2 0xac204848b0912 0x72c20585308b13 0x14374829302c6)) (q (w 0x122c2c480c1012a 0x9a402984090912 0x1601582ed05d6 0x68c07f802d013d) (w 0x102602983f90527 0x28422c4c4790922 0x1b343ec46298bea 0x27c2337c6290fb6))))) (q (q (q (q (w 0x5840d2468b849e 0xab4366ca490d53 0x18a40c887e50f1e 0x3d4345805f049e) (w 0x1f544ff89f68d17 0x1a2c3e3878d0f96 0xf0417a83548d17 0x3fc0168a890e86)) (q (w 0x17c02981a308f2 0x18a423c87db0cde 0x123c3d0824f0b12 0xac2c4868b08fe) (w 0x291a337c00508f2 0x1fd4345c7111376 0x105415184371096 0x23e41fd8629144a))) (q (q (w 0x190408488008d9f 0x1ffc38882a31096 0x17c36741098c52 0x1e8c04a88f90212) (w 0x1b3e0c081a28213 0x11fc24780bf0212 0x19bc02985890812 0x42600284790056)) (q (w 0x16263f288950fcd 0x2ac17981ff0379 0xfa4113861d0b26 0x1d8c4e588850c86) (w 0x27fc3ea878d0f92 0x11c02f8059049e 0x93c33d87d48cdf 0x19bc35486d393fe)))) (q (q (q (w 0x1401587a308f2 0x19be084848b0912 0x19141e0858113e5 0x134430585bb0a02) (w 0x162438886f7148e 0x17d447c8667055a 0x25423c87e50f1e 0x4c400481108b13)) (q (w 0x1c420eac1d502ea 0x6f2354c7b3148e 0x182c35446e98432 0x23e43d8884b110a) (w 0x27fc06480c1012a 0x1aa4345879c8d53 0x23e44ff87b11096 0x1a2e06480c1012a))) (q (q (w 0x162434585f50f61 0x11ec33780c90182 0x42424484870916 0x1e9a002c479000a) (w 0x6cc1aa82f50e86 0x42623c84f907f2 0x4241fcc5fb0f4d 0x51c3d14109800a)) (q (w 0xbcc158865489f3 0x1ba42c4c9ff0f66 0x22142c9860b0c3a 0x19be09a89ff0c86) (w 0x89c320860b0b11 0x1ec4425866f0ebe 0x4d40a2813b13fe 0x122427c87b10bea))))))))) (q (q (q (q (q (q (q (q (w 0x11e400284f70212 0x6940b28292800b 0x162601584088213 0xfec20a84370f49) (w 0x1a2e263842a8cdf 0x1b32337c66f0f4d 0x492354c19101ea 0xdbc344846900fe)) (q (w 0xf041e488f90cf2 0xb40588163078a 0x6940d1850309fe 0xa0402f80ff00a6) (w 0x19bc02f86a900ff 0x11a6002802b0b12 0x1b040f681e71305 0x23f41ce83cd0e36))) (q (q (w 0x164175850309fe 0xa2c142810900be 0x18a43ed82ed051a 0x1401584690bf6) (w 0x11a605f88f88213 0x34c3eb860114c5 0x131c36f866b0996 0x11a438e458981a2)) (q (w 0xe740258059079a 0x276a337c50309fe 0xb40b1862708d2 0x19bc07f81a50346) (w 0x140c02988fd145e 0x19be0b085308c4f 0x1c741e6837f0da2 0x1d0c512846905ea)))) (q (q (q (w 0x13fc1ce804b00b2 0x19ec51244698a06 0x189c23481a502c2 0x189a234c053049e) (w 0x11a41518a25049e 0x6044e344698f4e 0x11a4313c05f0346 0xac00281090812)) (q (w 0x23e438e410987f2 0x12c02c83cd0182 0x1aa41408a288813 0x32452d840908d3) (w 0xdfc46a46fb873a 0xab43f246fd86f6 0x1aa414082ed0f1e 0x1bf406380c90812))) (q (q (w 0x140c27f839d0df6 0x344191868a8df7 0x3fc1a884ff0d17 0xd0c02f82fd08ba) (w 0xac27980f50df6 0x1bee0848407000a 0x103423385290c59 0xb447c89ad0e22)) (q (w 0x3fc0d281a30182 0x1c3e1ce80c90812 0x9a40f3816313dd 0xbb417581a50346) (w 0x1c3c3f28409018e 0x140c27f86fd073a 0x250c07f471f8192 0x1c7c1a1805f08ba))))) (q (q (q (q (w 0x1bec2e485cf0bea 0x1401584f301ea 0x27237dc109080e 0x2041e6871f811e) (w 0x1a24347871d02f2 0xb406388f90da6 0x68c060816102c6 0x102406480ff034a)) (q (w 0x13fc37e839d0e1e 0x1401580c90a06 0x26b2344c6fb0212 0x3fc0d1840d005a) (w 0x3241aa86fd0782 0x1a24369c05f05fa 0x426002802b0212 0x277c344c05f0d9d))) (q (q (w 0x42427c81b30df7 0xc446541b38056 0xfc41f986fd0782 0x68c2068a0706a2) (w 0x6940b282fd00be 0x134432a470f80be 0x91c13489c08e3b 0x103448c85c501ee)) (q (w 0x68c0bc8a170a52 0x245c393c1a502c6 0x51c09d88cf81fa 0x2446113876c91ab) (w 0x24444e782bd1381 0x3f40d189df02f2 0x1ec42fa80831096 0x4ec46a89ff0f4a)))) (q (q (q (w 0x6cc38784f9028a 0x426002802b0212 0x67c0b083f91491 0xa0414586c103ce) (w 0x3d417682eb145a 0x1c6c01587a30322 0x13fc1ce88fd079a 0x6ce02c80050a06)) (q (w 0x79c36286a101c9 0xb41758a2d136e 0xfe607f80b10346 0xfe43ed85fb08d1) (w 0x13fc1ce81a502c6 0x6ca1fcc50311fa 0x1401583f900be 0x290c1bd89668367))) (q (q (w 0xfe436b838887f3 0xbb414086a900b2 0xe74029819101ea 0x1e8c314850309fe) (w 0x11a60d980050056 0x17c354807f0525 0x140d9862908d2 0x136a03fc02b00a6)) (q (w 0x6ce45b86310c1e 0x9a42c4824b13bd 0xe240b181950522 0x1b9402582d900a6) (w 0x16260be819e88d3 0x1b042c481951309 0x93c2348a2f051e 0x1c0c38a83330366)))))) (q (q (q (q (q (w 0xfe41e6871b0e32 0xe74029804b00b2 0x6ce28188fd09fe 0x3941e681790e3d) (w 0x19ac346869f0e36 0x2c41498a29023e 0x6cc07f81a3005a 0x23f427f839d00a6)) (q (w 0x2cc51f41b38a06 0x19ac36f846508ce 0x11a61ce83cd0e36 0x170c0ca80f90491) (w 0x11a41bf852b0a62 0xe7402c83f90096 0x65612787a100a6 0x298a1fcc6150ca5))) (q (q (w 0x93c11d85d90302 0x68c07f80d10c52 0x1f52234c1a502c2 0x11a415182c70302) (w 0x6cc26381950346 0xa4a0cac50309fe 0x1fc0ca805f0c4e 0x1fe002802b00a6)) (q (w 0xdda0cac4bd0f11 0xe3c26141b393f6 0x16944634293882e 0x17d415589a8858f) (w 0x23c040809c88d3 0x68c063816302f2 0x1a343438059034a 0x1c8c3358667079a)))) (q (q (q (w 0x3244ea80950182 0x20420489c88103 0x140c27f86fd073a 0x1401586d30192) (w 0x2a04433407f80fe 0x20615185f50db6 0x1fa204c21b0379 0x10dc0d944c389f2)) (q (w 0x12ec3d983fb0f4a 0x1a243d387890952 0x14467813b13be 0x1fc0a3813b0212) (w 0x1eca0d9c02b0986 0x4240d987b10102 0x167448540818986 0xfa411385b505e6))) (q (q (w 0x18b42c087a50ec2 0x4ec09a8a230c1a 0x27fa084c407028a 0x277a0d9c281116e) (w 0x4ec3d380fd0e4e 0x89c0414589828e 0x5143d887a50ec2 0x4ec0d981090b12)) (q (w 0x1fc26180810df6 0x163d6802b000a 0xae1bd837f104d 0x1fe38687450b0d) (w 0x16042dc408186fe 0x4262b587ac8107 0x1a920d9c28b11ed 0x42400244c386fe))))) (q (q (q (q (w 0x4261428a50800b 0x1626102820b0d91 0x1ea2313c2bb05d5 0x24c0534005800a) (w 0x1600287ae8c53 0xbaa343c6f10591 0x176c3324689856e 0x11a444c865e8d1b)) (q (w 0xfec21946a98c32 0x1b6e14486c88da7 0x2712372c2b50576 0x13d435246f1805e) (w 0x1c0e08c846a8df7 0x1912387c3f10819 0x230c12347158c3a 0x1c7e16588e48e33))) (q (q (w 0x87c10c82cb1315 0x230e17f83508e4f 0x91a467c1810341 0xe8c2ab48d5845a) (w 0x60428d8561136a 0x244607884329217 0x245e06883230855 0x251a384c7090d91)) (q (w 0xe3c18e49438322 0x244a3c415082e 0x262e30e863e92cf 0x10a4021896701e1) (w 0x17bc1fd8439085a 0xae441149a98bfe 0x10a402180f0936f 0x167447549b9885a)))) (q (q (q (w 0x270612a87a09377 0x5ec0d149c7800a 0x272623c84fe82f7 0x22c620a88b1082d) (w 0x26a607a823d1351 0x272e26884cb0e19 0x1c42344c2050d11 0x1a924e7c4d10996)) (q (w 0x26c407f49db8386 0x27ce1e0850093e3 0x271c00289a90f4d 0x19842ce89829353) (w 0xae4158856d0f66 0x27761f889dc93eb 0x1b144fbc22d0489 0x15b41c4816513e2))) (q (q (w 0x1a24175820b05fa 0x121c1e285029423 0x288e2df88be942f 0x19ea4fac9f51421) (w 0x186c1bb4a25855a 0x1e940c089f49453 0x250c4d487a30f5a 0x13a445849a9938e)) (q (w 0x17bc21c83fb09ce 0xae44fac7a70f66 0x28ac49489f49457 0x1e8c0c08005098e) (w 0x1b12494c9a9138e 0xacc50849a993e2 0xe240b281631352 0x1e9417e856d0d12))))))) (q (q (q (q (q (q (w 0x22424d4c7ad0302 0x26a43d149f1855a 0x24a64a189c71252 0x140a4a1c48909fd) (w 0x124427f49a9878e 0x1ba610f86e8938f 0x24a24fac4690595 0x10ca494c00504b6)) (q (w 0x1f52508c0d10646 0x96c27c4a2b8912 0x28ca494c0051252 0x183c3164a3d87f6) (w 0x1c6615c8718947f 0x761b2801d06b9 0x1822521c32106b9 0x110c2ff85ef0af6))) (q (q (w 0x10aa002c0051252 0x1942494c33901de 0x16944704a4b8c1a 0x164425c883a949b) (w 0x1600287a894a3 0x1402529c5fd0c11 0x29861e0834f0742 0xbaa531c34901fd)) (q (w 0x160c2954a658d46 0x270c28042f985f2 0x29c601883329387 0x161c18386ff0e89) (w 0x29e60e5801714e7 0x29ee2c18301104d 0x29fe15b81850489 0x154a540c1870491)))) (q (q (q (w 0x270c542c39f0736 0x2a1e3a585a29387 0x18d2107c20f05d9 0x139c2144a8b8b02) (w 0x19942ce8554951b 0x2a3e318860b0b76 0xdda548c3b50679 0x161a549c4ad0942)) (q (w 0x140254ac6730e7e 0x2a660a28a978792 0xb9a54dc1411255 0xf4428a4a9d8572) (w 0x2a863018936953f 0x18fc0eb858b02e9 0x2a962c5863c9547 0xf7c1bb4aa78be2))) (q (q (w 0x2aae2c685b89553 0x1ee2556c0eb0859 0x14dc0ba4aaf8ac6 0x1bdc1834ab18046) (w 0xff420c4ab38cce 0x25ae4b5881e956b 0x10ba527c3c1149d 0x12f4425442f87f6)) (q (w 0x2532153c2a7156f 0x36433c494d8392 0xe941d54ab981aa 0x111c1888410874b) (w 0x2aee21a88828757 0x190a0f8c1f10319 0xf942dc4abd895e 0x11f426484fe957f))))) (q (q (q (q (w 0xa2c11882ec9583 0x27640c289bc9587 0x14324dec24b048e 0x1452562c4e107a2) (w 0x5642884ac787ca 0x2b2e09d85029593 0x21a254dc4cf1535 0x10f42864acd8896)) (q (w 0xc4c2094acf87ca 0x2b461f585128627 0xdda039c0730e9d 0x13943304ad387aa) (w 0x17c44bd4ad58b4a 0x14e629c841892f7 0x191256bc311082d 0x290a56cc5f3097a))) (q (q (w 0x10f42c88a43803a 0x18fa56dcabf07ca 0x165c2f88619054a 0x165e30c88aa854b) (w 0x145256ec5f31319 0x15ec5294adf87ae 0x17a4224898c95c3 0x10541c7841695c7)) (q (w 0xa4e149841495cb 0x154a573c21105d5 0x9f432f4ae98b3a 0x12b4209427f84fe) (w 0x10a4021842c95d7 0x2bbe19d842a95db 0x2bc62f485ff0c11 0x2bce2ff843f0c11)))) (q (q (q (w 0x14f257ac3df0a2d 0x3fa57bc63f0472 0x6044624af980b6 0x2bee26789b6918b) (w 0x20c256bc5f715ad 0x1902418c3fb0876 0x17745764afd8bba 0x4e41734aff8ba6)) (q (w 0xf6c186835e9603 0x2c16151887c9607 0xdda583c3110825 0x1432435c43110d6) (w 0x162c4c54b0989c6 0x2c2e0f985b49317 0x21aa577c0e915dd 0x1a407483391606))) (q (q (w 0x21ae1ff8ad681d3 0xb92452c4dd1149 0x17cc1534b038572 0x137c30f8476854f) (w 0x2c3e15c8246961b 0x21f2588c40115d9 0xab44bd4b13855a 0xf4c2db4b158c32)) (q (w 0x2c6634a86e6962f 0xf4c2b9831106b9 0x16a42d84b1b866a 0x2c7e0c8857e963b) (w 0x16da590c14105cd 0xcf42144b238b4a 0x2c1e2278b06964b 0x220a593c4890819)))))) (q (q (q (q (q (w 0x100421648838876 0x2cae2c7853e9653 0x2a92596c6050499 0x168a552c5f10c32) (w 0x18144a74b2f83d2 0xb1e27282c6929f 0xd7400e83910641 0xdc41ea8a4c803b)) (q (w 0x20e641c8248949b 0x2cc625a80890259 0x92415980b111ed 0x109253fc24514fe) (w 0xe41a04b3387de 0x2cd61ae8367076a 0x2cde1c3846106dd 0x2ce615e82bf0d49))) (q (q (w 0x1e3a42bc44910ad 0x7a40c44b3b855a 0x1dc20c4c5530aae 0xa7438a4b3d828e) (w 0x122448c4715837a 0x128c20088a4967f 0xf441ed8376914b 0x2a8644c8aa09683)) (q (w 0x18f40ec82770379 0x10045464b438c82 0x16642a14a8d8c02 0x166625688628a87) (w 0xe1c29181c91529 0x18d2291c6310c5e 0xc421248638392 0x28f25a2c0df0492)))) (q (q (q (w 0xa341734a3d886e 0x21742114b478272 0x2d262c8886690bb 0x2d2e2fa84af1105) (w 0x2b5a5a6c1710ce1 0xd3a5a7c3fb086e 0x1c18e4b518706 0x1674263866096a7)) (q (w 0x19942ee843296ab 0x1834267865096af 0x2d6e2c3862e96b3 0x13ea5aec0d10865) (w 0xc4420c4b5f868a 0x55428b4b618bee 0x2d8e1f284470962 0xbca58bc5a5162d))) (q (q (w 0x114c304415182a2 0x21e622a887896cb 0x112c2578afd1319 0xebc28b4afd8be6) (w 0x127e1be849e875f 0x145a46fc4cf11bd 0x23425b3c3e5088e 0x16f6523839b0b7a)) (q (w 0x16e25b4c0230635 0x14525b5c59107be 0x26325b6c15707d6 0x26361fd85f3086a) (w 0x220a5b7c44f10d5 0x17ec3a148838bf6 0x26162ae898496e3 0x28e25b9c55d1305))))) (q (q (q (q (w 0x17dc1d54a398aba 0x262e2f8898a8757 0x2cc2039c45500e5 0x10dc58d4b3182a6) (w 0x20ce25388329637 0x1b1a39dc4470e75 0x17ec4b34b758aba 0x29ee2498a7a92cf)) (q (w 0x2b12074c44501d1 0x15b45034b77887a 0x1aa630186a8940f 0x2b9a5bcc3d51551) (w 0x15841c44b7b8286 0x13b41ba84ee96fb 0x13be2b089b489db 0x296a4b3c3ff12cd))) (q (q (w 0xdf437e49b58926 0x23f61be88fc8dfb 0xdba015c4930055 0x280252dc47b090e) (w 0x12dc5894a01818a 0x19ec2ee85389627 0xab425e86410c86 0x16dc2d483768a73)) (q (w 0xc740d581a706b6 0x6f4011839102ea 0x186c0eb84150832 0x19ec32185dd0c3a) (w 0x17cc25e82ad110a 0x6ae2b28aae834f 0xd6e4b188c90ef1 0x207a464c74d0b45)))) (q (q (q (w 0x12c0d0496387de 0x8842dc4aaf8306 0x2e0606d882496ff 0x2e0e30d84ab1109) (w 0x23ba5c2c7210e89 0xe443214b8787de 0x2e2e25c89fc9713 0xca41fb80d50849)) (q (w 0x9a41358244971b 0x243e4878554971f 0x154a5c8c1e503c6 0x179a5c9c51b0652) (w 0xaac3214b958c06 0x12cc1bb4b978b26 0x14325cdc4a31733 0x2db25cec3e5088e))) (q (q (w 0x108a5cfc4e30882 0xcbc4654ba181aa 0x209421080d51747 0x1b7c39a84d8974b) (w 0x10641ab8414974f 0x1804200843286af 0xdbc240840c9753 0x9225d5c6791566)) (q (w 0x10325d6c0dd045e 0x6ca5d7c493120e 0x6ce2068631002e 0x2ec633386910199) (w 0x59a5d9c1c102cd 0x36c41c4bb58d62 0xc7618e8418976f 0x1ea45dcc4cf0f65)))))))) (q (q (q (q (q (q (q (w 0x1d8409f87889777 0xebe1d78510977b 0x36c06e80df1761 0x18042718432977f) (w 0xf7c25a85129783 0x2f1614586309787 0x10aa5e3c143041d 0x194a5e4c0350072)) (q (w 0x13543524bcb906e 0x15a41a74bcd89a6 0x17342f08418979f 0x14041be84fe8b9b) (w 0x1e0c21d880697a3 0x10e4228877c97a7 0x15743e84bd397a6 0x127c370872e97ab))) (q (q (w 0x1b861018908893f 0x2400f81110261 0x4c6333867c803f 0x16ba397c5fd118d) (w 0x232a484c59107ba 0xacc2c44bd78736 0x271a5ecc2e705da 0xee41bb49c78282)) (q (w 0xe5438f893708da 0xa8c2fa886710aa 0x2dd25edc46913ea 0x17642fe878313d6) (w 0x17d4433858117b6 0x18644bd87810546 0x170c2aa49eb8546 0x10b25eec24917b7)))) (q (q (q (w 0x2f7e201860501da 0x4ca5c4c38f1711 0x253a0edc1db03b2 0x1cac24d40eb81d6) (w 0x6d4343449b8db2 0x1a1e0588bb0836b 0x253e26684c90e21 0x232a5f0c8990cc9)) (q (w 0x103406580c305ee 0x2f8e195832507de 0x2eda4b2c16112c9 0x193c1254be58302) (w 0x9242e2892e97cf 0x133c06d871897d3 0x2fae0a681048e33 0x24ba5f6c9270489))) (q (q (w 0x10325f7c0db13d2 0x107c1254bf188f2 0x14b25fac98517e7 0xbaa5fbc1c70396) (w 0x2bb45924bf9828e 0x60414a88be97f7 0x29f653e833297fb 0x21ca5ffc28b0d49)) (q (w 0xca44b548738cd6 0x4c6098806092d7 0x25d619880df12e9 0x18b2600c1c705d9) (w 0x912601c60f0902 0x2f9214ac181052a 0x412602c18117ea 0x2fb2603c82501a2))))) (q (q (q (q (w 0x6041254c09898e 0x303602f81a49817 0xae45fe8bf317d9 0x11419e4bf38302) (w 0x3046306862e981f 0x1af2609c2b90cad 0x25a235ec1890cea 0xfbc2064c1588fa)) (q (w 0xfe01f833c982f 0x194252cca5914bd 0xc2260cc4d10b3e 0x1c3a60dc6790e02) (w 0x307e17e8c1d8902 0xca41fa84d30841 0x58c10581a49843 0x291652283ce9847))) (q (q (w 0x30960b283030a5d 0x309e0c183311309 0xf141aa83810a05 0x1540268a1a9853) (w 0x7a43654a1b8426 0x30b602f83549857 0x23e21f3c3e70a1d 0x18b2617c6c502fe)) (q (w 0x1982618c60f08c2 0x3c47c4c338562 0x24b6248892c986b 0x36c014802717d1) (w 0xaec15a86c897d3 0x30e61f78bae986f 0x155261dc0790eb1 0x6045d64c3d8b76)))) (q (q (q (w 0x25ae0c0896a987f 0x26a2620c4c90d49 0x37c47c49a9891a 0x25d60c389749887) (w 0x31160f381ed0aa9 0x2b9a42cc2fd10b1 0xc40d14ae78292 0x1b9637282ec988f)) (q (w 0x1084624c02f0d0d 0x692625c3ef104a 0x46c1724c4d8032 0xe842124c4f85d6) (w 0x71c3644c51904a 0x69433a81e704d2 0x36417582ed0346 0x59a629c0f701f2))) (q (q (w 0x68c0cf80fd1802 0x315619884249803 0x1c3a62bcab90cf2 0xdbc1838c5988c2) (w 0x945994c5b8e02 0x31760c183310346 0x1b74137826b05c9 0x103459b852a98bf)) (q (w 0xe8423387110602 0xfbc6298825084a 0x317c2e380c10192 0xfbc62b867511f2) (w 0x146c62e80c10192 0xc04504840c8a57 0x26141d185a29413 0x29a45ba81931306)))))) (q (q (q (q (q (w 0x2cde35187470ea6 0x31861b784d309e9 0x64c4c1859f0d92 0x1d1c59b8a6916ea) (w 0x8141058c570cea 0x282406080c9184e 0x1a4a534c3ef0a36 0x14bc3888ba50326)) (q (w 0x1b24516840b0902 0x146c102820b07de 0x30406488f90cea 0x146c6138a0914d2) (w 0x12dc512469387de 0xb9c07b8c509413 0x171c240826f0e22 0x1b243088a2d050a))) (q (q (w 0x3241f7867511f2 0xe8c525426f8182 0x29a626a8421144b 0xd8c1b083e508b1) (w 0x14ae349852a96eb 0x19e4212804b188d 0x183c31846939572 0x1c42623c481174b)) (q (w 0x2f4427f839b08f6 0x11ee1f785010842 0x18ba295c52b0f3d 0x2eb44654c518b0a) (w 0xae44644c638302 0x301427788f9056e 0xe8406480c1184e 0x36c41283ef125e)))) (q (q (q (w 0x319615b89bc9193 0x14ae29588c90f3d 0xa8c59d48c9941e 0x129425a83769677) (w 0x31a601881a098cf 0x31ae06c804b084a 0x193c11686ef0589 0x13bc124866b03da)) (q (w 0x20940c08c27180a 0x232406080c901b6 0x1272295c79f0a56 0x2c4c40948c98e56) (w 0x17d43c4884b102e 0x1e3458a87d6980b 0x18445ad4c6d8fa2 0x1a94637c73f16b7))) (q (q (w 0x314a638c4810db2 0x36433a84f50b12 0xb241714c7381aa 0x59c0d881af038e) (w 0x12dc3d542c99766 0x30163c482ad180a 0xa1430884930c61 0x162460287b104de)) (q (w 0x6940be854f0416 0x11ec63982c90342 0x23e437786b90f46 0x3dc07c866b0cea) (w 0x36c29580c70192 0x108441280d901aa 0x36c4ef426f87de 0x9be137882508f7))))) (q (q (q (q (w 0x2acc513839d06dd 0x301620f80d51572 0x9ac1fc854d0b8d 0x1b6463888c884d7) (w 0x82c1428b5a8a9b 0x12743d18c530b12 0x1d1447c80c7129e 0x30433a86670e56)) (q (w 0x127623080d90192 0xad430a826b05cd 0x314c5d985890342 0x121c135c4d90f46) (w 0x9bc230849d06d2 0x1ae41f7873501ee 0x3e4060866b0cea 0x127629580d90192))) (q (q (w 0xb240d28211079d 0xdb42698a270f46 0x107c602894f1566 0x1ae438d86ef11f2) (w 0x36c06c866b0cea 0x1cd407b826a8593 0x3e433586750d72 0xdac1bd850301b2)) (q (w 0x127420682c906d2 0x324137852b07de 0x9ae07c80f70182 0x140a164c1550f55) (w 0x11ec135436d86f6 0x19e45d98c6a84d7 0x194a1e7c6bb0d26 0xb7c0d086150aa2)))) (q (q (q (w 0x11ee35c8bb30b12 0x171c0e3864d05c9 0x69462f854f02ce 0x19d435c847b0346) (w 0x11ee21280ff0662 0xfe4173854b13a1 0x82c2c48c370c2a 0x1a4e2a785c6893b)) (q (w 0xbac6008c5f0c9a 0x3f433a86b9093a 0x1e8c23dc47b0096 0x3041e7873d09b2) (w 0x10941d0852b0192 0x9bc23083ef04d6 0x9bc21283a114b6 0x324060826b079e))) (q (q (w 0x1e8a24ec3ef0a56 0x118426c849d17e6 0x1cf413784250742 0x324060826b079e) (w 0x194a24ec3ef0a56 0x296c24e464d8572 0x14ac06480c1079e 0xfbc13584250742)) (q (w 0x18643ce449d84de 0x1c6e43e8aa7055a 0x13641b5832918b5 0x30423d84248e57) (w 0xe8439583ef0192 0x3041e7873d084a 0x1e8c0cb83ef0192 0x9ac13780f50c0e))))))) (q (q (q (q (q (q (w 0x70c0d241978a56 0x11ee3088291038e 0x1aa43f28baf0c6a 0x1cae2068383098e) (w 0xd8e023857306c5 0x1b8e37183310ccd 0x6043678bb30341 0x99a464c6750d72)) (q (w 0x1f641b186e30e56 0x1f843f3836f05ee 0x10941d08323018e 0x324060826b079e) (w 0x127420682f50a56 0x9bc26484cf07de 0x10740cb84f308b2 0xd8e07a84070c0e))) (q (q (w 0x140c02f837b060d 0x65c1b1814701fe 0x30413583cf0e02 0x1274206852b0192) (w 0x2484635419787de 0x193c5ed4363968a 0x277c0c0824b0492 0xe84230845989b2)) (q (w 0xfbc1e7873d084a 0x116224ec0c90182 0x10941d0830706d6 0x10341e7873d0e02) (w 0x109424e832907de 0x11661f780c90182 0x12760d08bb30345 0x1cae1278c6d0fa9)))) (q (q (q (w 0x8b42aa81ed0589 0x60412582490b86 0x17e41b1866b0dde 0xb644ff872b0f5a) (w 0x18d407e847a86c7 0xe0c1b185030c5a 0x109418386e306f6 0xd8e16c83cf0e02)) (q (w 0x10341b182f706dd 0x116426784c914b6 0x10941d083cf032e 0x31c06480c104d6) (w 0x65e29583ef04de 0x9ae00983471565 0x92a0cbc1970f3d 0xae4137cbcb0aa2))) (q (q (w 0xe84335873509b2 0xa440d782c486c7 0x19ac33a86ef0dd6 0x162437282ea879f) (w 0x11ee33a86dc88b3 0x13543068c3906dd 0x51c281452b89a6 0x1b8e1458c508dbb)) (q (w 0x1e1c3b785970f09 0x65c3b845978efe 0x1bae12987d68dcb 0x1dc2395c2530f19) (w 0x15cc2dc492184b2 0x137c1bb49d18b16 0x19de33b80e093ff 0x15325adc167033d))))) (q (q (q (q (w 0x153624086a5050a 0x1caa5e5c4791109 0x171a395c619110a 0x4c6264bdb84da) (w 0x1e144f587869803 0x19ba602c25913d7 0x19be321867b0b02 0x32c24184951195)) (q (w 0x48600781208907 0x692465c0cb0cd9 0x1f52626c00f002a 0x314e3c28c5184a6) (w 0x2c462686770b11 0x13d45f9866d005e 0xbc05881970f46 0x19de41283ef0842))) (q (q (w 0x18643e788ab0f19 0x165c375825318bf 0x76c2da45978c4a 0x2b4412686591132) (w 0x8cc30183eb02a6 0x1e1c3ba876f0eba 0x29141aa41db8efe 0x53c43c87c9064a)) (q (w 0x120412987cf0f1a 0x165c0ed8c510926 0x684101821102ee 0x312c0078015189a) (w 0x2094068840b08f2 0x2c446583ef0842 0x20941f78421005e 0x165e44a878883b7)))) (q (q (q (w 0x21e60078015119d 0x1d8244ac1db1896 0xcbc2414c5182ae 0x31c601780b118d7) (w 0x19d4091811d17b1 0x108401780b10196 0x76c44a882507de 0x19de0cb86770f46)) (q (w 0x1dba639c6eb0f0d 0x31cc3958619110a 0x19bc3c0472b98a6 0x314e12c82a3160a) (w 0x6843c285511495 0x312c007801504b2 0x314c0cb83ef0842 0x19dc2058479032e))) (q (q (w 0x102c23c8c5298e7 0x314c12c878498a7 0x65c33b8c73092e 0x314e017866c8cef) (w 0x21946034c738842 0x10842068047068e 0x1624627486587de 0x31cc3d184f50572)) (q (w 0x5c34380b10cea 0x10840178677081a 0x19de0cb882507de 0x1b92103c2070d89) (w 0x91233bc67704b2 0x15cc1ae4c078302 0x4c2639c45507ca 0x2c446540a18142)))))) (q (q (q (q (q (w 0x1a7c41086de9197 0x10344ee848701c2 0xbc4658c4b002e 0x209405883ef0842) (w 0xe6c1bd83cc81c3 0x103427d813f12c6 0x19e4245892b0e46 0xfbc210802f0d0e)) (q (w 0x38443c88250162 0x932070c677032e 0x120438846778c06 0x83410348cb8926) (w 0x162c2b9853e840f 0x21964328776841b 0x81c0f081310341 0x68a63ac8f90d8a))) (q (q (w 0xa0c17340a18142 0x31e6058866c98ef 0x20941f78421005e 0x5c0ed840c98f7) (w 0xfbc070819718f6 0x31ee49087a283b7 0x76e0ed8c7d832e 0x1b1253fc18114fd)) (q (w 0xe0c31a4c7f856e 0x232c5d5840d1903 0x120c47748cb91f2 0x4c409e81249757) (w 0x2acc1b588c90216 0x1aac1f78c71081a 0x42e06f80dd11f2 0x4d4355cc0510c9)))) (q (q (q (w 0x1034559837b0142 0x232404784830302 0x23e43478c4b07de 0x23e41280df01ba) (w 0x8fc235811905c5 0x46653f813d0b7e 0x8fe07081970d55 0x19e43a985a309dd)) (q (w 0x91413985c685c7 0x14a4381863284e7 0x604631819f0c1e 0x209406f8421065e) (w 0x312c24b840d136a 0x1a8c171448387de 0xe140e3810a8c67 0xacc559819f0d8a))) (q (q (w 0x313c2068243056e 0x37447c83ef18e2 0x6bc5ad410b81be 0xda41c2808f0302) (w 0x37433a86b91566 0x1032047c82501be 0x1084085808f18d6 0x37c06e8c4b07de)) (q (w 0x4c4464408f904a 0x23c06f80dd0422 0x3840ed882512c6 0x9c4092408f832e) (w 0x81c1168b8f048a 0x23240c08131012e 0x23e42058ab3070a 0x23c60287a2812f))))) (q (w 0x1c0a047c0e1032e 0x125c1f78c470c1e 0x6041478b5a8217 0x2acc04b83691196) (w 0x125c206810b17c6 0xfbc2108c4b011e 0x65c06e86750d72 0x23e0ed882501be)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026874047126118425),(14,586853704731496090487578239174),(15,66498963705999737574629509),(21,68725181653069),(31,113263121064079),(41,3837377657284981891077),(54,7674552683927042113669),(57,1031448023216103557),(63,4021840617514677665836),(64,4021840617514879008812),(65,127557308907629),(71,27916242340567030042148957143345471492),(74,247720521641435143),(79,378317763405463556),(80,9500652770468108066127486679072313332726499426308),(91,1270064574820999191),(112,415986241059241028724246356009),(116,8449622213886123122823),(117,8191327264458348617881),(121,117657945956485),(125,57181181501447),(132,572025876515348512),(133,4612109406825978961949),(134,9224371956933029240979),(140,70347555450671878289673152708834333466749665273757700),(144,57177356419077),(152,21761550277852453192908804),(168,7121298999746992775313),(189,3837138965954975301639),(196,88859885105833825941127174),(202,139103053717532),(203,6198651001501764984857),(211,139103523479709),(212,1098981675118174345),(213,109962438058089),(217,20771662115917615945649282286008549382),(218,4648863265240792809516),(232,9335151500565008490670),(234,4624934149143260406514033687306397),(237,3407744426338601201478374013714473),(248,97318054715526),(259,1783457341564592145),(262,1139536613296603300),(263,292766964148076561),(266,1026906483659022361),(280,68725651152941),(287,15347551420390523766820050011862129759795592634377),(309,30225949715258441121996806),(311,571996189500039190),(313,3615931166055800913958),(319,1148553159809392795),(329,623995532539951399431013286044),(330,468412848314703913),(334,139100905914525),(338,1148557008569901229),(339,1148557007496159389),(353,1432213955031851062),(355,1148557009711014095),(356,106113677893728),(357,140200686117036),(359,69825297276990),(369,2555833697524128951754384298000388),(380,4612154448320548937801),(393,990910679573143685),(398,604183656060510382628976263300),(427,9003002017000365564103),(429,900803498021822473),(433,15952663001182005286527008519512702980),(438,436899746557763616),(439,224306412503116),(452,57181383196708),(466,38387453479846891496267846),(468,968384434159108228),(469,8449622216635707965641),(471,1013430876934627488),(487,2555742085427971425024115575144452),(499,68010268698602296885641361),(508,69826370846779),(516,102266461061265),(521,120960776315076),(525,1139540462862532821),(533,999917878962077846),(535,9076770979996407218326),(536,1013428127551529110),(556,122106193546838133239447581),(561,1499200),(564,17114833069),(567,74357940935342691024781490),(573,2140065534968940511236),(577,170158465473170564631512188353106875187204),(589,29017651170518961356374044),(590,88255422205017766615908356),(591,307037240588872628475169177628),(609,32946549363266367393218604),(630,139653010940118),(631,60479917973545),(634,69825297129531),(636,105559626096665),(657,309521885084379590869811314725),(658,106115690905654),(661,15053115190025522962517),(668,1139544861512999069),(671,1062977070777794724),(673,73752924623204367514050724),(674,140203706269907),(678,170157800757758147670517743929882518585372),(708,1819489987478298665),(715,140204712886300),(716,73752777004220180550230217),(734,4685909891720273322016),(742,124809335447748),(744,139104060145843),(779,14905536733288342437946),(785,74357940935341591244529842),(787,571992890025566240),(788,515045322516465967765447049350),(793,20937450554298668790450899543067246596),(801,139104060407996),(803,9408812373322977894598),(806,572024230267854903),(816,140203706269886),(817,9298185943824139460677),(819,213856219611140),(820,14351814601070975533060),(821,216055242866692),(822,1992356458997280194564),(823,9335043396576127787076),(824,9335097462319832473764),(825,213858904293420),(826,222652312633348),(827,9408695262138332397718),(828,224851335888900),(829,139102986404004),(832,3252489),(833,3318025),(834,3350793),(835,126113985249460228),(836,292764215503298592),(837,972895723387936791),(838,9408947493957323702462),(841,549484239281078311),(842,3252501),(844,3318037),(845,3350805),(846,37480722140567033904218156),(848,3252503),(849,57181383041071),(850,3320765255823988736044),(851,3350807),(852,140204712902839),(854,3350811),(855,3318049),(857,3219749),(858,3252517),(859,3285285),(861,3350821),(862,257521149436727042284453937156),(863,3350823),(864,216057927548972),(865,1787960941527588882),(866,217707194990636),(867,59380608049188),(868,222105241501740),(869,224854020571180),(870,41211017252701483865499988218075226120),(871,468404601037856776),(872,139102986444964),(873,9076798001594171441302),(875,74962403692009472916652069),(876,213861052039244),(877,14905261979072094126109),(878,436899746759057433),(879,216060075294796),(880,1071986469256175665),(881,563017030409134125),(882,6198790622437203173461),(884,12953534641),(885,139648245415990),(886,3187007),(888,3173159765939943784452),(890,140203773345996),(892,3219781),(893,314465183056012789434441646124),(894,468429892288651341),(895,3318085),(899,3252551),(900,179774043832364),(902,222657145061452),(903,50583642480708),(904,217709342736460),(905,15052948535398095282194),(906,76473561164703735578198173),(907,378317763069919236),(908,4685909891719199383577),(909,1139536614571098140),(910,572024229395554366),(911,1148553159809441964),(912,3318097),(914,57181382934533),(915,1148553160883183793),(916,3318111),(917,8117134914158596423704),(918,120960709206217),(919,1148557009912447198),(920,1148557008301654229),(921,1148541615004664012),(924,959377234770149510),(925,1139534415078695046),(928,1026930674324283433),(929,1098999269787607236),(932,8449581680390435315848),(935,8449622214435878797445),(938,140202833862860),(939,9335178535360200933549),(940,8302007721203017785480),(941,2109620692289712716710386317246500),(989,66497118752335100499361832),(1020,977365238222061640),(1039,51682885648457),(1040,53332153090127),(1041,69827377741886),(1042,51682885672982),(1043,563009333223923780),(1044,110511187443849),(1045,468412847844802582),(1046,51682885574678),(1047,864776896066879513),(1048,1139528917520195737),(1049,139102919524565),(1050,8117549265122436989068),(1051,67624126308374),(1052,423386197419933718),(1053,1148557009039884501),(1054,9408852906269715611798),(1055,9002984002601856082053),(1056,1067469668241670228),(1057,1139546511787262172),(1058,4295295000),(1059,60480119676998),(1060,977347095474798616),(1061,1148557009576755388),(1062,192970331111500),(1063,106113677860960),(1064,1013431976714764489),(1065,140204712886460),(1066,140204712886465),(1067,1121531562716569813),(1068,3837377677628765970468),(1069,8596867351469420511256),(1070,572017632124526614),(1071,139104999932097),(1072,83567179005976),(1073,563000534983090213),(1075,1148557009576886460),(1076,120960776315090),(1077,1031443076219478163),(1078,572024229194113079),(1079,1026943868463816800),(1080,30226466255621554296102916),(1081,3172948079714691497988),(1082,12953264168),(1083,990910679573176521),(1084,57178295967749),(1085,136905774579798),(1086,139103590645948),(1087,140203773083820),(1088,9076901584935490994326),(1089,120960709206169),(1090,139104999932061),(1091,2140020493476518051844),(1092,105007722922016),(1093,121510330744989),(1094,10268098600),(1095,139102986543292),(1096,139101979771037),(1097,972894631259349149),(1098,171519594839442272280569986178670961852440),(1099,140204712829085),(1100,140200551833772),(1101,8449599694788474929321),(1102,9297843613625530097688),(1103,88521223381088),(1104,69825498669118),(1105,1139541563179573456),(1106,1139534415481462938),(1107,9335065933273479381197),(1108,139103053660317),(1109,139104999973021),(1110,139654017376430),(1111,1071984268623323333),(1112,9002993011450579665102),(1113,1139546511787131068),(1114,8043753310768690962589),(1115,69827377725500),(1116,136903425425432),(1117,16710549528),(1118,571992890495336480),(1119,571992890495352870),(1120,8560320698775009566884),(1121,3837377671030823256069),(1122,4685909891719199383593),(1123,1148557009711120606),(1124,257521753346175968497299931140),(1126,16980091054),(1127,468404600568053768),(1128,572010484829143110),(1129,62871706505693199774892168),(1130,34088820334614),(1131,604186074354943536038968729682),(1132,76473634987712128990462130),(1133,139104127500494),(1134,139105067180238),(1135,4685909894469454929945),(1136,9298230997419579539660),(1137,136904768676053),(1138,1148553159809417388),(1139,4685909891719534927897),(1140,8781695128552868380704),(1141,130857454665777),(1142,83015275585544),(1143,454914145604223049),(1144,114905475416096),(1145,69827377856604),(1146,130300517498972),(1147,2140029502323630850052),(1148,218254266122244),(1149,9187541525778134745284),(1150,563007134804615245),(1151,3837377677628094857224),(1152,3726625148994528288793),(1153,184665178586136593),(1154,8412616117598292582454),(1155,563017029805252677),(1156,1139541563179376841),(1157,55530639253545),(1158,436899746289025041),(1159,495453137776599078),(1160,4990022472863264961743147158880390),(1161,3837251568591855493145),(1162,12685000861),(1163,999917878961037335),(1164,563000536661000252),(1165,864796144030826669),(1166,9335151507164830122148),(1167,900805693085909017),(1168,1581080),(1169,819740899793092633),(1170,864776896871931929),(1171,69825297104947),(1172,8191327264457543311495),(1173,436900846605959197),(1174,563003286043729945),(1175,391858252256043033),(1176,391859901523484697),(1177,108308070047826),(1178,247715573369208839),(1179,1148557009711120574),(1180,6715317457704702353462),(1181,75318694191126),(1182,1098997070630109277),(1183,391851654179504153),(1184,328785314934104086),(1185,563003286044188704),(1186,7674624745369370738828),(1187,73752887684684622807498884),(1188,9371909852130196578344),(1189,572010485164728352),(1190,4575283472122610548773),(1191,1783478785128718412),(1192,4649007398023202455628),(1193,292766963879641105),(1194,1013431975908450337),(1195,1098997070764351684),(1196,562985690770677785),(1197,495453139454443542),(1198,9076811514592278274246),(1199,972895730301067411),(1200,118209782145156),(1202,9003074083391569174565),(1203,1026939476592099475),(1204,4685972943763988234284),(1205,3837346153530214768681),(1206,8560302678878136598664),(1207,8302025743848334500000),(1208,9335065929974206242976),(1209,1013428677844263072),(1210,57180443566087),(1211,109408387088422),(1212,9076811516241478590614),(1213,139105000005820),(1214,47834259333142),(1215,118211795779737),(1216,495453139454468134),(1217,60480119676966),(1218,66527232049190),(1219,55531176271910),(1220,1139531664621674661),(1221,139103590383803),(1222,139103322169557),(1223,139101174472878),(1224,69827377872958),(1225,9297978754048064987190),(1226,9298059818841827450941),(1227,9261364533069014925476),(1228,118761551708356),(1229,77078356160941473930887350),(1230,9371972920119112179817),(1231,125357748330601),(1232,1013431976714764495),(1233,1148541614803321039),(1234,1098999269653364805),(1235,131400163344446),(1236,563003284902903825),(1237,4612172464368527310884),(1238,3136320334185749331972),(1239,1148557009710989502),(1240,1787959290313760772),(1241,9261373529272213880982),(1242,563007134804648013),(1243,572025878461554743),(1244,609133602681357536392912240786),(1245,127557308375089),(1246,18740379544046989234716676),(1247,30239858483222),(1248,2039862),(1249,468428243826499616),(1250,3173083187703512612868),(1251,563003286044024861),(1252,121502545199136),(1253,1824027674583752780),(1254,279253416822448153),(1255,1783495277937418316),(1256,1139536613766406320),(1257,15089819488501457166344),(1258,15089819488502061203481),(1259,34088551628819),(1260,34088551653395),(1261,27203708975711765798461486),(1262,53332421550148),(1263,1581110),(1264,572010485097168925),(1265,572010485097603104),(1266,1148557008100319422),(1267,1148540514956067020),(1268,45633893752854),(1269,869278299422949400),(1270,1139544860908814523),(1271,4575067281746162974748),(1272,16980222109),(1273,436900846203641888),(1274,140204712665279),(1275,34088820334630),(1276,468428242014363689),(1277,9408812373322977894601),(1278,1139532216055480524),(1279,1148541615004565708),(1280,222653050986502),(1281,69822679752751),(1282,3837377677628564643848),(1283,3726625152843020312601),(1284,139103321751709),(1285,8707800048278948495422),(1286,85768416796697),(1287,524342),(1288,9076798001593969074199),(1289,563003285440167968),(1290,2361457992901016780828),(1291,436895898267099168),(1292,247725470584791078),(1293,1480737233094692327419541605974025),(1294,175375997321260),(1295,4648867771589467684908),(1296,4648867771589669011500),(1297,572024777003687974),(1298,572025878461669447),(1299,3837283095438648746009),(1300,139105066926284),(1301,9297978721614351212598),(1302,68725651284027),(1303,68725651234845),(1304,9408965508355497582782),(1305,972894631594893445),(1306,69827176046639),(1307,10469679129),(1308,66527231664135),(1309,1139544861982556286),(1310,118211795820677),(1311,68726725247067),(1312,3320778767723590647824),(1313,574473094970082798742581878982),(1314,3542180230654153293840),(1315,572024229395554336),(1316,74962403692009472916750488),(1317,69827377872990),(1318,9408974512256620175567),(1319,10219933115482406223945),(1320,140204712829133),(1321,1148554810553598168),(1322,279253416017141785),(1323,7379562373944026071057),(1324,314456114820962973672685223952),(1325,1837521980522930254),(1326,167679415926828),(1327,2361444477154332344336),(1328,3837359659931050475552),(1329,2988701341748555882518),(1330,3837377666632240193568),(1331,59380608049220),(1332,572025877991931983),(1333,7932919676104843198518),(1334,981902929958609095),(1335,178671847522308),(1336,12027664488512367419431),(1337,32946918275626545650696196),(1338,105007051849766),(1339,7084351460706658254912),(1340,4021840609817693560893),(1341,68726255427661),(1342,25994783138088232987705348),(1344,30239925387271),(1345,2324532975707915386898),(1346,57181181976655),(1347,1765480330611507246),(1348,307037240588845604125068541956),(1349,130300517253180),(1350,1148538315999994054),(1351,5172623582532897679568862473322534),(1352,131405062922374),(1353,123709890928846),(1354,4021840609816753848364),(1355,436900845800652817),(1356,436900845800595473),(1357,4685909891720541642781),(1358,571992890830938144),(1359,8302034751047723458720),(1360,1148557009173799084),(1361,76473782561643824523026564),(1362,140204712960220),(1363,139105000005852),(1364,123709689569486),(1365,1044961021591658672),(1366,74357129233564152391721113),(1367,468396903651024903),(1368,1049447026616762533),(1369,30225949719762040749342724),(1370,1098999270056042692),(1371,9408979022452310376605),(1372,1842020078028251140),(1373,1099002018902237397),(1374,1139540463198052540),(1375,1062977070509400240),(1376,563003285842878496),(1377,563000535318634528),(1378,8302025743849005637833),(1379,1013431976446206112),(1380,8302034753247350628505),(1381,436899746758762521),(1382,1013430876733325465),(1383,1013431976714756297),(1384,1013431976714305681),(1385,123709689569484),(1386,140202833731774),(1387,1031443076219551945),(1388,9335178530960543547549),(1389,5132024102819174754963721633185968),(1390,1139534415280120018),(1391,8302034751047723122833),(1392,1148554810553467081),(1393,1139547610023633106),(1394,1098997070630109389),(1395,436884902143926289),(1396,131398619643974),(1397,1013428677710028996),(1398,9076798002144061571207),(1399,8191327264457945718919),(1400,1139547610493419735),(1401,1121530463204942039),(1402,1013430876934611104),(1403,76473782561670217097584866),(1404,328780366661992465),(1405,4686035998007800373303),(1406,1139534415078588569),(1407,1130525566757953671),(1408,292768064666312729),(1409,571992890830938160),(1410,139103590645953),(1411,1031445275242733721),(1412,9408852908468806017232),(1413,1071986467646464175),(1414,9408852908469007302810),(1415,571992890495352854),(1416,9076798003793396162695),(1417,139103590686877),(1418,140204712960157),(1419,1148545462221480112),(1420,2597141),(1421,1031442526463713481),(1422,1062977069301235887),(1423,1117020815994978345),(1424,436884902144081949),(1425,1148545462288638128),(1426,609133602681357536394523246726),(1427,563003285440184388),(1428,9076798003793396162710),(1429,1044961020786090148),(1430,7932955736241568268438),(1431,1648386740299874343),(1432,1013422626637562001),(1433,47834460635158),(1434,72241877984119475637133508),(1435,8275535116660946437348986915790889),(1436,38386715538020300621275180),(1437,139100905013276),(1438,83569393803297),(1439,563003285440069692),(1440,123709689569481),(1441,9335178535359059845294),(1442,391858251249369095),(1443,562985691710201881),(1444,1148557009576632508),(1445,1139534415213011097),(1446,1139538264443338925),(1447,125908511531209),(1448,4021858626415561875526),(1449,1026932878649892999),(1450,140200484135007),(1451,631423777755100336306609701014),(1452,572025879535558743),(1454,9076798001593970114583),(1455,3579091739247060246597),(1456,1031445275242807497),(1457,1013427027637182621),(1458,9187586568371679535305),(1459,1013430876733251744),(1460,954875284611965093),(1461,1139538264174731440),(1462,1013431976445812881),(1463,1031441426146336915),(1464,120960709206212),(1465,66527836282918),(1466,5030612050569196355788775116439688),(1467,1013430876867518665),(1468,15101280465),(1469,292768063391211537),(1470,55529900941348),(1471,1062977069368320145),(1472,423386199433338905),(1473,16980336797),(1474,2990417),(1475,454914145738465353),(1476,139101979844796),(1477,139103053717710),(1478,47833654960147),(1479,33539064520742),(1480,468404601105014822),(1481,495453140394106953),(1482,77078245471472032650027186),(1483,16980345005),(1484,1139534415615705294),(1485,139103322218702),(1486,1013431976714739913),(1487,1148541614467260561),(1488,423386199231766547),(1489,27204041017110587443822596),(1490,68725651497020),(1491,4649011904371877331020),(1492,9408839397120100843670),(1493,250089580634930975393007681542),(1494,47832447107091),(1495,563017029335531597),(1496,126113984913915908),(1497,1315106070062211076),(1498,1747451633954234372),(1499,423386197419933721),(1500,139644487065687),(1501,139652338819167),(1502,85771571437601),(1503,391843406030233604),(1504,9408852905719624155286),(1505,1013431975707672733),(1506,563017029805154349),(1507,292766964148019217),(1508,999917878961578119),(1509,139104999415901),(1510,38386900045993434027507756),(1511,4464566973385440542788),(1512,53332622811168),(1513,977398225181523992),(1514,1026920778719633462),(1515,27203819656181702929203204),(1516,14905261978522136944672),(1517,441397847553171506),(1518,495453137306697750),(1519,999917878961954963),(1520,77078245480485829779841196),(1522,423386197419958297),(1523,4685972946511357853718),(1524,391843405828792327),(1525,7969700589106730508424),(1526,572008833883758630),(1527,391851654649405465),(1528,121501739794500),(1529,4685941416916590977065),(1530,36573732713535219381493798),(1531,468429893160902701),(1532,436884902143983641),(1533,74357129233564152391909576),(1534,4685941407570742140969),(1535,309512213530320782689804173358),(1536,468412297619251205),(1537,68726725238869),(1538,106111328813080),(1539,34088551858217),(1540,1004372540053184550),(1541,34088551784470),(1542,3837251556495415607321),(1543,113263121064103),(1544,69827377856572),(1545,572017632124346423),(1546,314474553005963631645853958188),(1547,50583374045252),(1548,69827176439887),(1549,30226244885681618611650564),(1550,68725584339012),(1551,563005484866117705),(1552,69825095983177),(1553,3837377666631099293704),(1554,3837377684775725506565),(1555,544991086087839751),(1556,3837359658831538552840),(1557,1842033274382549031),(1558,3837283095438514528281),(1559,143617668984422448746939432964),(1560,68726725271643),(1561,140203706269759),(1562,218254266146822),(1563,1819524072808636460),(1564,563017029469773901),(1565,8302007721203017785497),(1566,67627347935270),(1567,47832447131667),(1568,240189082819664412155060797484),(1569,14647106637931078631428),(1570,57181181829167),(1571,68725584339004),(1572,319770968316895236),(1573,3468379745756100362244),(1574,57177826205701),(1575,35738289045533),(1576,123705863905296),(1577,2619680866042317520900),(1578,47834258915335),(1579,15089828510543649062916),(1580,52232909922372),(1581,1010189298707624892906248667140),(1582,3837314627231633711111),(1583,9408978988359597080604),(1584,123315119465542951681663035),(1585,222855504085979446976083705860),(1586,160948829571311251945712304132),(1587,123709890871453),(1588,3837242545447534395399),(1590,9334872225705158426652),(1591,117270416639039205540323372),(1592,3431486257611566981143),(1593,8449622206189340754073),(1594,141569428867573553478963633728785825710084),(1595,292768064599228445),(1596,243207575561093124),(1597,524312),(1598,6198651001501764984896),(1599,14610114074992253001772),(1600,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e1f783251755 0x2842df811708d5 0xf2c0f681ef048a 0x60433c872305c6) (w 0x46411f813509de 0x318c0cf813102c6 0x312c04b81810d9e 0x102c0cb80dd01be)) (q (w 0x76c41283ef0842 0xcbc047830101c2 0x1032050c3ef0842 0x108462580a118e2) (w 0x2860cb882507de 0x384047832f0c65 0x37406f83ef0842 0x28605081db104a))) (q (q (w 0x91408bc5bf0c59 0x31d40bc81e30a52 0x8c4103858914be 0x125c2068a2f0906) (w 0x19d404780970142 0x3740cb8c4b11f2 0x20941f7842101be 0x9643d1408f83b6)) (q (w 0x65c44a8c7a812f 0x23c00b840d0196 0x1caa047c3ef01c2 0x3c00a81a10302) (w 0x11e407081971896 0x286047848b0912 0x13fc00b81411895 0x4660cb83ef081a)))) (q (q (q (w 0x496017801718f1 0x232427e813f0261 0x4945af8ab306f6 0x108400b802f1896) (w 0xfbc41280b1081a 0x496050808f032e 0x103421080171891 0x29da098c3ef104a)) (q (w 0x9140b0822b180a 0xb8c0f6819f03be 0x208459b84ef0302 0x23c08c80e118a6) (w 0x103418186790602 0x108401781250142 0x2094058819707de 0xc0c0858bd68143))) (q (q (w 0x29ec206813109f6 0x108401780a10912 0x65c1f788250162 0x21fa047c125011e) (w 0x175447288c704ee 0x15cc106853b03a6 0x18644bd858b0be2 0x38622a8ac68143)) (q (w 0x682085c02918d1 0x42c212802d004a 0x4660c085588217 0x5ea092c3a1074e) (w 0x1c34352804f0b12 0x814339413190e2 0xb42c381a30e7e 0x4c41d08425004a))))) (q (q (q (q (w 0x5ee336897c8263 0x18d40e9c3830b0d 0x18d41c1813083b7 0x4c61f78a2d188e) (w 0xc1c0f7c6ff0d71 0x940168353093a 0x41d0839d084a 0x12740168424840f)) (q (w 0x21c435c832b009e 0x81e00082070e1a 0x1eb4106caa50f65 0xb1c1bb423f88f2) (w 0x25f2138c4a30966 0xfbc0bd42e38162 0xcae559817b802e 0xbdc10382e302f5))) (q (q (w 0x5c438817b87de 0xe162ed853a85c7 0x1e841e5c2530ee1 0x275a241c1970817) (w 0x4c0d044fd81ba 0x18ce5d686790032 0x5fc347c0290939 0x5fc34784248d57)) (q (w 0x1a3e359866b01be 0x1aec35581810c65 0x107c4be836b18b6 0x1982319c01707de) (w 0x155c2ce85c314ea 0x131c355c1810232 0x23c31987b3011e 0x1cd461f868e8c67)))) (q (q (q (w 0x23c1f7863309b2 0x23c2418125002e 0x49411f840c824b 0x120c5f987b107de) (w 0x8fe11685c6824b 0x332139c22d04e5 0xdba319cbad0242 0x2ec433c814106da)) (q (w 0x8b45ed436d802e 0x1c0e0e481668d67 0x1272391c1910905 0xe84212802d004a) (w 0x1a4434b86d90d6e 0x1cae0018001019a 0x8fa432c19118f9 0x2c4066423f8c22))) (q (q (w 0xdbc438869b12fa 0x1adc5d94895802e 0x2ec434b810b18ba 0x6440cb83ef019a) (w 0x1ade42787708d2f 0x18433f817d0d81 0x42e085819f034a 0xc030817d0345)) (q (w 0x19cc3418699019a 0x42c0b386b10d72 0x5040a4828b05c2 0xdec1c185030c6a) (w 0x13340cb82e302f6 0x1224516808f0992 0x2c9c00b88650322 0x2b0c098410b87de)))))) (q (q (q (q (q (w 0x30c0a0828d06da 0x23c26484cd032e 0x5c0c888650912 0x1a5a098c3ef164e) (w 0x5fc1b6417b987e 0x18d2341c4fd0496 0xd1c14581a50e06 0x21c435286b50b12)) (q (w 0x1324266894f0e1a 0xb7431a4699945a 0x1a641bd83830a06 0x2efc2128683056e) (w 0x2c9c00b810b0262 0xfbc26684c90912 0x21940c88197011e 0xe0c103832a8217))) (q (q (w 0xa342068c470c6a 0xfbc06180cb092e 0x21940c88197011e 0x10941d08ba68263) (w 0x313c121819e8657 0x109435885890e06 0x2d141d086670cea 0x18d439a85bf09b2)) (q (w 0xa343478c470c62 0x30c0658497145e 0x21940c8808f07de 0x5ea341c7230216) (w 0x1a0c0bdc40d002e 0xcaa347c3ef0e46 0x1c8c08583ef177e 0x64404784610d06)))) (q (q (q (w 0x1c8c43c868f0926 0xa2c291819e8657 0xaec15a8c370422 0x152c24e899100c2) (w 0x10944be85c70a9e 0x1cac34b86870166 0x183461c84d50e1a 0x1aec1f784d30262)) (q (w 0x65c195852b0d0a 0x148e0c88865011e 0x3134102820b0a99 0xfbc171840d0a46) (w 0x1354269810b032e 0xcac3068c39011e 0x2fcc098819110ca 0x1b22085c8650656))) (q (q (w 0xbac1458131856e 0xdb2171c58917b2 0x10341bd80c3040e 0xfbc0a0848b0a06) (w 0x23c26484cd032e 0x21940c8810b024a 0x120c1f7817a840f 0x18ca0bdc2070322)) (q (w 0x5ec52d869b0302 0x120c09284cd040e 0x65c04788650216 0x30cc5fa410b8322) (w 0x131c27781810b3a 0x1c8c04787b3024b 0x1c8c5f981910216 0x42e3cf808f90ca))))) (q (q (q (q (w 0x5ee03c857d12d9 0x1e220cbc2570dc9 0x98c08542078592 0x5ac5954197832e) (w 0x65c3d142638aea 0x180c44c88e4832f 0x176411a899a8593 0x8d443f86648657)) (q (w 0x37c4df436d8bbe 0xadc27e82eb11f2 0x28b456186c88907 0x1f0c3da84838906) (w 0x62607d81888a47 0x185c295c5850c69 0x153c36488950b8e 0x2eb415b82b305ba))) (q (q (w 0x1a54066822f09fa 0x1324266894f0e1a 0x2efc2128141002e 0x18d416e88368a9b) (w 0x5042a646179872 0x253c38685230a9b 0x148e00b84c9099a 0x50416e8bbf106d)) (q (w 0xe0c61c85030c6a 0x22343e1852306f6 0x103400b825d04a6 0x1092291c0f507de) (w 0x2ae407f86790052 0x18ce1f781470182 0x1e143ba854d0905 0x253c1b7870d0c66)))) (q (q (q (w 0x103400b84c9099a 0xe0c30b454d87de 0x2efc30bc3ef081a 0x140c3c287750282) (w 0x148c2a6837b0dba 0xfbc2068017011e 0x9443724523832e 0xdec1b7454d84a6)) (q (w 0x103400b86dd0c66 0x1534291463387de 0x1a0e49787708a47 0x1a3e5d383a10f42) (w 0x28b45f48c650365 0xd820d9c3ef178a 0x1fcc5a086978afa 0xbd407f8047068e))) (q (q (w 0xd1e497832301b6 0x198c5a080770d2d 0x24bc19182f50a3e 0x20441a381430ed6) (w 0x92a331c3ef081a 0x1a440188673056e 0x2eb234bc0cd1762 0x120a349c0b30d26)) (q (w 0x136430b87370e52 0x5c31a828d177e 0x10341c1836b06d2 0xe84341448387de) (w 0xc44de461787de 0x6cc07f82dd0496 0x2efc21286930d2e 0x119c6238bc5051a))))))) (q (q (q (q (q (q (w 0x148c3d08617174e 0x28b41f7840d002e 0x97408541b3832e 0x15020d9c1b30217) (w 0xa04341c23b0bc6 0x1ed40b685f90af2 0x120c3e887c90c6a 0x6cc18082f70706)) (q (w 0xbd42918197011e 0xd820d9c3ef081a 0x120e2bc8b4100ee 0x1dac24183290fe5) (w 0xd1c3318143102a 0xbd40cb8ba708be 0xc8c2918811081a 0x9743c2892f0742))) (q (q (w 0x6cc3ea808f0f86 0xcc41b1434787de 0x24bc06d834706d6 0x1f5412e87850182) (w 0x103400b81b30f86 0x148c0cb808f07de 0x6ce2a78248811f 0x30ea047c54d011d)) (q (w 0x2cbc4c2434788aa 0x13243194483908e 0x6a45ba4523899a 0x146c2e3822b0afa) (w 0x101c3f68797055a 0x17d430383ef083a 0x1e222a7c3230dca 0x119c2a786339156)))) (q (q (q (w 0x317c49783a1174e 0x31c477808f0c32 0xfbc206830105ea 0x1ecc0cb87710a46) (w 0x15d42c5853e8603 0x5b420682f508cf 0x1b9404783ef0f02 0x15e4341454f8602)) (q (w 0x1e5c3f6816d055a 0x18cc19485f5101a 0x317c1f7892f0c32 0xbd40638523011e) (w 0x148e1f78197081a 0x15e4319c97d0fe9 0xab411d85e30a82 0x205c3ce80db02da))) (q (q (w 0xbd429185f50fae 0xc042a7840d018e 0x1534372808f07de 0x11540bd408f8216) (w 0xc062ce866082f7 0x1d82291c89f0f11 0x1ec20a6c789029a 0x122c24484790b2e)) (q (w 0xfbc347454f811e 0x1ec4047849308c2 0x18645e5808e8b2f 0x125430b8ba68cc7) (w 0x11843d086630f12 0x42c2a78597011e 0x125614282e6811f 0x6f2047c54d011d))))) (q (q (q (q (w 0x1e8a2a7c217043a 0x23c3d9459782aa 0x185e4f58776811f 0x196a331cb810ee1) (w 0xd041d98683876a 0x24dc1dc84ea8d1f 0x7dc46644eb935e 0x242431f85b90d27)) (q (w 0x1a5e2fa859107ba 0x1dd234cc4890f61 0x1a8c17446dd9246 0x15362a687a085d3) (w 0x23e085808f0cc6 0x198e1f2857d0b6d 0x2f4455c839b06dd 0x3dc064850113c6))) (q (q (w 0x9bc21246a3899e 0x23e04782b907de 0x1b9606080c90cf1 0x23c381c0db0ee1) (w 0x23e085854d032e 0x2642085c2510f41 0xf542894197986e 0x1c8e51a82e48a9b)) (q (w 0x15d42c585f10709 0xdf41a74385954e 0x1e74063878686fb 0x1cde04787ae8e57) (w 0x1dfa3b5ca370ee1 0x1082406c797018e 0x1a8e1f788250d46 0x7b441bc1cb1429)))) (q (q (q (w 0x5ae0b58670909f 0x140a338c4cf1049 0x36c0a3892f14c6 0x21e60a4890c90cb) (w 0x85c43fc5a90b69 0x14f244ac8cd0c76 0x19c244fc58b0aea 0x1b941b748c981b6)) (q (w 0x242615c89a69197 0x3041f78c5714b5 0x54c568490d8192 0x22561ea88949247) (w 0x258e2c6830d0a7d 0xe544d3c46d0981 0x1c8e15d8722937b 0x1a924ebc1490799))) (q (q (w 0x28824f5c4930902 0x298e1248a2f83ce 0x29de023832306c1 0x4c253fc3311745) (w 0x176c44f41318566 0x13aa563c5f1154e 0x37c62a4b279132 0x99613287709657)) (q (w 0x1e8a597c5db12f5 0xb2c275426584ca 0xa9615282ca966f 0x186432e83b9135d) (w 0x240e0a28902968b 0x1e8a5adcb4506ed 0x169c5504b5f84b6 0xabe14e82af16eb)))))) (q (q (q (q (q (w 0x1f225b2c57716c9 0x1eba5d1c7cf08a6 0x5cc2a04bab96be 0xf4c2dc4315862a) (w 0x186c374830d06ee 0x15ac3cf4bb38a76 0x17c448e4bc58f5a 0x262c2ed8bb2923b)) (q (w 0x2ece2c585f112f6 0x1eb24dec9bd10cd 0x23c2ad87a51766 0xa8c5d5808f0aba) (w 0x11e42ed88d69797 0x17c42c5887d12f6 0x2f5e2b1808e91af 0x2eca5d5cbcb1756))) (q (q (w 0xf944e84bb38ae6 0x2f2e2b2808e93a3 0x1ba25edc0db0f41 0x2eac3d14be39316) (w 0x2fd61e983769757 0x16ba363c5610d8d 0x5240304c058b52 0x30ce09c879680c3)) (q (w 0x191261dcc0506ed 0x25a2255c61b0956 0x312632a8651056a 0x23ec29e8b8916d1) (w 0x162c2f4897b0bb6 0xf0c28048fb8ae2 0x313e3868c369897 0x442025c04b01fd)))) (q (q (q (w 0x13c0d1447388e6 0x2ea62738ba898a7 0x258a075c43b01d5 0x17e429c49638ae6) (w 0x2d962f58b648a73 0xc5244fc5f1113d 0x71434e43158bf2 0x1b3e2b286ce8d3b)) (q (w 0xd5a5f0c60317c1 0x8cc19543578bf6 0xdb62ec836c8657 0x2e4256dc9d115b5) (w 0x9a41e74b91830a 0x69e29c81a6879f 0x9aa29cc55f1725 0x114c570426b8052))) (q (q (w 0x2bde2c58af69727 0x2d965b285d30baa 0x23143bf4c558aee 0xf4c2d485b698b7) (w 0x317e19b836098bb 0x2d9259acb350b5d 0x1a41b2485b90b6 0x6f42ed8b4c80d3)) (q (w 0x7dc466898b12f6 0x1a4c2d74b4d8b5e 0x2d365a689d08d27 0x2d960a081470edd) (w 0x252a631cbbf0ce1 0x2efc55c87d714b6 0x31c5d581470192 0x1f5c26786a29297))))) (q (q (q (q (w 0x24ee49d836098cb 0x243449783231266 0xe641e9894b18ca 0xfbc4f88b8306ee) (w 0x24365d581470af6 0x3243c68c630f39 0x24364868933818e 0x2ec4181816516f9)) (q (w 0x318e54d876e8607 0x22ec3b988c50f0d 0x302a486cbab121a 0x36c634cbab0572) (w 0x1dfc5d187bf1026 0x2a72486c343121a 0x9544864ba38282 0x6c0118366921b))) (q (q (w 0x18fc11d859302ea 0x174c2ec83d312f6 0x27c45c1860906ee 0x24cc15685e90af6) (w 0x1e0454d83028037 0x18242e985d515ee 0x37c05885e90af6 0x1e1c3ba8bab0ce2)) (q (w 0x1f3a00dc01b0ee6 0x204c3e780db18d2 0x95400d877f0f7e 0x19c4319401b921a) (w 0x2e0c1bb83991296 0x8e49983ef13e2 0x1dcc3c38c5b0ee9 0x8e12a8bab0046)))) (q (q (q (w 0x36c3f683ef12f9 0x954011877f0f9e 0x6e3d782610036 0x131c2fe86f5118d) (w 0x1dac5c189f1104a 0x6e00d89c10e06 0x6a011c5fd1335 0x198200dc7af04c2)) (q (w 0x16c426081f308da 0x2a9c2c585730d2e 0x25ec46685a7162a 0x75c0ea40df8c32) (w 0x2e0c321867b0c3a 0xc0e25b88ab055a 0x1daa236c91f0ef1 0xc0e00d830304c2))) (q (q (w 0x18ce58982550db9 0x11b2338c5e918a9 0xfbc06d867112fa 0x17a442d87788ce3) (w 0x141c61d467b8a3e 0x182455384a30966 0x8e429e85d50bb6 0x162c47d8571119a)) (q (w 0x19c433d83430bd2 0x6c20386331626 0x97c3d782610606 0x15943e2401b8f5e) (w 0x18ce00d808f0607 0x23a338c7410f71 0x1efa33dc01b178a 0x15943b946978aca)))))))) (q (q (q (q (q (q (q (w 0x1a5c26786a30deb 0x2f12351c01b011e 0x18ca3dfc1ab01be 0x6c04787bf0d46) (w 0x15a43e04633880e 0x2d32338c7410ce2 0x19ec2c581ab07ca 0x18cc00d808f0ab6)) (q (w 0x17c45f886448c67 0x169c2d746a38b16 0x37c4bd83e5119a 0x223206fc58b0c32) (w 0x23442b285471826 0x2eac04783ef099e 0x1a4c46b47418036 0x1d0434b83e513a2))) (q (q (w 0x162c0d580df0606 0x156c1f784070cf6 0x18ce319801b011e 0x23a33dc55d102d) (w 0x1a4e00d87ad0aba 0xfbc20684790419 0x23c42dc420d85ea 0x108234bc2ed0406)) (q (w 0x22143c445478a8e 0x1d0630c84790916 0xa41bd855d1565 0x24bc43280ff0a06) (w 0x23c060814701b6 0x1efe1f7840d002e 0x9743e0c55d0f01 0x21bc5ea87410f7e)))) (q (q (q (w 0x2eac04782510cf6 0x18ca33dc6330036 0x1524468474184a2 0x1d045ea82b917da) (w 0xfbc33d886f099e 0x6e00d8bab011e 0x6c0b6820d08cd 0x2324631420d8c66)) (q (w 0xab410686dd101a 0x176c17a82510d46 0x9740b6889f08ce 0x18cc5d583ef0036) (w 0x23344f681bc8037 0x22541bb420d8bea 0x128c25985db12f6 0x1a4c0b68ac7113e))) (q (q (w 0x182200dc6330036 0x6c3d34467889a 0x18643ab883a8c67 0x7cc0de467b8be6) (w 0x1a4e14186da83e7 0x134c1fa861308d5 0x1a8e009852e88d7 0x1b6e568813d0eb9)) (q (w 0x3fa3a0c31706ed 0xfb42114757809a 0x216e1bd83509077 0x1d5a025c0d90095) (w 0xfd4520475781b2 0x240c211885d0746 0x23a21d1c4cf084e 0x4341bb48658502))))) (q (q (q (q (w 0x227e1578890912b 0x134c46bc3f50845 0x1b6e09a86da91d3 0x145c1d788331551) (w 0x10821d7c44b095e 0xf642da48f18b82 0x2c5c1bb490d8eda 0x1d841e487a4923f)) (q (w 0x185c5f2879e9267 0x252e312825704b2 0x19844f6c59d09dd 0x1eb412b89f50f3e) (w 0xa8c4bd894b098e 0x180c3d0494b8c32 0x129c2c9894b166e 0x1074151884b10ce))) (q (q (w 0x240a425c4f30be6 0xff42f3490381b6 0x246e0db891a8bcf 0x119a4a5c13b01fd) (w 0x186c3a044678af6 0xeba1c2caa7070a 0x17cc20c49f582b2 0x15341dc85b49537)) (q (w 0x1ba443f454d87aa 0xeba14bc297131e 0x1743c3876d02ae 0x2a6c17a835100be) (w 0x2a943e287f50652 0x2a9c2ee83ab0356 0x6044c3487f895e 0x2b462238adc958f)))) (q (q (q (w 0xa8c2f989a50cdd 0x15ac337c85f0bba 0x1eca4d2c4af0f3e 0x8f4133844b0e62) (w 0x112c39886ea95ef 0x2c5e5ba820c8dd7 0x2e5c37587870eea 0x3d413346eb895e)) (q (w 0x12bc5cb8b16966f 0x1d6a58bc7b3166e 0xbfc2974b378326 0x15b62b6852f82ca) (w 0x5ac2a78b1d0379 0x15d42c585db0c3a 0x153e29c877882d7 0x106a09bc13715f1))) (q (q (w 0x12bc225883311b6 0x16d42ce85388837 0x43c004831c95f3 0x29441bb83fd161a) (w 0x8340dd81a70be6 0x299a18ec4af172e 0x18f42c0841905ea 0x12bc2f9861b07fa)) (q (w 0x2be24cec817133a 0x26741bb859107be 0x85c18e88170fea 0xc762578b97041a) (w 0xc7433185a70f65 0x12bc5cb820d042e 0xcfc5a98418863b 0x19845a181ff077a)))))) (q (q (q (q (q (w 0xb1c2d284e50bae 0xdc425785f30c32 0x7fe20e87b307aa 0x8940e8829d02b9) (w 0xecc3318347042e 0x7fc5b38b9d0772 0xe120e8c4af0be6 0xca449f416b82d6)) (q (w 0xac418041ff8302 0xa7606d8bef12b6 0x15c455385d310ad 0x131c2134301895e) (w 0xe165cb820c867f 0xa7606d833f0539 0x1e9219fc2b116a9 0xece3d6879f158e))) (q (q (w 0x11a429c859d1541 0x215e1d987a10f4a 0x116c44c883316b5 0x1f44301825308d2) (w 0x107452883b310ae 0x24cc28043b38c0e 0x17c06d894a88b7 0x69c3c482590ee2)) (q (w 0x19ba42bc79f0f46 0x1e443bc813b1392 0x215c3ec81a704b2 0x1ecc267879f0ad6) (w 0x19be3d58a0f0766 0x140a42bc69317b1 0x24ce1e2848f891e 0x215a4a5c20505d5)))) (q (q (q (w 0x1c3422c46898d12 0x1704468445993c2 0x704298852d068a 0x1a9434982ed0d3a) (w 0x1c345cb820d03be 0x140427f83c108f2 0x13d40a089e11266 0x18943e289490f16)) (q (w 0x1e221a2c569083a 0x2f4428083c108b2 0x1e22298c4cf034e 0x13d4298869d8282) (w 0x69c1a287b3099e 0x11621a2c3b30cde 0x5045e885010b7a 0x69c26784f50f22))) (q (q (w 0xecc1a287b90fea 0xad463b43458cde 0xd161a287aa8767 0x1eb2298c69305d9) (w 0x212c3d14345868a 0x36c1d1466f8f66 0xd0c5e885011242 0x69c50643a3899e)) (q (w 0x1e7c3d183a31242 0xd1433787a313be 0x242c2d143a38f56 0x82c360874b09de) (w 0x77c17382ed0566 0x1ecc42983850502 0x11e409284fe8f73 0x69c3c481410f72))))) (q (q (q (q (w 0x113c03441258f66 0x496092879e80d3 0x180c11985e709d5 0x226428e86190be6) (w 0x13ae20e867b0f42 0x1e843018469164d 0x1ecc20e84eb094e 0x2dca092c3a3024a)) (q (w 0x154446844eb8326 0xb3c32b8927048a 0x2f1a167c4cf0572 0x16f452086a50512) (w 0xe1412981df0ee6 0x140427f8bd108f2 0x69c3c5814113c2 0x133c27a83430f6a))) (q (q (w 0x58c3518c228bcf 0x171c05c8a8308f6 0x108c15d802f0a36 0xfd430988a111a2) (w 0x2f442de8459093e 0x6c312850109fe 0x179c2b584cf09ea 0x94c3b74459859e)) (q (w 0x51c0a081a70f1a 0xd1409282cf08b2 0x4963d587ad0746 0x2802167c5890a61) (w 0xb3e27a82cf184e 0xad432784eb0eb5 0xd1628d82ed05ce 0xd141d1ca010d25)))) (q (q (q (w 0xb3c26984d5184e 0x116615d894a859f 0x10642da83d90e81 0x106609f87650436) (w 0x86c2b98a570ec9 0x14041df85b50b5e 0x2c141c28b3b0832 0x182c30d86510b3a)) (q (w 0x17cc553887d0bba 0x86e33784cf0b16 0x16d220cc2971715 0x182c328859d17c6) (w 0x1e8c2c5841912f6 0x86c23c84fb077e 0x86e092866f099e 0xbb41df82030b69))) (q (q (w 0x84448644198a02 0x1d042d482ed0406 0xe1438d81411536 0x162c28f86250f76) (w 0x2a9c30d85dd154a 0x106223dc87d0502 0x133c328859d0d3a 0x182c140847b034e)) (q (w 0x162c00d8aa710fa 0xddc2d287b28833 0x140c10183bf0b6a 0x6540a0828105da) (w 0x11e425c84a70b16 0x162c2f98a3b0832 0x133c34e84fe832b 0x106425e8479032a))))))) (q (q (q (q (q (q (w 0x4963d581250436 0x2b5a0cac18117b9 0x82c176421b889e 0x62421342898512) (w 0x62640f83290b82 0x1066191841f1275 0x97420fc4f30249 0x37606e8c4288f7)) (q (w 0x261c36f81e9150d 0xa0434b449f8a72 0x1864552897b08f2 0xa9c3c444a78b16) (w 0xa9e3b887a30276 0x253c2808349084d 0x11fc54444b99266 0x13fc5e884270736))) (q (q (w 0xf1c247447f8a02 0x12e4031847f129e 0x2fc47c866b0cfe 0x2adc3c7447f801e) (w 0x2fa423f8b3b04ae 0x6442f9862501fe 0x189430b82a701b6 0xa9e324847b083e)) (q (w 0x11fa247c47b0ee1 0x3fc20f81910c4a 0x11fc44b878888ff 0x123c06d80ff17d2) (w 0x50444b876e88ff 0x11ec153847f028e 0x154442e87b2854f 0x217223dc0db084e)))) (q (q (q (w 0x11ec41c447f8aa2 0x2ee424780db054e 0x107c12887a1054e 0x107e2ae87ac854f) (w 0x1f6223dc5630f49 0xff41bb448f8ac6 0x13ae2b187788973 0x27d43d144f5828e)) (q (w 0x1ddc4d287808a63 0x179e09285310b7b 0x142c2db85a91451 0x8645b585dd15ba) (w 0x80456985b68a17 0x186c5b5850b05e6 0x12bc151885f0432 0x1f1c0ff87d88a17))) (q (q (w 0x179c1c2850b0f6e 0x2192285c125095e 0xf542d48afd026a 0x181c133841b075e) (w 0x12bc1c2812505b2 0x2b421d7c50b024a 0x12bc5ce84c71076 0x186c62e84f08837)) (q (w 0x1e8c42f88550432 0x4942578b9d070a 0x106a285c3af083a 0xcdc278441b81b6) (w 0x1cec39883fd00d2 0x2e741f28447159a 0xb640928267095e 0x181c20e83af0a16))))) (q (q (q (q (w 0xebe298812480d3 0x106c3e889a50f8d 0x1a42bf83af0b7a 0x2bda1d7c1250c0e) (w 0x1e8416c8607153a 0x99c09a8afd0502 0xebc16c84af16ce 0x49430380690afe)) (q (w 0xebe0ff87a480d3 0x1f1c3ec81ff0eed 0x2af41518acd0f6e 0x162c31e85dd0756) (w 0x49425780690be6 0x153455485128757 0x2c0c4368203098e 0xa0415c82e7026a))) (q (q (w 0x18f430d860b157a 0x1e8425785f30b16 0xeac092806910fe 0x496194891280d3) (w 0x207c41683f70cd9 0xa9e15387aa8757 0x1e9220dc46300d1 0xd12278c2f5024a)) (q (w 0xd1626384d30db6 0x1b6c1758283166d 0x131c269864f068a 0x77c2cf852f0756) (w 0x146c613854f130e 0x1e04375876f070a 0x106c257823d0ef2 0xa9c0348253034e)))) (q (q (q (w 0x31821a2c79f0356 0xbfc54288870cf2 0x146c61389871846 0x36453742ff86f6) (w 0x4e406280ff0612 0x289c1bd82ff0f32 0xca402f8b8d024a 0x4e40ef82ce81b3)) (q (w 0x3643f78791070a 0x1e7c1a28b170036 0x106c16c84af0c0e 0x3660d582a7034e) (w 0x2a6c3cf84f10ee1 0x94c06c8aa70bba 0xa9c25780690356 0xc442b98b3481b3))) (q (q (w 0xb3c3c441ab8b16 0x1dc458b84590f5a 0xb640d382530f3e 0x4d40d58bc50836) (w 0x36422383e516ce 0x107403482a7095e 0x2ae438040698c0e 0xd9c01c835c81b3)) (q (w 0x1e8c12b80688073 0x77e4f4897c8357 0xc72167c25d00d1 0xb3c3b841d183a2) (w 0xae41378bee859f 0x74217fc0db04df 0x6ac03482a705b2 0xc7602a88c283a3)))))) (q (q (q (q (q (w 0x42a1a2c01706a1 0xb3c0d581d105fe 0xfdc5d0410b80d2 0xca45c686bc8357) (w 0xb3e0a983e683a3 0x5ae257816b154d 0xd9e4ad82430ab1 0x42c034816b054d)) (q (w 0x256c327842680d3 0xd42085c0db17de 0x1cd433582fb00aa 0xfd41d384d9174e) (w 0x25d4497895b084e 0x5ae5c6832901b6 0x832153c2031605 0xe12106c8cd1312))) (q (q (w 0x1a43d741bb8376 0xe1652e821285f7 0xeae30a82bd0ca9 0xf9e271843d0851) (w 0x10a220dc4890c61 0x10a2278c3fb086a 0x440cf450b8b9e 0x14c60bc8c2e8a5f)) (q (w 0x1536542839d11e1 0x43a2a7c1851305 0x16f605d8279024e 0x299a2f3c4a310a1) (w 0x20142afc2fd0abe 0x2a9c2d68af10fd6 0x128c2f4863d0b02 0x20cc3fb46518c36)))) (q (q (q (w 0xf9432885ad15e2 0x186c25185e90c7a 0x10ac005833c8b5b 0x43e13c85bd021e) (w 0x2fea13ccaed0679 0x43c2dec6410b92 0x53c087c401114a 0x128c30d83750a22)) (q (w 0x190600d87a90bce 0x100445281270b79 0x128c30d851106ea 0x1444442815c824f) (w 0x14341f5861b0c82 0x43c3be45bd8946 0x186c2f3801b06ea 0x128c28885bd02aa))) (q (q (w 0xdd408746418c82 0x128c28881550c36 0x16c2b48a048ca3 0x19443b488050fd6) (w 0x2a9c1f585bd0c82 0x128c28683bf0c36 0x5722dec5e70036 0x143428883eb0ca2)) (q (w 0x201a093c1270946 0x128c28681270b5a 0x14341f285bd0036 0x98440341278946) (w 0x4060808b288b5b 0x53c2f3810f0b59 0xdd400d85bd024e 0x43e25185110c36))))) (q (q (q (q (w 0x43e08788330f4d 0x49e07f8a1106a5 0x1d822d6c0690f4d 0x179e3d185bd8286) (w 0x10ca022c0450499 0x6c2d64641867a 0x194619a84288b5b 0x194a336c98d0f51)) (q (w 0xed42da466f987a 0x19fe00d87a88cf7 0x1946270843d0ca1 0x2a7a34bc89106ed) (w 0xddc34ec43d09c2 0x180446346a392e2 0x1b6e1d683768d7b 0x2b7a375c4e106ed))) (q (q (w 0x1724421471b89c2 0x43e26e810e8e6b 0xf9a285c5c90a15 0x15cc19043e78c02) (w 0x12bc5e4835f06ca 0x2d041bb8ac509c2 0x10f40878a6d001a 0xd7c1518b888e77)) (q (w 0xce421e83db006a 0x1ee62e989b28ecb 0x1ee439a88810c79 0x12cc19c87650b22) (w 0xce639d800d087a 0x288239ac00701e1 0x3fa39dc28d051e 0xcc449f4765801e)))) (q (q (q (w 0xa2c17647b9830e 0x1f160a387bb8416 0x207e14582851799 0x20ce5618a2d0d89) (w 0x20e630084e3135d 0x67a41dc0750ec1 0x11f41b74843838e 0x9c01485569097)) (q (w 0x2ffa428ca3901fe 0x2aea42ac919145a 0x26fc17548578bf6 0x8b401388f690bb) (w 0x91c125876501fe 0x10a2013c9d910ba 0x1f2a432c5d90bca 0x1f72436c7cd0036))) (q (q (w 0x1c24199487f811e 0x1c1413986c08e13 0x67a139c333135a 0x1b1e0b186c7038a) (w 0x1d2c124822d0d81 0x23c13985a301f6 0xa405c8a7c84e7 0x3114367824b048a)) (q (w 0x220613981811722 0x2216271854507cd 0xdf2448c4410a29 0xe1c24d437d8702) (w 0x135e42684d68937 0xd3a426c4e30d79 0x25ea44bca85064e 0x167c26b48c38c32))))))))) (q (q (q (q (q (q (q (q (w 0x23c61d086a491a3 0x25ba486c3ad0679 0x138c4484913895a 0xfe615e83f89123) (w 0x154e2aa8a710aa5 0x25e2493c47d147d 0x1284288493b89c6 0x12c442b451189ba)) (q (w 0x304064867490af 0x25261198b94927f 0x2bb24adc4e115d9 0x17ec55a496f89ba) (w 0x146c62282e892e3 0x13f627e871685d3 0x25d628d8c4514c9 0x20724a9c14912a5))) (q (q (w 0x2164206497d8912 0x121424c86a490b3 0x15402681d09307 0xf14246850283a3) (w 0x26260ff87d6930f 0x119a43dc1ff10f5 0x1334213499d8bda 0xed41dc842a884f)) (q (w 0x233e02f88ce934b 0x3fa26dc4db09f5 0x49a016c04d005a 0x12b457a49ad80be) (w 0x26bc2888376935f 0x714176451192e6 0x13449a49b38396 0x26fe05d812a926b)))) (q (q (q (w 0x1a22088c4710221 0x15bc60644719402 0x13fc1ce83cc8d13 0x298c12349c98a06) (w 0x28161bd830893d3 0x4f6146813d05d9 0x1052506c4dd1651 0x15ec5784a298952)) (q (w 0xac2814a398886 0xc5c5754a3b8912 0x1b61db806c947f 0x2b8252bc22d0a61) (w 0xafc50a4a5d8886 0x16745254a63857a 0x29be1ee8aaa94cb 0x86610c898f17c5))) (q (q (w 0x263e5468b110679 0x15602a804d11f1 0x29c61fd843b0851 0x92253ec6051559) (w 0x2a0e2e283f30a62 0x298a323c5450c8d 0xeb43234a638572 0x3ec54043b18762)) (q (w 0x2a0600b88708c8f 0xa9630082a51689 0x542540ca810819 0x13a435e4151844e) (w 0x540b34a858b4a 0x2a260a382ec950f 0x2a6e26883c109f5 0x9a4316884f1495))))) (q (q (q (q (w 0x213e3068823116e 0x2a7254fc6010e3d 0x12b41bb4a9d828e 0x51c09d884e9543) (w 0x70c1754aa989fe 0xae40138a9d1557 0x2441a4aad828e 0x2ade0e18026956b)) (q (w 0x197c5a18201118d 0x17ce2f988c78c32 0x2ae64ba88f91065 0x8601083930635) (w 0x7ca1c9c39b0a99 0xc120e6c277039a 0x101423740138026 0x17c2b7835083e7))) (q (q (w 0xc1620088d884ef 0x17e40b882ab0475 0x17e40b885428557 0x1dec00d877c880b) (w 0x4f6108813c88df 0xb9c31a81e30985 0x78e5618a2d05da 0x1c6a261c269106d)) (q (w 0x12c47c454382b6 0x138c491454d818a 0x1d9401884fc8e37 0xc606d8bef0496) (w 0x36c5f785490495 0x20de300893a89fb 0x182c2dd8ae90cc9 0xb940e2862e8ccb)))) (q (q (q (w 0xdfc5a848d98516 0x292a1bec37d11e6 0x2aee411893b83da 0x166255ec4b71245) (w 0x5644484599888e 0x25be200896e9123 0x119a537c57314dd 0x13a41d844678bd2)) (q (w 0x17a62b488fe8763 0x37a092c5670249 0x159408c40df8ae6 0x1b1e2b086c691ff) (w 0x233a192c325084d 0xbf442c44278ace 0x233e2fc823a90b3 0x74242ec2b710b9))) (q (q (w 0x157442841d180be 0x2940fa809290a3 0x158c3f94093815a 0x20562ae8814958b) (w 0x2aca568c5630f91 0x125c20686350706 0x1ec2559c28d0196 0x5640704ad38036)) (q (w 0x13cc103851282b3 0x134c5408479092e 0x143a269c3ef098e 0x143e27984550a46) (w 0x311c6018a790e1d 0x1ec253cc36b0902 0x4142068523092e 0x5ec1a082f50086)))))) (q (q (q (q (q (w 0x13cc22a8079068e 0x2b7e1f7801b083a 0x2ba661c8a691501 0x2b7c575c5650f3d) (w 0x2b7e3b88375011e 0x2bd61b783310dc9 0x13f604782b909f9 0x2ccc61c84d515e9)) (q (w 0x36c569860d1702 0x117c3d98adf0f42 0x2bde2df8bae95bf 0x23c2a48af50492) (w 0x36c59983a107de 0x3241b14af59702 0x23c2a48331175a 0xd8e06d8b331702))) (q (q (w 0x1eda57cc45f15e9 0x1ede3bb856504ba 0x5642b282570ee5 0x2cac559415989be) (w 0x382559c3ef0186 0x137c27987710a46 0x2be40ac87b71566 0x2b7c28f8343011e)) (q (w 0x143a070c7a115a6 0x31ba0acc479092e 0x168436c8969103e 0x1e7a0cbc70d032e) (w 0x148e2b2850f84a2 0x292a070c0e1011e 0x5b44b145478a8e 0xd8c12b87e68db3)))) (q (q (q (w 0x147c53c84f30fae 0x247c3dbcad30686 0x23c2ad8a6f01c2 0x2acc48f87869567) (w 0x384047855b14de 0x29be57a87c6923f 0x19821b1ca7906c5 0x169427281431112)) (q (w 0x29bc1b183770ec6 0x29e407084f30f6e 0x1dc41a1851f15a6 0x80c11182250db2) (w 0x2bdc53f4143923e 0x152406480c10492 0xfbc0478a791666 0x1ed43b9836381b6))) (q (q (w 0x2b4c28f83430286 0xd8e1b187b48287 0x88c2698a650cc5 0x1e82269c3e50686) (w 0xd8c2698a6f09fa 0x30e41a1851f14f2 0xfbc5698a690c1a 0xae446c819686c7)) (q (w 0x1dcc2698777136e 0x30e453483630eea 0xfbc0a1860d14f2 0x1594569851f0686) (w 0x23c5758251011e 0xddc23c89a28287 0xc0c17a830d081a 0x151c191834718e6))))) (q (q (q (q (w 0x2b4c07083ef0842 0x386047814308aa 0x50c56983e502b1 0x5ec3cf4159898e) (w 0x3840ac840d05ea 0x23c2b2814307de 0x386047855d0f5a 0x300c53c85270e1d)) (q (w 0x23820a1c08f0902 0xf541de4159915e 0x3845eb87a482f7 0x183c230863081c3) (w 0xc0e00d87fa832f 0xd1e4e9804d0dc9 0x19021b1c1c10a59 0x1086302800b01da))) (q (q (w 0x1f8c3ed80e10fb9 0x13f650c819e89a7 0x2bb2296c9691495 0x2bca2a3c60109c6) (w 0x24fc17146418ae2 0x13844d042e38096 0x10a41ed833c8cc7 0x174c1b8850d15fe)) (q (w 0x198c1bb43db8bba 0x1ed61d08a248db3 0x47608d811d116d 0x1ede1cf839d1495) (w 0x1562030c14700c1 0xd420f6c1e703da 0x2bca2acc353140a 0x9e428547fb8af6)))) (q (q (q (w 0xd741c78a4284f3 0x22be02c81a29113 0x1594415c1811055 0xff42508acc923f) (w 0x39c201883c9343 0x144109483d8882 0x22f450183a280a3 0x51c54e8aad01ae)) (q (w 0x286625e8b70940b 0x2b82512c55d14cd 0x2fdc6084a658bda 0x4544274a678b0a) (w 0x11f423584ff116e 0x133c55d4115899e 0x29a6615875288d7 0x1c343a8848300fd))) (q (q (w 0x15442d83528ea3 0x168c3a5874d0dbe 0x216e0a38a128e9b 0x1902204c2210811) (w 0x173c13c46418bd6 0x173e49f86c884f3 0x294a03ac07517d5 0x305a509c5eb0ae2)) (q (w 0xd1c1b74a6f8912 0x29fe2c78b7e94f3 0x1d1c1b785871805 0x26ce4d98c10955b) (w 0x183447984c30c61 0x289e2b78a269567 0x2b2a566c0871289 0x78c2814acb8922))))))) (q (q (q (q (q (q (w 0x2b7e5428b8a83c7 0xdfc3164af38be6 0x2a257ac48d09f6 0x28442ab4af78112) (w 0x17141f685c10492 0x2be615b86729423 0x92a579c60115e5 0x6042b28bfd122e)) (q (w 0x307c55649178572 0x27fe4d189fe95fb 0x2c0e06d8be7176d 0x13f201fc3b7007d) (w 0xa5c31f44fd82f2 0xe061c08906852f 0xae40c08a230ca5 0x288e03487b0920f))) (q (q (w 0x256e4b7895b06ed 0x9d2582c1210e2d 0x9d630a822d057a 0xc0a30ac48b0ffd) (w 0xfac055430380d2 0x295e1178a569623 0x15de2f585770c11 0xdda2f5c67f0f61)) (q (w 0x7e40c74b178c3e 0x1ea400d879283f3 0x139c08683a8963b 0xe0c539410d8c3e) (w 0x21da595c529164f 0x115622a8877895a 0x272259ac33706b9 0x138c1644b379476)))) (q (q (q (w 0xe561ca859a9683 0x13845bb84f10989 0x2d0e1b88375066a 0x1ea45a2c0e10f4d) (w 0x202c0708800969b 0x257c5068a6c96a3 0x257e302843d01da 0x144243bc44710ed)) (q (w 0x4440994511886a 0x17dc3a141118256 0xf345c285868257 0x2bd429643cd86fe) (w 0x22dc1478287022a 0x1e4a08ac4910c1a 0x10ca296c4890922 0x18cc3d4474394da))) (q (q (w 0x2d4e03487a88f27 0x3052181c3031009 0xf8428b4b55891a 0x2d9e14586ca96b7) (w 0x1e32099c9150265 0x222c20a4915938e 0x2dd611b823a96e3 0x125246bc4c911ad)) (q (w 0x295c1254b7f8566 0xff45144a57848e 0x2e1606d87a89453 0x2dea5c4c38d17e9) (w 0x54c5ad4b7b8572 0x135e1d384d682a7 0x2d6e3ed801b0fb9 0x23da5aecb5d0495))))) (q (q (q (q (w 0x11644ec80950192 0x1e7a47bc2b90212 0x96c3ec425f84be 0x142c3418278972b) (w 0x166c55f42798b96 0x238445681f7036e 0x2be2341c3e51486 0x17fc4ae48ad8566)) (q (w 0x54e25a815292bb 0x1042004c0090e69 0xfec32844118e82 0x182c47a47358bfe) (w 0x2a0247ac65b0b6a 0xfbc61c862d0a4e 0x16fc2a482489487 0x23c5378b331486))) (q (q (w 0x139454945498912 0x1b22521c5150a2e 0x61c2e74a819402 0x43c1bb4af9830a) (w 0x26ce4d98c369667 0x2a142f98a5113cd 0xf7c45345f38c02 0x169c585865c914f)) (q (w 0x2e5e26689f29617 0x263e1ba84e7131d 0x13fa532c44d14c9 0x172c4cb4ba188fa) (w 0xca42b1810a932f 0x280c3498b008217 0x2e9e09c82b9117a 0x40e28681030a25)))) (q (q (q (w 0x183432984d71045 0x1edc3da835289af 0x16e41c5853e9757 0xa6411d438b8b1a) (w 0x17dc2084235846a 0x1b4a14cc43507f6 0xa145b344118c02 0x14c462986748da7)) (q (w 0x137c25289228a63 0xfec21b89fa96cf 0x2c841448c369773 0x28025e2c1410e1a) (w 0x2c841448c370096 0x1ce42094bc78282 0xfec20a85c912b6 0x11da39cc43d10ee))) (q (q (w 0xddc26e8b290176 0x17242e586510e72 0xfec21e8877082a 0x1ecc45b87b088ef) (w 0x21943ac81a90502 0x29b45dc84e10a16 0x12841bb843d08f2 0x6a623b84af095a)) (q (w 0x2dd40b08b7d0f59 0x99c3cf851505de 0x142c20b82f50352 0xf4427083fb01ce) (w 0x10f44af8a6d0e6a 0x12841bb8431169e 0x1e7a0d4c477095a 0x1d643d087ad09de)))))) (q (q (q (q (q (w 0x2c6c0d480f1006a 0x181421e83350862 0x32177c3fb0ca2 0xcd428583fb107e) (w 0x5ec01d80f0882f 0x10c40d482ef0b3a 0x1944302833509c2 0x2bbc20b40f187f6)) (q (w 0x6a421e84e101e2 0x29b2078c4771526 0x161a0bdc4a30966 0x30c439f8675063a) (w 0xdf44b486730d92 0x91c2a88187045a 0x27644c885a10496 0x23420c3c5631046))) (q (q (w 0x22dc4c88823090a 0x6a424c88b68353 0x65c24d41a9851a 0x2f72177c8b71822) (w 0x170c4fc44179606 0x121631987f688ef 0xd8a24cc5ef0ff5 0x139c32d41c5838a)) (q (w 0x8ea1b1c6010c3e 0x17e4151897b0bbe 0x91419984768937 0x283a23bc181012a) (w 0x26a2319c2bb057e 0x191c439413f827e 0x191e2e283f30492 0x138c448838d1591)))) (q (q (q (w 0x16342b9853a8ca3 0x5b429f430d861a 0x29cc60145798af2 0xae4337436b86d6) (w 0x1ce61ff89468e6b 0x73649b81cd0b61 0x92c017822f01c5 0x6042b28295117e)) (q (w 0x16c615c86c50d42 0x2dbc414844f0e91 0x86c58383fd1712 0x1d261fe8ad68437) (w 0x2cd23acc86b0019 0xe23fdc37707a6 0x28ca3fdc7fb07ba 0x1d62414c3150bc2))) (q (q (w 0x15cc41483110ff6 0x2f6c5c287cc8eb3 0x1d263a487588ff7 0x140c3b881450ec1) (w 0xff45b047598436 0xefc1f4875908f2 0xf761e983dd06ee 0x1eaa1fec4790b99)) (q (w 0xf763a4844707ba 0x1d663a484470f55 0x932035c06b18bd 0x20a61b08037006a) (w 0x14fa021c0430089 0x239a022c58f02e2 0x36c2678bb708fe 0x25a40e1884288ff))))) (q (q (q (q (w 0x133c1d5883f8302 0x11f46088b590aca 0x1e143b988f3091a 0x162c2c0875908fe) (w 0x159441f48438436 0x11da41fc3ab1496 0x25419988ff0c9e 0x273c27b87070aca)) (q (w 0x11f4608883f09a2 0x20243de88f3091a 0x86c1a188430efa 0x16043ac8749086e) (w 0xa0444d44778b16 0x202447984791822 0x162c2c08749086e 0x11fc3b8447788ee))) (q (q (w 0x11de3ac84770436 0x155a2bcc3110af2 0x155e0c081a114ee 0x105a3dec7bd0aca) (w 0x105e06d85650302 0xff4427483f8f3e 0x20fc3c28afb022a 0x15e43de8069099e)) (q (w 0x14ec29f851902c2 0x86c18885f708ee 0xf743a484370ae6 0xc442ab41158eb2) (w 0x2bac3cf83dd0ae6 0x36c0d9892e87fb 0x276a0d9c5c10b86 0x67c246847d171e)))) (q (q (q (w 0x208427e862d0c5e 0x1dcc37a87850302 0x146429d85810366 0xff42e185bb0b82) (w 0x1d642b983110bee 0x68a0d9c0690436 0x16741b0804711d6 0x6044fc85550646)) (q (w 0x10621fec7730dea 0x171408b892f09ee 0x11de06d8bb70492 0x160423b81810f3d) (w 0x14fc28c83fd0f62 0xc440d981611182 0x1d641ee85730436 0xee44fe41b380d2))) (q (q (w 0x29440508aa50b5e 0x2862b983110b16 0x1ea21fec5d50d19 0x6ce3a484370366) (w 0x13de3a484370f51 0x1dc406d85e701fd 0x176c2ea865c8aab 0x1dc2aa45578b4a)) (q (w 0x98c165821b008e 0x1de27b83110366 0x155c03b868f06c1 0xf743a4843700d6) (w 0xc442ed85d50366 0x2e143b8406b8ae6 0x1e2439d824680ef 0x11e425481170c6a)))))))) (q (q (q (q (q (q (q (w 0x1ec423b81850b9a 0x1ac1bb80770ee2 0x15cc4b1853f0b02 0x13dc034811507ba) (w 0x86c3a484370eb2 0x1ae0d9816d0622 0x1ae03581150f65 0x6cc035816d1181)) (q (w 0x2a2c29f406b8ae6 0x182c31687b080ef 0x16745dd8a4a822b 0x11e447985810b5e) (w 0x10dc5a987b30f62 0x15cc3a4875907ba 0x17dc08a8948830b 0x2843a4840f08f2))) (q (q (w 0x4562c083dd030a 0x292414086350f61 0x113412781150a66 0x6141ee80a104a2) (w 0x17dc10d874908f2 0x106433241158b02 0x1e2c27f8565098e 0xff20d9c76f124a)) (q (w 0x2cf42d284ff098e 0x6cc25d84a906ee 0x18d431687a3051a 0x10643a841b388f2) (w 0x2b0c4e1837f0992 0x2cf42b2850309fe 0x1464324879f0ee2 0x1ec40d987a308f2)))) (q (q (q (w 0x17dc3d481150a76 0xc442b980451132 0x86c12884370c06 0x6140508759049e) (w 0x1ac3d0874907ba 0x1ae03587a08143 0x2f1a08ac0431051 0x1f0c3f2879b0246)) (q (w 0x264427f87851012 0xef441a859d177a 0x19c019808d02be 0xd843d98bbb09da) (w 0x45419b82b11132 0xffc25c858b001a 0x14ec18683150bae 0x17345b0897104a2))) (q (q (w 0xf74223821b0bee 0x15cc02280a10eb2 0x1ac119824f0622 0x11343d78749086e) (w 0x301446640458e92 0x1ae05f854c80cf 0xb9a046c447059d 0x5bc11d40a19366)) (q (w 0x5c411d41158552 0x57e2658ba08247 0x19cc4e5893b1141 0x2a6c39f874500fe) (w 0x17ca0b7c62b0b0e 0x72c0b7418595be 0x12244798af504d2 0x5be30688230836))))) (q (q (q (q (w 0x6ce35289eb1749 0x29f2123c39d1559 0x28045d342638882 0x25744b7833c8623) (w 0xb9a18ac5ff087e 0xf6c36d43379556 0xd862ee84290a1a 0xfcc1aa832d1869)) (q (w 0x161c206802b06fa 0x74e2b188f303a6 0xf6e51a81e11879 0x264218ac3750629) (w 0x32443843dd8b42 0x154a1bdc40d06f6 0x1c143a583fd8b46 0xd541cd85e887ff))) (q (q (w 0x103e15686428737 0x2efc41284cd0a91 0x188c5cc441995a6 0xcac4cd88c70a3a) (w 0x180416386a90bea 0x12cc44742c789c6 0x10f408786a288ef 0x13de12d878289db)) (q (w 0x121633f89f50909 0x1df4237806909ed 0x14142144485890a 0x18fc32185d30bba) (w 0x121435b84ec89ef 0x10f4599448589e6 0xd7c2be807a89db 0x150c19c83210016)))) (q (q (q (w 0x13b41e88335003a 0xd9200ec0f1087a 0x95c03d835f0a6a 0x2419c801d0016) (w 0xcd41e884310a86 0x3d411e859109da 0xa5a00ec43d090a 0x2ddc28584f70c72)) (q (w 0xcd41e884e10d3a 0x190a03dc01d087a 0x1ec27684b30546 0x1ee3c9801d803a) (w 0x2d4c14bc25b0f5d 0x1ea200ec07b003a 0x263456e844905f6 0x1e9c257885f0bba))) (q (q (w 0x174c270836080f7 0xa8c42f864311b6 0x43c3754321821e 0x10a219ac3210966) (w 0x2a8c2e986370cf6 0xa8c11d825705e2 0xf5411b84030bea 0x12cc19a837712e6)) (q (w 0x2a8a19cc10f0642 0xcec432823b04ae 0xa8c19c800d15fe 0x12cc19a83770bea) (w 0x15fa19ac10f0642 0x16dc2da858b04ae 0xcd400489a505e2 0x8f41bb83d512e6)))))) (q (q (q (q (q (w 0x43c12d8259003a 0x1e02178c3210966 0xc864778215842a 0xcd619085c5180d) (w 0x11e43cf82b10f4a 0x1ec12b8259096e 0x14c43644339803a 0x8540b1885886bf)) (q (w 0x313415f82bd06be 0xc8419a83f30e56 0x20e4179820308da 0x96415186710672) (w 0xa5c12b879f003a 0x142425b847900f6 0xc8610c821585e2 0x262c2da820105ad))) (q (q (w 0x8f419082f30b16 0xa9417885070a12 0x128c1bb82a3042a 0x237442f42018966) (w 0x85610082a30c86 0x1ba42d4857f0b6d 0x1b44106858b07aa 0xa8c321825b003a)) (q (w 0x95c100885f0c3a 0x1ec2038793042a 0x1ee49a8310803b 0xe92100c3290d55) (w 0x8363db859f09aa 0x1b4c362874703a5 0xb3a0e9c2850c56 0xa45d84215887a)))) (q (q (q (w 0xa61aa834f001e 0x1f2a152c0d30cd1 0x18543cd42cf9456 0x24e43e542d78a5a) (w 0x200400d880a85e3 0x1f2c07087cc8623 0x8e447d43218f9e 0xdc41ba84c08473)) (q (w 0x1b4c51a8626866b 0x57c386836f0142 0x28630681491352 0x1e7a111c2230f3d) (w 0x540ce416d82da 0x285c4a884fe802b 0xd565378ad28673 0x7721afc58f0b69))) (q (q (w 0x124c26b4361843e 0x22dc1e8c481074b 0x1eac3d987b101c2 0x11261f08af68863) (w 0x2b541f588d306ed 0x7dc23a8be08903 0x4b441a8755036e 0x2c05183e10266)) (q (w 0x1d5449140a38962 0x2c4405180a50112 0x26fc08840a38962 0x2960dc82a9010e) (w 0x1e22088c7370f4d 0xdda096c3cb0272 0x198426f84e50892 0x7c416981fb03fa))))) (q (q (q (q (w 0x12d4099418d831a 0x4d426f84e506ee 0x16f444c808705a6 0x6e62a28bc08267) (w 0x1ea456683bb076e 0xddc3d383d701c2 0x248c25284b50962 0x95444c87af0266)) (q (w 0x16f409a818d0cee 0x4ce1e58233025a 0xddc1eb80911289 0x24604384a5096a) (w 0x24409784731245 0x226416882a9010e 0x2ea4240400b8016 0x15943d3808f0f52))) (q (q (w 0xdc01e87af0146 0x2c12682550086 0x8cc3cf85bd0266 0x4b41e58603026a) (w 0xf2c0a387ab04a2 0x13941eb85128017 0x2f45988b0d06ee 0xde079800d0176)) (q (w 0xd412a80a30221 0xde3d480370076 0x159401dc2550f5d 0x1e9c070803a807b) (w 0x1e7c01e80368123 0xf62588090806f 0x1ea401e8251006d 0x1c6c56a8c66806f)))) (q (q (q (w 0x16f401b80a51132 0x3d40a3800b0f56 0x4e43c481350796 0x4e43b8400b8796) (w 0x1eaa01ec789006f 0x30cc3bf4091967a 0xe0451240a396ca 0x207c17740a58b06)) (q (w 0x194c41185a10b3e 0x6ac47c40bb8c1a 0xad45e686c500a6 0x29405d82bb05be) (w 0x183409c8c270dc6 0x164c20740bb8aca 0x300c1d240bd896e 0x3f436640f391e6))) (q (q (w 0x148c3d741118f3e 0x8543d2412d84aa 0x208c26b84c7183e 0x4be53d80e10f52) (w 0x1e9410a84c71891 0x311c0d987b7140e 0x4bc15d82dd056a 0x1b8c07087a90b7a)) (q (w 0x692097ca7b0c1a 0x135c60e80fd0a52 0x22dc47982dd05c2 0x38453d812f08f2) (w 0xa04170811081fb 0x44616c8479116e 0x168410a81d30f49 0x23640798431098e))))))) (q (q (q (q (q (w 0x183431288231322 0x3ce07087a90f66 0x10f43a789611659 0x67c3d2804702ee) (w 0x2a540e48689034a 0xad445b8c110926 0xac415d82dd05be 0x1eb42fc811101e6)) (q (w 0x8cc07087a901fa 0xf459e82510f3e 0x1ebc00587b3025a 0x16f4129809104aa) (w 0x1a243d240f38796 0x1eb454a87590392 0x22dc60883870176 0xaec16e82df056a))) (q (q (w 0x1b5c34440bb8f4e 0xbbc3d2828105c2 0x208c26384d5011a 0x17ec42b87a90176) (w 0xb6407987a70962 0x24459e82510f3e 0x1ecc2de8037007a 0x9543d7800b0796)) (q (w 0x138434b403784a6 0x1ea4046cabd09ba 0xdc3d882ad0b5a 0xf43d783cb0b7a) (w 0xde12982550122 0x1e9a05dc0f10f4d 0x1e92079c76b131a 0x25043d380fd808a)))) (q (q (q (w 0x5cc11d82ad0ed6 0x16b42fa80f5000a 0x28240dd801e8223 0x3cc15684b71706) (w 0x3b400681110f56 0xdc11980d101de 0x1e7c2d687a901ea 0x75200fc2550f5e)) (q (w 0x2f45c18a090376 0x3cc15684b71626 0xdec1f68742817b 0x1b941b783c50f4a) (w 0x1e9c26384cb09a2 0x12fc25e84ff0a06 0x3b62d687a908f2 0xde43d284c70e85))) (q (q (w 0x296c1b7894109fe 0x30437289e3138a 0x1c52088c7a90192 0xefc10185b30b52) (w 0x2ac43d28c2d0d12 0x286402282f50e82 0x182c60c81110f4e 0x2abc07686450bba)) (q (w 0x12ac52487b302c2 0x1e7c2fa82ad162a 0x2f43d5858b0a3e 0x1ebc07a85ad0f52) (w 0x9dc28c896481db 0x271419680fb155e 0x1e9c02287a51282 0x1e243b580c5017e))))) (q (q (q (w 0x142c582ab01da 0x8f400f80bd0f56 0x3d401b82d90466 0x16b43d486050bea) (w 0x9543d78aeb0f3e 0x228a00fc2510f62 0x236a05ec3e50ae6 0x22644f2886709ce)) (q (w 0x3b62fa8469150a 0x4463e6806910d9 0x232a035c06b129d 0x57c37d412d983a) (w 0xa0411d412f948e 0x15f43cf4133967e 0x5ce223891282bf 0x19420c6c601131d))) (q (w 0x11406f41b38882 0x74e201842081bf 0x153a0eac0f115b5 0x17ec49e41f18b42) (w 0x50e0a18ad283fb 0x10ac56712d5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026874047126118425),(4,100065759912069),(5,140200013996065),(9,11953868503918762827785),(10,216195324652355589),(13,16979255381),(14,139103321989175),(15,100613635973145),(16,116561655931021),(17,77078356174452272812998838),(19,19647332212725034982252566),(20,31435023117832310143254546),(21,68725181653069),(22,328784215422476295),(24,26297235908875983368978457),(27,12281454625),(28,8560262142083443753095),(29,1499256),(30,85772108046369),(31,13423403151),(33,9076694405056833142919),(34,15369674953),(37,391835709717291015),(40,752682354924100121502851080197),(41,3837377657284981891077),(42,1787969185918369801),(48,653661659850430338636724617220),(51,9335115478366401716413),(52,139102516093015),(53,240189082819655385712607600665),(54,62871780468309880617443461),(57,1031448023216103557),(58,7969898749689559433361),(59,70126147029229946415054908),(61,38386088290163452388024345),(63,4021840617514677665836),(64,4021840617514879008812),(65,127557308907629),(70,9335065929423309217937),(71,66527433515093),(72,123155503390753),(73,62871743399174749788635270),(74,247720521641435143),(75,1253440),(79,378317763405463556),(80,4686035998007196393489),(81,1008892088639037473),(82,563017031751606349),(91,1270064574820999191),(93,123709488177236),(94,1139541562978214089),(108,1463717709329129476),(110,1787976884513071108),(111,140204712960201),(112,123703179010133),(116,8449622213886123122823),(117,999917329071923353),(118,1148557007630336183),(120,123709488275657),(121,1139534415212544152),(125,57181181501447),(126,15369674824),(128,74357129247075501365010585),(129,1013431976714698905),(132,572025876515348512),(133,4686017978110793146393),(134,631415919036265033522105000068),(135,1139534415481471191),(136,1139528365683712054),(138,1098976177224392837),(139,68726725247027),(140,495453138313469993),(142,69827377242141),(144,57177356419077),(145,1099004215777706157),(146,391853304319385625),(147,40878264097695863098152565067800059912),(149,1031445275377049796),(150,37782068160772249273704454),(151,21104030036372685446239567487525290016),(152,1819489987813892140),(153,73751042776041685133205572),(155,328778717394550801),(158,562985690300915729),(159,563003284902879249),(161,544985588530061384),(166,88520953921552),(168,869299194304897169),(169,1013428677172764817),(172,9298230997419579539653),(175,15638011944),(181,38085000673021548472754201),(182,15369281576),(183,38388006909196199044751433),(185,1013427027905683616),(189,9335065932723656401095),(194,140204712845525),(195,2576175541246283036140736243507222),(196,88859885087828774555664424),(198,1148538315999994056),(202,495453137306722326),(203,68725852823612),(211,16980287645),(212,38388006891175751274971165),(213,51682885181459),(217,9408852905719288570009),(218,4648863265240792809516),(220,77077802664043672013160598),(221,16980345019),(226,468429893160804397),(230,77078356160950272977076413),(232,31435687263672108994207753),(233,8191322755910046507155),(234,76473118393303623680966832),(237,110016861721360227189096492),(239,391853303916847126),(241,309514329667076999896604573728),(246,57179302780975),(247,2662693),(248,572014334059143215),(249,74357940935342691024519315),(252,105015575634054),(254,118761551708253),(255,391853303446970393),(256,77077211823223531830173737),(259,106113677393948),(262,572025877991907398),(263,292766964148076561),(266,423386198628032553),(268,139103590424753),(269,125908377215129),(273,12953460776),(280,68725651152941),(282,134152969289885),(284,9335174023512558469285),(287,563003834994483255),(291,1010196854678509964920586076204),(303,2039848),(305,8302034750498168823961),(306,16710631448),(309,3689691127350883926025),(311,4685864843627626438678),(312,1148557009711014109),(313,772468305686171289848470506487165794907427783576792645636),(314,571990141984759834),(315,4464440867097980248089),(316,77078097902020843980644552),(319,1148553159809392795),(324,292758717542432797),(329,623995532539951399431013286044),(330,468412848314703913),(331,1581176),(332,69219305198682468769243342),(334,9408307899786571735065),(338,1751930493294796804),(339,797206957395509303),(341,139103590301869),(343,1148557005885464733),(353,1432213955031851062),(355,9408979013657022881984),(356,140202632208556),(357,140200686117036),(359,9298113876332685008950),(363,1135023664799686749),(369,2535516627715366463940708771561497),(372,3837377666632105975840),(376,7822239228153448603702),(380,4612154448320548937801),(381,139104865656919),(383,572004985794387993),(384,1139547610292166869),(385,1139536064412590180),(386,76473634987712128990503090),(390,1099004218328064201),(392,1144053407936053374),(393,990910679573143685),(394,1121520016971981000),(398,3837377671030823395333),(400,7896161326732369723446),(402,436896997912944662),(405,1148557008100130995),(410,1008927826794635420),(411,35738289020960),(412,2555823798236346489616725262802976),(415,140195182403647),(418,468414498118631429),(419,15089819498398605377561),(426,53332153114692),(427,990909030104375495),(429,900803498021822473),(431,1071982619355644077),(432,8707732500884695056524),(433,140203706245335),(435,4058752118410801831991),(437,309515236324525701424663068676),(438,1148539963522310316),(439,224306412503116),(445,2028468768536362809526698522509337),(446,4686036001855420047430),(448,68727664648261),(450,2140043014223769698320),(452,57181383196708),(453,1044961021390094500),(457,57180443779151),(458,1135037413527888044),(461,299612925304997159177395142664),(465,2398351474450225111046),(468,968384434159108228),(469,69825297080375),(471,900767757921230873),(472,1148536666665394383),(473,571992890763640861),(485,1499160),(486,32946918298147842523758608),(487,311980235037594151600418504708),(488,38388006891179600975142974),(493,572017632795303983),(494,69827377479727),(499,9408852905719624179910),(508,69826370822199),(510,7424169089927126125132126507040814),(511,970583075800420163719220756526),(514,1031448573240705197),(516,12483698833),(517,442392),(520,9408839394920943370390),(521,120960776315076),(523,4686017978109585072153),(524,2454411749613514542714484164886532),(525,563017030140862524),(527,15301812329),(531,328793012119568409),(533,999917878962077846),(535,9076770979996407218326),(554,1013427027905683609),(556,571992889958408224),(557,900799096821628960),(561,1499200),(563,1139547611432919241),(564,17114833069),(565,572025878663061551),(566,900805697582309448),(567,1139528367697231896),(568,19647073895251010994249734),(571,139103322087612),(573,13422764137),(575,572010484828921881),(577,110621361619237880587731014),(583,900825486711398464),(586,562985691710447648),(588,136904298913993),(589,139103590424740),(590,88255422205017766615908356),(591,38084889965535508786937929),(595,77078356097894921062064160),(597,9335151509363181977757),(604,117112150016204),(609,4021678473083544256540),(617,9150598488138068787264),(619,38388006891177951707627582),(621,866596112242166784197556568142),(629,900803496478842904),(631,60479917973545),(632,9076811516241478590662),(634,60451899335923152221380641),(636,105559626096665),(638,3837170492802037260324),(647,1499176),(648,123709488275616),(658,106115690905654),(661,563005484933021741),(663,3837138962656239099909),(664,67294276837966923028887300281303449604),(668,60479918235721),(671,1062977070777794724),(674,140203706269907),(675,9408852906269715611783),(678,119989097514885949906165778),(684,802216581217963555740656402436),(687,59380406591561),(694,454917443333464069),(699,1121531562515169481),(708,1819489987478298665),(715,123705863938112),(716,9003024534998502449353),(728,21103948817592915276193415527628349464),(734,79169199546393),(743,3136207726600731697158),(744,139104060145843),(755,105562780213273),(756,4464566976134219612168),(757,14362312789),(779,684616420914888728),(788,515045322516465967765447049350),(793,8523341871),(800,136904567431383),(801,139104060407996),(803,2109613261022515100660460433899524),(806,572024230267854903),(816,140203706269886),(817,1013430876934693071),(819,213856219611140),(821,216055242866692),(822,139103322153046),(823,572017632795410470),(825,213858904293420),(826,222652312633348),(827,9408695262138332397718),(828,224851335888900),(829,1062963875161890992),(832,3252489),(833,5152356031233434385715932316664009),(834,3350793),(835,126113985249460228),(836,4464440855001540362265),(837,972895723387936791),(841,1819489987679600669),(842,3252501),(844,138544975421525),(845,3350805),(848,3252503),(850,3320765255823988736044),(851,3350807),(852,140204712902839),(853,9408839333888450289705),(854,3350811),(855,3318049),(857,441397847553171511),(858,3252517),(861,3350821),(862,1148557009174118615),(863,3350823),(864,216057927548972),(865,1787960941527588882),(866,217707194990636),(867,55528357437478),(868,222105241501740),(869,224854020571180),(871,544965794703155208),(873,1842040971433844782),(876,8302025744948584440012),(877,119860794851527),(878,819740904289640502),(879,216060075294796),(880,1071986469256175665),(881,563017030409134125),(882,224855832338438),(886,3187007),(888,3173159765939943784452),(892,3219781),(894,468429892288651341),(895,3318085),(897,83568722632727),(899,3252551),(900,212949263467218826628199448582),(902,222657145061452),(903,50583642480708),(904,217709342736460),(905,15052948535398095282194),(906,76473561164703735578198173),(907,378317763069919236),(908,4685909891719199383577),(910,572024229395554366),(911,1148553159809441964),(912,3318097),(913,572024227247915055),(914,57181382934533),(915,1148553160883183793),(916,3318111),(917,1144000077460652117),(918,120960709206217),(919,1148557009912447198),(920,1148557008301654229),(921,1148541615004664012),(922,4685968447860204036134),(924,73752887684684622135976068),(925,4649142491166938611741),(928,1031444175731146949),(934,20937592538597162213973322437239185426),(938,140202833862860),(939,391853301903335431),(941,2109620692289712716710386317246500),(946,17593863946245),(949,10470228053),(969,16980295892),(986,69827377619015),(987,69827377635407),(988,47832447000583),(989,562985690569449504),(991,299610809352780450746820124697),(992,1026904286045216792),(994,4612122903328390979609),(1020,977365238222061640),(1021,117659958190103),(1030,1008892088639291477),(1034,1135032458745421929),(1041,69827377741886),(1043,563009333223923780),(1045,468412847844827158),(1046,51682885574678),(1047,864776896066879513),(1048,1139528917520195737),(1049,14610384306913283522592),(1051,1148541614467752086),(1052,1148557008301646014),(1053,110511187370000),(1054,1148541614467260563),(1056,1067469668241670228),(1058,4295295000),(1059,60480119676998),(1060,977347095474798616),(1061,15053106167432971141196),(1062,1148557009174143191),(1064,4464566983278293360647),(1065,140204712886460),(1066,2535529008627654552108231844962350),(1067,123709488275613),(1068,3837377681477190885412),(1069,4612122914325856264217),(1070,292764215503224854),(1072,83567179005976),(1073,563000534983090213),(1076,120960776315090),(1078,1139528367697477686),(1079,1026943868463816800),(1081,3172948079714691497988),(1082,12953264168),(1083,123709353992393),(1084,436899746289295377),(1085,75264745530076767558377497),(1086,139103590645948),(1087,7896071221203576725568),(1088,6328060360181115206440032681725616980567330107458496714031108),(1089,120960709206169),(1090,9408911458012673679558),(1091,2140020493476518051844),(1092,574473095154568256077478568134),(1093,121510330744989),(1094,10268098600),(1097,972894631259349149),(1098,75566055071188231870718099),(1099,468428242618490948),(1100,140200551833772),(1102,9297843613625530097688),(1103,1148557006959206557),(1104,69825498669118),(1106,1139534415481462938),(1107,1139534415682797773),(1108,139103053660317),(1109,139104999973021),(1110,1751935993403334700),(1111,3837138962656239230993),(1112,9002993011450579665102),(1113,1139546511787131068),(1114,8043753310768690962589),(1115,69827377725500),(1116,136903425425432),(1117,16710549528),(1118,571992890495336480),(1119,571992890495352870),(1121,140204712960188),(1122,4685909891719199383593),(1123,9408979023553902657756),(1124,4685909891720541560857),(1126,16980091054),(1127,125906699305124),(1130,34088820334614),(1131,53332421566486),(1132,563017027993190445),(1135,4685909894469454929945),(1136,9298230997419579539660),(1137,136904768676053),(1138,1148553159809417388),(1140,69825095983126),(1142,83015275585544),(1143,454914145604223049),(1144,28715308972093318854197292),(1145,69827377856604),(1146,631423777755100332456842076252),(1147,2576175530365655480172649411510297),(1148,218254266122244),(1149,9335174023512558469308),(1150,563007134804615245),(1152,3726625148994528288793),(1153,3579060193706555678737),(1154,8412616117598292582454),(1155,572017630178107433),(1156,1076430138117726263),(1157,55530639253545),(1158,114912388505734),(1159,495453137776599078),(1160,4990022472863264961743147158880390),(1162,55011880739619910873260086),(1163,549710667369640007403244544041),(1164,563000536661000252),(1165,105565935550637),(1166,1139538264443338916),(1167,544974041510125590),(1168,1581080),(1169,1013431976714281105),(1170,864776896871931929),(1171,68726725288027),(1172,8191327264457543311495),(1173,436900846605959197),(1174,563003286043729945),(1176,391859901523484697),(1177,436891499951816733),(1178,328793011515498503),(1183,222656809082886),(1184,328785314934104086),(1185,563003286044188704),(1187,73752887684684622807498884),(1189,292768063793995808),(1190,4575283472122610548773),(1191,1783478785128718412),(1192,4649007398023202455628),(1193,436884902009708561),(1194,1013431975908450337),(1195,1098997070764351684),(1196,562985690770677785),(1200,118209782145156),(1203,1026939476592099475),(1204,4685972943763988234284),(1206,8560302678878136598664),(1209,1013428677844263072),(1210,468429890946195488),(1211,109408387088422),(1212,9076811516241478590614),(1213,139105000005820),(1214,9372080965826292457557),(1215,118211795779737),(1216,495453139454468134),(1217,37782363308667531545640989),(1218,66527232049190),(1219,563003284903239712),(1220,76773504727873169574404121),(1221,139103590383803),(1222,139103322169557),(1224,69827377872958),(1225,9297978754048064987190),(1226,9298059818841827450941),(1227,1130533264211607716),(1228,118761551708356),(1230,136905708183753),(1231,125357748330601),(1232,123709756711065),(1233,1148541614803321039),(1235,8265145769249046364316),(1236,563003284902903825),(1237,4612172464368527310884),(1238,40878264097695863098152565068404097049),(1239,1013428677710028960),(1240,1787959290313760772),(1242,563007134804648013),(1243,572025878461554743),(1244,609133602681357536392912240786),(1245,127557308375089),(1246,5172640920343794502787276738101404),(1248,2039862),(1249,468428243826499616),(1250,3173083187703512612868),(1251,563003286044024861),(1252,101553347930352102320373776),(1253,1824027674583752780),(1254,279253416822448153),(1255,1783495277937418316),(1256,1139536614907257008),(1257,15089819488501457166344),(1258,15089819488502061203481),(1259,831925025839625061987854589985),(1260,34088551653395),(1262,53332421550148),(1263,1581110),(1264,572010485097168925),(1265,572010485097603104),(1266,1148557008100319422),(1267,1148540514956067020),(1268,38083524775852071021019158),(1269,37782363340203724858834988),(1270,131398417965097),(1271,4575067281746162974748),(1272,16980222109),(1273,436900846203641888),(1275,34088820334630),(1276,468428242014363689),(1277,9408812373322977894601),(1278,1139532216055480524),(1279,9408852910118341902540),(1280,222653050986502),(1281,69822679752751),(1282,4685909879623900176409),(1283,3726625152843020312601),(1285,8707800048278948495422),(1286,9076811514592278274198),(1287,524342),(1288,74357129228999521345134630),(1289,140204444524760),(1290,2361457992901016780828),(1291,436895898267099168),(1292,1139528917520515229),(1293,1480737233094692327419541605974025),(1294,175375997321260),(1295,4648867771589467684908),(1296,4648867771589669011500),(1297,117106310848599),(1299,4464472393944773500953),(1300,1098998720098902173),(1302,68725651284027),(1303,4648867771589668995111),(1304,9408965508355497582782),(1305,972894631594893445),(1306,69827176046639),(1307,10469679129),(1308,139104932782281),(1309,563003285440143392),(1310,118211795820677),(1311,1031448024223228109),(1312,3320778767723590647824),(1313,9408852906269581377696),(1314,3542180230654153293840),(1315,572024229395554336),(1317,69827377872990),(1318,9408974512256620175567),(1319,10219933115482406223945),(1320,140204712829133),(1321,1148554810553598168),(1322,279253416017141785),(1323,2287643987311497232388),(1324,314456114820962973672685223952),(1325,1837521980522930254),(1326,1148554810553458889),(1327,2361444477154332344336),(1328,3837359659931050475552),(1329,4685756755037546446876),(1330,140204444393673),(1331,4686036001857030864941),(1332,1652882090032988199),(1333,7932919676104843198518),(1334,981902929958609095),(1336,9076798001594171441305),(1338,105007051849766),(1340,222854899623069649558040739865),(1341,68726255427661),(1343,1044961021591396497),(1344,2140029502324369203206),(1345,210474894029341685010047090692),(1346,140204712845519),(1347,160535408902181),(1348,436884902009765913),(1350,1148538315999994054),(1351,5172623582532897679568862473322534),(1352,131405062922374),(1353,123709890928846),(1354,4021840609816753848364),(1355,436900845800652817),(1356,436900845800595473),(1357,572010485164662857),(1358,4685909879624235933721),(1359,1148539965200146604),(1360,1013431426824708302),(1362,140204712960220),(1363,139105000005852),(1364,4686035998008270356505),(1366,123315045737117300424278060),(1367,468396903651024903),(1369,38388006873149258003234844),(1370,8117549265122436939909),(1371,160950945708053964401347338262),(1372,2535558722513401601021103820554244),(1373,69827377741871),(1375,1062977070509400240),(1376,563003285842878496),(1377,563000535318634528),(1378,1135017065582633065),(1379,454911396019626025),(1381,563003285104205849),(1383,1013431976714756297),(1384,900819989153259574),(1385,8322211925),(1386,140202833731774),(1388,9335178530960543547549),(1392,1148554810553467081),(1393,1139547610023633106),(1394,1098997070630109389),(1395,436884902143926289),(1396,21104030036373592066880364656596762696),(1398,9076798002144061571207),(1400,1139547610493419735),(1401,1148557008100319445),(1402,563017030140936269),(1404,3136207731548534136857),(1405,4686035998007800373303),(1406,1010196854346423531748914176044),(1407,1130525566757953671),(1408,292768064666312729),(1410,31435170547653219069345798),(1412,9408852908468806017232),(1413,9408965512754483560623),(1414,9408852908469007302810),(1415,571992890495352854),(1417,139103590686877),(1418,140204712960157),(1419,140204578554060),(1420,2597141),(1422,1139528367697264668),(1423,1117020815994978345),(1424,436884902144081949),(1425,1148545462288638128),(1426,609133602681357536394523246726),(1427,4021840607618468773892),(1429,4021714505177957179396),(1431,139103590703292),(1435,831933488910721230093368426512),(1436,38386715538020300621275180),(1437,139100905013276),(1439,563003285440069692),(1440,1148541614467506348),(1441,76171403447234030657413276),(1442,123709286195287),(1443,562985691710201881),(1444,1148557009576632508),(1445,1139534415213011097),(1446,123709421158521),(1448,9371959417022582866041),(1450,38388006958735794878496812),(1451,631423777755100336306609701014),(1452,572025879535558743),(1453,1139528367697559616),(1454,609133602644441523642232660006),(1455,2039872),(1457,1013427027637182621),(1458,702645111263600673),(1459,1148541614735728785),(1460,954875284611965093),(1461,1139538264174731440),(1462,1013431976445812881),(1464,9002984002601856123037),(1465,66527836282918),(1468,15101280465),(1469,4685765758937326624785),(1471,562985691509088288),(1472,423386199433338905),(1475,454914145738465353),(1477,139103053717710),(1478,47833654960147),(1479,33539064520742),(1480,57178296033327),(1481,1148554810553540809),(1482,136902620020800),(1483,436896997912944672),(1485,139103322218702),(1486,1013431976714739913),(1487,1148541614467260561),(1489,4685909879624235933725),(1493,4686036001855554265096),(1494,47832447107091),(1495,563017029335531597),(1497,1139536613296578748),(1498,1747451633954234372),(1499,423386197419933721),(1500,1148536116775346377),(1504,9408852905719624155286),(1505,1013431975707672733),(1506,2576106207235092483328596299292701),(1507,314466089639638480371205775385),(1509,66526292647977),(1510,38386900045993434027507756),(1511,4464566973385440542788),(1513,977398225181523992),(1514,1026920778719633462),(1517,100061396803607),(1519,999917878961954963),(1527,391851654649405465),(1529,4685941416916590977065),(1532,436884902143983641),(1534,4685941407570742140969),(1536,468412297619251205),(1537,68726725238869),(1539,34088551858217),(1540,1004372540053184550),(1541,34088551784470),(1543,113263121064103),(1544,69827377856572),(1548,69827176439887),(1549,30226244885681618611650564),(1550,68725584339012),(1551,563005484866117705),(1552,69825095983177),(1554,3837377684775725506565),(1555,544991086087839751),(1556,3837359658831538552840),(1558,3837283095438514528281),(1560,68726725271643),(1563,1819524072808636460),(1566,67627347935270),(1567,47832447131667),(1568,240189082819664412155060797484),(1570,57181181829167),(1573,436900846203306001),(1574,57177826205701),(1575,38386715538020300755558444),(1576,123705863905296),(1579,15089828510543649062916),(1580,52232909922372),(1586,76773504597268781186072601),(1587,123709890871453),(1590,9334872225705158426652),(1597,524312),(1599,14610114074992253001772),(1600,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a126c5c904f1 0x17ec11d41e583ca 0x8e12a802284a3 0x1c8a13cc55d0905) (w 0x18ec03342d38c1a 0xbbe2b4839a80cf 0x2142106c32f0419 0x8743cf439b8a36)) (q (w 0x5a60b4879e843b 0x1e7a1d2c5750f3d 0x8943cf425784ae 0x85e10b879e844b) (w 0x1e7a03cc0790f3d 0x1943cf406f80de 0x62e0c5879e80cb 0x1e7a12ec25d0f3d))) (q (q (w 0x6440ba41ad835a 0x8a60c8822882eb 0x1f2133c19104cd 0x2adc173407d8322) (w 0x8b42d8419185d6 0x17e40b68540876f 0x33452780288777 0x2cfc0b280b5051a)) (q (w 0xbf442c8c1f11de 0xb8a05aca7b0912 0xe12171c14716fe 0x65c0f14385946a) (w 0x25420cbc503073a 0x2ae20f1c92711e6 0x65c27f43d78736 0xfd462b875287b7)))) (q (q (q (w 0x2e34194849f04f2 0x177c2e5811487c3 0x87410b81bc822b 0x1e40af836487db) (w 0x100e21f866286cb 0xc5e2c683170a7d 0xce05680330151 0x2a63c280690ef5)) (q (w 0xc4a056c24f0ee9 0x12a408643139116 0x4365dc8313151a 0x16742e18a751461) (w 0x4660c0811913f2 0x245a189c31912ad 0x1143f6440f9812 0x10941d084228843))) (q (q (w 0x162409889f68743 0xe1c54a44238416 0xf7615d83dc870f 0x211c5258c4511e1) (w 0x183428d89690ca6 0x21bc2b18420884b 0xeb61d6867a8843 0x18f4466838d1615)) (q (w 0x17d430c85911692 0xddc2d38362871b 0x2a14300838d119a 0x2532224c8c30863) (w 0x146c2af8389112e 0x11d61b1837688e7 0xec62d283b10b6d 0x12062fa82a30c7d))))) (q (q (q (q (w 0x2da2241c181121d 0xfb429d891d16d6 0x21f4553827b0bb6 0x9ee1d285f10b16) (w 0x121602e82110d9d 0x124e00e824f0f91 0x1f6c00e824f0f95 0x128e597891c893f)) (q (w 0x12ce1d2816d00ce 0xe942c7821d0b71 0xe940b6853e897f 0x138c2a38b248983) (w 0x3a400644d58c02 0x404262407380e6 0x1e41d4896d061e 0x1804271815f06ca))) (q (q (w 0x53c41e83e5087a 0x29b42d2888480f3 0x2b3c25a84a506ee 0xe4c1f040e989c6) (w 0x74417c831d06a6 0x40628d85630652 0x7463a0858d0981 0x26144238a6904f1)) (q (w 0x7d60fa822884f3 0x13c433083b509a9 0x8a627183fb086a 0x197a187c1551785) (w 0x18042718ad5162e 0x16dc1af8b1e86a7 0x6e21afc3d50b4a 0x92c191859d01a2)))) (q (q (q (w 0x138c0c086ab0906 0x128426f85128373 0xed62ca85b48727 0x3407780431781) (w 0xe4c39985148087 0x3be223817307ca 0x19720b9c6dd0f95 0xddc2cc85d70bba)) (q (w 0xe4e56a866109be 0x1f321f0c87f0fb5 0x10a2262c7cb011e 0x19842ee8aff1522) (w 0x11ca26fc6010cbe 0xe94253447393ba 0x11ce17e8472894f 0x13b62c082f50981))) (q (q (w 0x2a140c6838d06ed 0x11cc18144f78c02 0x1fac0a384a7142e 0x117431284f70efa) (w 0xc0e12e808f0c0e 0x307460184ed0fa1 0x28ec0478951183e 0x122428184ff073a)) (q (w 0x11ce3d286490a1e 0x129e0a380370ee9 0xeea239c7b108e6 0x29844e182f50a32) (w 0x300c27687808777 0x23c4a88c1f183a 0xd1c57e833889db 0x2b0c51d808f09da)))))) (q (q (q (q (q (w 0x122428184ff073a 0x3241eb8b268673 0x254460e8c030182 0x13fc1ce83390ef2) (w 0x23c51d8ac30a06 0x11cc3d880910912 0xc0e12e83030c92 0x8ea19cc5630fd5)) (q (w 0x2174068842d0bca 0x65c55682810d96 0x2b0c28184c7073a 0x28b42fc84ff1476) (w 0x143c56880910912 0x157430084f7158a 0x267c303845d02da 0xce600d833888e7))) (q (q (w 0x45c099834b0799 0x8240f082450456 0x2ab436582b705d6 0x28ec5618503073a) (w 0x4ce2448a2d09fe 0x2b142878ad109ea 0x5b42fc84730672 0x974181899f0aba)) (q (w 0xb9c0e2813083c3 0xdbc38686d305da 0x1e8c0f087a68413 0x287416041e18f56) (w 0xcf444a89108457 0xdd41b9861f0802 0x2be412542c18c02 0x2e442e740f781ee)))) (q (q (q (w 0x231a181c93505d6 0x2e6c321427184e2 0x229219cca850b26 0x169c1bb81bd04fa) (w 0x213454284770672 0xa043d8827d9072 0xd2e07087a88673 0xb1c5428b9b04f5)) (q (w 0x77213dc1e10f62 0x187c1bb85950116 0x2b54472865f02d2 0xb52045c60109c6) (w 0xd8c58685a704fe 0x18042718401094a 0xddc1ea8b2282d3 0x7761d2816d0716))) (q (q (w 0x1e8213fc2a90115 0x16942da42c78a1e 0x9743b842d58b36 0x77416a837686c7) (w 0x16f41018bc307d6 0x5a417382e5026a 0x180427188e50562 0x87448d827e83bb)) (q (w 0x784063878903ba 0x9ec163823d0c4a 0x169447a41dd86c6 0x248c13fc37708f2) (w 0x16f45e183eb044a 0xac40b48303026a 0x89611e860109c6 0x894472821d0115))))) (q (q (q (q (w 0xa143c4860109c6 0x774140828b051a 0x9ec16381e106c6 0x7841a5847b0f4a) (w 0x138c138408b8f4e 0x22c3d141dd8c02 0x1674518408b84ae 0x8762ee842883c3)) (q (w 0x190c27385930591 0xabc54288a906ee 0x5ec03c4225913e 0xf94567851506ca) (w 0x1ea203cc43d09c6 0x1d4c1fe4271811e 0xabe195830484f7 0xe3428e837709ce))) (q (q (w 0x18042fa8a8501be 0xdaa181c7b105ab 0xe744a88c1d002e 0x216c4a18a3b1586) (w 0xd0c3248363028e 0x9ea182c489011e 0x25d441986cb0e0e 0x140c561839d0a36)) (q (w 0x28b4047834309fe 0x24213dc6490912 0xc0c182827b04ba 0x9c43d1808b0f56) (w 0x14f42f1823a84f7 0xc162c083038bf2 0x1e604580790ee1 0x22c03c80e9146d)))) (q (q (q (w 0x9ee138827b00f3 0xcae3ba80910265 0x15740b685f90a1e 0x9ec12e877f0f82) (w 0x211404582d50f62 0x17e409987aa86cb 0x3d4048841f02da 0x78c2938c1c86e7)) (q (w 0x13fc42d839d12a2 0x29ec43781470912 0x1ec43d083730a3e 0xb54287841d0c92) (w 0x1e8c1b2808b04f6 0xbd403b407980f2 0x157440240779232 0xd9600d8b1505ab))) (q (q (w 0x17e412e832b0efd 0x1062195c51f02da 0xb540a18355002e 0xdea1aac86f17aa) (w 0xfbc0a18943073a 0x1f34244814710b6 0x51c09943738f9e 0x1b9439e84d886eb)) (q (w 0x24c40a18331065e 0xdcc1ba88031702 0x147c0b685f90656 0x44c1a1864906aa) (w 0x22c1b287b10a1e 0xb52195c07904f6 0x1dd216ac01b01be 0x2032099c77f0266))))))) (q (q (q (q (q (q (w 0x28c099837306ea 0x147c0b685f904ba 0xf6a099c7b10686 0xd5416b828d0282) (w 0x1ec41a1813310de 0x22c19582d50a1e 0xd2c3d1807904f6 0xc1203cc7a700f2)) (q (w 0x95c03c408b8502 0x2a141c6847480f3 0x4c404c82ea8267 0xf0c1b7870d13a6) (w 0x1ec204cc3c7028e 0x1e4c3d8427b8266 0x1774191811885ab 0x466300842d0856))) (q (q (w 0x184420d42d781a2 0x65415881e0860b 0x1e820f0c1810496 0x1f4049432b806e) (w 0xc8c2ee83e680fb 0x344271891f03c2 0x48a049c4e30232 0x78208cc5f90552)) (q (w 0x872091c56505ae 0x180435581230646 0xbc09641238aca 0xbf407f85e905de) (w 0x10f4049402f80be 0xfcc2e340938aca 0x1ac424e412d845e 0x48609082a501f2)))) (q (q (q (w 0x92c124822d143d 0x87629781a283c3 0x44206ec24301ba 0x1e22121c6a913ca) (w 0x1ea43d887a1044a 0xa044de8852844b 0x44c2fa824305da 0x1eac11287b10282)) (q (w 0x1e2112c2b115a6 0x94c30b42438aca 0x11243d842a58c92 0x1ea415280050553) (w 0x3b2152c07915a6 0x29ac15288110862 0x8943248ad30f52 0x896145852a81db))) (q (q (w 0x300c008834d1655 0x25440cf81a313ba 0x13fc0da839d03ce 0xdc2818ac31476) (w 0x1e43248a2d0f42 0x1594076841d0912 0x159413840ed80f2 0x1eac03c80ed054b)) (q (w 0x1f1c12c877481db 0x3b60768a0e85af 0x2794542838d13cd 0xcc63d8832f8c02) (w 0x22b45da43558562 0xd94145886286cb 0x1b3c0c0819f0022 0x12240ed8b3e86cb))))) (q (q (q (q (w 0x13fc123850283b7 0x1cfc0ed82dd1476 0xadc15988ad0d96 0x12241b242478912) (w 0xd9603c80ed06aa 0x26143638c2504e5 0x604277890b0a36 0x694001806084e7)) (q (w 0x31340a08529019a 0x12241768b3f0c6a 0x332001c6910cfa 0x183c2908c01025a) (w 0xe7435281e313ba 0xa3416e84ff0a06 0xacc45686910006 0x26d424480b5056e))) (q (q (w 0x122420e8365044a 0xe03c80ed06aa 0x2a2428f828b048d 0xd5420e8003000a) (w 0x1e42b2807901da 0xe03c856504e2 0xac456983310f51 0x1aec54384fc80c3)) (q (w 0x184439f87470ce6 0x122431881db0b7e 0x28ec02489c8825b 0x30c08d86670a62) (w 0x1ad439086e70522 0x68c0b386b10d72 0x9a42448a2f033e 0x13f450f4049825a)))) (q (q (q (w 0x18d42df86110a52 0x4b62448631167e 0x89611780b10491 0x3361488b190199) (w 0x78c4a8852913b9 0x46c4958503073a 0x28bc0cf8225019a 0x26d4002812d04d2)) (q (w 0x122462680490a3e 0x1740a585028093 0xc1c061805d869a 0x1be433586af127e) (w 0x5fc16286ef0de6 0xe0c0e4819f034a 0x12246268b3f0c6a 0x136a066c1af0362))) (q (q (w 0xae18383690056 0x1be4357872900ba 0xf3c37786f30182 0x300c413817f058a) (w 0xa3c0e5819f034a 0x122462680cd038e 0x26aa02ec1af0362 0x12402e81630b0a)) (q (w 0x5c59340498912 0x1762448b3f0c6a 0x47c08d809d166d 0x1ad439086e70522) (w 0x12240cd81670d72 0x21ca04ec56b0ade 0x45a060c02501f2 0x2a0c124840d164e)))))) (q (q (q (q (q (w 0x2740ce82250182 0x12245178a1f03d6 0x15bc2b5805d04d2 0x32c50a409d8092) (w 0x5e400780148183 0x174134809d0182 0x3e024856b0ade 0xc1c37b86ed0589)) (q (w 0x192459f86350706 0x1e42b5856f0912 0x1be4394802a802b 0x209c16286ef0de6) (w 0x192400a81cb1806 0x15ac2b7841d0912 0x560d781b100f2 0x209a015c017167d))) (q (q (w 0x5401581cb002e 0x192420e8049001e 0x122400180ed00f2 0x1eac03c82a500c2) (w 0xac441c87b08007 0xc07087a90006 0xbb44aa8630801f 0xd6c4918788802b)) (q (w 0x18b423c8acf0206 0x59c35d87470b0e 0x79c0cf81a30022 0x541468285036a) (w 0x182c00780790c92 0x187c1bb83df06f2 0x2b5427186010cbe 0x2dca008c0030562)))) (q (q (q (w 0xa140da802b83ce 0xddc00883df002a 0x1984305861f0b3a 0x192430084e30cbe) (w 0x3c158800315aa 0x3c1a58002801f 0x1f5412787e4801f 0x1ddc187876e8023)) (q (w 0x1cfc37682c2802b 0x1261bc862f0b0e 0x265c010c02106c1 0x172c3e887c7061a) (w 0x1dda02ec5950bb6 0xc343ec40619242 0x18402f824f0fc2 0x68c0b0805d04c6))) (q (q (w 0x9a411581e7033e 0x172c32480490502 0xddc30585dd0bb6 0x4456a865f0c3e) (w 0x20e430084e311ca 0x3c07087a90562 0xc7a024c0790006 0x73c3c78397022a)) (q (w 0x2b3c58f85b9043e 0x16541ef8479092e 0x9a4015822a80bb 0x12428f805d0c62) (w 0x167403c86490c0e 0x197c30f83770c16 0x2394330801115aa 0xac441c860109c6))))) (q (q (q (q (w 0xc00780e10f52 0x462208266801f 0x2a5431684790a1a 0x13bc1ef83790c0e) (w 0xddc3d882d9047a 0x197c2ce860b0c3e 0x180441c84e30cc2 0xadc3d4807915aa)) (q (w 0x52015c2b10566 0x1d1c220813513aa 0x125c2c3850d0a26 0xde4318862f08f2) (w 0x1cc26f401587be 0x6cc41e84410fc2 0x180432f861f06ee 0x99a024cad509c6))) (q (q (w 0x5c4010405d847a 0x24c2ca8b1f080a 0x12402e821f0b72 0x1e430380150502) (w 0x16541ef860b0bb6 0x2b5432f861f06ee 0x1ea4271860111ca 0x13bc03c401581c2)) (q (w 0x1ea427186610b3a 0x1ec4010c01501c2 0x3c01587a91072 0x3e158800301c2) (w 0xae30084e311c9 0x90c00781bf0f52 0xe158800301c2 0xc007c32b05d5)))) (q (q (q (w 0x1a1a024c9df0f46 0x9662686cf004a 0x167419180d116ad 0x60424182950496) (w 0x12400180790c02 0x152c1a4888080bb 0x6042418295073e 0x313427d808f0d9e)) (q (w 0x1e400186490912 0x13a41bb8379098e 0xcc402e87ab09ce 0x14943d1405d8092) (w 0x174001800f0c92 0x1af42ce8482801f 0x2fe40a08024813b 0x295c001807905d6))) (q (q (w 0x3c0018079189a 0x2743d840c18f56 0x196413d409d80f2 0x9aa04ec601013a) (w 0x45c5d7840d0a52 0x67c50880c30b7e 0x60414a8025048a 0x1b3c07c84890d9e)) (q (w 0x1e4001809d0c02 0x1c9c1df83b4804b 0x1e8c27d83770596 0x131c27484e70cb2) (w 0x12246268a57004a 0x1743008003013a 0x1eac060800f00f2 0xcc2007c08f0f52)))))))) (q (q (q (q (q (q (q (w 0x9604787a9013a 0x17631881cb0c59 0x122402e85bf180d 0x1e40078003004a) (w 0xb92007c7ab0092 0x12600780030672 0x1ea204ec03705d5 0x25ca024c08f0092)) (q (w 0xd4c0b483770022 0x4d401b89931786 0x1e430382eb05ca 0x124271862505b2) (w 0xc82008c003001e 0x13cc0018011013a 0x1e400781b9001e 0x9f2008c2710006))) (q (q (w 0x94c16b40498862 0x74c021409d81ea 0xac56a80e9022a 0x138c32f85df0bba) (w 0x1843e3882f0c02 0x4404787a9013a 0xc3c0b9402b801e 0xd4c04e802b049e)) (q (w 0x23c00887a909c6 0x443d1402b801e 0x6e401586490a4a 0x1e4047800f0f52) (w 0xe03c85650006 0x3e08b8baf1529 0x230c63682811641 0x4628f86490faa)))) (q (q (q (w 0x4444c84690f61 0x463d583310562 0x140c4e483c11559 0x1cfc0ed82e11476) (w 0x1b2433986cb0e42 0x1eac015c489145a 0x84428f82050416 0x283c008800300f2)) (q (w 0xddc32c82ae8023 0xcbc2fa838d0266 0x18043d88043950a 0x18616c80110a3a) (w 0x1624390832b1391 0xac5168a7b016a 0x8440478489000a 0x1843d5820b040a))) (q (q (w 0x186008800300f2 0x23c03c800518f5 0x1ea400880610f56 0x4603c8565011e) (w 0x1ea400883550049 0x2d41394025811e 0xac28f8a7b000a 0x8c40478211040a)) (q (w 0x192403c80030912 0x1714116800e8057 0x2884182400f8b7e 0x2e440078245143e) (w 0x3e24482310302 0x9cc612864711dd 0x147c53d851b000a 0xac0c08b91001e))))) (q (q (q (q (w 0x1e400186490912 0x4401287ab011e 0x664177400f8486 0xbf442c8c1f10aa) (w 0x3a008ca7b040a 0x3843d487b10092 0x319c4914025801e 0x181c3b3835f0f22)) (q (w 0x138c001820300f2 0x12d413f402b801e 0xfac36e892316ce 0x138c3008763173e) (w 0x1d7c063875c8093 0x94c08c876a80c3 0x8440248b410466 0x3c0018203004a))) (q (q (w 0x31c3bc409d80f2 0xc03c82110056 0x27604e87ac8057 0x2d63b18b9f0ee9) (w 0x125c3ae89230edd 0x844008802f08f2 0x3c0128a7b0006 0x1c4314401180f2)) (q (w 0x1845ef800d010a 0xf9421e89291686 0x6dc008802b01d2 0x1245a082530016) (w 0x84401286250406 0x138c300800300f2 0x1e42b2809d001e 0xc9c4f58a8e8017)))) (q (q (q (w 0x1aac15882b305b6 0x82c10281810372 0x2c01284e30c02 0x1e94007800300f2) (w 0x1e4007800b0126 0x3c1a580790aca 0x1e2008ca0f0017 0x3843d484e30246)) (q (w 0xac41a9402b801e 0x138c2cb8bc30372 0x2c3d480790022 0x52017c00f01c2) (w 0x125c0df82b111de 0x2a7c0c081b91422 0x180401287770ede 0x44015844109c6))) (q (q (w 0x38400587a900f2 0x8200ac02f001e 0x6e421382b10382 0x2c3d480250006) (w 0x5403c800f01c2 0xac401040038022 0x1f6454f81b9037e 0x2c3d484e3004a)) (q (w 0x4403c800f01c2 0x1e400880930006 0x159400780e10f52 0x312a001c7a700f2) (w 0x37446b870d099a 0xa1415b81310d8a 0x8444a98ae71352 0x1042005c1490f76)))))) (q (q (q (q (q (w 0x3e191834911da 0x1a4a008c05b1435 0x12440cb40159722 0xa010c28d138e) (w 0x10ca012c7b115e6 0x6b2015cc0f0082 0x116a017c16d074a 0xbc22f806512a2)) (q (w 0x8d418b83ed06ee 0x19240b683a50776 0xc3d285630bf6 0x2b0c00782788093) (w 0x82423e8a2d0a06 0x19244ba851b1386 0x158c0a389870006 0xb04015804880c3))) (q (q (w 0x180420e83770952 0xc1d2831707f6 0xd4017402b82da 0xd619d84330082) (w 0x49c04f800f0689 0xfec300840701fe 0x4a412840418006 0x6dc1b680a70156)) (q (w 0x63c0fc81fb07b2 0x11c02d802f0ec2 0xfb401580350082 0x1843d6816d046a) (w 0x1e244c38563126a 0x3d41fd86010f4a 0x51c01080030bf6 0x1eac1b180250f42)))) (q (q (q (w 0xd607587708057 0x50401040498006 0xae01587a28043 0x10dc086889314d9) (w 0x8dc0f9829280c3 0x14741d4806106ae 0x10dc0228a3d0852 0x2bcc030c3fb0c02)) (q (w 0x95c001802b0bf6 0x1c623c84128057 0x251a015c50f0055 0xe5448d88750012) (w 0xfb41d883ad074a 0x16944d1865b0c42 0xfec26a824d0452 0x10d441b80f115e6))) (q (q (w 0x29a03cc60109e2 0x5744a3808500de 0xb3407583ed097e 0x144403c82d11132) (w 0x243401f8229049a 0x12c430084f10a8e 0x3c41fd84d51346 0xae001802b086a)) (q (w 0x89201fc5f70625 0x31460d406f8302 0x3c069804104ee 0x26b44a08c29012a) (w 0xc1fd84070c02 0x1074002851f00be 0xefc03640798056 0x341a7876316e2))))) (q (q (q (q (w 0xbd443c878d01ce 0x842168aed0646 0x10ec538897f03fa 0x17ec1fd877505ae) (w 0xc8c068891e80db 0x180421d8a71085a 0x1dc4015800307f6 0x94001860100da)) (q (w 0x1c02036c02b0ade 0x42ac80cf0d36 0x250402080b1001e 0x129c007c021135a) (w 0xfec20386010f8e 0x147c02f80f50006 0xac2b7841d000a 0x10427c80788083))) (q (q (w 0x1d82020c02b0ade 0x4ec0a28789010e 0x163c1b087a100f2 0x10438f829f02e2) (w 0x10742b7806d000a 0x1e94012802b0c02 0x1862fd80608083 0x189403080350081)) (q (w 0x3a01ac0250006 0xfec2038601006e 0x147c02f856f0006 0x1e8c015841d000a) (w 0x1840208035049e 0x1e9400180250c4a 0xc012862500c2 0xefc28a400f8f56)))) (q (q (q (w 0x17c07f8a27026a 0xb5c09e80b4804b 0x1ec435588570f1a 0x26344ab82f504ee) (w 0x10d4015856f0bf6 0x180400784f10646 0x3c07887a50006 0xac01280490006)) (q (w 0xc8c41b80d1086a 0x3c001860109e2 0xc00780f10f4a 0x1ec45288002801f) (w 0x3c27484e706ee 0xae3a0812a804b 0x17ec1fd843b15c9 0xddc0e8899e806b))) (q (q (w 0xc00784e909ce 0x25d428d82088083 0x13fc280847d0782 0x1e8c3d087ad0122) (w 0xde427184c70082 0x74401a80250686 0x3c27484e706ee 0x138c3d5850f0006)) (q (w 0x1dc2012c257001e 0x139c1bb8003006a 0x1f201ac00f09d2 0x22425d8033156a) (w 0x1d843c483e3044e 0xddc09a813b09f2 0xac002403381ea 0x2a6401984ff08f2))))))) (q (q (q (q (q (q (w 0x131c001841d006a 0xd0c00784e709d2 0x3c27187ab004a 0x13fa015c7a5004b) (w 0xc2c21b84c700e2 0x3c27484e706ee 0x224a015c02b0006 0x4ec3d28789086e)) (q (w 0xac27484e706ee 0x940078003006a 0x3e00784e30f56 0x2841c240258f66) (w 0x22343b8402b8212 0x13c0c181a08067 0x13442cf8656806b 0x27ec08688b48083))) (q (q (w 0xdda024c3fb086e 0x15c4578404f86f2 0x1b62b888e280c3 0x1b62038c4430aed) (w 0xdda03cc8a7021e 0x268c1f283df031a 0x12243f2407d9612 0x1c2042c7db0fbe)) (q (w 0x22743bd40718bfe 0x2264be8800810f 0x24626e84e10531 0x24e21a84af00f2) (w 0x43c5b58a6d03a9 0x5ec444409d887a 0x5f40f281a2813f 0x13845508090814f)))) (q (q (q (w 0x2ae51c87b08123 0x2db205ac4b11739 0x55c22589af0eaa 0x2a9c2ed891c8183) (w 0x231c2d289fc8187 0x29442fe85ed0e5e 0x3360ff87a08197 0x34e3fa8045102d)) (q (w 0x13ea06ec7390019 0xd02073c4ff13ae 0x49a01cc35d0072 0x1d32074ca99098e) (w 0xc8c21740eb899a 0x105417a85c904ee 0x1ffa076c3fb0826 0x3642ac4103893e))) (q (q (w 0x743c240d981f2 0xf2407440ad815a 0x943d440e9828a 0x1f3400787d681f3) (w 0x3fc3788350821b 0x20740078808821f 0x1f9c00787dc822b 0x16e02d80e88233)) (q (w 0x1e2074c3a50945 0x156203cc435095e 0x19d402a832d0736 0x158c36486c50dfe) (w 0x47e08887d48237 0x199c37f804d0ab1 0x1c32026c6b10d72 0x24cc4f089cb13e6))))) (q (q (q (q (w 0x32041a741238282 0x1e3a093c3c5091a 0x124c3f64129849e 0x18cc337412b8fb2) (w 0x4b62b285a102fa 0x4c63f5800f0fe9 0x4ce3ce800f0f29 0x212a0a5c0031001)) (q (w 0x88c2db4157891a 0x1ecc4ff80b482c7 0x1e2443b84470962 0x5a607887a8816b) (w 0x2a20bcc0030f65 0x7dc2d540a995a6 0x2dac14082a682f7 0x1edc5e7417d88ee))) (q (q (w 0x288c3d4417f8f6a 0x63657d87a28307 0x1eb20c7c21b0f49 0x25a20cbc7a50436) (w 0x65a0ccc5391842 0x131c48b419b8ade 0xae40c0840e833b 0x2f120d6c78d034b)) (q (w 0x11644f081230d26 0x5040cb8503078a 0x11e4418843b035a 0x1ec44418b8b0732) (w 0x9743d1800f0f66 0x204a0a0c2590a3e 0x5043ef87cf034a 0x9740078b4b0876)))) (q (q (q (w 0x50612982590f62 0x5040cbc2610f5d 0x82c10e866a8283 0x2e407185b10d3e) (w 0x22fc125832d045a 0x241c0c08bfd0b42 0x60a05cc2b90ade 0xab456c41418282)) (q (w 0x5060a08196835b 0xd9c5c688d70e99 0x158c1948bef056e 0x1ea0d7c0db064a) (w 0x5c06c407b8272 0x17c092832901fe 0x2e8c00a82ea802f 0x218415c80a30246))) (q (q (w 0x13ac2ed81ad0ede 0x162c1d2891d0efe 0x3c3c3816d0126 0x1a43be80450ef2) (w 0x1dd200ac1410f62 0x560a080150a1e 0x1e8c15c80a305cd 0xa8c14081ad0126)) (q (w 0x24742ed85e304a2 0x3e40b6858b074a 0x3663d8814100d2 0x85c0c58065005d) (w 0x154062810e80cb 0x28c49989e10e22 0x19400680af0f8e 0x2b4402d8763112e)))))) (q (q (q (q (q (w 0x1f24086878d0f9e 0x94415188cd0a1e 0x146417a8319035a 0x13042ea85db0bc6) (w 0x24c2c583a5123a 0x1141fd816d00d2 0x543d8814101b2 0x363d880690f52)) (q (w 0x99a00ac1410ee1 0x15611e860705b2 0x19611e860704cd 0x17444678161084d) (w 0x1962c580650546 0x181c16c801f04cd 0x2be0a0800d002a 0x93c2da83d90ec5))) (q (q (w 0x233c0b881bd0b52 0x190c2e98b8b00b6 0xa8c4c5897b0ba2 0x16e2c583fb0432) (w 0x19402d80af0f45 0x342b780150282 0x1f7a02dc7b101fa 0x109c0b080550936)) (q (w 0x30b4370868880ab 0x1d042d481610a6e 0x12ac38a825105ea 0x17e425e82ad1432) (w 0x196155858b0ade 0x31414483b30235 0x3fc05880650f2e 0x204c02f8407006e)))) (q (q (q (w 0x1961198093001e 0x194057c24f0fbd 0x204c09680550f9e 0x5402d81410126) (w 0x1ec4007800d01fa 0x182006c7af0306 0x1563d8800d0872 0x16e0b683a50185)) (q (w 0x32c0e683b91715 0x162c2b888c3154a 0x97c00640618bfa 0x1fb438c87c880cb) (w 0x32e14d898a8127 0x1d8c1df84090b71 0x133c0ff8a970a02 0x3640ff87ce81b3))) (q (q (w 0x1e8c05180930196 0x15c40d3825504b6 0x194180858b008a 0x1543d480150282) (w 0x2622032c7b1001a 0x97c03087f504aa 0x1ec400a8065008a 0x3602a800d0f52)) (q (w 0x1ebc15c819d1045 0xd8c3d4800d0876 0x66c5f940158f46 0x543d187af0a3e) (w 0x56490877106c6 0x1d4c36f86d3024d 0xa5415b85a30e96 0xca44c084cd0992))))) (q (q (q (q (w 0x1562b78181042a 0x130a030c00d01f2 0x1234093862d0e76 0x16ec2d1874b0dbe) (w 0x132414a89f903da 0x8541948981099a 0x3e4030856f0302 0x5412e818f001a)) (q (w 0x314452187b280c3 0xddc1ea844b090a 0x1964d0844b147e 0x1943f384e50401) (w 0x112c51f837704b2 0x1eac0c7856f1342 0x97400a80f900c2 0xe1200ac7710f5e))) (q (q (w 0x51c46c80a1092a 0x1e8c30682b917f2 0x306412b8015001a 0x1863d5800d0c1a) (w 0x236438e802b17f1 0xae30682b9028e 0x1eaa030c06101f1 0x7b4075406588fe)) (q (w 0x2e340ef882d06ce 0x36c46b848f0652 0x95c03281af0686 0x28e00a806101fa) (w 0x1143f6842102d5 0x18400a80650146 0x1e444ca8b0080c3 0x1fac09888570572)))) (q (q (q (w 0x1960068625008a 0x11403282570fb1 0x28e42b87a880cb 0xdf42c08c3109ad) (w 0x10ac2ea83230a7a 0x28c3ca843512f2 0x2364263818701a2 0x17e430682b9136e)) (q (w 0x3403284f302da 0x1942b180f9074a 0x2c0415c80f880cb 0x1e8c0068065051a) (w 0x19612b801500c2 0x42c051c56302d5 0x5403284f301fa 0x1c22030c7af00c2))) (q (q (w 0x2ff422c81090f6a 0x482032c5650262 0x17c06cc0ff0302 0x159404a87bb00ca) (w 0x196006851f008a 0x8b431883870c5d 0xb7c17082450b7e 0x109c36781c1040a)) (q (w 0x1143d2805f0302 0x196032800d0a3e 0x1e443f688570fd5 0x54032806081d7) (w 0x42e61f88f880cb 0x194087c1ff01f9 0x362032c061002a 0x296206cc05f0ade))))))))) (q (q (q (q (q (q (q (q (w 0x109c36780a70382 0x46e02f856f0302 0xe0424e81ef0611 0x46c04d8c2d0032) (w 0x15bc0c084270d9e 0x6606c860d00be 0x147c203800d01fa 0x2834048409b81f2)) (q (w 0x52048c43512f2 0x19603280610136 0x1fc1bf83811859 0x15bc30688f300ba) (w 0x19420b80608137 0xcfc5db40d9802a 0x15940c08c0b032a 0x7fc06d851f01a6))) (q (q (w 0x54032806101b2 0x158c0c440158f5e 0x13fc5cb81570d7e 0x542054061899e) (w 0x34e00a87a080cb 0x2eac55484cb0135 0x39204dc56f00be 0x1a5435080cf0002)) (q (w 0x42407f86c50162 0x17c01b87bb08b2 0x3420387a30003 0x3f4287824f0226) (w 0x19400a80d301f2 0x60008132819f 0xb4196804d0939 0x2c400080c5138a)))) (q (q (q (w 0x602f803701fe 0x124404d824f0231 0xfc4b0402d8a3e 0x2bc30284350122) (w 0x4a4006802d0f52 0x147c06780fd0002 0x34c287800d080e 0x3042000c01500ca)) (q (w 0x5a006c8b7070e 0x407e8463006e 0x34c28784070a3e 0x34c287856500ca) (w 0x284c3d940018f5e 0x1ea40368000802b 0xb612f8000802f 0x1dc201fc4b110d1))) (q (q (w 0x36c605404d84c2 0xb400b804d00cb 0x2026c0010572 0xca44154015802a) (w 0x56026801480db 0x21242b3870300d9 0x11440168607080e 0x43c00b8001002a)) (q (w 0x563d08017005a 0x1b4c17387c5186d 0x261c2d0870d06de 0x51c5ac8c191582) (w 0x994000404d8c1a 0x1145ca802d03fe 0x1e8400a80170002 0xb9a000c00104aa))))) (q (q (q (q (w 0xc0c14082ad16ca 0x22c47940158b16 0x21c016c077002f 0x1e1c15c80150f62) (w 0x1e0c3ba877b0006 0xe940b6800104ba 0xa61f98028802b 0xccc07186a70e15)) (q (w 0x167c2a5822f01f6 0x2e45fe88bf0496 0x11615c8181120e 0x1ebc3d080f90aca) (w 0xc3d7406d802a 0x5e00b841a80ef 0x13cc00087db010a 0x9643c3408b8c1a))) (q (q (w 0x4fc54a40918232 0x2e3c5c88a1514be 0x22c0e58161033e 0x106c2b2818111e6) (w 0x147c12c87db010a 0x1834000857309e6 0xc04887b10ee2 0xa8c5d9409b8002)) (q (w 0x26e04d80970eee 0xf145d7811d0051 0x132c03f8a3b05ee 0x5bc54d88f300ba) (w 0x1f6404280298ade 0x1834279851f0fb6 0x1de2042c0010f62 0x9643bd80870052)))) (q (q (q (w 0x147c3d8860d010a 0x192c12240298002 0x13ea042c5bf187a 0x92c48f864f0692) (w 0x19ac34f80e3032a 0xd40d08057044a 0x21f423c856f0302 0x1ddc151849b02c2)) (q (w 0x26c01480970ef2 0x211400080030122 0x1f8a014c06d05ae 0xa401ac78304b2) (w 0x15945f9402980da 0x15bc0a18ae880af 0x131416783ef0c1a 0x23143e5811f0222))) (q (q (w 0x1b620e80010a3e 0x540368bcb1001 0x5601480010006 0x1eba036cafb0151) (w 0x5b40454015802a 0x10741f0855b16b6 0x1f6c56980030fce 0xf842b2800104b2)) (q (w 0x21e000841d04b2 0x1dec04785651089 0x5401480870002 0x1e9a00ac015006a) (w 0x274c52d40298002 0xbc1df80470a06 0x291c2ce81770b6e 0x27bc13683f9171e)))))) (q (q (q (q (q (w 0x280c0e180c70056 0xae445e82e70406 0xbe01483a5028e 0x5b42c582ad0605) (w 0xd1c1b54035874a 0x2ab44a880c913ba 0x250c51d8ac3073a 0xd440e808910b6)) (q (w 0xa401780c70266 0x51c00080030a3e 0xbc401a82ce805f 0xd436e40478002) (w 0x434023802d0faa 0x3d4000802f0f96 0xbe1d2816d002a 0x11e00187191001))) (q (q (w 0x6c3df88c90111 0x1f2a00dc003008e 0x6e001801b18ca 0x51c45e81810845) (w 0xa404a893f01f2 0x400d802f028e 0x274a00dc7a1002a 0x296c47c86d500a2)) (q (w 0xeac52389cf1396 0x122424389ef04da 0x1b54109402f8386 0xbc2818099127e) (w 0x31c50181c301ae 0x278c0c882e713b2 0xbe0a382b9117a 0x13fc28184cb0101)))) (q (q (q (w 0xd43c74047948e 0x122424587b10936 0x1460b6801b0052 0x20ba00bc60d002d) (w 0x5c3d8849b006a 0xa40b683a500a2 0x21f200bc0150036 0x11e424586991676)) (q (w 0x273201ac01b0052 0x1c7403f8baf0b8a 0x23cc53180471142 0x1ec4306841b00ba) (w 0x54014851f018e 0x6c3d14047806a 0x16a4027836e8037 0x291c1df85b50dca))) (q (q (w 0x13e4f18503012a 0x131c1f186db0851 0x195450587930ec2 0x4d40a282f30562) (w 0x182c2ee85d30546 0x186c02784810c36 0x120422e81bd0c16 0x8640b88bb30196)) (q (w 0x162c00d849b0546 0x13cc00b8035008e 0x400a802901ea 0x5e0008178802b) (w 0x29e200ac7a1002a 0xa2c47b401b93c6 0x1eba01ac147116e 0x285c00d4015802a))))) (q (q (q (q (w 0x5200dc1471536 0xc42023c77104c2 0x1c406f87a90e32 0x96c00087db0ffe) (w 0x2b4c05587a8809f 0x28e4436404f809e 0x54000804f0faa 0xae45ae404f808e)) (q (w 0x8c0038801067a 0xe3c4d387f70636 0x7fc2ea85e1066a 0x30c29f87db0302) (w 0xa8c156825f123a 0x1ffc47d80cb0472 0x13cc28f88410fd2 0x296a003c0010ae2))) (q (q (w 0x1e42011c147068e 0xa0415687f51746 0x43f988fb0892 0x6a028cad30f52) (w 0x14415c80410046 0x23ec156872a8037 0xaa407a8001103a 0x1c56987a90036)) (q (w 0x1b72003c25b0f46 0x1f2c3ea88fb055a 0x3d4000804f000e 0xd2003c015008e) (w 0x8e3d9801b8912 0x1ea201ac02904be 0xb8c2fc803514ba 0x96c3d1802904be)))) (q (q (q (w 0x11c00a80070f42 0x106090824a806b 0x1d8453f88e50562 0x250c43c83bf098e) (w 0x51c0c0856710b6 0x21ec011851f0912 0xa412f801b0f4a 0x2d7c00a401b8ae2)) (q (w 0x11c01a80070036 0x12ca003c7a1002a 0x5602d8b9b07aa 0x1ec4003825d0efe) (w 0x8e0d2880e8037 0x7dc11b82ab0379 0x274405e80730196 0x8e13084450046))) (q (q (w 0xd640780b90fd9 0x1104023c1a50f5d 0x1ea41308023006a 0x1ec4003802915a6) (w 0x8e12c87a30036 0x69421e80b90ef1 0x2b432087770f06 0x4011877f08de)) (q (w 0xa456987b1000e 0x3e440d401b8036 0x2b4c3d482610892 0x11bc0ee87868047) (w 0x42fc80230efe 0x6c01487b1000e 0x8e00387aa8037 0x25c22081a50049))))))) (q (q (q (q (q (q (w 0xeda01ac2610f5e 0x241c2d088bf11b2 0x2d44269860d0572 0x604303800301c2) (w 0xd40008259032e 0xa400d83630046 0xd6c10181a28037 0x554150815105e6)) (q (w 0x6e00d8770806b 0x13e2b3832917f9 0x3615e8a630019 0x16c07480671735) (w 0x16e58987b080a3 0x5b41f280510f61 0x118432a4051874a 0x16c01140718c26))) (q (q (w 0x3a41408b0080b7 0x1ce0b687f30f22 0x1cc03fc07b0f35 0x45415c805b00a2) (w 0x5440c801b083a 0xb200ac0230c82 0x1c00087a707a2 0xe9400a802d8572)) (q (w 0x1eba00ac41d02da 0x8c3208015004a 0xb643208266802b 0x6c011801501ea) (w 0xbac10588f6802b 0x43c940258572 0x5b41d2802c80a3 0x1ec43d380e104ce)))) (q (q (q (w 0x181c0018b5100a2 0xb6401180f50002 0x1eba001c0150036 0x146001802d84be) (w 0x5415c80650f51 0x1eca028c0510036 0x15cc3d7845314a6 0xebc3d4405b8bf2)) (q (w 0xc028802d00b6 0xe011801b002a 0xc00ac2570f45 0x92c345829480a3) (w 0x16e0c080850caa 0x1963d8801d0f45 0x3d4133801d0f61 0x81c28b40738c82))) (q (q (w 0x2aca040c479092e 0x10f41f28081018e 0xafc3d387a3010b 0x10f4000856500b6) (w 0x8c003807301f2 0x6c028841d0006 0xc0328022800f 0x147c00c87e880b7)) (q (w 0x3402040198002 0x31c36780a70382 0x6042b2805f084e 0x6042b28040801b) (w 0xac401a846c8083 0x6400687d90082 0x8c28f81810aca 0x14407a80070006))))) (q (q (q (q (w 0x107407c805b0036 0x1e01186410f5e 0x1e8c14b80011699 0x1e840118003000e) (w 0x1ab405b8b0e8003 0xdbc116828504ea 0x4ac3f940038d4a 0x3639a8102800f)) (q (w 0x1f8a00cc14b0ff9 0x143c000401b8232 0x1dc412980008047 0x106000801f006b) (w 0x59c3648aaf127d 0x147c06486c50d6a 0xd422c81090f76 0x8c00080370052))) (q (q (w 0x10400b80230aca 0x5e00082550f5e 0x5c3d1824f0001 0x97402387a08003) (w 0x1ea43b8843b0f46 0xac3d040178f4e 0x1e9418e86788047 0xfe439687130aa2)) (q (w 0x27bc25e8b8f0d66 0x107c28d8a050f12 0x70c4508a0313b2 0x64406b8bf905ce) (w 0x40a387ad0572 0x8c3d887af0f42 0x1ea43d38001000a 0x5e3d580170f46)))) (q (q (q (w 0x70c01380d70745 0xae445e82e71406 0xf2c002850e8047 0x1eac00b8001004f) (w 0x1e840228362802f 0x1eb42b5825c8053 0xa601480010ee2 0xae60f8a7b09ad)) (q (w 0x4002802f0f41 0x2e3c2a883f8805f 0x280c00889ef0bd2 0x276445e82e7066e) (w 0x1eaa008c07b0572 0x1ebc00b8029005e 0x43d640178f46 0x401380168053))) (q (q (w 0x9e12b80178f56 0x5e00b80051241 0x9a017c0050ee1 0x9d200bc001002e) (w 0x1b243888287020e 0x15b409b8a011362 0x146c08d85a105f2 0x2eac0c084ef0d8e)) (q (w 0x27e4196805f0ad6 0x1eaa013c56b0a36 0x8fc1484017802e 0x31644d885210dce) (w 0x208c26b8a5708ca 0x324316805d14c6 0xd653d860d116e 0xba020c25f002d)))))) (q (q (q (q (q (w 0x5c020800104c2 0xbe1308778802f 0x60421680d10495 0x5e00b87aa8083) (w 0x974422806d0f05 0x63400b4045802e 0x5c23f8044808f 0x66439080e6808b)) (q (w 0x299c57a8c3716aa 0x208c52582b50b3e 0x1834267855d0a36 0xce022803280a3) (w 0x1e9c034801f0fc9 0x1ebc20e811f15a6 0x16e00b8033008a 0x184050847d1481))) (q (q (w 0x2bd452388df0a02 0x183400b84cf028e 0x16c01980450f46 0xcc28787d28067) (w 0x1c643f24033808a 0x16e00f87d4808b 0x13fa019c25f0065 0x122426787a1006e)) (q (w 0x164c0ba405d8f4e 0x5c17d87b080c3 0x1ce0a3828880db 0x2f1c141894b0d89) (w 0x1f9203dc073028e 0x1e9a043c7e300d2 0x1b600b8ad300da 0x2bd423587bb025d)))) (q (q (q (w 0x1f42044c4cf0c1a 0x2bec044803700a2 0x1463d78001002e 0x1f1a023c04700d9) (w 0x1443bb804704a6 0x5a023c06d0066 0x11c3d181470112 0x22ea023c06d0066)) (q (w 0x11c0198017118a 0x119c14088b280a3 0x237c0228a9d08f2 0x18412840458bde) (w 0x2e2c1e980670c7e 0x17640008a33082a 0x1f5423385d30bae 0x17bc2bd8255008a))) (q (q (w 0x25040494045889a 0x51c00b823d01b6 0x153461b807a80c3 0x1d5c05f80731402) (w 0x9540a387c90f1a 0x114030805b034e 0x11c019801700a2 0x26dc45d40458f46)) (q (w 0x1140238017099e 0x1b2c0ab84fe80a3 0xddc1cc8823056a 0x1f444498a290dc6) (w 0x2aec57d860d122a 0x95400084cf028e 0x16e00b85ef089a 0x95457d804d0f91))))) (q (q (q (q (w 0xcc00b805100b6 0x1f1a019c045008e 0x9843bb825508fe 0x13612a87c6808b) (w 0x11c00b80330089 0x11620e82d48067 0xcc0228afb00b9 0x1f4a019c7a3002e)) (q (w 0x24840194045823e 0xcc4ef801708fe 0xfd43ad40178f56 0x1b0c0b280530b8e) (w 0x1d9408540338cea 0xdda023c0db012a 0x27c567405182fa 0x1e421e83e502be))) (q (q (w 0x2e6c0dd40538002 0x27402983ed09c2 0x8e09c802280b7 0x280c0f48a5505d5) (w 0x176306864d0572 0x1863d488570f11 0x1dc400b84410349 0x19e20587a906c6)) (q (w 0x12dc4f8840306ed 0x1dc2036c499062a 0x25c0338073832e 0xf940af816280cf) (w 0xfec4b389b880f3 0x19c3b8407b8002 0x14e02987b080cf 0x138426e80510f61)))) (q (q (q (w 0x14600b815f00a6 0x215c33680230f35 0x16f2029c067002e 0x1e941568011011a) (w 0x8c3d387b10f12 0x19c014805300a2 0x10f40d24011802e 0x1fca011c0170022)) (q (w 0x5c42b898d00fe 0x2914038870e80a3 0x281c17e82ef0dfa 0x1e9c5bd87a500be) (w 0x442b5802300a2 0xa4033801709e6 0x3dc1eb40118572 0x1c428d80c9047e))) (q (q (w 0x17453d800307e2 0x264441183a7168e 0xa44ec860d11b2 0x25da011c2b900ce) (w 0x3442e3842b0482 0x3ac001818708ca 0x146c0d483dd014a 0x208c1d384c709e6)) (q (w 0xae430688d91322 0x1e9c07884350052 0x157400b80670046 0x1e82001c0290022) (w 0x460338003003e 0x313a011c0bb002d 0x24140158c1f02fe 0x1b8c00b84f30f92)))))))) (q (q (q (q (q (q (w 0x1460008a7b0c1a 0x307c15d817f0d49 0x13cc3d2802b05fa 0x29ec30686e3002e) (w 0xae02880370212 0x24fa028c003058d 0x42422c86c90736 0x1b8c01187a1006e)) (q (w 0x4244c140538c1a 0x264c09c88b705a6 0x17c42b8bab0f12 0x189400b87c90f96) (w 0x34423c80ec80bb 0x17c14680ff116e 0x1e9c3d2843500c2 0x1b8c02e8037002e))) (q (q (w 0xac03380290c1a 0xa4033805100a6 0x420f80110006 0x4600b80650007) (w 0x204111808311e5 0x57c3d1801709e6 0xae00b83e5087a 0x1e8c04080c70069)) (q (w 0x5c1f2843d09e6 0x19c00880230056 0x1092011c0290006 0x5c27984d7057a) (w 0x146c533860d014a 0x1e9c01380608057 0x8c00a80170f4a 0x4401480670006)))) (q (q (q (w 0x1e9460f802a802b 0x8c00880150052 0x5c05d899e8023 0x16c40a40158002) (w 0x42ad84f3000e 0x264415f8084800f 0x13cc3d180790b3a 0x5400387a5002e)) (q (w 0x5c00885690ad6 0x1e00180670052 0x1c4ef80030f45 0x1b413340038f52) (w 0x3ca003c01d047a 0xb400387b101ea 0xc3d8806701ea 0x1b43d74007802e))) (q (q (w 0x1ebc12a81728023 0x3d43d88011131a 0xc0338007002e 0xc3d740078f52) (w 0x1e9c01287a28007 0xdda008c25b00ce 0x4d42f3897302a6 0x1c03388570022)) (q (w 0xc5421f825f04b6 0x5600b80030932 0xfec03d84e11161 0x1c03380f50022) (w 0x97c2f785ff047a 0x5c24c8315087e 0xf43d140078006 0x19c07a8015000e))))) (q (q (q (q (w 0xa003c00304b6 0xe3d480071382 0xc5ed826f0f41 0xbfc00140078f46) (w 0x143c12b80068023 0x2ce446a401586c6 0x1e8401481f10d4a 0x146c052820d14ce)) (q (w 0xc01488e90c1a 0x1ec40348b44803b 0xa011c003002e 0x541e587a100ae) (w 0x2f340d58032804b 0x15ac28d80a5041a 0x1b14001860d0052 0x424001804b0d92))) (q (q (w 0x1834371803708b2 0xb6400380110052 0x1e00a8023004a 0x5940d080130711) (w 0x1b2c36487010cea 0x960038c7a8027 0xa42b58bdb0039 0x8c01284630006)) (q (w 0x1e3d78015000e 0x1ec4470860d1211 0x22ec2eb859915c6 0x17bc1f2857b133a) (w 0x760008017000e 0x1e941308ac70ee9 0x1c0018029003a 0x16740ac401d802a)))) (q (q (q (w 0x18341b8864d0072 0x22e42378ad30d06 0xf942bd82611176 0xc20e864908a6) (w 0x8e0008017000e 0x8c3d2804f0005 0x1c00e88bb002a 0x741328006803b)) (q (w 0x167432687a0803b 0x2b8c3d888e10c1a 0x15ec4ce85d70b32 0x5c00385ef07ca) (w 0xebc3d040238002 0x7400a80030046 0x4e44dd82ea8047 0x15840c0800d0572))) (q (q (w 0x17ac43688ab163a 0xc20e80290f62 0xf94011801d002a 0x17bc2bd86090ba6) (w 0x36003801708a6 0xe440ac817b157d 0x189434183710072 0x114c1f2857b001a)) (q (w 0x1c001841d0c92 0x360008023002e 0x492008c0110039 0x443e587c9120a) (w 0x540018023001a 0x1c5af8001003a 0xc12a80068007 0x1ea40c2881a8007)))))) (q (w 0xbec00180f90006 0xc0bc80078f62 0xb643008042801b 0xc000881b0a3a) (w 0x1c00c85eb001a 0x3e2006c0030f62 0xc1ff40118006 0x5e00887ae802b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,127),(2,1026874047126118425),(3,16644743292),(4,100065759912069),(5,309516445471715248288376889361),(6,16644014145),(7,17114521721),(8,991318),(9,1159776238358264059651487524739118772638597126),(10,118478567686401038425325614),(11,2031702),(12,136353669955668),(13,1116998269160570944),(15,100613635973145),(16,68725986828317),(20,100),(23,136902620020760),(24,26297235908875983368978457),(27,12281454625),(29,1499256),(31,1013428677710069917),(32,609133602681357536384858382377),(34,1117010367546884150),(35,14647106637932286705689),(36,1148536116775297181),(37,391835709717291015),(38,136902083084342),(42,2555893131643516922032214749143081),(52,139102516093015),(53,240189082819655385712607600665),(55,3691323411),(57,983064),(58,7969898749689559433361),(59,17114792148),(61,609133602681357538043387887768),(62,1148541614803321047),(67,9150544432842005995584),(71,66527433515093),(81,38085627862320054597509145),(82,563017031751606349),(90,1013427027636633628),(96,1148541614333042833),(102,819702965836521497),(110,73752887684684622135869572),(119,1148541614333436064),(120,123709488275657),(124,8456708182),(128,311998673296345763670019981337),(139,68726725247027),(158,562985690300915729),(166,88520953921552),(169,1013428677172764817),(171,1837537373954220110),(180,123709353959510),(202,495453137306722326),(215,311997463485019375410885353497),(226,468429893160804397),(238,1148557009576796375),(240,38083524748825525051768854),(250,7084346956006177234985),(255,391853303446970393),(263,292766964148076561),(299,1581096),(303,2039848),(307,1116998272919207977),(334,9408307899786571735065),(356,140202632208556),(369,309514329482587034013875380249),(372,3837377666632105975840),(433,327704),(457,77078024083521000816844990),(464,47834259382294),(485,1499160),(554,1013427027905683609),(561,1499200),(563,1139547611432919241),(568,19647073895251010994249734),(586,562985691710447648),(604,117112150016204),(631,60479917973545),(647,1499176),(674,140203706269907),(675,9408852906269715611783),(757,14362312789),(816,140203706269886),(827,9408695262138332397718),(832,3252489),(833,5152356031233434385715932316664009),(834,3350793),(850,3320765255823988736044),(864,216057927548972),(867,55528357437478),(869,224854020571180),(873,1842040971433844782),(907,378317763069919236),(914,57181382934533),(920,1148557008301654229),(938,140202833862860),(946,17593863946245),(988,47832447000583),(989,562985690569449504),(1020,977365238222061640),(1021,117659958190103),(1049,14610384306913283522592),(1051,1148541614467752086),(1053,110511187370000),(1060,977347095474798616),(1083,123709353992393),(1091,2140020493476518051844),(1097,972894631259349149),(1111,3837138962656239230993),(1116,136903425425432),(1131,53332421566486),(1150,563007134804615245),(1152,3726625148994528288793),(1153,3579060193706555678737),(1165,105565935550637),(1168,1581080),(1170,864776896871931929),(1174,563003286043729945),(1191,1783478785128718412),(1196,562985690770677785),(1210,468429890946195488),(1228,118761551708356),(1232,123709756711065),(1233,1148541614803321039),(1236,563003284902903825),(1249,468428243826499616),(1268,38083524775852071021019158),(1270,131398417965097),(1300,1098998720098902173),(1312,3320778767723590647824),(1313,9408852906269581377696),(1318,9408974512256620175567),(1330,140204444393673),(1344,2140029502324369203206),(1353,123709890928846),(1376,563003285842878496),(1377,563000535318634528),(1379,454911396019626025),(1381,563003285104205849),(1386,140202833731774),(1392,1148554810553467081),(1395,436884902143926289),(1410,31435170547653219069345798),(1423,1117020815994978345),(1457,1013427027637182621),(1468,15101280465),(1471,562985691509088288),(1475,454914145738465353),(1481,1148554810553540809),(1486,1013431976714739913),(1494,47832447107091),(1513,977398225181523992),(1532,436884902143983641),(1555,544991086087839751),(1568,240189082819664412155060797484),(1570,57181181829167),(1576,123705863905296),(1597,524312),(1599,14610114074992253001772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xfc43b89a30971 0x5200ec4470962 0xc3d940158d82 0x1a94369820e8047) (w 0x3102012c47d02ae 0x26a401284ff1586 0x146c5bf89751386 0x20ca012c1490aba)) (q (w 0x18c342868102ae 0x3fc3b281af004a 0x146c0a389c312ea 0xc2ae87b901b6) (w 0x9405a87aa804b 0x28c3d280030226 0x2a02012c003004a 0x25641748b7f038a))) (q (q (w 0x157428d828d0272 0x1e843dc80250f12 0x1574047801906c6 0xc00b8029001a) (w 0x3e2006c50f0f5e 0x3c3d44017811e 0x1e8c12f800c804b 0x119c017400d84ae)) (q (w 0x8c00387b10bfa 0xc45c8018800f 0x3c02487f08033 0xadc1598014804f) (w 0x34403a8768802b 0x1b1c00a824b15ce 0x15ac3f5851b0302 0x224c1bb8399001a)))) (q (q (q (w 0x201c3f5844f1452 0xc01385fb0036 0x92c62281e0802b 0x6e00680030302) (w 0x534227883b0209 0x29400940278226 0x92415b82b30b7e 0x2c01380d10496)) (q (w 0x6045d686c70f46 0x1e940068561184e 0x6401480150f5e 0x843c4400b8ee2) (w 0x1c00587ab0f46 0x24843d580230032 0x2b8401740078f42 0x17ec00386071092))) (q (q (w 0x1dc412980230032 0x16d40fa83bc800f 0x246c4cc859b06b2 0x2b542d28a4d0a8a) (w 0x13941f282590182 0x344d0845506ee 0x1e9412987310002 0x8c00384f30ff2)) (q (w 0x345b18266800f 0x6400387708017 0x2b2c47e894e800f 0x3410888ae8027) (w 0x1d940378716802b 0x1406d81470096 0x6a013c001001a 0x6542a587ad0d8e))))) (q (q (q (q (w 0x156c00dc181053a 0x4006800501b6 0x9c2b2801a8057 0x34089800501b6) (w 0x11c200dc7a10002 0x140a380270096 0x4a013c001001a 0x1e3c023892d0ad6)) (q (w 0x181c49280870fc2 0x4e000800d000a 0x89c2db859d0329 0x1d7c015856b07d2) (w 0x4c48180db0f32 0x4e000800d000a 0x18d408b828f13d1 0x24b41ce8a4106fe))) (q (q (w 0x1ec400984911596 0x36c48188d7004e 0x8c00d800500d2 0x40068003000e) (w 0x24b447e806a8027 0x1e342b5813b1596 0x6c00987d1008a 0x3c0038607000a)) (q (w 0x1eac000800d0046 0x8c53287ae801f 0x221a007c00f0027 0x2fe424a81930e4a) (w 0x8cc0bb86770562 0x35406881470f76 0x4006856b000a 0x3540a3804b160a)))) (q (q (q (w 0x3400287ad0ad6 0x7c089801b8002 0x140a013c0070046 0x1b2c352815711fa) (w 0x146c4ba85c70c22 0x1eb4006856b0f76 0x1c5c1fb80b30742 0x7c0138ac10eca)) (q (w 0x1c00281470096 0x9e00680010226 0xae007801f000d 0xac01080270f11) (w 0x3c12787a3001e 0x3e3d280130f56 0x343ea84710f35 0x2dfc0238c7e8027))) (q (q (w 0x9e006878d0062 0x343d084ef0f59 0xac41c9859d0002 0x1eec013828d05ce) (w 0x17ec034804b0026 0x2c077813502d2 0x1ebc0068a6501ea 0x3c011800714ca)) (q (w 0x1e8c0ad87608017 0x4d43fd80ff00b2 0x2c00680f101de 0x2e0078023000e) (w 0x16d40eb81d90475 0xb2454982210b4a 0x17ec43b8755173a 0x740ae83e50466)))))) (q (q (q (q (q (w 0x2c00380f501de 0x118c16c800f0046 0x1e3d387a50016 0x9403480550f61) (w 0x1e84001800d0f56 0xf2c0398023000e 0x340ff80048017 0x1c007c7a10002)) (q (w 0x7a009c00b0f56 0x1c02f80ff0036 0x7c010800d006e 0x2c00980230f56) (w 0x31ec005c0130076 0x6e066800c8027 0x1c009800f0f55 0x2e3d3800b08c6))) (q (q (w 0x29340048261163d 0x12b425080dd06ee 0x20dc0ee807d0a8e 0x443d48bd307f6) (w 0x26000800d0bf6 0x53c3c4813d18a1 0x112c5bc8a43001a 0x1a43d887711342)) (q (w 0x6403983430012 0xf2c00580070046 0x180403d400998f6 0x3d43d4843509c6) (w 0x1c3d3801b0686 0x2e00580230012 0x8f400f81010f59 0x2400880010006)))) (q (q (q (w 0x2c01d800b000e 0x1c231800a800f 0x2612a87d6800f 0x5a005c407000d) (w 0x1c00188170ad6 0xc40d8001001a 0x1eaa007c00b00ee 0x10741308771000a)) (q (w 0x460078001001a 0x19842a282b10081 0x3427189ed001a 0x9542ff80290f42) (w 0x3c0118011087e 0x2b8422b87708023 0x4e00780230bde 0x1c00682e30009))) (q (q (w 0x17ac00987ab0002 0x9543d080070022 0x2e1c3d24005801e 0x1ea43d584890052) (w 0x1c00280110bd6 0x443d440058f46 0x7fc5c987ee8027 0x17bc40b82610f02)) (q (w 0x40098005001e 0x1db200bc003001a 0x31c00a879d02a6 0x2b8413086830f0e) (w 0x18942f784530af6 0x15840c080110bd6 0xc002800f002e 0x34000800b000e))))) (q (q (w 0x56130800e8017 0x1e9200ccac70019 0x4c00b80190016 0x3c2f78b928017) (w 0x3c0048005800a 0x543b840098006 0xa41948900802b 0x1c0068013002a)) (q (w 0x1e00580090f4a 0x1f8400c80050fb1 0x4400387dd0fce 0x1c02680030002) (w 0x7825b001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h26 h28 h44 h51 h58 h59 h64 h79 h92 h120 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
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
  have u90 := (R (R (R Z3964 u15 15) u26 26) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4123,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨(R Z272 u5 5),Z1500,Z2335,Z3353⟩,⟨(R u92 Z597 92),Z1729,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u51 Z945 51),(R u37 Z1910 37),Z2753,Z3932⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1224 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R Z377 u136 136),(R u90 Z1538 90),Z2356,Z3425⟩,⟨(R u10 Z689 10),(R Z1763 u97 97),Z2547,Z3694⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1969 37),(R u51 Z2824 51),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1355,Z2256,(R Z3207 u128 128)⟩,⟨(R u10 Z463 10),Z1575,Z2377,Z3517⟩,⟨Z793,(R (R Z1817 u97 97) u115 115),Z2591,Z3811⟩,⟨(R u21 Z1077 21),Z2016,(R u57 Z2926 57),Z4026⟩⟩,⟨⟨Z163,(R u92 (R u90 Z1436 90) 92),(R u37 Z2278 37),(R Z3261 u128 128)⟩,⟨(R Z533 u15 15),Z1620,Z2413,Z3560⟩,⟨Z883,Z1867,(R u51 Z2651 51),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1130 21),Z2052,(R u121 Z2942 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1190,(R u10 Z2124 10),(R Z3099 u128 128)⟩,⟨Z288,Z1514,Z2341,Z3375⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1737 u33 33),Z2474,Z3649⟩,⟨(R Z957 u17 17),(R u37 Z1914 37),(R (R Z2777 u53 53) u56 56),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),Z1229,Z2217,Z3168⟩,⟨Z403,(R u90 Z1543 90),Z2362,Z3443⟩,⟨Z711,(R u51 Z1773 51),Z2560,Z3706⟩,⟨(R u92 Z1029 92),(R u37 Z1974 37),(R u120 Z2842 120),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z147,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2261,Z3211⟩,⟨(R u10 Z474 10),(R Z1579 u15 15),Z2383,Z3524⟩,⟨Z797,Z1825,(R u51 Z2604 51),Z3818⟩,⟨(R u21 Z1083 21),Z2029,(R u121 Z2930 121),Z4053⟩⟩,⟨⟨Z176,(R u21 Z1449 21),(R u37 Z2291 37),Z3318⟩,⟨Z547,(R (R Z1630 u64 64) u160 160),Z2425,Z3602⟩,⟨(R u90 Z920 90),(R u37 Z1873 37),Z2661,Z3908⟩,⟨(R u21 Z1142 21),(R u120 Z2056 120),(R u121 Z2973 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1199,Z2164,(R u57 Z3112 57)⟩,⟨Z333,(R Z1521 u26 26),Z2345,Z3412⟩,⟨(R (R Z670 u69 69) u79 79),Z1752,(R Z2484 u128 128),Z3665⟩,⟨Z989,(R u101 Z1937 101),(R u120 Z2793 120),Z3949⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1256 u17 17) u26 26),Z2221,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1553,Z2368,Z3488⟩,⟨(R Z722 u74 74),(R u51 Z1785 51),(R (R Z2567 u58 58) u178 178),Z3747⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R (R u120 Z2907 120) u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z152,(R u92 (R u90 Z1422 90) 92),Z2265,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1592,Z2390,Z3547⟩,⟨Z817,(R (R Z1842 u44 44) u164 164),(R u51 Z2613 51),Z3824⟩,⟨(R u85 Z1106 85),Z2042,(R u121 Z2934 121),Z4057⟩⟩,⟨⟨Z180,(R u21 Z1461 21),(R u101 Z2311 101),Z3322⟩,⟨(R Z559 u79 79),(R u92 Z1649 92),(R Z2434 u79 79),Z3610⟩,⟨(R u90 Z927 90),(R u101 Z1889 101),(R u120 Z2684 120),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1156 85),(R u57 Z2070 57),(R u121 Z2977 121),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4165,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1217 120),(R Z2168 u74 74),(R u121 Z3132 121)⟩,⟨Z372,(R u90 Z1532 90),Z2349,Z3418⟩,⟨(R u10 Z677 10),Z1758,Z2488,Z3689⟩,⟨Z1001,Z1958,Z2798,Z3953⟩⟩,⟨⟨(R u65 Z118 65),(R u92 (R u90 Z1325 90) 92),Z2252,Z3194⟩,⟨(R u1 Z420 1),Z1560,Z2372,Z3495⟩,⟨Z789,Z1800,Z2586,Z3755⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R (R u120 Z2911 120) u128 128),Z4022⟩⟩,⟨⟨Z158,(R u92 (R u90 Z1432 90) 92),Z2272,Z3257⟩,⟨Z521,Z1606,(R Z2406 u15 15),Z3553⟩,⟨Z822,Z1847,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3868⟩,⟨(R u85 Z1111 85),(R u120 Z2047 120),(R u121 Z2938 121),Z4067⟩⟩,⟨⟨Z187,(R u85 Z1481 85),Z2329,Z3327⟩,⟨(R u10 Z567 10),Z1724,Z2450,Z3633⟩,⟨Z941,Z1905,Z2689,Z3928⟩,⟨(R u85 Z1166 85),(R Z2086 u33 33),(R u121 (R u90 Z2981 90) 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4124,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨Z284,Z1503,Z2336,Z3357⟩,⟨(R u92 Z610 92),Z1732,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642⟩,⟨(R u51 Z946 51),(R u37 Z1911 37),Z2770,Z3937⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1226 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z395,(R u90 Z1539 90),Z2358,Z3427⟩,⟨(R u10 Z690 10),Z1765,Z2548,Z3696⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),(R (R Z2830 u53 53) u56 56),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1358,Z2257,(R Z3208 u128 128)⟩,⟨(R u10 Z466 10),(R Z1576 u15 15),Z2379,Z3519⟩,⟨Z794,Z1818,Z2592,Z3813⟩,⟨(R u21 Z1078 21),Z2020,(R u57 Z2927 57),Z4032⟩⟩,⟨⟨Z164,(R u92 Z1437 92),(R u37 Z2281 37),(R Z3262 u128 128)⟩,⟨(R Z534 u15 15),(R (R Z1627 u28 28) u160 160),Z2414,Z3598⟩,⟨Z896,Z1868,(R u51 Z2655 51),Z3902⟩,⟨(R u21 Z1131 21),(R u120 Z2053 120),(R u121 Z2943 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,(R u10 Z2135 10),Z3105⟩,⟨Z293,Z1515,Z2342,Z3376⟩,⟨(R (R Z644 u5 5) u15 15),Z1749,Z2479,Z3651⟩,⟨Z968,(R u101 Z1932 101),(R u120 Z2790 120),Z3943⟩⟩,⟨⟨(R u1 Z99 1),Z1235,Z2218,Z3178⟩,⟨Z404,(R u90 Z1544 90),Z2365,Z3445⟩,⟨(R Z718 u74 74),Z1774,(R (R Z2562 u58 58) u178 178),Z3742⟩,⟨(R u92 Z1030 92),(R Z1983 u167 167),(R (R Z2858 u115 115) u117 117),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z149,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2262,Z3226⟩,⟨(R u10 Z477 10),Z1583,Z2385,Z3525⟩,⟨(R Z798 u15 15),Z1830,(R u51 Z2606 51),Z3820⟩,⟨(R u21 Z1085 21),(R Z2032 u56 56),(R u121 Z2931 121),Z4054⟩⟩,⟨⟨Z177,(R u21 Z1452 21),(R Z2299 u173 173),Z3319⟩,⟨Z548,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2430 u79 79),Z3603⟩,⟨Z922,(R u37 Z1875 37),Z2662,Z3916⟩,⟨(R u21 Z1143 21),(R u120 Z2057 120),(R u121 Z2974 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1205 u56 56),(R Z2165 u74 74),(R u57 Z3117 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1525 u26 26),Z2346,Z3413⟩,⟨Z671,Z1753,(R Z2485 u128 128),Z3666⟩,⟨Z990,(R u101 Z1938 101),(R u120 Z2794 120),Z3950⟩⟩,⟨⟨(R u65 Z115 65),(R u121 (R u90 Z1265 90) 121),Z2222,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u10 (R u1 Z414 1) 10),Z1554,Z2369,Z3489⟩,⟨(R Z723 u74 74),(R Z1787 u33 33),Z2574,Z3750⟩,⟨(R u21 Z1050 21),(R u101 Z1995 101),(R u120 Z2908 120),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z155,(R u92 (R u90 Z1423 90) 92),Z2266,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z515,Z1597,Z2394,Z3548⟩,⟨Z818,(R (R Z1843 u44 44) u164 164),(R (R (R u51 Z2615 51) u59 59) u179 179),Z3825⟩,⟨(R u85 Z1107 85),(R u120 Z2043 120),(R u121 Z2935 121),Z4062⟩⟩,⟨⟨Z182,(R u21 Z1462 21),(R u101 Z2317 101),Z3323⟩,⟨(R Z560 u79 79),(R Z1656 u128 128),Z2435,Z3611⟩,⟨(R u90 Z929 90),(R u101 Z1891 101),(R u120 Z2685 120),Z3922⟩,⟨(R u85 Z1157 85),(R u57 Z2074 57),(R u121 Z2978 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4166,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1218 120),(R Z2169 u74 74),(R u121 Z3137 121)⟩,⟨Z373,(R u90 Z1533 90),Z2351,Z3420⟩,⟨(R u10 Z683 10),(R Z1760 u97 97),(R u57 (R u51 Z2490 51) 57),Z3690⟩,⟨Z1005,(R u37 Z1959 37),(R Z2804 u117 117),Z3959⟩⟩,⟨⟨(R u65 Z125 65),(R u90 (R Z1339 u74 74) 90),Z2253,Z3204⟩,⟨(R u65 Z443 65),Z1562,Z2373,Z3496⟩,⟨Z790,Z1809,Z2588,Z3756⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u57 Z2923 57),Z4023⟩⟩,⟨⟨Z159,(R u92 (R u90 Z1433 90) 92),Z2274,(R Z3258 u128 128)⟩,⟨Z522,Z1608,(R Z2408 u15 15),Z3555⟩,⟨Z823,Z1855,Z2647,Z3871⟩,⟨(R u85 Z1112 85),Z2048,(R u121 Z2939 121),Z4068⟩⟩,⟨⟨Z188,(R u85 Z1482 85),Z2330,Z3328⟩,⟨Z570,Z1725,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨Z942,(R u37 Z1906 37),(R u120 Z2690 120),Z3929⟩,⟨(R u85 Z1167 85),(R u121 Z2093 121),(R u121 (R u90 Z2982 90) 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4125,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1187,(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨Z285,Z1504,Z2339,Z3359⟩,⟨(R Z613 u74 74),(R Z1734 u33 33),Z2465,Z3644⟩,⟨(R u51 Z954 51),(R u37 Z1912 37),Z2771,Z3938⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1227 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3158⟩,⟨Z401,Z1541,Z2359,Z3428⟩,⟨(R Z695 u142 142),Z1770,Z2551,Z3697⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1971 37),(R u120 Z2840 120),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2258,Z3209⟩,⟨(R u10 Z470 10),(R Z1577 u15 15),Z2380,Z3521⟩,⟨Z795,Z1819,Z2593,Z3816⟩,⟨(R u21 Z1080 21),Z2022,(R u57 Z2928 57),Z4033⟩⟩,⟨⟨Z173,(R u92 Z1439 92),(R u37 Z2287 37),Z3263⟩,⟨(R Z538 u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2416,Z3599⟩,⟨Z899,Z1869,(R u51 Z2656 51),Z3903⟩,⟨(R u21 Z1133 21),(R u120 Z2054 120),(R u121 Z2944 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4133,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R Z296 u69 69),Z1516,Z2343,Z3384⟩,⟨Z651,Z1750,(R Z2482 u128 128),Z3661⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z1933 101),(R u120 Z2791 120),Z3945⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z405,(R u90 Z1545 90),Z2366,Z3449⟩,⟨(R Z719 u74 74),(R u51 Z1775 51),(R (R Z2563 u58 58) u178 178),Z3745⟩,⟨Z1038,(R u101 Z1985 101),(R u120 Z2897 120),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨Z150,Z1393,Z2263,Z3227⟩,⟨(R (R u10 Z480 10) u26 26),Z1586,Z2387,Z3545⟩,⟨Z814,Z1831,(R u51 Z2607 51),Z3821⟩,⟨(R u85 Z1104 85),(R Z2034 u56 56),(R u121 Z2932 121),Z4055⟩⟩,⟨⟨Z178,(R u21 Z1456 21),(R u101 Z2304 101),Z3320⟩,⟨Z554,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2431 u79 79),Z3606⟩,⟨(R u90 Z924 90),(R u37 Z1879 37),Z2663,Z3917⟩,⟨(R u21 Z1144 21),Z2064,(R u121 Z2975 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4146,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1206 u56 56),(R Z2166 u74 74),(R u57 Z3118 57)⟩,⟨Z369,(R Z1526 u26 26),Z2347,Z3415⟩,⟨Z674,Z1754,(R Z2486 u128 128),Z3668⟩,⟨Z992,(R u101 Z1939 101),(R u120 Z2795 120),Z3951⟩⟩,⟨⟨(R u65 Z116 65),(R u121 (R u90 Z1268 90) 121),Z2250,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z415 1) 10),Z1557,Z2370,Z3491⟩,⟨Z777,Z1796,Z2579,Z3752⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R (R u120 Z2909 120) u128 128),Z4018⟩⟩,⟨⟨Z156,(R u92 (R u90 Z1424 90) 92),Z2267,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z516,(R Z1600 u79 79),Z2399,Z3550⟩,⟨Z819,(R (R Z1844 u44 44) u164 164),(R (R (R u51 Z2616 51) u59 59) u179 179),Z3854⟩,⟨(R u85 Z1108 85),(R u120 Z2045 120),(R u121 Z2936 121),Z4063⟩⟩,⟨⟨Z185,(R Z1470 u157 157),(R u101 Z2322 101),Z3325⟩,⟨Z565,Z1712,Z2437,Z3613⟩,⟨(R Z932 u81 81),(R u101 Z1895 101),(R u120 Z2686 120),Z3924⟩,⟨(R u85 Z1158 85),(R u57 Z2076 57),(R u121 (R u90 Z2979 90) 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1221 120),Z2170,(R u121 Z3138 121)⟩,⟨(R Z374 u136 136),Z1536,Z2353,Z3422⟩,⟨(R u10 Z684 10),(R Z1761 u97 97),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3691⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1960 37),Z2806,Z3960⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2254,(R Z3205 u128 128)⟩,⟨(R u65 Z447 65),Z1566,Z2374,Z3505⟩,⟨Z791,(R (R Z1814 u97 97) u115 115),Z2589,Z3757⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2009,(R u57 Z2924 57),Z4024⟩⟩,⟨⟨Z160,(R u92 (R u90 Z1434 90) 92),Z2275,(R Z3259 u128 128)⟩,⟨Z528,Z1609,Z2409,Z3557⟩,⟨(R Z824 u79 79),Z1865,(R u51 Z2649 51),Z3895⟩,⟨Z1128,(R u120 Z2049 120),(R u121 Z2940 121),Z4069⟩⟩,⟨⟨Z191,(R u85 Z1487 85),Z2332,Z3351⟩,⟨(R u10 Z576 10),Z1726,(R (R Z2457 u44 44) u176 176),Z3637⟩,⟨(R u51 Z943 51),(R u37 Z1907 37),(R u120 Z2692 120),Z3930⟩,⟨(R u85 Z1168 85),(R u121 Z2096 121),(R u121 Z3026 121),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1188,Z2117,Z3052⟩,⟨Z287,Z1510,Z2340,Z3372⟩,⟨Z628,(R Z1735 u33 33),Z2472,Z3645⟩,⟨(R u51 Z956 51),(R u37 Z1913 37),(R (R Z2776 u53 53) u56 56),Z3939⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1228 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3166⟩,⟨Z402,Z1542,Z2361,Z3430⟩,⟨Z700,(R u51 Z1771 51),Z2553,Z3703⟩,⟨(R u92 Z1026 92),(R u37 Z1972 37),(R u120 Z2841 120),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z141,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2260,(R Z3210 u128 128)⟩,⟨(R u10 Z472 10),(R Z1578 u15 15),Z2382,Z3522⟩,⟨Z796,Z1822,(R u51 Z2600 51),Z3817⟩,⟨(R u21 Z1081 21),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4050⟩⟩,⟨⟨Z174,(R u92 Z1445 92),(R u37 Z2290 37),Z3317⟩,⟨Z542,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2420,Z3601⟩,⟨(R (R Z908 u17 17) u26 26),Z1870,(R u51 Z2657 51),Z3906⟩,⟨(R u21 Z1140 21),Z2055,(R u121 Z2945 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4138,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1196,Z2144,(R u57 Z3111 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1520,Z2344,Z3385⟩,⟨(R (R Z665 u69 69) u79 79),Z1751,Z2483,Z3663⟩,⟨(R (R Z988 u81 81) u115 115),(R u101 Z1936 101),(R u120 Z2792 120),Z3946⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z406,Z1546,Z2367,Z3473⟩,⟨Z721,(R u51 Z1782 51),(R (R Z2565 u58 58) u178 178),Z3746⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R (R u120 Z2906 120) u128 128),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z151,(R u92 (R u90 Z1421 90) 92),Z2264,Z3231⟩,⟨(R (R u10 Z484 10) u26 26),Z1588,Z2388,Z3546⟩,⟨Z816,(R (R Z1839 u44 44) u164 164),(R u51 Z2610 51),Z3823⟩,⟨(R u85 Z1105 85),(R Z2035 u56 56),(R u121 Z2933 121),Z4056⟩⟩,⟨⟨Z179,(R u21 Z1458 21),(R u101 Z2310 101),Z3321⟩,⟨Z558,(R u92 Z1644 92),(R Z2433 u79 79),Z3608⟩,⟨(R u90 Z926 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2667,Z3918⟩,⟨(R u21 Z1145 21),(R u57 Z2067 57),(R u121 (R u90 Z2976 90) 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4147,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u120 Z1215 120),(R Z2167 u74 74),(R Z3129 u53 53)⟩,⟨Z370,Z1530,Z2348,Z3417⟩,⟨(R u10 Z676 10),Z1755,(R Z2487 u128 128),Z3670⟩,⟨Z995,Z1957,Z2797,Z3952⟩⟩,⟨⟨(R u65 Z117 65),(R u121 (R u90 Z1271 90) 121),Z2251,Z3192⟩,⟨(R u1 Z417 1),Z1558,Z2371,Z3493⟩,⟨Z788,Z1798,Z2583,Z3753⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),(R (R u120 Z2910 120) u128 128),Z4019⟩⟩,⟨⟨Z157,(R u92 (R u90 Z1431 90) 92),Z2269,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z520,(R Z1605 u79 79),(R Z2404 u15 15),Z3551⟩,⟨Z821,Z1846,(R (R (R u51 Z2618 51) u59 59) u179 179),Z3866⟩,⟨(R u85 Z1109 85),Z2046,(R u121 Z2937 121),Z4064⟩⟩,⟨⟨Z186,(R u85 Z1475 85),Z2325,Z3326⟩,⟨(R u10 Z566 10),Z1723,Z2439,Z3632⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2687,Z3925⟩,⟨(R u85 Z1159 85),(R u57 Z2080 57),(R u121 Z2980 121),Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1223 120),Z2188,(R u121 Z3143 121)⟩,⟨(R Z375 u136 136),(R u90 Z1537 90),Z2354,Z3424⟩,⟨(R u10 Z688 10),(R Z1762 u97 97),Z2541,Z3692⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1961 37),(R u51 Z2823 51),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),Z1353,Z2255,(R Z3206 u128 128)⟩,⟨(R u10 Z460 10),Z1571,Z2375,Z3506⟩,⟨Z792,(R (R Z1815 u97 97) u115 115),Z2590,Z3810⟩,⟨Z1076,Z2011,(R u57 Z2925 57),Z4025⟩⟩,⟨⟨Z161,(R u92 (R u90 Z1435 90) 92),Z2276,(R Z3260 u128 128)⟩,⟨Z532,Z1614,Z2411,Z3559⟩,⟨(R Z828 u79 79),Z1866,(R u51 Z2650 51),Z3896⟩,⟨Z1129,(R u120 Z2051 120),(R u121 Z2941 121),Z4070⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1493 85),Z2333,Z3352⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1728,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨Z944,(R u37 Z1908 37),(R Z2697 u115 115),Z3931⟩,⟨(R u85 Z1169 85),(R u121 Z2100 121),(R u121 Z3028 121),Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
