import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2579386 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 35738221977645) (lf 139654017433774) (lf 141838207991812)) (node (lf 29138736029701) (lf 647239) (lf 3227907) (lf 29138736029701)) (node (lf 85837127663781805736280084) (lf 1531274456545656852) (lf 3342667) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 9298167940976811278492) (lf 139653010145376) (lf 15906250925))) (node (node (lf 1105927) (lf 139101174472885) (lf 2023603) (lf 1105927)) (node (lf 99516071190661) (lf 7315529805) (lf 3473689) (lf 99516071190661)) (node (lf 6509830173) (lf 9076798001593970114710) (lf 3408225) (lf 6509830173)) (node (lf 4362477613) (lf 140202833862875) (lf 4362477613) (lf 4362477613))) (node (node (lf 139273) (lf 8523358271) (lf 8389615707) (lf 139273)) (node (lf 118207768879239) (lf 14027448519) (lf 3195179) (lf 118207768879239)) (node (lf 106113677893777) (lf 68725718605909) (lf 3252619) (lf 106113677893777)) (node (lf 12148170899) (lf 123710025113761) (lf 12148170899) (lf 12148170899))) (node (node (lf 7674638256168252850316) (lf 1441187619047702560) (lf 1139548161054572732) (lf 7674638256168252850316)) (node (lf 119309428007049) (lf 123709085556881) (lf 3522871) (lf 119309428007049)) (node (lf 19864616996) (lf 139103053766869) (lf 1179664) (lf 19864616996)) (node (lf 20804255794) (lf 200119438647340) (lf 20804255794) (lf 20804255794)))) (node (node (node (lf 9798992004) (lf 68723839311917) (lf 1007699) (lf 9798992004)) (node (lf 46732801187861) (lf 13826056326) (lf 3350935) (lf 46732801187861)) (node (lf 6936696433977169445004) (lf 9003002017000365523092) (lf 3424597) (lf 6936696433977169445004)) (node (lf 1433647) (lf 53332690034775) (lf 1433647) (lf 1433647))) (node (node (lf 9597689991) (lf 103915996946589) (lf 1859763) (lf 9597689991)) (node (lf 6641530511650192507012) (lf 14027432133) (lf 3490077) (lf 6641530511650192507012)) (node (lf 4362346513) (lf 123709622493337) (lf 3539297) (lf 4362346513)) (node (lf 12953460911) (lf 140202699612375) (lf 12953460911) (lf 12953460911))) (node (node (lf 79174032212100) (lf 516155) (lf 17114833147) (lf 79174032212100)) (node (lf 10330320810210796666888) (lf 14966972615) (lf 3244337) (lf 10330320810210796666888)) (node (lf 123705863905425) (lf 53332555767837) (lf 3375485) (lf 123705863905425)) (node (lf 1387141674136125460) (lf 1013431976714764448) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 1812127763) (lf 869299194305118384) (lf 2089087) (lf 1812127763)) (node (lf 7969822186296669536392) (lf 1728595) (lf 3440961) (lf 7969822186296669536392)) (node (lf 385069) (lf 139103322218709) (lf 123155772080156) (lf 385069)) (node (lf 170428463464470) (lf 1941677) (lf 170428463464470) (lf 170428463464470)))) (node (node (node (lf 10000343173) (lf 106115557187765) (lf 679987) (lf 10000343173)) (node (lf 86321931657363) (lf 180325276221448) (lf 3514795) (lf 86321931657363)) (node (lf 6375858199) (lf 1540278906820018198) (lf 3424599) (lf 6375858199)) (node (lf 12819243183) (lf 6510338135) (lf 12819243183) (lf 12819243183))) (node (node (lf 13355901063) (lf 7084401006900703232156) (lf 16980549845) (lf 13355901063)) (node (lf 1677910023) (lf 13758931085) (lf 3227941) (lf 1677910023)) (node (lf 53328528777241) (lf 6241869851) (lf 3457383) (lf 53328528777241)) (node (lf 11879686289) (lf 1843297) (lf 11879686289) (lf 11879686289))) (node (node (lf 112710479126669) (lf 140200686117051) (lf 17114816699) (lf 112710479126669)) (node (lf 1261025489527668744) (lf 1712209) (lf 3424565) (lf 1261025489527668744)) (node (lf 3557138469) (lf 68725718556749) (lf 3539325) (lf 3557138469)) (node (lf 103916265447589) (lf 1859683) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 15944596496403) (lf 869298094524989600) (lf 1720444884026638398) (lf 15944596496403)) (node (lf 102814874558611) (lf 6107619411) (lf 3547567) (lf 102814874558611)) (node (lf 1532079) (lf 139103322218653) (lf 1474612) (lf 1532079)) (node (lf 12819341499) (lf 16980484269) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 11074183301) (lf 139100906021045) (lf 2007251) (lf 11074183301)) (node (lf 117110136283283) (lf 1794255) (lf 3178773) (lf 117110136283283)) (node (lf 1318945) (lf 8191327264458147414166) (lf 3277149) (lf 1318945)) (node (lf 8781505959783715618958) (lf 8523604059) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 1677795333) (lf 4362592315) (lf 16443416757) (lf 1677795333)) (node (lf 188435) (lf 7449747535) (lf 3457321) (lf 188435)) (node (lf 53330676293649) (lf 1810525) (lf 3244397) (lf 53330676293649)) (node (lf 434227) (lf 12986944728738600452128) (lf 434227) (lf 434227))) (node (node (lf 113811198713999) (lf 139650796044462) (lf 1711436586065559612) (lf 113811198713999)) (node (lf 119307817394325) (lf 15101206735) (lf 3408183) (lf 119307817394325)) (node (lf 12148056197) (lf 105181121517887267174711324) (lf 3441023) (lf 12148056197)) (node (lf 9002857885867424759956) (lf 1099008066618687652) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 46732801122323) (lf 14295867589) (lf 1148555359906676926) (lf 46732801122323)) (node (lf 119859250946194) (lf 1744981) (lf 3162443) (lf 119859250946194)) (node (lf 7315267629) (lf 139103053652125) (lf 139652204838996) (lf 7315267629)) (node (lf 35738222026805) (lf 1648386740299874350) (lf 35738222026805) (lf 35738222026805))))) (node (node (node (node (lf 1106053) (lf 35738221977629) (lf 16040960177) (lf 1106053)) (node (lf 46730922074117) (lf 712775) (lf 3252619) (lf 46730922074117)) (node (lf 121508719730843) (lf 9003002018649834406084) (lf 3391821) (lf 121508719730843)) (node (lf 12684992677) (lf 9298154428528259072156) (lf 2064508) (lf 12684992677))) (node (node (lf 1543626759) (lf 106115557073053) (lf 2056419) (lf 1543626759)) (node (lf 117108257235077) (lf 6241755205) (lf 3490073) (lf 117108257235077)) (node (lf 2214797329) (lf 123709622509781) (lf 3440993) (lf 2214797329)) (node (lf 4362477585) (lf 123710025162959) (lf 4362477585) (lf 4362477585))) (node (node (lf 204809) (lf 4362592303) (lf 8389615675) (lf 204809)) (node (lf 83573018345606) (lf 14966989007) (lf 3244331) (lf 83573018345606)) (node (lf 123705863938193) (lf 68725718605853) (lf 3449251) (lf 123705863938193)) (node (lf 12550824083) (lf 123709890961617) (lf 12550824083) (lf 12550824083))) (node (node (lf 7674638256168252850312) (lf 1441187619047604256) (lf 1139548160517701820) (lf 7674638256168252850312)) (node (lf 6789122479188201341064) (lf 14027432081) (lf 3350935) (lf 6789122479188201341064)) (node (lf 19864518664) (lf 121510733455517) (lf 1245208) (lf 19864518664)) (node (lf 170428463464470) (lf 200118431744044) (lf 170428463464470) (lf 170428463464470)))) (node (node (node (lf 1409359877) (lf 68723839311901) (lf 1007667) (lf 1409359877)) (node (lf 46732801122309) (lf 5436399685) (lf 3416479) (lf 46732801122309)) (node (lf 8117288054694580748428) (lf 1761367) (lf 3490133) (lf 8117288054694580748428)) (node (lf 4228259887) (lf 69825498701915) (lf 4228259887) (lf 4228259887))) (node (node (lf 10134560903) (lf 139100905971885) (lf 1728691) (lf 10134560903)) (node (lf 1237015) (lf 14832771277) (lf 3359007) (lf 1237015)) (node (lf 6509830161) (lf 119311374647448) (lf 3359079) (lf 6509830161)) (node (lf 11879702673) (lf 140202699579599) (lf 11879702673) (lf 11879702673))) (node (node (lf 86321394720901) (lf 516143) (lf 16980599003) (lf 86321394720901)) (node (lf 1261025489527685140) (lf 16040714439) (lf 3309873) (lf 1261025489527685140)) (node (lf 123708011454617) (lf 68725987057741) (lf 3391869) (lf 123708011454617)) (node (lf 1387137825643986964) (lf 1013431976714698912) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 10134659219) (lf 869299194305118368) (lf 1720444884832075870) (lf 10134659219)) (node (lf 7969822190145161576584) (lf 5839167571) (lf 3473729) (lf 7969822190145161576584)) (node (lf 163831125229612) (lf 123709890928797) (lf 1277980) (lf 163831125229612)) (node (lf 106115288703129) (lf 16980484301) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 11074084997) (lf 106115557187741) (lf 2023669) (lf 11074084997)) (node (lf 99516071190675) (lf 181425459019852) (lf 3547567) (lf 99516071190675)) (node (lf 10551960982613844508694) (lf 1540282755446259734) (lf 3473751) (lf 10551960982613844508694)) (node (lf 16040468655) (lf 69825498701903) (lf 16040468655) (lf 16040468655))) (node (node (lf 1122313) (lf 9298023808194401697964) (lf 16980549813) (lf 1122313)) (node (lf 204823) (lf 15906611405) (lf 3375401) (lf 204823)) (node (lf 35736342732817) (lf 6376087635) (lf 3506535) (lf 35736342732817)) (node (lf 12953460881) (lf 53332690051105) (lf 12953460881) (lf 12953460881))) (node (node (lf 95118293049477) (lf 140200686117039) (lf 2072701) (lf 95118293049477)) (node (lf 101715631349911) (lf 6510223439) (lf 3506485) (lf 101715631349911)) (node (lf 3557072901) (lf 68725718556701) (lf 3359103) (lf 3557072901)) (node (lf 101716973625493) (lf 1941669) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 29138736029715) (lf 1613893) (lf 1148555360443678942) (lf 29138736029715)) (node (lf 120407060603027) (lf 14430150867) (lf 3408201) (lf 120407060603027)) (node (lf 12483674284) (lf 139103053717709) (lf 1572928) (lf 12483674284)) (node (lf 12685107355) (lf 1957999) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 13221666949) (lf 139100906021021) (lf 2007219) (lf 13221666949)) (node (lf 86321931657349) (lf 14631420108) (lf 3375385) (lf 86321931657349)) (node (lf 2214830105) (lf 9076798002144061571222) (lf 3293533) (lf 2214830105)) (node (lf 1450033) (lf 8523604055) (lf 1450033) (lf 1450033))) (node (node (lf 1677795333) (lf 69823350956091) (lf 17114783959) (lf 1677795333)) (node (lf 188423) (lf 6375989319) (lf 3506473) (lf 188423)) (node (lf 88521223381137) (lf 53332555817045) (lf 3211631) (lf 88521223381137)) (node (lf 3959857203) (lf 1585320401457348640) (lf 3959857203) (lf 3959857203))) (node (node (lf 113261375774854) (lf 1581121) (lf 1711436585126035516) (lf 113261375774854)) (node (lf 101715094446217) (lf 123709085573265) (lf 3424567) (lf 101715094446217)) (node (lf 98967590576260) (lf 123709890978005) (lf 3539327) (lf 98967590576260)) (node (lf 9002839869819446395028) (lf 196819964149830) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 15944596496389) (lf 14295801989) (lf 1148553160883421374) (lf 15944596496389)) (node (lf 1286173) (lf 1531274456545771588) (lf 3244363) (lf 1286173)) (node (lf 7315234853) (lf 9298167940976811344076) (lf 1753174) (lf 7315234853)) (node (lf 35738222026781) (lf 17114718415) (lf 35738222026781) (lf 35738222026781))))) (node (node (node (node (lf 1204357) (lf 68723839311925) (lf 130857723101360) (lf 1204357)) (node (lf 46732801155093) (lf 581639) (lf 3293443) (lf 46732801155093)) (node (lf 103914654638229) (lf 9003002018649834406036) (lf 3375445) (lf 103914654638229)) (node (lf 15906349229) (lf 9298167940976408625308) (lf 2080894) (lf 15906349229))) (node (node (lf 4764917767) (lf 139101174472877) (lf 2056403) (lf 4764917767)) (node (lf 117110136316053) (lf 7315628109) (lf 3522841) (lf 117110136316053)) (node (lf 4362346521) (lf 119311441764505) (lf 3490145) (lf 4362346521)) (node (lf 11215908654132681342992) (lf 140202833862871) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 84122371432583) (lf 69823350956079) (lf 8523833435) (lf 84122371432583)) (node (lf 1253401) (lf 16040730831) (lf 3309867) (lf 1253401)) (node (lf 123708011454621) (lf 53332555767885) (lf 3187075) (lf 123708011454621)) (node (lf 1482805) (lf 1013431976714764496) (lf 1482805) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 1441187618913386528) (lf 9335178535360133824700) (lf 7674638256168252833928)) (node (lf 7969714099905612644488) (lf 15101206673) (lf 3375425) (lf 7969714099905612644488)) (node (lf 19864616968) (lf 139103053766813) (lf 98966515908636) (lf 19864616968)) (node (lf 20804157462) (lf 2072813) (lf 20804157462) (lf 20804157462)))) (node (node (node (lf 2483200005) (lf 68723570810925) (lf 811091) (lf 2483200005)) (node (lf 83417800140907063963435012) (lf 1477224662940811272) (lf 3449251) (lf 83417800140907063963435012)) (node (lf 8117414157133615890572) (lf 1540282755446358086) (lf 3539285) (lf 8117414157133615890572)) (node (lf 3288719375) (lf 6510338139) (lf 3288719375) (lf 3288719375))) (node (node (lf 13355786375) (lf 139100905971869) (lf 9224480056518695862450) (lf 13355786375)) (node (lf 1677910035) (lf 15906513101) (lf 3522847) (lf 1677910035)) (node (lf 6510092321) (lf 123159866671256) (lf 3408231) (lf 6510092321)) (node (lf 106114751766673) (lf 1008928926708973774) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 95117487743109) (lf 1040447) (lf 16980598971) (lf 95117487743109)) (node (lf 1261021641035644936) (lf 13893165199) (lf 3375413) (lf 1261021641035644936)) (node (lf 123708011454609) (lf 53332555702301) (lf 3416479) (lf 123708011454609)) (node (lf 1387141674136010772) (lf 1013431976446263456) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 7748434236364146507923) (lf 869299194305052832) (lf 1720444884832075838) (lf 7748434236364146507923)) (node (lf 7969822190145161560200) (lf 6107603027) (lf 3506497) (lf 7969822190145161560200)) (node (lf 1433773) (lf 139103322218701) (lf 139648446742556) (lf 1433773)) (node (lf 12416614552) (lf 16980484269) (lf 12416614552) (lf 12416614552)))) (node (node (node (lf 13221568645) (lf 139101174472891) (lf 2056437) (lf 13221568645)) (node (lf 117108257235091) (lf 1695949) (lf 3383707) (lf 117108257235091)) (node (lf 10551960982613844508686) (lf 122610110882003) (lf 3490135) (lf 10551960982613844508686)) (node (lf 16040583343) (lf 6510338127) (lf 16040583343) (lf 16040583343))) (node (node (lf 1677795335) (lf 1564735) (lf 2007253) (lf 1677795335)) (node (lf 1677910023) (lf 5436465223) (lf 3408169) (lf 1677910023)) (node (lf 53330676293661) (lf 14967087323) (lf 3539303) (lf 53330676293661)) (node (lf 864788446912544912) (lf 53332689952801) (lf 864788446912544912) (lf 864788446912544912))) (node (node (lf 112710479093893) (lf 139650863194298) (lf 1711436586065690716) (lf 112710479093893)) (node (lf 101715094462601) (lf 6510223437) (lf 3522869) (lf 101715094462601)) (node (lf 1315079681447600132) (lf 68725718491165) (lf 3383707) (lf 1315079681447600132)) (node (lf 6936804533563976614036) (lf 1613989) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 46730922074131) (lf 5704884293) (lf 1148555360443678910) (lf 46730922074131)) (node (lf 119857237680274) (lf 14698602707) (lf 3424585) (lf 119857237680274)) (node (lf 3288703013) (lf 121510330736797) (lf 117661971955796) (lf 3288703013)) (node (lf 9224227824150620029082) (lf 8523735119) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 13221798021) (lf 106115557138605) (lf 2056439) (lf 13221798021)) (node (lf 99516339658901) (lf 1679437) (lf 3408153) (lf 99516339658901)) (node (lf 2214830097) (lf 9076770979996205891734) (lf 3318163) (lf 2214830097)) (node (lf 4362477615) (lf 8523604047) (lf 4362477615) (lf 4362477615))) (node (node (lf 73733) (lf 4362592303) (lf 2056315) (lf 73733)) (node (lf 712727) (lf 7449862223) (lf 3522857) (lf 712727)) (node (lf 106113677893785) (lf 68725987057755) (lf 3285391) (lf 106113677893785)) (node (lf 483379) (lf 1585320401457250336) (lf 483379) (lf 483379))) (node (node (lf 79724190736521) (lf 11806208975238779502624) (lf 1139548161054703836) (lf 79724190736521)) (node (lf 119309428007061) (lf 14027448465) (lf 3473719) (lf 119309428007061)) (node (lf 1368198) (lf 139103322218715) (lf 85771570872336) (lf 1368198)) (node (lf 9002857884217955877012) (lf 24025874530) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 29139004497941) (lf 116561924366468) (lf 3162371) (lf 29139004497941)) (node (lf 51129237069845) (lf 1531274456545771540) (lf 3260747) (lf 51129237069845)) (node (lf 11879686309) (lf 8265136760400524181660) (lf 139652339056726) (lf 11879686309)) (node (lf 68723839311931) (lf 17114718383) (lf 68723839311931) (lf 68723839311931))))) (node (node (node (node (lf 1204359) (lf 35738221912093) (lf 1007715) (lf 1204359)) (node (lf 29139004465157) (lf 118211393151111) (lf 3326211) (lf 29139004465157)) (node (lf 121508719763613) (lf 9002984002601856041108) (lf 3391829) (lf 121508719763613)) (node (lf 8707709976289488437388) (lf 1826911) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 9666409158693288476679) (lf 139101174472861) (lf 2056371) (lf 9666409158693288476679)) (node (lf 117110136348821) (lf 100344827939109294114897932) (lf 3326235) (lf 117110136348821)) (node (lf 6509830169) (lf 123709622509721) (lf 3514795) (lf 6509830169)) (node (lf 106114751783057) (lf 140202833862863) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 84122371432581) (lf 8523358271) (lf 8523833403) (lf 84122371432581)) (node (lf 13745439023113) (lf 14027448463) (lf 3326251) (lf 13745439023113)) (node (lf 106113677861009) (lf 68725987057749) (lf 3219847) (lf 106113677861009)) (node (lf 1387141674136125476) (lf 8302034753247350751392) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 1543675923) (lf 106115557171361) (lf 1139544861982818492) (lf 1543675923)) (node (lf 7969822190145161576596) (lf 1008921229322190992) (lf 3408193) (lf 7969822190145161576596)) (node (lf 162730942431240) (lf 123709890928845) (lf 116558702215196) (lf 162730942431240)) (node (lf 20804255766) (lf 1941709) (lf 20804255766) (lf 20804255766)))) (node (node (node (lf 4630814725) (lf 68723570810909) (lf 811059) (lf 4630814725)) (node (lf 83418980732527781374738436) (lf 180325276237832) (lf 3482023) (lf 83418980732527781374738436)) (node (lf 4228079639) (lf 1540282755446358038) (lf 3359063) (lf 4228079639)) (node (lf 7449485359) (lf 53332690001999) (lf 7449485359) (lf 7449485359))) (node (node (lf 13355835527) (lf 139100905906333) (lf 2072821) (lf 13355835527)) (node (lf 1677910035) (lf 14832738501) (lf 3178789) (lf 1677910035)) (node (lf 35736342732825) (lf 6376104027) (lf 3424615) (lf 35736342732825)) (node (lf 12953460909) (lf 1144037465621479630) (lf 12953460909) (lf 12953460909))) (node (node (lf 95118293082253) (lf 8523341871) (lf 17114816731) (lf 95118293082253)) (node (lf 1261025489527685128) (lf 16040845519) (lf 3391797) (lf 1261025489527685128)) (node (lf 1351717) (lf 68725987057693) (lf 3441021) (lf 1351717)) (node (lf 99517816152213) (lf 1013430876934635680) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 1220629) (lf 869299194036617376) (lf 1720444884831944766) (lf 1220629)) (node (lf 10404369013426366930962) (lf 5704933395) (lf 3522881) (lf 10404369013426366930962)) (node (lf 1532077) (lf 123709890863261) (lf 116560312827956) (lf 1532077)) (node (lf 12886417560) (lf 16980484301) (lf 12886417560) (lf 12886417560)))) (node (node (node (lf 13221601413) (lf 103916399665309) (lf 2007267) (lf 13221601413)) (node (lf 99516339626131) (lf 1794253) (lf 3490055) (lf 99516339626131)) (node (lf 10551960982613844475918) (lf 9076798002144061571270) (lf 3178845) (lf 10551960982613844475918)) (node (lf 16040452239) (lf 8523620447) (lf 16040452239) (lf 16040452239))) (node (node (lf 1677795335) (lf 4362592315) (lf 2007221) (lf 1677795335)) (node (lf 5838675991) (lf 6376005711) (lf 3424553) (lf 5838675991)) (node (lf 53330676293657) (lf 14832853147) (lf 3178861) (lf 53330676293657)) (node (lf 1466419) (lf 1585320401457348688) (lf 1466419) (lf 1466419))) (node (node (lf 1140973575) (lf 139650863194286) (lf 1711436586065690684) (lf 1140973575)) (node (lf 119309428007063) (lf 6510223377) (lf 3359031) (lf 119309428007063)) (node (lf 12148121765) (lf 105180088500219139439820828) (lf 3408255) (lf 12148121765)) (node (lf 9002857885867424759972) (lf 15906414757) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 29139004465171) (lf 5704818693) (lf 1148555360443547838) (lf 29139004465171)) (node (lf 119859250954395) (lf 14430134419) (lf 3457353) (lf 119859250954395)) (node (lf 4094042157) (lf 139103053717661) (lf 1736788) (lf 4094042157)) (node (lf 1548349) (lf 8523735087) (lf 1548349) (lf 1548349)))) (node (node (node (lf 7231862348606289805445) (lf 106115557138589) (lf 2023635) (lf 7231862348606289805445)) (node (lf 117108525703317) (lf 6241787981) (lf 3424537) (lf 117108525703317)) (node (lf 4362346525) (lf 9076798002144061472918) (lf 3375457) (lf 4362346525)) (node (lf 3288719377) (lf 123710025195735) (lf 3288719377) (lf 3288719377))) (node (node (lf 1677860873) (lf 532543) (lf 8523849851) (lf 1677860873)) (node (lf 118207768879251) (lf 7449731087) (lf 3162411) (lf 118207768879251)) (node (lf 123705863938201) (lf 53332555816989) (lf 3482023) (lf 123705863938201)) (node (lf 12550840499) (lf 1585320401323032608) (lf 12550840499) (lf 12550840499))) (node (node (lf 6493974569610265067656) (lf 1441187619047702576) (lf 1139548161054703804) (lf 6493974569610265067656)) (node (lf 119309428072601) (lf 15101206733) (lf 3506487) (lf 119309428072601)) (node (lf 162730942431240) (lf 123709890977949) (lf 123154966773776) (lf 162730942431240)) (node (lf 9002857885867424645268) (lf 24025776198) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 46731190542357) (lf 1630279) (lf 3187075) (lf 46731190542357)) (node (lf 33537050976269) (lf 1531270608053633044) (lf 3293515) (lf 33537050976269)) (node (lf 12685025453) (lf 9298167940976811344028) (lf 1835104) (lf 12685025453)) (node (lf 68723570860085) (lf 140203773255855) (lf 68723570860085) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def p2579386 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161e08f823f04c1 0x148a186c2830619 0x162e24f85898a86 0x106c0ef458d8776) (w 0x10fc23741d583aa 0x5ca2c8c24d0b1f 0x11ba128c25104a6 0x105423145938812)) (q (w 0x2140e4446388ce 0x87c0f581d888cf 0x10ec1d583168b2b 0x16662aa850e8b2f) (w 0x137c1ef840f03c9 0x145424784910a62 0xc4e14183130a26 0x126c247c55509ad))) (q (q (w 0x32c2cec1e30b37 0x1686042859f8372 0x152a2d1c3970b21 0x169e29085a58a9a) (w 0x16a620f842508e5 0x10c422583e508b9 0x4340f980f88b57 0x166424d45ad8216)) (q (w 0x11bc20581e28b5f 0x12442ac84df0b63 0x14462888515091a 0x16ce02281a30ac1) (w 0xc122dac411061d 0x16de218845d084a 0x16e6218844908b9 0xc6a2ddc2eb05f9)))) (q (q (q (w 0x15542a945bd8876 0xe6c288830e8b7f 0xc7a2e0c2eb017a 0x160a18cc319083e) (w 0x107422e431f8866 0x170e2248460883f 0x170a2e2c54d09cd 0x147a2e3c2210866)) (q (w 0x172e2a985c98aaa 0x150c26845cd877a 0x14c429f85128b9f 0x17462a685068a27) (w 0x172428745d38a42 0x149629385248a1f 0x17561de85c989da 0x14222ebc5c5099d))) (q (q (w 0x112422f45d98a86 0x17762aa84e48bb7 0x159a2efc48f09c9 0x7622b2c565014a) (w 0x9442bc45678842 0x178e26b81e08bc3 0x17962b880a50aed 0x117a2f3c3e508c5)) (q (w 0x12a22f4c41b084e 0x10c42bb44a98922 0x131428e84fe8bd7 0x7622f6c16b0526) (w 0x122426345ef8382 0x106418e44c782d6 0x17ce17983048be3 0x159404e809f0add))))) (q (q (q (q (w 0x15be0be81728acb 0x118a2fac54d099d 0x17e61bc85f787d6 0x142a2eec5dd0aa5) (w 0x155429545fb8a4e 0x17fe222846e8bfb 0xbfa300c36d0789 0x13140b542ff8822)) (q (w 0x10c41b485c2898b 0x164e2c9830e8c07 0x181609e822704e1 0x153a303c5df04c1) (w 0x15222e7c4590b9e 0x9e41814609891e 0x183612081e08c17 0x183e120860703c1))) (q (q (w 0x9842e2c5c50a95 0x12dc2a184e88c23 0x185620881c88c27 0xeea305c3730c15) (w 0x91c1314617825a 0x150c27a4619825a 0x112423944f58a46 0x15642a184da8a47)) (q (w 0x168a26dc46f03c2 0x12022a9c4950aa6 0x8ac0b945a38a82 0x18762a184b68c37) (w 0x13ea10cc2190c35 0x168e14980010b46 0x7922d3c5a708b1 0x13ca26bc49509ae)))) (q (q (q (w 0x178a279c5070a9a 0x6e40f04495892a 0x86c11781728bc7 0x8be2e5846e8437) (w 0x1b2243c489090d 0x154c2a444898382 0x154e09682628a93 0x186e26f85270a29)) (q (w 0x178a04bc0970bdd 0x22417e45ef8482 0x10fc22c461f8692 0xe5c12684da8c43) (w 0x17241304623887e 0x184422c45c98776 0x175e2eb82608c23 0x169c1dd46258392))) (q (q (w 0x189e22881728b4f 0x7922e2c5c508ad 0x124c25246298c36 0x17662ec854e894b) (w 0x142c22c840905f9 0x134c24684910a9e 0x1204000449189a2 0x142417e44818906)) (q (w 0x7242a78411091a 0xa32241c49108b2 0x342146c30109e6 0xe5c1dd448d8b1a) (w 0x214102848289a3 0x11fc29b83e289e7 0x12da284c29309f2 0x124c25e44b78b12)))))) (q (q (q (q (q (w 0x138624984e0897b 0x1162249c49309a9 0x12440e444d58a92 0x814042840b0923) (w 0x130c0b544f389e6 0x142e20781e08987 0x5ca27dc4fb0525 0x102422c45498422)) (q (w 0x122c283854b05f6 0x133c2a6849c8a9f 0x72e04281ca8b13 0x1636059824d0b41) (w 0x128427bc53f09ed 0x122c28383008b43 0x3442c583be8a0f 0x18b605981e68c57))) (q (q (w 0x33a317c40b08dd 0x1272318c1e70b36 0xd1417d46338ba2 0x11fc23e80008c6b) (w 0x11fe126862c88fb 0x128425cc53f0971 0x18e609883ba8c6f 0x33a314c6290621)) (q (w 0x150c24f463b816a 0x18f611f81e6893f 0x79231fc44908e9 0x91c13046418372) (w 0x15f61c8857c8c87 0x191621f82410c21 0x342323c0b3019d 0x181c2f146498102)))) (q (q (q (w 0x192e20584588c0f 0x122c267854b0392 0x133e10286068917 0x12ca2a5c5a1019d) (w 0xddc18245a18aaa 0x170612685c08c0f 0x18a2326c23f0bc5 0x224248464f817a)) (q (w 0x175c0e34491841e 0x83c09085a68baf 0x194e179831a8ca3 0xc420f9c1f30465) (w 0x15220f4c1e90c36 0x5640ed4233843a 0x98c2ef81e68a93 0x195617983068c37))) (q (q (w 0x120a248c3530921 0x18c2241c20f06a6 0x69c11946578166 0x94232cc26f04d6) (w 0x196e1358271035a 0x117c213817d03ad 0xd4c17e41818302 0x9c40be81d48cbb)) (q (w 0x84c111817282fb 0xfd41fb85ec8427 0x19860d4826e8cbf 0x103c293853307bd) (w 0x7a618881e90a2a 0xf3228ac53f0a61 0xe8c1e6453185b2 0xd7c1e4453385b2))))) (q (q (q (q (w 0x1684295453f873e 0xf561ea83068a57 0x194a2d0c09d03a9 0x4c0ea46538646) (w 0xf9422f40118022 0x15be0c8856e8cc7 0x1bc04e865d0ad5 0x77c0df856e8ccb)) (q (w 0xc1a0efc27103b2 0x10a40eb4667814a 0xbcc3334669882e 0x64c23a46678872) (w 0x121e24380008327 0x6a413781950809 0x19b61d283188cd7 0x1522337c0410521))) (q (q (w 0x17742384549886e 0x13be27884ee8ce3 0xc12297c5430a5d 0x8540b9454386d2) (w 0x541834215844a 0x12b627884ac802b 0x11ec23b83fd0c4d 0x8740d7827089e3)) (q (w 0x19d621183d88ce7 0x77c135467788ba 0x107423d41df8442 0xc94333447988f2) (w 0x165604e859488f7 0x19da31ec0bd0c79 0x8ac0c04667885e 0x120e04484828303)))) (q (q (q (w 0x2328c34f0ca1 0x125c0134001890a 0x121625f816a804f 0xa4a0b5c4c102d5) (w 0x13f4149449789f2 0x130627f8292897f 0xa9a149c5010525 0x155425542a78a06)) (q (w 0xa9e2a682a68957 0x9a251c5270945 0x151424240278a4e 0x125e2a28496890b) (w 0x12c20b5c54702d5 0x14f425f44b18a82 0x13e628e851a897f 0x1302000c51d0001))) (q (q (w 0x138c25344c18a3a 0x6062198180894f 0x138e11f80bd03c5 0x13f62ad84e103c5) (w 0xe9c27fc2d90789 0x9be129826e8a03 0x140e17782ed0b45 0x146e06886330601)) (q (w 0x72228ec34900fe 0xbfe2fa85d105fe 0x5ca293c44908ed 0x12020d3c1ad034e) (w 0xe2c2ff453d815e 0x1516212831c8a83 0xeea2a3c07b01a1 0x172c1dd454d871a))))))) (q (q (q (q (q (q (w 0x155619d838b0a82 0x149a2e5c38b0775 0x3c18045ff8876 0x18ce19d854c801f) (w 0x1d603a80ad0195 0x78a33bc3a90535 0x174424782fd0822 0x2cc065849d0936)) (q (w 0x172e19f85ca8cf3 0x14f201ac0350c75 0x10c067453d816a 0x156c25681128c77) (w 0x13842df85b08cf7 0xefa2d8c5290a3e 0x110c22c467d868e 0x62c0c7846c8887))) (q (q (w 0x6260c481a48cff 0x116a340c40f07bd 0x7f4221417782ee 0x9601283de8d07) (w 0x1a1601c808301a1 0xaee15d82bd07b5 0x10cc0ee842708c1 0xef415c846a8d0f)) (q (w 0x7400446898726 0x1a2e02180d0803b 0x1a360fe823904c1 0x5da347c00d02c5) (w 0x101c344417782f2 0x1a4612182628d13 0x1a4e18382af0701 0x10cc11583ed0bb5)))) (q (q (q (w 0x162e2c580ce8457 0x1a560ce81a10989 0x13d61de84f50521 0x1a5e131861302c9) (w 0x98234cc4ef04c1 0x11c234dc49f09d2 0x19c4131469d8b7e 0xde41b2829a8ce3)) (q (w 0x1a8622684648d3f 0x58a278c25109e1 0x16fc237452b8a56 0x1a9602c80628d47) (w 0x2cc067859b08fd 0x1a9e226845e8b37 0xd403a86850901 0x1aae27085348d53))) (q (q (w 0x18461a7820b0c21 0x13022e2c5c504c1 0x13ea356c3930716 0x972357c3930716) (w 0x147a309c1650c26 0x8fc32b469d8d3a 0x59431b80ce8caf 0x6bc0d481728c6f)) (q (w 0x8ae11582508d63 0xc82359c42703b5 0x78a35ac0ab04fe 0x59235bc4e5091e) (w 0x174c17e44b7896e 0x10fc23545d38776 0x1aee028810c8d73 0x16e235ec3fd08e9))))) (q (q (q (q (w 0xef22dcc3eb06e6 0xad41ed42bb8576 0xfe215ac2bb0572 0xe541de42bb8a76) (w 0xfe61d4831687b7 0xa2229dc20508ad 0xa5c1bf46bf8596 0x5c412b437f870a)) (q (w 0x8740be425584aa 0x10cc0ef417d84a2 0x95e016828883bf 0xc3a1c2c2df0535) (w 0x176a187c3bb0a1e 0xff410a82690806 0x10fc32844038c7e 0x10dc2ca450f872e))) (q (q (w 0x18fe1f285da8b2b 0x1946339825104d5 0x1b06073802b01d9 0x1b0e2d38409061d) (w 0xc721ebc3d70611 0x8ac20146c585e6 0x89c1bb85c28457 0x8be11783ba8807)) (q (w 0x17ca2e1c51307bd 0xbc418746c78646 0x992178c33d0712 0xbf20bbc20902ee) (w 0xc42199c32f0666 0x6e40e44389816e 0xc0c00d83048d93 0x1476098851c8037)))) (q (q (q (w 0x72365c14b0791 0x760ea81d90382 0x11e2366c07d0195 0x48418746cf87fa) (w 0xc12368c0bd0722 0xb941e546d3886a 0x15602a85ac8dab 0x16b61f2842f08b9)) (q (w 0xe9c23c46d78892 0x118a36dc3fb0db3 0x118236ec3e5044e 0x117a36fc42f044e) (w 0xfc42178449044a 0x1b8e21885428dc3 0xc72372c2db0799 0xeea164c31b0592))) (q (q (w 0x4dc11f80b30b62 0x17de1b685f68b63 0xc1e18282af060d 0x982349c6930609) (w 0x1b9e10286b78d6e 0x98a374c1270775 0x5141e546eb8346 0xc5c018831a8ddb)) (q (w 0x1bbe14383188063 0x1b722a9c23f0aa5 0x138430646f186ee 0x10c404f86068c1b) (w 0xc2303c2f3064a 0x982379c41d084a 0xbdc03646f5824a 0x1bde05f80930382)))))) (q (q (q (q (q (w 0x1a9a37cc3a50789 0x64420246a787ca 0x1bbe06086ee8323 0x100a331c42f0cc5) (w 0xb1423c44038862 0x109422e46fb8586 0x10c415482ad0606 0xab617a80308553)) (q (w 0x198a2e6c5cd08e1 0x14403246fd8892 0x8b42f342e385c6 0x1c0609a82608dff) (w 0x17ca381c289062d 0xc6a2f9c0a5064a 0x814130431b85ea 0x5cc10d86a08e0b))) (q (q (w 0x1e404584868437 0x153e1a3854e8117 0x11740c281f102e5 0x46c366418588c2) (w 0x10ec17a83f883e3 0x71c0bd845a85eb 0x5ee2d285f5041a 0x4b41758347061d)) (q (w 0x1a6c065430f8722 0x1a6e08f826087f3 0x17ca2edc3eb0bb5 0xf72350c43306d2) (w 0x76a28ac4dd0a2a 0x10c32b46cd8856 0x16ee1a385ba8e0f 0x1982384c2d7077d)))) (q (q (q (w 0x1944339823304a2 0x198616183ce8ca3 0xf32385c29f06b1 0x150a386c14905ca) (w 0x150e17984310646 0x17ca2fcc2270bf1 0xaac15445f38872 0x1a9e21786a68553)) (q (w 0x18422d5c3610b55 0xb641c24611826a 0x8ae219822a8e1f 0x1c4619d83450525) (w 0xf5a37fc3710dfd 0x11842318687084a 0xf5e053822d06ee 0xa0c06685af0711))) (q (q (w 0x11642ec865c8b5f 0xf722ecc40b0822 0xc9c386450b8a16 0xa0c188465d874a) (w 0x11f424c808c8623 0x5560ba8154811b 0x1a1e05f809301cd 0x1c4e194814b01d9)) (q (w 0x15722bec3970af9 0xf222aec1210256 0x82422c46618cc2 0xac01683188e2b) (w 0x6ee0dd84668057 0x1c5e1de829f0775 0x1bd238cc2d30bd9 0xc942bd46f5848e))))) (q (q (q (q (w 0x26c004471b8ac6 0x4b431240918122 0x1c7612383970c5e 0x1c2c25fc4bf0a31) (w 0x45401184868a33 0x21c07e80770226 0x44c01181148e3f 0x1e404580ef0047)) (q (w 0x129c28b871f0e16 0x1c5c15c8293092e 0x139425583bb077a 0x1c7413084ed0a4a) (w 0x163c2a0846f088e 0xe5c1238471025a 0x22e045829280f3 0x91c03c86990ab5))) (q (q (w 0x8dc34a4079825a 0x9b2089c26104ca 0x112c1be42b98282 0xf3a223c45f08c6) (w 0x39222fc14b064e 0xd5a34cc0c10056 0xc621abc4970a2e 0x13402f44978512)) (q (w 0x8c202fc047034e 0x2320b8c16d02e2 0x9d42d1406780ce 0x69e1a38616811b) (w 0x8c60dc80b703c5 0x3320f4c0bd03d1 0x128c0f84517810a 0x10c4179801a83e3)))) (q (q (q (w 0x80426345a386d2 0x13bc2a9470b83f2 0x17f434081e08e3b 0x95c072468189c2) (w 0x81403c4257863a 0xbfe04282fe8e3f 0x13f2390c09f01cd 0x1c8e28884fd8b6a)) (q (w 0x56a017c02f0511 0x6f40f040198032 0x1c9e24285368e4b 0x7b2394c69504c9) (w 0x4dc38241ed838a 0x18e61a786388e0b 0xf22395c345077d 0xb94202432b8656))) (q (q (w 0x101e20383dc8e5b 0xe4405e85b509c5 0x4f439044e38b32 0x1c8609c86ea8b6b) (w 0x1cbe232843d08d5 0x1cc60b1815502c9 0xcae0a283710655 0x1b7a399c22104e1)) (q (w 0x2c34746df8892 0x7ac0a587328017 0x54410081cc8d1f 0xd441a084fa8e67) (w 0x8e412184c28e6b 0x7560f581d48473 0x942121c23d0989 0x104c2b344c3843a)))))))) (q (q (q (q (q (q (q (w 0x7e025801e8acf 0x1cde0fc82010989 0x158a046c2770119 0xc4203fc56b00fe) (w 0xb8414d43118a26 0x4e438442e185b6 0xe262e183888a27 0x1682187c0bd061d)) (q (w 0xfc40b945a1845a 0xd7c1b7829a87e3 0x148c0ca818486bf 0xe841d3829a830b) (w 0x185e1c886168b87 0xf3a384c72707c5 0x84c138472785be 0x17042c24213827a))) (q (q (w 0xd741b6829a8b83 0x90e11b82428e73 0x942337c2d70cdd 0x6e432746e18dc2) (w 0x16641c8830c8c9f 0xb3c293430d8a0a 0x77a293c44908ea 0x1b422ccc13d013a)) (q (w 0x16642b5834905d6 0x1b4635386b08b33 0x193e14182eb0c9d 0x1ac434785990afd) (w 0x193c2b881eb0d4e 0x193c2b845998ac6 0x1fa2ccc5990442 0x15fa195c2f90656)))) (q (q (q (w 0xe1c185832b0722 0x193e2c481cc8657 0x2dc2d7832b0625 0x166402180c505d6) (w 0x177431743138ae6 0x90430782610657 0x112c1b284648b33 0xfc622683f086cb)) (q (w 0xde61f7837908b9 0xfbe23083f108c5 0x71a0c1c18307b1 0xcac31241c782a2) (w 0x17d431781c88657 0x97c27284e70b7e 0x11400441c9848e 0x113619185a287e3))) (q (q (w 0xde21ebc43707ad 0xd4c2ec4379885e 0x10cc11680968b47 0x17e0a3805e812f) (w 0x7a6141823f03d1 0x14122d7c1250ac5 0xf7a282c50d0d02 0xbac0f4450d8d56)) (q (w 0x135c24d43138626 0x176604880e689af 0x18a2195c32b04c1 0xe2605b8389081e) (w 0x392033c03d00cd 0xb6c1e545dd808e 0xd841b9829a85b7 0x18be123832a86e7))))) (q (q (q (q (w 0x1a060fd82070989 0xa6a0a1c1430da9 0x8ec34a427984f2 0xeb2353c26504c2) (w 0x23a1d6c295052e 0x149a047c47d0932 0xb0c20244998dc2 0x16262c486c88a4f)) (q (w 0x7c426f40cb8196 0x138a0f8c0bd0462 0xfc2b04231891e 0xfb40bf8404807f) (w 0x138e12681f082ff 0xa3a327c64f01a1 0x1034286454b8a96 0x1044286c62903ca))) (q (q (w 0xb3c20243898712 0xf6400c83088c53 0xc2610a83ee8033 0xe22129c2530db1) (w 0x198205bc283016e 0x94a1c4c3290296 0x1ac054425387fe 0xfbe03780cc80d7)) (q (w 0xffe16a82d30525 0x44a355c4c10d29 0xd341df41138d02 0x674131468185aa) (w 0x44e089823d033b 0x2f428884fd0b25 0x147c30b423d849a 0x9140ce44fd8462)))) (q (q (q (w 0x9160d58172833b 0xd6211ec39b0479 0xe42a3439b897e 0x144601c8648897f) (w 0x81e10381a104c9 0x121a127c24f08e1 0x622a3c08100e6 0x9cc33340198306)) (q (w 0x164e101869a8307 0x17b230bc11b019d 0xcdc1bd46678476 0x42415583c306f7) (w 0xc5a1e1c065021a 0x1bd234dc2f30646 0x14ec102855109de 0x1b5613c83028a77))) (q (q (w 0x1ac230ac61505f9 0x23a0fac26903ea 0x120427d87350686 0x112c1ae85ac8687) (w 0xfb411284628db3 0xfb61658404844b 0xa6a291c43b0a45 0xdb4193814b0a66)) (q (w 0xe1422f435d86ba 0xc9c1e4839f0cc2 0x1b921aec35d0296 0x104c20f436d8746) (w 0x107e20e8544870b 0x107c1c285f108b9 0x71e10681c68a8b 0x17c621c80a70d8d)))))) (q (q (q (q (q (w 0x1e2351c6a309c9 0xc9c1e646c78406 0x1b9616082888dc3 0x1b821dbc395076d) (w 0xe9432946e1874a 0xe7c1ad83c88ca7 0x17c61b585f08deb 0x145a373c1b90dcd)) (q (w 0x15bc13845178086 0x8f42c2456f84d6 0xb541a583be8e77 0x175e10285d68e7b) (w 0xc62286c2830a19 0x58a165c2cb059e 0xd9c393473f8086 0x43419b80f88e4f))) (q (q (w 0x42c0f9810c81f3 0x4bc03e86248217 0x6e430741f38372 0x4a4375460f8416) (w 0x17b434a86908dd7 0xb5416986918982 0x1a0c0bb83bf0c66 0x12942d284ed0a52)) (q (w 0x1d061a3849d0946 0x110422a871507c5 0xd1c16a82d309f6 0x98a1f1c5a50a72) (w 0x14a427781770472 0x1a0c34a83e3077e 0xffa11cc3470b4a 0x8e429083bf0c66)))) (q (q (q (w 0x18ec0588001090e 0x1d0435480750d0a 0xc1203ac347026e 0xbe419c834f0aca) (w 0xa5c1b780548473 0xa5e021851c80ab 0x142a054c0030151 0x169a1f1c4e10a5e)) (q (w 0x9bc10943ff887a 0x2d426b4213827a 0xf8c2ac4035806a 0x163a137c46d0ab6) (w 0x85436843e38e46 0x70c036446d8352 0xbd415682888387 0xec01b8480855b))) (q (q (w 0xb042d48596806f 0xce427e42c5858a 0x9601281e485eb 0xae2243c43b0931) (w 0xeac29142b98366 0x9d431a43fb87f6 0x135e21d84f08933 0x5227ec1b30e59)) (q (w 0xe342f640158146 0x14761cb86e88a17 0x11da054c0070151 0xf6a0c2c449030a) (w 0x10c40c243db85a6 0x14be38d83048a47 0x4fc002809b00a9 0x5c158827c800b))))) (q (q (q (q (w 0x121429b83e0802f 0x124404485a280ab 0xac6189857a84fb 0x28c00443e18aee) (w 0xa842f64095812a 0x994130845b0316 0xdb20c5c1770d06 0x10ec32942a1829a)) (q (w 0xef419e871886db 0xc7222dc7170776 0x10bc0c242898512 0x5e422b418586e2) (w 0xa6a104c20904be 0x17a12fc35b06ce 0xdc40a1405f82de 0x12160a586e086cf))) (q (q (w 0x9f2162c3ab0589 0xa7c28c427d841e 0x95e1648256853f 0x1b2200cc4350031) (w 0xcbc22c44918112 0xb5439544418882 0xf9433a86628a33 0xe940184537885e)) (q (w 0x20c06645398876 0xe8c27f40398072 0x33635186428107 0x13fe1e482ab0799) (w 0x1a5a2acc1b90c49 0x4c36645658346 0x5621c80a5002a 0x1aca2c7c41103c1)))) (q (q (q (w 0xbbc0464597882a 0xbb618082fd05da 0x1232177c1eb0ca1 0x6f435b448d8086) (w 0x6c412241fd83fa 0x4b41cb822e848b 0x169e21f85a3848e 0x103c208831107bd)) (q (w 0x90438043118a1a 0x10fc1a385a28b53 0xef616983bc8c67 0x11922eec09b0bb9) (w 0x1ad41ef441b8836 0x1044174840d03ca 0xee01d82908c6b 0x14c2017c2cd005d))) (q (q (w 0xbbc2b84291874e 0xbbe1f383d8859b 0x179a119c2330ae1 0x190e110853186d2) (w 0x1bd2110c2210ae1 0x2ec04746518646 0x189435b800d0172 0x23e11f81b90bae)) (q (w 0x1b221d5c3ab0ced 0xea418d45d783fe 0x7432a431b8876 0x3e408446258872) (w 0x14e0b780530446 0x6ea07cc43f0a75 0x1cdc353416f83f2 0x175430c41bb833a))))))) (q (q (q (q (q (q (w 0x494317453b872e 0x17561cb848c824b 0x1a0c28c81770d21 0xc4c2dd858282ef) (w 0x4261bd81088b77 0xdee0e0809903b9 0x177607285dd07e1 0x23a0fec23703f9)) (q (w 0x15c2047c205025a 0x48411742378c4a 0x1962117c397049a 0x14ea261c65b0986) (w 0x1a5430d453b825a 0x65e0cb80608c33 0x7ca30dc69d0775 0x1cc01b41f38406))) (q (q (w 0x8fc3734625819e 0x33a317c1370166 0x4fc1c14653806e 0xa6414a83c5079a) (w 0xf162c480c88707 0x195210fc21f0ae1 0x22c17643cd84f6 0x27c1ba86d28117)) (q (w 0x62e220818a8b13 0x15c2220c5f10ae1 0xb7c30040a7814e 0xff40c884748be3) (w 0xde01b86488323 0x15c21c7c38f0779 0xea4156409d813a 0x7042b842ad8532)))) (q (q (q (w 0x18062e884988383 0x15c2324c4150ce9 0xb1424241eb83d6 0x8a61148570858b) (w 0x15c20ebc1d70ae1 0x7642b841db83b6 0x846108857083b3 0x15c210ec21d0ae1)) (q (w 0x7742b840a5814a 0x10de21b857083bb 0x15c2049c0930ae1 0x2842b840998132) (w 0x74e0e985708143 0x15c2219c4330ae1 0x73c2b844398872 0x6fe0df8570839f))) (q (q (w 0x15c210bc2170ae1 0x5642b8415782ae 0x56e0e2815a82b3 0x15c20e8c1d10ae1) (w 0xc7c2b8422d845a 0x19563398570863f 0x15c2008c0110ae1 0x6042b8447b88f6)) (q (w 0x86610c85708303 0x15c232dc6650ae1 0x19642b845498a92 0x199633485708cb3) (w 0x15c20efc1df0ae1 0x5f42b845c78b8e 0x8ae115857082fb 0x15c200ec01d0ae1))))) (q (q (q (q (w 0x1a842b846698dee 0x122624485708ce7 0x15c22f9c5f30ae1 0x1a1c2b846758dfe) (w 0xf5e1eb85708cef 0x15c20b8c1c502e1 0x16542b846858d1e 0x159e2b385708b2b)) (q (w 0x15c22d0c5a10ae1 0x71400c4097812e 0x1ae0e2806a8033 0x42a0eac1d50ae1) (w 0x714054410b838a 0x7162cb85708153 0x15c200ac0150ae1 0x190c2b8437b86f6))) (q (q (w 0x130e26185708b2f 0x17822b8c3270559 0x15ea2bac575047a 0x8842f345c18b82) (w 0x92412584c48bc3 0x26c00f44c58002 0x26e0a881cc803f 0x73622881bf0859)) (q (w 0x85e0df821703b9 0x1b5207bc33701ed 0xcde19182f3086a 0xa6a216c52b07bd) (w 0x7ca228c3350556 0x182422c41f3847e 0x18260a382cc8a57 0x10ec22783a908e5)))) (q (q (q (w 0x113e18985828753 0x104e209842103b5 0x1342261c1eb0985 0x174430a44d18242) (w 0x43c2f146158bea 0x2ee05d81e4821f 0x43e0dc810f03c9 0xe9424282ab0d95)) (q (w 0x14cc39c83ce890b 0x1a1e0d482688c87 0x1302347c25102e6 0xefc1dd82d5071a) (w 0x161c2ef864c8d23 0x9be120826e8bbf 0x199a326c6910d29 0x4d4380819d040e))) (q (q (w 0x8b404e81d88ccf 0x15be0df856e8d3b 0x76226ac43f09a9 0xd3c24546a18382) (w 0xe741ab448b841e 0x55c0ee43578732 0x7dc233822c8733 0xe76235872f0816)) (q (w 0x119e02280c101c5 0x422203c4070cfd 0x4261bf8017055e 0x62e15b82050315) (w 0x2cc08c81f70195 0x1bc1b486610bce 0xdfe08c80ca856f 0xdfc235c07d0ad5)))))) (q (q (q (q (q (w 0x109423080b303ee 0x19840a282b7060a 0x180a15bc3690862 0x9342c28253042a) (w 0x514059846b0b3e 0x1bec1e542158232 0x7c42c28235074e 0xda42bd856b09c6)) (q (w 0x7c610a82b70646 0x7c4201873b0af5 0xe242b182b70646 0xd741f041f186d2) (w 0xf8210ac1f10ac6 0xdc416d425383e2 0x46c091856b0ac2 0x8542bb858d0232))) (q (q (w 0xe8c243858503e2 0xc4c2bb41f184a6 0x112c13c8018842b 0x179c2d68423084a) (w 0x15ec39c821507ca 0xe7c14d401983e2 0x15842fc8367042b 0x163408d81230ad6)) (q (w 0xd742b1857703e2 0x9442ff42538032 0x94c2c242b7874a 0x7c439c8225056e) (w 0x1afc2a242538032 0x1ac15483eb080a 0x89c0d4829b0152 0x14c418486d90dc6)))) (q (q (q (w 0x10c422682f30646 0xd740f8873904a6 0x2942ba40198032 0x1a140ef826b0302) (w 0xd740a582b103d6 0x165a0c0c0190442 0x19e20f8c5770032 0x161403f811b049a)) (q (w 0x19d2129c5630ad6 0x642f042a98032 0x121c19c82528033 0x7c415480190e72) (w 0xac40f840198302 0x9342cf40198032 0x6ea0c0c1270166 0x142a0ddc5110002))) (q (q (w 0x15920f8c45b07b6 0x2d423e42538082 0x42408640af815e 0xa5414c837c816b) (w 0xa5633d846e8213 0x87c10880f70cd1 0x17cc21c801d0012 0x7605281eb08f6)) (q (w 0xcd42b382210701 0x52c016802b0d8a 0x30436080e90b6a 0xabc19280a503d6) (w 0x7207bc5f308f6 0x15ec23d80f704f6 0x2840ac81d4803b 0xe940be84768533))))) (q (q (q (q (w 0x78c0db854882fb 0x10fc12683530a56 0x87c0fb85850ad6 0x714209817d0022) (w 0x160c05585770026 0x77c19380e701da 0x7ac050857f0296 0x22008c01d0af6)) (q (w 0x7ac0a583270cee 0x28621b81d88027 0x15fa073c0930382 0x462bd80110026) (w 0x762009c1c508e9 0x19aa076c4170852 0x8cc38783cf0566 0x6a60d4827082fb))) (q (q (w 0x123c0f084110cb5 0x59c25a84b30ba2 0x6fc21b81d7029e 0x195413881730336) (w 0x15dc2c2824d0352 0xe8c14d817d0066 0x3ac015839f074a 0xc9c2c186c10182)) (q (w 0x15fc0f5814b06ba 0x462bd801d0022 0x7620c842b03b1 0x752075c13d0599) (w 0x8da0b3c09d043e 0x7ac052832501ee 0x5f61a4822e81ef 0x198c302843d0ad6)))) (q (q (q (w 0x3dc2bb81eb08da 0x6a62bd80110b0a 0x4f40b3856f0b29 0x5f42bb416783d6) (w 0x59c2b5843f01ee 0x24e04986a082cf 0x15ec0d481670b05 0x13520b3c5850022)) (q (w 0x160c10f856b069e 0x59c2c281f70442 0x30400441678022 0x87426b417d817e) (w 0xe1c1a783fe8353 0x9440d486bd0242 0x87411985830ad6 0x440fb8221043e))) (q (q (w 0x6a62bd81670876 0x1a3a073c1eb01cd 0xc5421b8157039a 0x7ac21d81d501da) (w 0x135a076c2cd01b2 0x3640ea80ed02ae 0x6a40b3857b059a 0xd1c2e3858281b3)) (q (w 0x8ac2c140ed8672 0x196a0e2c43b03d6 0x220e6c5210ba2 0xee2073c29901ce) (w 0xc741c382e9039a 0x189c0fa41cd8632 0x73c0ab82510d0e 0x30418d80f503d6))))))))) (q (q (q (q (q (q (q (q (w 0x364073800701d6 0x3ae2bd81670352 0xa34139843705dd 0x9fc143829b0082) (w 0x1bc06082d7039a 0x10ec0f580eb0cca 0x18242b08119038a 0x36407380c10636)) (q (w 0x6a407b857701da 0x15ec0b382cd0022 0xb400e831c8023 0x39c060801101d2) (w 0x59c21d81a901b2 0x14a2008c1eb0af6 0x7616b83b90e3a 0x16cc2b083870272))) (q (q (w 0x72015c0450056 0x7608c85730346 0x15aa016c20b0b91 0x7401685610276) (w 0x762b9823f0232 0xac0728319070e 0x1862022c5730182 0xbec04680b903fa)) (q (w 0xe541c685050982 0xa6c14e801d047e 0x160c022827f050e 0x8421282e90cc6) (w 0xac07281190636 0x158200ec0c10ae6 0x15ac277813b0e42 0x4640d3802d0a52)))) (q (q (q (w 0x160c18f863e808b 0x11611f8044811b 0x23400e85bd070e 0x442b9802b01ca) (w 0x16f200ec57b0182 0x10e417983070756 0x12cc20784948057 0x10411f8161085a)) (q (w 0x7742b0814f0346 0x1064215827f0292 0xe9429c866d0d32 0x23206cc0c10ae6) (w 0x3642bf801d068e 0x304008802b0aee 0xb8c2b0401d8af6 0x154c390819b0b66))) (q (q (w 0xb4294856b09de 0x2341a38045034e 0xe1c2b9812d047e 0x19c2e9402b8756) (w 0xb431a81e702c6 0x10ec01080c5047e 0x12f42708347025a 0x69c28f85fd0a52)) (q (w 0x2c007402d8ae6 0x1a540f380b90002 0x1a0c016823f0aa6 0x138425e85d10b4a) (w 0x69c294852109de 0x3e0108573068e 0x169429284e502ed 0xd1c26c84df091e))))) (q (q (q (q (w 0xf4006815e805b 0x18740f380b90902 0x5dc27d869509d2 0xb411f85190d22) (w 0x842e882ed025a 0x361a385a50d06 0x1a54260858f0931 0x3429484ef0aa6)) (q (w 0xd1c2e885a50d06 0x36096802d047e 0x1484346864d0aa5 0xe541c6800d09ce) (w 0x2341a3812d001e 0xc942bb802b0ae6 0x15ec00e83270afe 0x109c0ec400d8022))) (q (q (w 0x7ac050400f882a 0x5cc0c98268803b 0x3c2b3815704a2 0x740df81d503d6) (w 0x7605e83e2801f 0x3e008800f0e75 0x42010c73b0021 0x8f42c0402b847a)) (q (w 0x130c010402d8022 0xb342bc40218296 0xf6008814b047a 0xca400a86c10091) (w 0x560a581eb0e26 0x52c01e82cd0b81 0x8400a80110616 0xeb437d82e6802b)))) (q (q (q (w 0xf4c20980128043 0xff43678021080a 0xc2c11982510c12 0x54007821d0022) (w 0x3c10886b103d6 0xd3c05e86c28027 0x15a408e855e8043 0x742c2403d8aba)) (q (w 0x196401682350afa 0x160c008830b03d6 0x4c00a800f0442 0x842b6401d828e) (w 0x44185857d0056 0x8842c1821f03ee 0x7401e8013005a 0x3e007821f002a))) (q (q (w 0xac0a582cd0b09 0x562f2800e8027 0x3c037830d0b75 0x15fc008801505d6) (w 0x43c080400f8026 0xb1c02d40118952 0x5b40d6805f00ca 0x117a009c047028e)) (q (w 0x4200ac36f05be 0x1b2426684d3091e 0x761b0829a8023 0x99411d81a1098d) (w 0x860ce870b04c2 0xb12015c1af030d 0x4bc2b1402d864e 0x10e41bd403d8ad6)))))) (q (q (q (q (q (w 0x1261618450808b 0x7a02fc43b0559 0x10cc34e401f808e 0x236193848480cf) (w 0x4a050c43b0ae1 0x10e411c40138006 0x3660c784068183 0x1422073c13b0bb9)) (q (w 0xcf42a640e982f2 0x3b621c81dc81d7 0x85207ac3970b61 0x2dc2b140f78746) (w 0x19401480608203 0x43e07881c28053 0x11ea08ec23f0ab1 0x6c035414784f6))) (q (q (w 0x1bbc1b9838480d7 0x149a018c2f30062 0xc41d7815f859e 0x4a018c3e508da) (w 0x90c3924013809a 0xfb2026c1a10d2a 0x18a419041678582 0x864155819082ef)) (q (w 0x11241f585db08ba 0xb0c19041798866 0x5de0b38176830f 0x10040bf81b50809) (w 0x63e16c838282ff 0x10ec1d285390e05 0xb4050829a8323 0xe841e5402d811a)))) (q (q (q (w 0x1c9c14d408d86b6 0x64e19185330ca2 0x14cc29f80150535 0x1afc18b40158296) (w 0x11dc23c84250de6 0x1bc05a41a18876 0x5c2a7830103ee 0x2d61a385d104e6)) (q (w 0x170a0d3c2d3076d 0x616224818506f2 0x63c09f84ff0535 0x2861d283270142) (w 0xfec0bc83a90535 0x22e1c6808a82f3 0xe620c7c13b0d75 0x7c20d4c4370452))) (q (q (w 0x12bc39841ad8e7a 0x2e00580af018e 0x116422b83510e11 0x31e037810a815f) (w 0x6be1f4804f0055 0x110a0dac1b9038d 0xff410c41bf83fe 0x5e621d86fd02f2)) (q (w 0x148a027c04f0785 0x10ec2dc83fb003a 0x28c21a83cc803b 0x70e05986168147) (w 0xc1a0e2c13b05c5 0x10e41798325014a 0x7360218646838f 0x45c08a806901dd))))) (q (q (q (q (w 0xecc010871080d3 0x8414940ef8726 0x861c582d5076a 0x45e32f824f0bd9) (w 0x1a20e7c6d70b09 0x19c42ad818d095a 0xe5c0b483f7022e 0xb4c1fa85cc80d3)) (q (w 0x109c20d41178726 0x156c34482b482d3 0xeaa0c6c5290a6a 0x75621d85230b72) (w 0x15ac0ea86c70b09 0x76631283f883af 0x76405680370a79 0x127c29283db09f6))) (q (q (w 0x81438284e909da 0x10d42974037826e 0x81408e41d9813e 0x17b42538068823b) (w 0x8040fc81170e22 0xd1419d8079048e 0xd3c317808e80d3 0x1a5429d408f868e)) (q (w 0xe6c1ac82d309f2 0xa7c15184f483bf 0x12940dd41df83be 0x2c405681bb89de) (w 0xcc42a082950ab6 0x7e408b81df088a 0x10c09b8079048e 0xe1c0ea8585015b)))) (q (q (q (w 0x23c2c182f90672 0xce421d852283bf 0x2b20f1c08f0b06 0x77c0f18585072e) (w 0x199a056c2f9011e 0x7542768585031a 0x10c06884a3094a 0xcfc101807d026e)) (q (w 0x160c19c80ad069a 0x3bc1ce40ad811e 0x5bc39985850cbe 0x16fc27686d707ca) (w 0x126c251842f0bea 0x4dc19c868b093a 0x15ac04283450676 0x15dc04785830692))) (q (q (w 0x181c0eb40ad815a 0x23c19c85770b06 0x73a056c0ad0ac6 0x160c19c812d00d2) (w 0x1a60568349011e 0x64a047c2050391 0x2b62a18531020a 0x3e406682a506ad)) (q (w 0x8142b185af048e 0x3ec0568583087e 0x3be034857f0aee 0x3bc2c285010321) (w 0x15dc19182f30672 0xbfa077c0690afe 0x193c24e814f0306 0xf940fb85af01a2))))))) (q (q (q (q (q (q (w 0x158c04280430bce 0x3bc2d7858c81f3 0x10ec0c240fb8ac6 0x47608e8582820b) (w 0x15fc07d81050b09 0x2142d7811d00d2 0x3da077c56301de 0x3ee32183c905be)) (q (w 0x36c02d816d0215 0x144171802900c2 0x6c4063808e80b7 0x1762030c25b0336) (w 0x144030802900b6 0x332014c58304b6 0x5f401485610252 0x1416f843f048e))) (q (q (w 0xe8c1d280f70b0a 0x3ec2c18205070e 0x4fc1e48327027e 0x15fc0778005864e) (w 0x1612014c33900d2 0x80c1c383a5024a 0x16e2b5856300fa 0x17c436c80830535)) (q (w 0x15ac0f9856280c3 0x1ac182408f8052 0x5c412d817e80d7 0x5241e083eb0bee) (w 0x18407d83a301ee 0xce4234832704b6 0x1a42bf808f0052 0x11c415f8342818f)))) (q (q (q (w 0x12ac2df81150046 0x1dc04380fd09ca 0x47c123832b0b26 0x23c0628203070e) (w 0x15ac063858306aa 0xb942b040238052 0x183c08c8133078e 0x23c19383390046)) (q (w 0x31c2c180690afe 0xa6a011c0290ad6 0x1be428082df00be 0x8c2c283270053) (w 0xce4034857f011e 0x1a6106809a8047 0x8c19c86dd0ae5 0x1f40c0857e80ef))) (q (q (w 0x1de2b180770ad6 0xce403b81d50b09 0x17e41d584d6810f 0x1b7c2c2408f844a) (w 0x15dc1a4856b00ee 0x15cc2bf8339010e 0x92c2f640778046 0x151c065859f03fe)) (q (w 0x32a043c0b30526 0xa4c0438547041a 0xb4c2a540878166 0x2cc01a80870502) (w 0x158c02181270372 0x1dc2c1833d0696 0xe8c19b40358afe 0x9dc01d4077873e))))) (q (q (q (q (w 0x1ac05484968077 0xc8c21a82f3060a 0x15dc191808300ee 0x160c19c856b06a6) (w 0xd401185730032 0x67c29e863680d7 0xa3c14087350bda 0x13dc03485d70076)) (q (w 0x1a2c24e84a10bea 0x50c16885610246 0x21402183390dda 0x15dc1a883410ac6) (w 0x160c03581450326 0xd401185730032 0x175c32f86b88077 0x126c2fa85bf00d2))) (q (q (w 0xd04042868b093a 0x65c200408386a2 0x158427e81b300a2 0xb7c1f380830246) (w 0xe8c1d280f70b0a 0x642c1803b070e 0x1ac0a281930aee 0xd401185730ac6)) (q (w 0x9e40be82c8806b 0x15dc38d801b0606 0x1094225856b0692 0xf942d68227070a) (w 0xce4185842f0bce 0xd42c18573018a 0x76200dc57f0046 0xd3c2bb856b05e6)))) (q (q (q (w 0xc2c2bf801b068e 0x6e01a80c50672 0xc9c19c80770791 0x160c1a985770296) (w 0x8c2b9803506ba 0xc9c00a403b8036 0x6c01d856b002b 0x6e0118573006a)) (q (w 0xa6a011c5cf0d91 0x18aa01ac37506c6 0xee2b0803f05ae 0xfe1fd837303a9) (w 0x160c1dd83870039 0x1274252848b0a52 0xddc0ea401d8036 0xeec0c583be80a3))) (q (q (w 0x12942d284ed0a52 0x1b5a035c49d0946 0x20e2c183fb0d3e 0xdc27d81110ca5) (w 0xeec39e81a701d6 0x161201bc13700d6 0x129400e85290a3a 0x4c400d804301a2)) (q (w 0x15ac2b1807d0afe 0x161409385d4803b 0x1cf4284408780a2 0x1694294806908aa) (w 0xe4c24e84a50bea 0x10c24680d10716 0x7b41384069887e 0xe1c2c284d70446)))))) (q (q (q (q (q (w 0x123403481b30282 0x21c2c181270076 0x742bf85630036 0x842c2403b8ae6) (w 0x160c1df805105a6 0x129403584ed0a52 0x10c24680d10946 0x158c01d81370036)) (q (w 0x18c2010c01d0afe 0x14a40df81ad0496 0x127425285a502f6 0x10c0dc80b30c76) (w 0x6c3788583024e 0x162c28e403b8ae6 0xec2bf4069824e 0x14a405881ba8077))) (q (q (w 0x1a609b851d00d2 0x13bc000868d0e51 0xdc31d85290162 0x1442c1806b040a) (w 0x6c02180690b0a 0x1c7c2c14001826e 0x1cc000803a806f 0x158c00e80210102)) (q (w 0xa2c1ef40018afe 0x14a417e83bf081a 0x126c25285d10bfa 0x763458297093a) (w 0x14dc28484550b05 0xb4c0e5814f02a2 0x7dc1df84110812 0x185429482fd0666)))) (q (q (q (w 0x9d42fa85d10b4a 0x146c24e84a504e6 0x10c042868b091a 0x15dc2bf801b024e) (w 0xc5a000c5630002 0x1074212816702be 0x11b42f386630d3e 0x8a010c22707ca)) (q (w 0xf3a011c585087e 0xa84328825f05c2 0xf1201dc14d0646 0x1672028c20f00fa) (w 0x2cc1358517046a 0x1a62b181ed0372 0x127403481f70c29 0x2cc2b58517028a))) (q (q (w 0x21400c858304fa 0x2cc02840698ac6 0x64c08c81450ad6 0x15cc00c85830ac6) (w 0x1a42bb406b8002 0x42b9801b00d6 0x15da034c5630086 0x1dc030406b89e6)) (q (w 0x1912039c32306d2 0x15ac101803d0036 0x1bc011407780d2 0x10d41b583050052) (w 0x400d82f30646 0x160c0358069040a 0x1a2c30a849c8047 0x16c03040298aee))))) (q (q (q (q (w 0x4191806906d2 0xdb4055805080b7 0x16c2c180770b0a 0xf403e82030052) (w 0x1a4000801b0ad6 0x15da014c5630086 0x41b880ad01f2 0xa4011802900d2)) (q (w 0x62b180690036 0xb2c18c80490809 0x2540be81670b6e 0xc4051846d07ca) (w 0x17ac2d5860b0536 0x1c6c17984690ae6 0xc2c00080c50aee 0x8c28785828047))) (q (q (w 0x140a011c57f0ad6 0x103401283df0502 0xc0430f827704ea 0x136429684d30bf6) (w 0x2240dc86150922 0x37c0698288804b 0x56c134826d0006 0x1014200816d032a)) (q (w 0xaac20e84250c92 0x198c2238109055e 0x10bc23683e50bce 0xc10785828007) (w 0x8c17c802503ee 0x15ac000801b08d2 0x42001c57f0ae6 0x6c21a869300de)))) (q (q (q (w 0x31438d805f05e6 0xfc2c1820f0616 0x15ac2bf80010242 0x160a008c0030b0a) (w 0x940fb820f0dfa 0xc2c280110aee 0xe2bf856b0036 0x64c2bb84830ad5)) (q (w 0xb42c2843f0296 0x4001835d0b06 0x80c2ef40038ae6 0x1912001c0030ad6) (w 0x61c0bb4011823e 0x35c20e842502ce 0x179c13886630d3e 0x160c113846d07ca))) (q (q (w 0x15cc09e81b90c46 0x160a011c0010006 0x8c0dc86230042 0x23a011c5730006) (w 0x13a012c3fb0d3e 0x7141d584f10446 0x9421d813d0366 0xa607080dd064a)) (q (w 0x9d414282810115 0x1494337828f0772 0x137426f85d109ee 0x4ac16b804109b2) (w 0x6d40a984c4805b 0x14a425e849302c6 0x2ec08880b90772 0x4ac01685e30c82)))))))) (q (q (q (q (q (q (q (w 0xb60dc804105ae 0x15840d980290425 0x6c1928577005a 0xc01285830002) (w 0x5f402984f08053 0x162412b83ab017e 0x10ec09e809f05e6 0x95c17b80e68063)) (q (w 0xeac377829a807b 0xfe04880db038a 0x4c0e283ab09e1 0xfc01e817d01aa) (w 0xb42b081b30426 0xa402f80310aee 0x161421d80250b06 0x6c2b9813d0046))) (q (q (w 0x17b2009c0030002 0x102429083f70c02 0x186c10081f9022e 0x91c2d185550776) (w 0x15dc096839700f2 0x430380368047 0x161400d80230006 0x8fc26740238026)) (q (w 0x4c0018083025a 0xd92009c57f0046 0x3ea011c42f07ca 0x54009402586e2) (w 0x17ba00ac0010006 0x1614310855109c2 0xdac2c180a1040a 0x542b98005004a)))) (q (q (q (w 0x4c09f83270036 0x592000c0010006 0x2dc2bd400381b2 0x15ec0dc850c800b) (w 0x42bd80bd0002 0x4e02383f08003 0x5616b81a30a75 0x6e2bb830f089d)) (q (w 0xca439385c30e19 0xef426040258292 0xa634085cb0d5a 0x23414d402d826a) (w 0x3b2018c2910e4e 0xe5c2cc81f707aa 0x15cc1798001026a 0x16140be82c90842))) (q (q (w 0x29421b81790ad6 0x17cc1b98607001e 0x419282f3028e 0x160c00086730afe) (w 0x161417a86d6806f 0x7a201fc57b047a 0x15fc19486e305d2 0x42bd80a5007e)) (q (w 0x3c2c180370ae6 0x1cc2bf40378002 0x11e01b8562807f 0x15cc09b80430b35) (w 0x160c0bc8585008e 0xfe2c1803f0002 0xf5c2b581310b35 0x15fc02181790b0a))))) (q (q (q (q (w 0xdc2b180010032 0x40200cc03f0b06 0x6600c857b006e 0x1b409c80130ac1) (w 0x41c081864501ca 0xb2421080ed03ee 0x3042f980a5006a 0xd600082f3064a)) (q (w 0xde10581350c89 0xdc2b583d50069 0x51c052843702fa 0x6417983250182) (w 0xd62b9857b0002 0x15ac008c20b0021 0x17cc19c857f0882 0xd42bd80010032))) (q (q (w 0x53c07640358ae6 0x8f401a4037836e 0x3c2b140358ac6 0x16f201ac001006a) (w 0x71c0a383ab02fa 0x42bd871b05e6 0xe3c3558262807f 0x139428f87170d1a)) (q (w 0x8c41c8812d05e2 0x11e11f80bd0afe 0x15cc37580250ac1 0x18f2012c001001e) (w 0x8fc01284e5091e 0x3c2b980470b0a 0x161401f80010032 0x76a012c563006a)))) (q (q (q (w 0xd600081c10132 0x11042bf81370e0d 0x1cfa01fc001004a 0x123c25c81e5006e) (w 0x33c000849b0942 0x29c02180b3024e 0x15ac10f84410afe 0x15ac01f85730002)) (q (w 0x4c43834037804a 0x1cf43578638807f 0x2c29e84bb0a4a 0x4c402180d1097e) (w 0x132c0d2400b8002 0xefc014817505ae 0x14a4001873f02ca 0x12942fe85bf0972))) (q (q (w 0x4c4021849b0942 0xc00580ce8007 0xe1a781310086 0xf740b582810575) (w 0x1cfc207817507be 0x123c2fe84b903ca 0x126c250824b0492 0x2cc0e186310c6e)) (q (w 0x10c00c803f0006 0x15ec01280370262 0xcbc07485c48007 0x166434b82bd06aa) (w 0x4bc120826f0c8a 0x9a005c43f0416 0x12bc23e8057050a 0x324038807b0e62)))))) (q (q (q (q (q (w 0x137426f84b90946 0x158408c80b308fe 0x4021803b0326 0x2e021800b0ae6) (w 0xd4022826703dd 0x137425c873f029e 0xc436d823503ce 0x30c3728001018a)) (q (w 0x14e40c8869b0156 0x161421d83a506da 0x31400c84370016 0xc8c01b82f3004a) (w 0x42bd80030afe 0xc42001c025016e 0x1612005c0bd0506 0xc2c185770c66))) (q (q (w 0x4d401681128033 0x8b42f481dc804b 0x41f28437013a 0x102c3068528804f) (w 0xc62d184d10053 0x130429082750a0d 0x15541a48113004a 0xc201ac241026a)) (q (w 0x15dc013856b0692 0x38403140278006 0x16420e82dd007a 0x86c232829b0356) (w 0xeea01bc13b031e 0xdc19c85a30052 0x4b41cb80150ac2 0x55c1f284370046)))) (q (q (q (w 0x5640be81d103a6 0x560008585004e 0x3fc13a82d5054d 0x7ec26080550a42) (w 0x81c012819d006a 0x15541a485a90226 0x132011c241026a 0x18742928161005a)) (q (w 0x139427484ed091e 0x15ac09a81170046 0x904013814f002a 0x6422985770b0a) (w 0x12dc28940158006 0x7a00cc0410346 0x78400484d9016a 0x77400681b70382))) (q (q (w 0xc2bb83b1086e 0x7e000813b013a 0x123c2d2864b03c1 0x7dc13084e509ce) (w 0xd1c096823f003e 0x40bc80030aee 0x13942058494803f 0x82c11f85870c22)) (q (w 0x9600f80238ad6 0xb8c14d82dd0d49 0x3cc122817301c2 0x1224087813b007a) (w 0x24011800105ee 0x74c0e8817d001a 0x1584012815702b2 0x15dc2c183470032))))) (q (q (q (q (w 0xc00a843b02f2 0x13ac130400d8002 0x58c096823f0972 0x38c049803303ee) (w 0x564233817d0012 0x27400f813b029e 0x15842d38585086e 0xc2bb83470032)) (q (w 0x342c180230002 0x158409d8466802b 0x5a400483390032 0x8b4033809702b2) (w 0x41f2809d0b42 0x5e401885848013 0x15ac00185770692 0x3400a80010012))) (q (q (w 0x15ca004c5630af6 0x24006c563001e 0xc00d40098002 0x26000800d0012) (w 0x360bc80f50b09 0x160c1f2822d08c5 0xc2bb8339068e 0x1d42bb40158002)) (q (w 0x3200cc0090006 0x113c2c1857b0002 0xc2bb80150032 0x179c2c1400d8012) (w 0xc2bb8339068e 0x15cc10f851d002b 0x55c0d740198002 0x15ec16b84d70ac2)))) (q (q (q (w 0xeec33e83870722 0x15dc00c8585024e 0x15cc10f80150006 0x73200ac0010b06) (w 0x5429484a5024e 0x8200ac00d0012 0x5400183e1065a 0x3141d8800d0ae6)) (q (w 0xd2400e400d8012 0xc2bb807f0262 0x24006856b018a 0x3600185768013) (w 0x70200ac0010439 0x421b40198002 0x7600081568037 0x19a200fc00102b1))) (q (q (w 0x433a40218002 0x9600081548047 0x87a013c0010139 0x410b40298002) (w 0x3e000800e805b 0x6a2018c00102f1 0x8c2bf40018002 0x190a011c5830012)) (q (w 0xce193814905ca 0xf7c331827f083d 0x974055840f03ee 0x17f427581e703c2) (w 0x59425984b9091e 0xcc2b081a30082 0x15fc193856b023e 0x113c2bd80230482))))))) (q (q (q (q (w 0x15cc2c18009001a 0x1612011c563001e 0x160c227857b0062 0x15fa011c023001a) (w 0x9c2ee40098012 0xce09482528063 0x12c016824500c9 0x4c018817d003e)) (q (w 0x2ba009c0270036 0x6f427785a50412 0x136c0fb855b0aae 0xd7c1c3810d0b22) (w 0xbc02e80590632 0x3940b982450332 0x2fc0ae800101e2 0x4c00380190042))) (q (q (w 0x954019856105ca 0x90421f8469064e 0x9c09f800f0ae6 0x15ac1a980108003) (w 0x9bc1f983f70002 0x60078573087e 0x4cc020820b0c25 0x15842b582350346)) (q (w 0x19741d280a10342 0xc9c2b980010b0a 0x600784530006 0x24000800b0af5) (w 0x62b1800d0046 0x10c06285af0cad 0x13240c440078002 0xae401684b104b2)))) (q (q (w 0xfbc0a7802502ea 0x1cfc0b280390052 0x12e4251856b0ac2 0x137426f811b0246) (w 0x6c059847f0b36 0x10c001857708d2 0x2e00080070ae6 0x8d41f985150c59)) (q (w 0x19241e8847708e6 0x54015801707b2 0xe9426b801d07d2 0x15cc00585850876) (w 0x2400080030036 0x8005000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2579386 : (runProg 5 (evenMask 217) (s2579386,get4 s2579386 0) p2579386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h114 h116 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u19 := (R u51 (R u27 (R u20 Z945 20) 27) 51)
  have good : Claims4 f s2579386 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1511,(R (R Z2858 u115 115) u117 117),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z473,(R u51 (R u36 Z1771 36) 51),Z3321,Z473⟩,⟨Z694,(R (R Z2143 u44 44) u58 58),Z3670,Z694⟩,⟨(R u85 Z1106 85),Z2379,Z4140,(R u85 Z1106 85)⟩⟩,⟨⟨Z88,Z1539,(R u121 Z2938 121),Z88⟩,⟨Z499,(R u37 Z1908 37),Z3436,Z499⟩,⟨(R u15 Z781 15),Z2222,Z3759,(R u15 Z781 15)⟩,⟨(R u20 Z1193 20),Z2411,(R u20 Z1193 20),(R u20 Z1193 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u27 Z1560 27),(R u57 Z3111 57),(R u36 (R u20 Z160 20) 36)⟩,⟨Z547,(R u101 Z1985 101),Z3519,Z547⟩,⟨Z817,Z2335,Z3854,Z817⟩,⟨(R u121 Z1271 121),Z2470,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z403,(R (R Z1629 u28 28) u64 64),(R Z3207 u128 128),Z403⟩,⟨Z611,Z2052,Z3579,Z611⟩,⟨(R (R (R u20 (R Z1011 u19 19) 20) u28 28) u52 52),Z2361,(R (R Z3915 u60 60) u124 124),(R (R (R u20 (R Z1011 u19 19) 20) u28 28) u52 52)⟩,⟨(R (R (R u27 (R Z1363 u19 19) 27) u28 28) u59 59),(R (R (R Z2775 u50 50) u53 53) u56 56),(R (R (R u27 (R Z1363 u19 19) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u19 19) 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1515,(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z478,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3328,Z478⟩,⟨Z718,Z2168,Z3710,Z718⟩,⟨Z1129,Z2383,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z115 65),Z1543,(R u121 Z2943 121),(R u65 Z115 65)⟩,⟨Z506,(R u101 Z1932 101),Z3456,Z506⟩,⟨(R u15 Z785 15),Z2262,Z3764,(R u15 Z785 15)⟩,⟨(R u120 Z1217 120),Z2420,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u27 (R u15 Z1565 15) 27),(R u121 Z3132 121),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z586 u28 28),(R u101 Z1995 101),Z3547,(R Z586 u28 28)⟩,⟨Z821,Z2342,Z3873,Z821⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2484 u128 128),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1654 u128 128),Z3211,(R u1 Z417 1)⟩,⟨Z615,Z2064,Z3616,Z615⟩,⟨(R u21 Z1044 21),Z2367,Z3952,(R u21 Z1044 21)⟩,⟨(R (R u27 (R Z1367 u19 19) 27) u59 59),(R u120 (R u114 Z2792 114) 120),(R (R u27 (R Z1367 u19 19) 27) u59 59),(R (R u27 (R Z1367 u19 19) 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1527,(R u57 Z2928 57),(R u65 Z63 65)⟩,⟨Z486,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3337,Z486⟩,⟨(R u15 Z743 15),(R (R Z2194 u44 44) u59 59),Z3719,(R u15 Z743 15)⟩,⟨(R u85 Z1157 85),(R u15 Z2389 15),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1547,(R u121 Z2978 121),(R u65 Z129 65)⟩,⟨(R u15 Z517 15),(R u101 Z1938 101),Z3491,(R u15 Z517 15)⟩,⟨Z790,(R u37 Z2285 37),Z3789,Z790⟩,⟨(R u120 Z1224 120),Z2435,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z288,Z1583,(R u121 Z3144 121),Z288⟩,⟨(R (R Z591 u28 28) u44 44),Z2011,Z3566,(R (R Z591 u28 28) u44 44)⟩,⟨(R u20 Z894 20),Z2346,Z3879,(R u20 Z894 20)⟩,⟨Z1325,Z2488,Z1325,Z1325⟩⟩,⟨⟨Z460,(R Z1658 u128 128),(R (R Z3236 u59 59) u64 64),Z460⟩,⟨Z650,(R u57 Z2076 57),Z3620,Z650⟩,⟨(R u85 Z1066 85),Z2371,(R (R Z4047 u60 60) u124 124),(R u85 Z1066 85)⟩,⟨(R u85 Z1475 85),(R u114 Z2797 114),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1533,(R u121 Z2933 121),(R u65 Z69 65)⟩,⟨Z495,(R u101 Z1895 101),Z3412,Z495⟩,⟨Z777,Z2218,Z3746,Z777⟩,⟨Z1180,(R u15 Z2398 15),Z1180,Z1180⟩⟩,⟨⟨(R u20 Z155 20),(R u15 Z1556 15),(R u121 Z2982 121),(R u20 Z155 20)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u37 Z1961 37),Z3512,(R u27 (R u15 Z524 15) 27)⟩,⟨Z797,Z2329,Z3813,Z797⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2457 u44 44),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z336,(R (R Z1605 u79 79) u91 91),(R (R Z3181 u58 58) u64 64),Z336⟩,⟨Z604,(R u120 Z2045 120),Z3574,Z604⟩,⟨(R u114 Z929 114),Z2354,Z3883,(R u114 Z929 114)⟩,⟨Z1337,(R u114 Z2592 114),Z1337,Z1337⟩⟩,⟨⟨Z469,(R u114 Z1755 114),(R Z3261 u128 128),Z469⟩,⟨(R (R Z670 u69 69) u79 79),Z2117,Z3661,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1080 21),Z2375,Z4123,(R u21 Z1080 21)⟩,⟨Z1501,(R (R Z2830 u53 53) u56 56),Z1501,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1512,(R u120 Z2889 120),(R u65 Z19 65)⟩,⟨Z474,(R u51 (R u36 Z1773 36) 51),Z3322,Z474⟩,⟨Z707,Z2164,Z3672,Z707⟩,⟨(R u85 Z1107 85),Z2380,(R (R Z4165 u60 60) u124 124),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1540,(R u121 Z2939 121),(R u1 Z99 1)⟩,⟨Z500,(R u37 Z1910 37),Z3437,Z500⟩,⟨(R u15 Z782 15),Z2250,Z3760,(R u15 Z782 15)⟩,⟨(R u20 Z1199 20),Z2413,(R u20 Z1199 20),(R u20 Z1199 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u15 Z1561 15),(R u57 Z3112 57),(R u36 (R u20 Z161 20) 36)⟩,⟨(R (R Z559 u79 79) u91 91),(R u101 Z1986 101),Z3521,(R (R Z559 u79 79) u91 91)⟩,⟨Z818,Z2339,Z3861,Z818⟩,⟨(R u121 Z1280 121),Z2472,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z404,(R (R Z1631 u28 28) u64 64),(R Z3208 u128 128),Z404⟩,⟨Z612,(R u120 Z2053 120),Z3613,Z612⟩,⟨(R (R (R u20 (R Z1013 u19 19) 20) u28 28) u52 52),Z2362,(R (R Z3937 u60 60) u124 124),(R (R (R u20 (R Z1013 u19 19) 20) u28 28) u52 52)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R Z2776 u50 50) u53 53) u56 56),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1516,(R u57 Z2925 57),(R u1 Z37 1)⟩,⟨Z479,(R u36 Z1819 36),Z3331,Z479⟩,⟨Z719,Z2170,Z3713,Z719⟩,⟨(R u21 Z1131 21),Z2385,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1544,(R u121 Z2944 121),(R u65 Z116 65)⟩,⟨Z512,(R u101 Z1933 101),Z3460,Z512⟩,⟨(R u15 Z786 15),(R (R Z2273 u100 100) u124 124),Z3784,(R u15 Z786 15)⟩,⟨(R u120 Z1218 120),Z2425,(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨Z284,(R u27 (R u15 Z1570 15) 27),(R u121 Z3137 121),Z284⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1996 101),Z3550,(R (R Z588 u28 28) u44 44)⟩,⟨Z822,Z2343,Z3874,Z822⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2485 u128 128),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1655 u128 128),(R (R Z3232 u59 59) u64 64),(R u65 Z434 65)⟩,⟨Z616,(R u57 Z2067 57),Z3617,Z616⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2368,(R (R Z3958 u60 60) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1432,(R u120 Z2793 120),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1529,(R u121 Z2930 121),(R u65 Z64 65)⟩,⟨Z488,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3339,Z488⟩,⟨(R u15 Z747 15),(R (R Z2195 u44 44) u59 59),Z3721,(R u15 Z747 15)⟩,⟨(R u85 Z1159 85),Z2390,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z141,Z1548,(R u121 Z2979 121),Z141⟩,⟨(R u27 (R u15 Z518 15) 27),(R u101 Z1939 101),Z3508,(R u27 (R u15 Z518 15) 27)⟩,⟨Z791,(R u37 Z2287 37),Z3791,Z791⟩,⟨(R u120 Z1228 120),Z2439,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z290,Z1588,Z3158,Z290⟩,⟨Z597,(R u36 Z2016 36),Z3569,Z597⟩,⟨(R u20 Z897 20),Z2348,Z3880,(R u20 Z897 20)⟩,⟨Z1328,(R u116 (R u114 Z2580 114) 116),Z1328,Z1328⟩⟩,⟨⟨Z462,Z1712,(R Z3258 u128 128),Z462⟩,⟨Z651,(R u121 Z2093 121),Z3653,Z651⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2372,(R (R Z4076 u60 60) u124 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1481 85),Z2806,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1536,(R u121 Z2934 121),(R u65 Z70 65)⟩,⟨Z496,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3432,Z496⟩,⟨(R u15 Z778 15),Z2219,Z3747,(R u15 Z778 15)⟩,⟨Z1182,(R u15 Z2401 15),Z1182,Z1182⟩⟩,⟨⟨(R u36 Z156 36),Z1557,(R u121 Z3037 121),(R u36 Z156 36)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u37 Z1969 37),Z3514,(R u27 (R u15 Z529 15) 27)⟩,⟨Z814,Z2330,Z3820,Z814⟩,⟨(R u57 Z1242 57),(R (R Z2458 u44 44) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1606,(R (R Z3184 u58 58) u64 64),(R (R Z352 u69 69) u79 79)⟩,⟨Z605,Z2046,Z3575,Z605⟩,⟨(R (R Z930 u81 81) u84 84),Z2356,Z3886,(R (R Z930 u81 81) u84 84)⟩,⟨Z1338,(R (R (R u51 Z2615 51) u52 52) u59 59),Z1338,Z1338⟩⟩,⟨⟨Z470,(R u114 Z1758 114),(R Z3262 u128 128),Z470⟩,⟨Z671,(R (R Z2138 u44 44) u58 58),Z3665,Z671⟩,⟨(R u21 Z1083 21),Z2376,(R (R Z4130 u60 60) u124 124),(R u21 Z1083 21)⟩,⟨Z1503,(R u120 Z2840 120),Z1503,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1513,(R (R u120 Z2909 120) u128 128),(R u65 Z21 65)⟩,⟨Z475,(R u51 (R u36 Z1775 36) 51),Z3325,Z475⟩,⟨Z709,Z2166,Z3707,Z709⟩,⟨(R u85 Z1111 85),Z2381,(R (R Z4166 u60 60) u124 124),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1541,(R u121 Z2940 121),(R u1 Z103 1)⟩,⟨Z501,(R u37 Z1913 37),Z3439,Z501⟩,⟨(R u15 Z783 15),Z2253,Z3762,(R u15 Z783 15)⟩,⟨(R Z1206 u56 56),Z2414,(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨Z172,Z1562,(R u57 Z3117 57),Z172⟩,⟨Z565,(R u101 Z1987 101),Z3524,Z565⟩,⟨Z819,Z2340,Z3866,Z819⟩,⟨Z1288,(R Z2482 u128 128),Z1288,Z1288⟩⟩,⟨⟨Z405,(R (R Z1632 u28 28) u64 64),Z3209,Z405⟩,⟨Z613,(R u120 Z2057 120),Z3614,Z613⟩,⟨(R (R (R u20 (R Z1014 u19 19) 20) u28 28) u52 52),Z2365,Z3944,(R (R (R u20 (R Z1014 u19 19) 20) u28 28) u52 52)⟩,⟨(R (R (R u27 (R Z1365 u19 19) 27) u28 28) u59 59),(R u120 (R u114 Z2790 114) 120),(R (R (R u27 (R Z1365 u19 19) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u19 19) 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1518,(R u57 Z2926 57),(R u1 Z43 1)⟩,⟨Z480,(R (R u36 Z1840 36) u44 44),Z3333,Z480⟩,⟨Z723,(R (R Z2191 u44 44) u59 59),Z3715,Z723⟩,⟨(R u21 Z1132 21),(R u15 Z2386 15),(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1545,(R u121 Z2945 121),(R u65 Z118 65)⟩,⟨(R u15 Z513 15),(R u101 Z1934 101),Z3467,(R u15 Z513 15)⟩,⟨(R u15 Z787 15),(R (R Z2275 u100 100) u124 124),Z3786,(R u15 Z787 15)⟩,⟨Z1222,(R Z2430 u79 79),Z1222,Z1222⟩⟩,⟨⟨Z285,(R u27 (R u15 Z1572 15) 27),(R u121 Z3138 121),Z285⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1997 101),Z3563,(R (R Z589 u28 28) u44 44)⟩,⟨Z823,Z2344,Z3875,Z823⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2486 u128 128),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z455,(R Z1656 u128 128),(R (R Z3233 u59 59) u64 64),Z455⟩,⟨Z617,(R u57 Z2070 57),Z3618,Z617⟩,⟨(R u85 Z1060 85),Z2369,Z3960,(R u85 Z1060 85)⟩,⟨(R (R (R Z1444 u84 84) u91 91) u124 124),(R u120 Z2794 120),(R (R (R Z1444 u84 84) u91 91) u124 124),(R (R (R Z1444 u84 84) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1530,(R u121 Z2931 121),(R u65 Z65 65)⟩,⟨Z489,(R u101 Z1889 101),Z3341,Z489⟩,⟨(R u15 Z748 15),Z2197,Z3722,(R u15 Z748 15)⟩,⟨(R u85 Z1170 85),(R u15 Z2391 15),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u20 Z149 20),Z1553,(R u121 (R u114 Z2980 114) 121),(R u20 Z149 20)⟩,⟨(R u27 Z520 27),(R u37 Z1959 37),Z3509,(R u27 Z520 27)⟩,⟨Z793,(R u101 Z2304 101),Z3792,Z793⟩,⟨(R Z1229 u84 84),Z2444,(R Z1229 u84 84),(R Z1229 u84 84)⟩⟩,⟨⟨Z291,(R (R Z1602 u79 79) u91 91),(R (R Z3179 u58 58) u64 64),Z291⟩,⟨Z599,(R u36 Z2022 36),Z3570,Z599⟩,⟨(R (R Z908 u17 17) u50 50),Z2349,Z3881,(R (R Z908 u17 17) u50 50)⟩,⟨Z1335,(R u116 (R u114 Z2583 114) 116),Z1335,Z1335⟩⟩,⟨⟨Z463,(R u36 Z1723 36),(R Z3259 u128 128),Z463⟩,⟨(R (R Z666 u69 69) u79 79),(R u121 Z2102 121),Z3654,(R (R Z666 u69 69) u79 79)⟩,⟨(R u21 Z1077 21),Z2373,Z4114,(R u21 Z1077 21)⟩,⟨Z1496,(R u51 Z2823 51),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1537,(R u121 Z2935 121),(R u65 Z71 65)⟩,⟨Z497,Z1905,Z3433,Z497⟩,⟨(R u15 Z779 15),Z2220,Z3756,(R u15 Z779 15)⟩,⟨(R u20 Z1187 20),(R u15 Z2402 15),(R u20 Z1187 20),(R u20 Z1187 20)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u27 Z1558 27),Z3105,(R u36 (R u20 Z157 20) 36)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u37 Z1972 37),Z3515,(R u27 (R u15 Z531 15) 27)⟩,⟨Z815,Z2332,Z3823,Z815⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2460 u44 44) u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z380,(R Z1627 u28 28),(R Z3205 u128 128),Z380⟩,⟨Z607,(R u120 Z2047 120),Z3577,Z607⟩,⟨(R (R (R (R Z986 u81 81) u84 84) u91 91) u115 115),Z2358,Z3896,(R (R (R (R Z986 u81 81) u84 84) u91 91) u115 115)⟩,⟨Z1339,(R (R (R u51 (R Z2616 u19 19) 51) u52 52) u59 59),Z1339,Z1339⟩⟩,⟨⟨Z471,(R (R Z1760 u97 97) u100 100),Z3317,Z471⟩,⟨Z678,(R (R Z2140 u44 44) u58 58),Z3666,Z678⟩,⟨(R u85 Z1103 85),Z2377,Z4132,(R u85 Z1103 85)⟩,⟨Z1504,(R u120 Z2841 120),Z1504,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1514,(R u57 Z2923 57),(R u65 Z25 65)⟩,⟨Z476,Z1809,Z3327,Z476⟩,⟨Z713,Z2167,Z3708,Z713⟩,⟨Z1128,Z2382,Z1128,Z1128⟩⟩,⟨⟨(R Z113 u19 19),Z1542,(R u121 Z2941 121),(R Z113 u19 19)⟩,⟨Z504,Z1931,Z3449,Z504⟩,⟨(R u15 Z784 15),Z2256,Z3763,(R u15 Z784 15)⟩,⟨Z1216,Z2416,Z1216,Z1216⟩⟩,⟨⟨Z178,(R u15 Z1563 15),(R u57 Z3118 57),Z178⟩,⟨Z567,(R u101 Z1988 101),Z3525,Z567⟩,⟨Z820,Z2341,Z3868,Z820⟩,⟨(R (R Z1310 u28 28) u58 58),Z2483,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z1644,(R Z3210 u128 128),(R u1 Z408 1)⟩,⟨Z614,(R Z2059 u100 100),Z3615,Z614⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2366,Z3950,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R (R (R u27 (R Z1366 u19 19) 27) u28 28) u59 59),(R u120 (R u114 Z2791 114) 120),(R (R (R u27 (R Z1366 u19 19) 27) u28 28) u59 59),(R (R (R u27 (R Z1366 u19 19) 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1519,(R u57 Z2927 57),(R u1 Z45 1)⟩,⟨Z481,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3335,Z481⟩,⟨(R u15 Z736 15),(R (R Z2193 u44 44) u59 59),Z3716,(R u15 Z736 15)⟩,⟨(R u21 Z1133 21),Z2387,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1546,(R u121 (R u114 Z2977 114) 121),(R u65 Z127 65)⟩,⟨(R u27 Z515 27),(R u101 Z1936 101),Z3488,(R u27 Z515 27)⟩,⟨Z789,(R u37 Z2278 37),Z3787,Z789⟩,⟨(R u120 Z1223 120),(R Z2432 u79 79),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z287,(R u15 Z1573 15),(R u121 Z3143 121),Z287⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1998 101),Z3564,(R (R Z590 u28 28) u44 44)⟩,⟨Z883,Z2345,Z3876,Z883⟩,⟨Z1322,(R Z2487 u128 128),Z1322,Z1322⟩⟩,⟨⟨Z459,(R Z1657 u128 128),(R (R Z3234 u59 59) u64 64),Z459⟩,⟨(R Z643 u5 5),(R u57 Z2074 57),Z3619,(R Z643 u5 5)⟩,⟨(R u85 Z1062 85),Z2370,Z4039,(R u85 Z1062 85)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),(R u114 Z2796 114),(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1532,(R u121 Z2932 121),(R u65 Z68 65)⟩,⟨Z491,(R u101 Z1891 101),Z3347,Z491⟩,⟨(R u15 Z749 15),Z2217,Z3742,(R u15 Z749 15)⟩,⟨(R u85 Z1171 85),(R u15 Z2392 15),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u27 Z1554 27),(R u121 (R u114 Z2981 114) 121),(R u36 Z150 36)⟩,⟨(R u27 Z522 27),(R u37 Z1960 37),Z3510,(R u27 Z522 27)⟩,⟨Z796,(R u101 Z2311 101),Z3810,Z796⟩,⟨Z1235,(R (R Z2456 u44 44) u64 64),Z1235,Z1235⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1604 u79 79) u91 91),(R (R Z3180 u58 58) u64 64),(R u15 Z305 15)⟩,⟨Z601,(R u36 Z2029 36),Z3572,Z601⟩,⟨(R u114 Z927 114),Z2351,Z3882,(R u114 Z927 114)⟩,⟨Z1336,(R u114 Z2586 114),Z1336,Z1336⟩⟩,⟨⟨Z465,(R u36 Z1727 36),(R Z3260 u128 128),Z465⟩,⟨(R (R Z668 u69 69) u79 79),(R u121 Z2106 121),Z3656,(R (R Z668 u69 69) u79 79)⟩,⟨(R u21 Z1078 21),Z2374,(R (R Z4121 u60 60) u124 124),(R u21 Z1078 21)⟩,⟨Z1500,(R u51 Z2824 51),Z1500,Z1500⟩⟩⟩,⟨⟨⟨Z87,Z1538,(R u121 Z2937 121),Z87⟩,⟨Z498,(R u37 Z1907 37),Z3434,Z498⟩,⟨(R u15 Z780 15),Z2221,Z3758,(R u15 Z780 15)⟩,⟨(R u20 Z1188 20),Z2409,(R u20 Z1188 20),(R u20 Z1188 20)⟩⟩,⟨⟨(R u36 Z159 36),(R u27 (R u15 Z1559 15) 27),(R u57 Z3106 57),(R u36 Z159 36)⟩,⟨Z542,(R u37 Z1974 37),Z3517,Z542⟩,⟨Z816,Z2333,Z3830,Z816⟩,⟨(R u121 Z1268 121),(R (R Z2461 u44 44) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z400,(R (R Z1628 u28 28) u64 64),(R Z3206 u128 128),Z400⟩,⟨Z610,(R u120 Z2051 120),Z3578,Z610⟩,⟨(R (R u20 (R Z1010 u19 19) 20) u28 28),Z2359,Z3909,(R (R u20 (R Z1010 u19 19) 20) u28 28)⟩,⟨Z1340,(R (R (R u51 (R Z2618 u19 19) 51) u52 52) u59 59),Z1340,Z1340⟩⟩,⟨⟨Z472,Z1765,Z3318,Z472⟩,⟨Z688,(R (R Z2141 u44 44) u58 58),Z3668,Z688⟩,⟨(R u85 Z1104 85),Z2378,(R (R Z4138 u60 60) u124 124),(R u85 Z1104 85)⟩,⟨Z1507,Z2852,Z1507,Z1507⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2579386 ok2579386)
