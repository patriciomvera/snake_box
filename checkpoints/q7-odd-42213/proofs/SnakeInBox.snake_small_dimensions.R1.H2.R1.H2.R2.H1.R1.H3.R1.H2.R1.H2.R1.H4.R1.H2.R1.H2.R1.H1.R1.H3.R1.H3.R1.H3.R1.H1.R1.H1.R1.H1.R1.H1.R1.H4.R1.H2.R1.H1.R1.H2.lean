import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2716816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244383) (lf 57349) (lf 57349)) (lf 163831125229612) (lf 16040714439) (lf 13503521126143398363182)) (node (node (lf 1207006484530044932) (lf 2031736) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16174686353) (lf 51682885648454) (lf 16712114389)) (node (lf 12147925125) (lf 139101174472885) (lf 16980386013) (lf 9445881521099734106302)) (node (lf 1318945) (lf 14430101703) (lf 486445941139456068) (lf 3326241))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 15101206735) (lf 1974385)) (node (node (lf 26940249612297) (lf 131955623329876) (lf 26940249612297) (lf 26940249612297)) (lf 32988905898004) (lf 16711885015) (lf 141303956054201)) (node (lf 14429642887) (lf 12953575599) (lf 123710025195735) (lf 141304224751841)) (node (lf 15101075617) (lf 972891882010476680) (lf 495453140528414790) (lf 3326251))) (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 6107603027) (lf 132507057660081)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 16711622809) (lf 6241869907) (lf 16980598971)) (node (lf 6789122479188201341064) (lf 141300197744817) (lf 9371954918371161194702) (lf 3195139)) (node (lf 12148056197) (lf 7315529805) (lf 1941613) (lf 3326271))) (node (node (node (lf 1188959098322862084) (lf 105565196386356) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62126769446957) (lf 46734747664404) (lf 2007267)) (node (lf 46732801155093) (lf 68723570860085) (lf 12839366271999406669900) (lf 9445872513900345131228)) (node (lf 12684845197) (lf 14295867589) (lf 9445746397715736690848) (lf 3162383)) (node (lf 12416508069) (lf 1695823) (lf 132507057627309) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 16040714383) (lf 132507192058031)) (node (node (lf 11610988677) (lf 117660629778496) (lf 11610988677) (lf 11610988677)) (lf 3557187603) (lf 9076798002144061571270) (lf 16980549813)) (node (lf 7822230218758660702340) (lf 12685058221) (lf 16980353229) (lf 9408965512754617893054)) (node (lf 53330676293649) (lf 14430036103) (lf 486445941139210276) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 132505178595473) (lf 62129722499121)) (node (node (lf 2951695242168969052172) (lf 123159664394326) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 9002839869819446395028) (lf 136904298930389) (lf 1121531563521802424)) (node (lf 13745439023113) (lf 17114325167) (lf 140202833862871) (lf 141304224555201)) (node (lf 15100813457) (lf 118761216049288) (lf 127008828350631) (lf 3309873))) (node (node (node (lf 11208302727) (lf 1245208) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 12470404365078758055954) (lf 9445818464107209818288)) (node (node (lf 5570224147) (lf 138553766936676) (lf 5570224147) (lf 5570224147)) (lf 4094124083) (lf 4501428942933745877018) (lf 2072701)) (node (lf 7969822190145161576584) (lf 9445602264933595545776) (lf 53332689952801) (lf 3293443)) (node (lf 125906229502117) (lf 6241755149) (lf 68727060930637) (lf 3227973))) (node (node (node (lf 10268778631) (lf 125356405981236) (lf 10268778631) (lf 10268778631)) (lf 12953460911) (lf 121510599237781) (lf 2023651)) (node (lf 10268876947) (lf 68723570810925) (lf 12839492374438441812044) (lf 9335178535360133824700)) (node (lf 846764701211852940) (lf 14295801989) (lf 194620404039779) (lf 3227925)) (node (lf 12416589989) (lf 6375989319) (lf 1080994217999302828) (lf 3244369)))) (node (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 53331750412305) (lf 140203773452495)) (node (node (lf 1216014783430647814) (lf 131954281152576) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550824083) (lf 9076798002144061472918) (lf 17114800375)) (node (lf 1252013892092182534) (lf 9298023808194401697964) (lf 53332690001999) (lf 141304359002305)) (node (lf 1319057) (lf 14564253893) (lf 1062975421309026468) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 1179664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 132506252353741) (lf 508967238012370992)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106115288703129) (lf 136903762026649) (lf 8523849851)) (node (lf 13745371906056) (lf 35738356260897) (lf 17114603743) (lf 141303419248833)) (node (lf 1351717) (lf 181425459019852) (lf 1071983720075411622) (lf 3178813))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 14698602707) (lf 1007699)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 8254906427) (lf 1810525) (lf 68727664902204)) (node (lf 155037179789339) (lf 9445602263833815416992) (lf 53332622835744) (lf 3178761)) (node (lf 161631296610310) (lf 15906513101) (lf 13429734148748914294828) (lf 3211591))) (node (node (node (lf 10268778629) (lf 139650057355316) (lf 10268778629) (lf 10268778629)) (lf 132504104607919) (lf 8117540287063797563540) (lf 2056403)) (node (lf 14295408787) (lf 106115557187765) (lf 139103053766869) (lf 69827243663423)) (node (lf 990895282450497676) (lf 1026937276964839556) (lf 57731139264581) (lf 3277079)) (node (lf 101166882275492) (lf 6375989263) (lf 69826572574823) (lf 3227987)))) (node (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 62127843418129) (lf 1144046262788341966)) (node (node (lf 13892722831) (lf 117661971955796) (lf 13892722831) (lf 13892722831)) (lf 33538661720085) (lf 136903762043093) (lf 17114783959)) (node (lf 10268893319) (lf 1432179870104240174) (lf 69825364418639) (lf 141304358904033)) (node (lf 12953329817) (lf 14027366537) (lf 1892455) (lf 3195179))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 16174948497) (lf 132507192107185)) (node (node (lf 7674638256168252850312) (lf 126458870415456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136901614280857) (lf 16711884953) (lf 8523833403)) (node (lf 101715094462601) (lf 35738289143840) (lf 140202699579599) (lf 9482770504547611443392)) (node (lf 1315079681447600132) (lf 14631420108) (lf 66527500755045) (lf 3211583))) (node (node (node (lf 7305658333200028598407) (lf 136349643374616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 46734814781461) (lf 679987)) (node (node (lf 46730922074131) (lf 139654083887216) (lf 46730922074131) (lf 46730922074131)) (lf 9224227824150620029082) (lf 53332555767885) (lf 141304224719069)) (node (lf 14698111123) (lf 55530505150469) (lf 9445746397716005191888) (lf 3326217)) (node (lf 15503581351) (lf 15906611405) (lf 132507057823949) (lf 3162443))) (node (node (node (lf 1187977) (lf 1835104) (lf 1187977) (lf 1187977)) (lf 106114751766673) (lf 9003002018649834291348) (lf 1728691)) (node (lf 14295441557) (lf 139100906021045) (lf 139103322218709) (lf 69827176546366)) (node (lf 999887088542466190) (lf 56630687883271) (lf 55531981545509) (lf 3244315)) (node (lf 101166882259080) (lf 14966989007) (lf 69826572574767) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3293535) (lf 155653) (lf 155653)) (lf 1433773) (lf 13893165199) (lf 13503584177088541343790)) (node (node (lf 9731940485) (lf 2064508) (lf 9731940485) (lf 9731940485)) (lf 132504104607889) (lf 51682885648406) (lf 16712114357)) (node (lf 14295408773) (lf 12953559213) (lf 139103053717709) (lf 9445881521099733975230)) (node (lf 35736342700049) (lf 15503843527) (lf 486445941139456036) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 16174948559) (lf 62129856946257)) (node (node (lf 1771031555610981269512) (lf 136353669906516) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 6936804533563976614036) (lf 14564384921) (lf 1153058410315284696)) (node (lf 963853893275631750) (lf 140200686117039) (lf 140202833862875) (lf 141304224751809)) (node (lf 10805780625) (lf 114362498449544) (lf 495453140528414758) (lf 3178801))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 5704933395) (lf 1153054011731837136)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 1116998273120764056) (lf 8255152219) (lf 17114816731)) (node (lf 7969714099905612644488) (lf 141300197728433) (lf 1843297) (lf 3227907)) (node (lf 15369412773) (lf 6241755205) (lf 68727060930661) (lf 3350935))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 62126769446929) (lf 50583239688212) (lf 2007251)) (node (lf 46732801122309) (lf 35738221977645) (lf 12839492374438441861204) (lf 9445872513900345131196)) (node (lf 12684894357) (lf 15369609413) (lf 9445746396616225063072) (lf 3211535)) (node (lf 11208532105) (lf 5436465223) (lf 139104127590605) (lf 3342667)))) (node (node (node (node (lf 9798992004) (lf 3228003) (lf 9798992004) (lf 9798992004)) (lf 3288703013) (lf 8781650092566125265038) (lf 140203907735759)) (node (node (lf 13758472325) (lf 123158187999296) (lf 13758472325) (lf 13758472325)) (lf 1378133375302656018) (lf 8191327264458147414166) (lf 16443547861)) (node (lf 1237015) (lf 139100905971885) (lf 1826911) (lf 141304359002361)) (node (lf 1297071879269580816) (lf 15503777927) (lf 130307497435301) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3309947) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 15101206733) (lf 508967238281003088)) (node (node (lf 2951695242168969052168) (lf 125358687682646) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 9002857884217955877012) (lf 123709622493337) (lf 1153058410315055288)) (node (lf 18143619751945) (lf 1144019871287689390) (lf 15101321431) (lf 141303956250849)) (node (lf 15101075617) (lf 647245) (lf 131407143297191) (lf 3227955))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 14430150867) (lf 1153054011731607728)) (node (node (lf 3025491222364862709779) (lf 139653278580836) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8254890043) (lf 14967087323) (lf 68727732019293)) (node (lf 7969822190145161560200) (lf 9445602264933595545760) (lf 53332555735073) (lf 3318163)) (node (lf 125906229436549) (lf 3984911095072614285324) (lf 68727060930605) (lf 3293509))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (lf 11879702673) (lf 119311307415701) (lf 2023635)) (node (lf 99516071190675) (lf 11658630518499585720364) (lf 123709890978005) (lf 9445872510601273245884)) (node (lf 990879889287708812) (lf 15369543813) (lf 15504023779) (lf 3277077)) (node (lf 12416491657) (lf 7449731143) (lf 1135039063399170220) (lf 3293521)))) (node (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 62127843434513) (lf 140203773452463)) (node (node (lf 9731956871) (lf 136352327729216) (lf 9731956871) (lf 9731956871)) (lf 1482805) (lf 9076798001593970114710) (lf 16712130791)) (node (lf 1252047976952643590) (lf 1564735) (lf 69825498701911) (lf 141304358969585)) (node (lf 1581217) (lf 13356277897) (lf 1099004218327990436) (lf 3309863))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 3288719375) (lf 132505178579089) (lf 508966138500743216)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 136902151184565) (lf 16711950553) (lf 8389615707)) (node (lf 17593863946248) (lf 35738356162593) (lf 140202699612375) (lf 9482770506747171700960)) (node (lf 29140078338053) (lf 1695949) (lf 1108012517094375590) (lf 3277117))) (node (node (node (lf 11208417415) (lf 125354526933016) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 14430134419) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4501284810151336230938) (lf 53332555817045) (lf 68727664771132)) (node (lf 1269907) (lf 1613893) (lf 53332488618016) (lf 3211529)) (node (lf 161635054764071) (lf 14832738501) (lf 13429788193594314162220) (lf 3227975))) (node (node (node (lf 10268778629) (lf 1572928) (lf 10268778629) (lf 10268778629)) (lf 12953460909) (lf 9003002018649834406036) (lf 2056371)) (node (lf 117110136283283) (lf 12953559227) (lf 14832853205) (lf 69827243532351)) (node (lf 990895282853150860) (lf 1630279) (lf 57731139264549) (lf 3293463)) (node (lf 96768164659336) (lf 7449731087) (lf 62129856897103) (lf 3277139)))) (node (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 62128917192721) (lf 1080995317645164718)) (node (node (lf 11745222791) (lf 123159530176596) (lf 11745222791) (lf 11745222791)) (lf 32988906012708) (lf 15101272279) (lf 16577781975)) (node (lf 14429659287) (lf 1432213954964701230) (lf 12913153249393756520526) (lf 141304358904001)) (node (lf 15100813465) (lf 14564237449) (lf 57731273482311) (lf 3244331))) (node (node (node (lf 4764803079) (lf 125353990062096) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 8855446076609906966672) (lf 141303419363537)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953526425) (lf 9150593986187843240088) (lf 13946306041455445753914)) (node (lf 119309428007063) (lf 35738289045536) (lf 14967038159) (lf 9482761497348356702400)) (node (lf 1315106069726666756) (lf 1679437) (lf 66528037642343) (lf 3244351))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 51132995510293) (lf 67076786634802)) (node (node (lf 46732801122323) (lf 138555109113976) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 68725987057749) (lf 141304224653533)) (node (lf 12550627475) (lf 55531042021381) (lf 8302034753247350751392) (lf 3178765)) (node (lf 15503515783) (lf 14832738445) (lf 132507057823917) (lf 3195211))) (node (node (node (lf 1253513) (lf 1867876) (lf 1253513) (lf 1253513)) (lf 132504104607917) (lf 1761367) (lf 9224480056518695862450)) (node (lf 99516071190661) (lf 16980091067) (lf 15101305045) (lf 69827176415294)) (node (lf 999903581619568790) (lf 1468229559387799623) (lf 59930430971973) (lf 3277083)) (node (lf 385069) (lf 16040730831) (lf 69826438291535) (lf 3293533))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 1532077) (lf 16040845519) (lf 140203907735783)) (node (node (lf 11611021453) (lf 2080894) (lf 11611021453) (lf 11611021453)) (lf 1466419) (lf 47834259308566) (lf 16980549861)) (node (lf 14295670933) (lf 139101174472877) (lf 14832804045) (lf 9445881521099197104318)) (node (lf 53328528744465) (lf 13893165191) (lf 468429893160960036) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 14027448465) (lf 62129856946225)) (node (node (lf 2951623176328392572936) (lf 138552693194836) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 9002857885867424759972) (lf 136903762043033) (lf 1153058410315284664)) (node (lf 1253401) (lf 17114341567) (lf 15101321435) (lf 141304224686305)) (node (lf 12953329817) (lf 118760544960648) (lf 468430992672604198) (lf 3211569))) (node (node (node (lf 2582715319200744800263) (lf 139647641436176) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 11879702671) (lf 6107619411) (lf 1153054011731837104)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 6376087635) (lf 17114816699)) (node (lf 7969822190145161576596) (lf 141300197728417) (lf 53332690051153) (lf 3252619)) (node (lf 15369281669) (lf 7315497029) (lf 62129722662989) (lf 3178821))) (node (node (node (lf 9731907719) (lf 117659824472116) (lf 9731907719) (lf 9731907719)) (lf 11215908654132681342992) (lf 121510599237843) (lf 2007219)) (node (lf 10182836929063844724740) (lf 68723839311925) (lf 12839492374438441861196) (lf 9445872513900345000124)) (node (lf 14832607393) (lf 13758931077) (lf 1859683) (lf 3326223)) (node (lf 12416589991) (lf 6376005711) (lf 139104127590573) (lf 3178833)))) (node (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1712209) (lf 140203907735727)) (node (node (lf 918828891648401540) (lf 125357211287616) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 9076798002144061571222) (lf 16443547829)) (node (lf 47830433718291) (lf 16980091061) (lf 53332690034775) (lf 141304359002353)) (node (lf 1297089473536073744) (lf 127008023044231) (lf 1099008066820260036) (lf 3162407))) (node (node (node (lf 13221666949) (lf 83572547584016) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 16174948557) (lf 508967238281003056)) (node (node (lf 2951695242168969035784) (lf 126458199326806) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 9002857885867424645268) (lf 16711885013) (lf 1153058410180837560)) (node (lf 144128933447761928) (lf 1581121) (lf 140202833862863) (lf 141303956250817)) (node (lf 123705863905425) (lf 745549) (lf 1108016365720846534) (lf 3309875))) (node (node (node (lf 10134610055) (lf 116558433779736) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 14698586323) (lf 1153054011597390000)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 4228341811) (lf 14967070875) (lf 68726792364093)) (node (lf 155035032051730) (lf 9445602264933595480224) (lf 53332622934096) (lf 3326211)) (node (lf 1026919682631049348) (lf 14027432133) (lf 68726792429645) (lf 3342661))) (node (node (node (lf 9731907717) (lf 131953475846196) (lf 9731907717) (lf 9731907717)) (lf 16174686383) (lf 121510330671253) (lf 2023603)) (node (lf 117108257235091) (lf 11658900736126696767532) (lf 139103322218715) (lf 2089087)) (node (lf 990895282853200020) (lf 125908377247941) (lf 1876069) (lf 3211543)) (node (lf 12416589961) (lf 5302181903) (lf 1135037413527748780) (lf 3342673)))) (node (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (lf 4094009357) (lf 62128917192781) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 138551351017536) (lf 113809185431687) (lf 113809185431687)) (lf 33538661834789) (lf 123709622509781) (lf 16712130775)) (node (lf 10268893331) (lf 69823350956091) (lf 69825498701903) (lf 141304358969569)) (node (lf 1843361) (lf 14564335815) (lf 9003074083391570215076) (lf 3326247))) (node (node (node (lf 1006706695) (lf 116557896908816) (lf 1006706695) (lf 1006706695)) (lf 7449485359) (lf 16175079633) (lf 141303419363565)) (node (node (lf 7674638247921714299016) (lf 139652339056726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622745) (lf 15101272217) (lf 8389615675)) (node (lf 17593863929864) (lf 35738221944865) (lf 14967070935) (lf 9482770506747171700928)) (node (lf 55528894341157) (lf 1794253) (lf 1108016365720617126) (lf 3309885))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 14698569875) (lf 811091)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 12819341499) (lf 68725987057755) (lf 68726725247036)) (node (lf 1532059) (lf 55531042086981) (lf 123710025212065) (lf 3227913)) (node (lf 161635054706694) (lf 15906480325) (lf 13429788191944442740780) (lf 3293511))) (node (node (node (lf 1122437) (lf 1736788) (lf 1122437) (lf 1122437)) (lf 11879686289) (lf 9002984002601856041108) (lf 1859795)) (node (lf 10268876933) (lf 139101174472891) (lf 16980353243) (lf 69826438225983)) (node (lf 12819112087) (lf 56630687948871) (lf 59930162520133) (lf 3326231)) (node (lf 101166211170440) (lf 4058707078566841466894) (lf 62129856897071) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 12396644407632502292496) (lf 1144046262788145326)) (node (node (lf 13892968591) (lf 125358553464916) (lf 13892968591) (lf 13892968591)) (lf 32988906012692) (lf 136904298930391) (lf 2039929)) (node (lf 118207768879239) (lf 12953575611) (lf 12913288357932669026382) (lf 141304358772929)) (node (lf 12953329809) (lf 14564335753) (lf 61029942616135) (lf 3260715))) (node (node (node (lf 1543626759) (lf 126453501706256) (lf 1543626759) (lf 1543626759)) (lf 7449600047) (lf 1728595) (lf 141303419347153)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 16711688377) (lf 1794139) (lf 17114833147)) (node (lf 101715094446217) (lf 35738154827808) (lf 17114587351) (lf 3162371)) (node (lf 12148121765) (lf 5436448837) (lf 66528037642341) (lf 3277119))) (node (node (node (lf 13745036271623) (lf 139648178307096) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 50583239802948) (lf 2023669)) (node (node (lf 29138736029701) (lf 139654620758136) (lf 29138736029701) (lf 29138736029701)) (lf 35738222026805) (lf 68725987057741) (lf 141304224653501)) (node (lf 14698111123) (lf 1459212463857246212) (lf 9445746397716005191840) (lf 3195149)) (node (lf 126455515504774) (lf 15906480269) (lf 139104396091597) (lf 3244363))) (node (node (node (lf 1155085) (lf 1884262) (lf 1155085) (lf 1155085)) (lf 12953460881) (lf 52232641470535) (lf 16980582645)) (node (lf 117108257235077) (lf 106115557138605) (lf 139103322218701) (lf 69826371108926)) (node (lf 999903581619568782) (lf 1468220762757849094) (lf 57731139018789) (lf 3293467)) (node (lf 483373) (lf 14027448463) (lf 69826438291503) (lf 3342685))))) (node (node (node (node (node (lf 141838207991812) (lf 3342687) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 14966972559) (lf 132507192058063)) (node (node (lf 13758505101) (lf 116561118134336) (lf 13758505101) (lf 13758505101)) (lf 3959857203) (lf 51682885550102) (lf 16980549845)) (node (lf 117110136283269) (lf 16980123837) (lf 16980353237) (lf 9445881518900173848766)) (node (lf 53330676293657) (lf 15503909063) (lf 486444291670442020) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 132506252353743) (lf 62129856716849)) (node (node (lf 2951695233922430500872) (lf 139652204838996) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 9002857885867424759956) (lf 15101272277) (lf 9445854497302812229816)) (node (lf 18143619768341) (lf 17114325179) (lf 123710025162959) (lf 141304224686273)) (node (lf 15100813465) (lf 118761216065672) (lf 495453140528185382) (lf 3260721))) (node (node (node (lf 10134560903) (lf 98966247473176) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 5839151123) (lf 1085498367919390896)) (node (node (lf 3422740499) (lf 136354743648356) (lf 3422740499) (lf 3422740499)) (lf 4228358203) (lf 8255168603) (lf 16846119099)) (node (lf 7969822186296669536392) (lf 7121298999747529801888) (lf 53332690051105) (lf 3260675)) (node (lf 99517413499013) (lf 7315628109) (lf 62129722662957) (lf 3195205))) (node (node (node (lf 10268778631) (lf 123157382692916) (lf 10268778631) (lf 10268778631)) (lf 11216124826914795126800) (lf 121510599237829) (lf 2056439)) (node (lf 10182981059645083369476) (lf 68723839311917) (lf 12839492372788973043788) (lf 9445872513899808129212)) (node (lf 14832279693) (lf 15369674949) (lf 6913040483) (lf 3178773)) (node (lf 12416508041) (lf 7449747535) (lf 139104127393965) (lf 3211601)))) (node (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 62128917192783) (lf 132507191861423)) (node (node (lf 1216014783430656015) (lf 126456722931776) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12148170899) (lf 9076770979996205891734) (lf 16443416757)) (node (lf 47830433718279) (lf 16980091053) (lf 69825498701915) (lf 141304359002337)) (node (lf 1319065) (lf 1035945575865442438) (lf 1099008066820260004) (lf 3211559))) (node (node (node (lf 13221798021) (lf 98965710602256) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 14027432081) (lf 508967238280806448)) (node (node (lf 114910844690577) (lf 131955757547606) (lf 114910844690577) (lf 114910844690577)) (lf 12953526453) (lf 14564368537) (lf 2056315)) (node (lf 17593863946260) (lf 35738356260913) (lf 15101321423) (lf 141303956119745)) (node (lf 123708011454617) (lf 745551) (lf 1108016365720846502) (lf 3326259))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 14295916691) (lf 1007715)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 4228341787) (lf 9224371956933029675162) (lf 68727664902236)) (node (lf 155037179535378) (lf 9445602264933327044768) (lf 53332622934048) (lf 3350935)) (node (lf 1368103) (lf 14832771277) (lf 68726792429613) (lf 3162439))) (node (node (node (lf 9731907717) (lf 136351522422836) (lf 9731907717) (lf 9731907717)) (lf 106114751783057) (lf 9003002018649834406084) (lf 2056419)) (node (lf 12147925139) (lf 11658900734477227950124) (lf 15101305051) (lf 69827243663455)) (node (lf 990895282853200012) (lf 125908377182341) (lf 59930430972003) (lf 3227927)) (node (lf 828759099600830600) (lf 7449862223) (lf 1957999) (lf 3162451)))) (node (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (lf 7315365933) (lf 53331750395921) (lf 140203773255855)) (node (node (lf 11745239183) (lf 139650862661696) (lf 11745239183) (lf 11745239183)) (lf 29140480991253) (lf 14564384981) (lf 17114783975)) (node (lf 118207768879251) (lf 69823350956079) (lf 69825364451415) (lf 141304358969537)) (node (lf 10805780625) (lf 14564335813) (lf 1099008066820014244) (lf 3162411))) (node (node (node (lf 1543577607) (lf 117657408552976) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 15101206673) (lf 132507192107217)) (node (node (lf 7674638256168252850316) (lf 125359358771296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711622837) (lf 136904298930329) (lf 8523833435)) (node (lf 88520954929301) (lf 35738289143856) (lf 17114587355) (lf 9482770506746634698944)) (node (lf 55528894275589) (lf 1794255) (lf 62129454243941) (lf 3326269))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 1744981) (lf 811059)) (node (node (lf 29138736029715) (lf 138554572243056) (lf 29138736029715) (lf 29138736029715)) (lf 12685107355) (lf 68725718605909) (lf 141304224768237)) (node (lf 1794203) (lf 46734412128261) (lf 123710025113761) (lf 3293449)) (node (lf 11745419399) (lf 13758931085) (lf 139104396091621) (lf 3342663))) (node (node (node (lf 10268844169) (lf 1753174) (lf 10268844169) (lf 10268844169)) (lf 16174686381) (lf 9003002017000365523092) (lf 1859763)) (node (lf 12147957909) (lf 12685107381) (lf 123709890928845) (lf 69827176546398)) (node (lf 855771900466610318) (lf 47834057990151) (lf 59930162520101) (lf 3195163)) (node (lf 101166882275464) (lf 14027448519) (lf 69826572574799) (lf 3244381)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 12396716465226540220432) (lf 1144045712428351662)) (node (node (lf 927837190414786694) (lf 126458065109076) (lf 927837190414786694) (lf 927837190414786694)) (lf 29140413874196) (lf 123709622509721) (lf 136905775325369)) (node (lf 14429642899) (lf 140200686117051) (lf 12913288357382577635406) (lf 141304224751857)) (node (lf 15100813457) (lf 118761216065732) (lf 61029808365639) (lf 3309867))) (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 5839167571) (lf 141303419347121)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 136902151184537) (lf 6376104027) (lf 16980599003)) (node (lf 119309428007061) (lf 141300197744829) (lf 17114587343) (lf 3187075)) (node (lf 15369347237) (lf 6241787981) (lf 1621357445551800420) (lf 3309887))) (node (node (node (lf 13745036271621) (lf 1474612) (lf 13745036271621) (lf 13745036271621)) (lf 35737416605713) (lf 50583239802900) (lf 2056437)) (node (node (lf 46730922074117) (lf 139654889193596) (lf 46730922074117) (lf 46730922074117)) (lf 68723839311931) (lf 68725718556749) (lf 139104127525053)) (node (lf 10403094669) (lf 1459221259950268420) (lf 9445746397716005126304) (lf 3293453)) (node (lf 11879637157) (lf 8707854109071898083468) (lf 139104396091565) (lf 3260747))) (node (node (node (lf 1206988890464952324) (lf 1966192) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 16174817457) (lf 52232641372183) (lf 16712114405)) (node (lf 117110136316053) (lf 12953559221) (lf 15101305037) (lf 9445881521099734106334)) (node (lf 999903581619536014) (lf 1468229558850871302) (lf 59930162274341) (lf 3244321)) (node (lf 483375) (lf 14966972615) (lf 61029808201775) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23861ba85110901 0x238e43e85bb10fd 0xab2472c5070dd1 0xc24151c2a30cca) (w 0xa8a0e3c101038e 0x1bea473c1010382 0x10fc24148e98d62 0x1b3c328845c91d7)) (q (w 0xc7c191820691db 0xc8e32886fa863f 0x1b9a477c3d70119 0xa72373c6eb0cbe) (w 0x14e424446eb81c2 0x19842cb48f18d32 0x1e0c0dd45918b22 0x1c39e873f0b2f))) (q (q (w 0x23d6129809e91e7 0x23de33686770b5d 0x23e633586710dfd 0x14bc47dc5250771) (w 0x23fe32c848291fb 0xb4480c0f10015 0x11c2481c46f08e6 0x11ca238c4790cc6)) (q (w 0x1a1c37084798ce2 0x1a1c35e86e0920b 0x242621f845e920f 0x242e08d86990919) (w 0x454486c1190015 0x122c3358490921f 0x244629383810917 0x224a489c36908e9)))) (q (q (q (w 0x1c8444549158582 0x66c0a449178e46 0xc7419082069233 0x24760cc81489237) (w 0x228a48fc5670b41 0x2132490c4b9095e 0x24864908859095a 0x22f2491c1c30b21)) (q (w 0x2142492c4b9096a 0x249649288590966 0x1b92493c2bb1239 0x11ca494c6bd0e22) (w 0x1c2c44a492b81fe 0x1c8c44b492d8e2e 0x1aaa496c92d11be 0xaf4355c6ad0cba))) (q (q (w 0x24be41487da8d5b 0x1b9248ac2bb1229 0x1a2449449318d7a 0x19f435149338602) (w 0x24de34086a2926b 0x81a49cc71d0ab9 0x1c2c351493b8652 0x24fe2dd8630927b)) (q (w 0x5240cd89271115 0x250632a8480924f 0x236c46e87111125 0xc9444248db925a) (w 0xd9c2eb858c925b 0x251625788869287 0x21244a3c2bb10e5 0x252e1c385b29293))))) (q (q (q (q (w 0x21624a6c387091d 0x245648a884b057a 0x1bda4a7c6b10ded 0x254e24089518ca2) (w 0x212a4aac3f9074d 0x11ba4abc2b5055e 0x10fc230495986c2 0x257625a888a92b7)) (q (w 0x1b8a4afc6b10df1 0xe2424849618d7a 0x24aa248c6990a7a 0xe24245492b8d1e) (w 0x25960ed805892c7 0x22da4b3c70f1261 0x20a43bb49698b72 0x25ae0c781488eef))) (q (q (w 0xa9a4b6c18f02ed 0x9cc103496f8cda 0x25ce1b0847092e3 0x5e24bac27f06a1) (w 0x10d42b14977831e 0xa1c37b831a92f3 0xfc42a8497b8ca6 0x1dca4bec23b0122)) (q (w 0x19cc371474b8e96 0x1a1c45147738cca 0x9fc322497f8cfa 0xad415d88609303) (w 0x1a2434388629307 0x24fe2f8893e930b 0xec43cf88050fc1 0x183410349878402)))) (q (q (q (w 0x262e14782a69313 0x3cc005498d81e6 0xfb41f98952931f 0xfce13f834887db) (w 0xd3a4a9c3890015 0x1e824c8c199064a 0x1b923d0c2010e9e 0x81a4c9c30d0d12)) (q (w 0x14f448549958d82 0x1dbe412876e9217 0x11ca4cbc5f10df9 0xee24ccc5070d0e) (w 0x217a4cdc4f30a0a 0xf341d3499d856a 0x1d3c3ba499f874a 0x268610c82068eeb))) (q (q (w 0x1b924d1c2c11101 0x177437349a58cc6 0xe2424749a78a12 0x141407884709353) (w 0x16f442949ab86c2 0x54c00549ad90ae 0xaac33c8476935f 0x1a3c0e183671363)) (q (w 0x1a4438586a49367 0x26de26d885a936b 0x21824dcc2b70d49 0x221a4ddc867035e) (w 0x7e24dec89b035e 0x69444549bf84fe 0x14ac24549c1834e 0x271635b86fa9387)))))) (q (q (q (q (q (w 0xee24e3c0e90015 0x196423049c989ea 0x1e7e3cf82009397 0x15824e6c6910d4d) (w 0x7da4e7c19b0a62 0x14044c949d183b6 0x2756200861e93a7 0xee24ebc3d50c85)) (q (w 0x158c1ff84cb07a6 0x56426749d98ac2 0x9dc326415988aa 0x52a4eec5df13b7) (w 0x7da4efc1a501ee 0xc1c1a849e184fe 0x266c48149e3834a 0x41e083898e9207))) (q (q (w 0x14141b0810308e1 0x113422783b90016 0x14144b949039206 0x279607a89c6931f) (w 0x279e4438717114d 0x17aa4f4c0f50295 0x13342a049eb87aa 0x13360bf817707fe)) (q (w 0x19ea4f6c3670b25 0x196414e49ef8d8e 0xe0c256890293e3 0x2072481c68100ae) (w 0x27ce30083b1125e 0x1d0a4fac6bd0dfd 0x1c3cd89f7904a 0x164c11185ea93f3)))) (q (q (q (w 0x88c0fc49fb8b1a 0x27fe2f589fd843a 0x280617c830b040d 0xec400389f70fb9) (w 0x280e41287dc93ef 0x1202502c64f0b05 0x13d42674a078a26 0x178c2c64a0982ae)) (q (w 0xa44360867a9417 0xbec1878206941b 0x272628489c8941f 0x1d32508c02d07bd) (w 0x18fc4f5474d8e9e 0x163c0fc8593043a 0x16023a7c2b70386 0x2a4f5c45d0caa))) (q (q (w 0x3bc4c54a1381de 0x2856473800b1317 0x285e18986af0df5 0x1b3a50cc43f0901) (w 0x179c1034a1b8d62 0x1b9435f86c10772 0x28764e48a0f0dce 0x287250fc1930699)) (q (w 0x1ac43694a1d83b2 0x288e29e86fe9443 0x2184512c1870a9d 0x136c35282b7057a) (w 0x1a0c42f4a278a16 0x289e3498a271453 0x136c22f843f10ed 0x289c29e80e11457))))) (q (q (q (q (w 0x28b6070845e944f 0x21fa517c4db1449 0x2122518c87b0b86 0xb943694a27944e) (w 0x136c42f88731467 0xfdc2f083b8946b 0x217a51bc64b0c8a 0xaf451a4a3981c2)) (q (w 0x197c35786a5056e 0x16ac3498a270dfe 0x192c10e8642944f 0x1a0424c86a2946b) (w 0x28f625686a29477 0x12b443a4a3f8d02 0x290e3498a418d46 0x290e521868110e9))) (q (q (w 0x190e3218a350bd9 0x81a513ca271485 0x172c3684a458d8a 0xd3c181891a948f) (w 0x1542524c19306a2 0x26045184a4b8836 0x293615b885e9303 0x26e2527ca290d4a)) (q (w 0x170436749b98d06 0x1ac45194a518b1e 0xaf4442887314a7 0x26e442f84db0d4a) (w 0x136c5194a558d26 0x64c1a54a578d62 0x1d143a1800694b3 0x17044c088728e87)))) (q (q (q (w 0x16ac3588a570d9e 0x295433f888509b6 0x1d1634989b910be 0x117a4c0c67f0b19) (w 0x17b252ac29f0cb2 0x296e322864b07a2 0x1d1651387451485 0x4ba513c7a11045)) (q (w 0xf143674a438216 0x297e0e1885e94bb 0x2a530c0d508c5 0x7641034a63851e) (w 0x299e2e186ce94cb 0xa724fcc9f90401 0xb940708a698ca6 0xa4433d4a339466))) (q (q (w 0x1e6e3cd820094d7 0x29b622f86510d9d 0xec2537c64f0b01 0xbc410347dd8fba) (w 0xc2417b820694e3 0x117432886d294e7 0x29de0ab84ce94eb 0xa9a53cc6c30a6e)) (q (w 0x38414f4a7b843e 0x1c8c15e86a494fb 0x55416c4a7f8cfa 0x2a0e2f2858e9503) (w 0x1a542c6530df5 0x285239ec73f0e7a 0x144c50c473f856e 0x28663588a66942b))))))) (q (q (q (q (q (q (w 0x1c5c39688b5115e 0x21944558a331112 0x219633f868309b6 0x2a1e26d80e11211) (w 0x2196341886510be 0x170451881c30b1d 0x1b5416d873e9513 0x16a402b885f1512)) (q (w 0x2214432871309b6 0x16a621f8373140e 0x16a239fc5370e11 0x220c3a28877150e) (w 0x11722d4c849070e 0x1c8c439474586a6 0x2a26385888490cb 0x21dc1b9843f140e))) (q (q (w 0x1c02545c3870b52 0xe0c50e4a8d8d7a 0x16a62d4867d1516 0x8f43008315144d) (w 0x21d250ec6f70df6 0x12b435445a98b52 0x2a3e1b785929517 0x5b2548c0dd0269)) (q (w 0x240c2d44a9382a6 0xa7432986d28b53 0x5b404189ae9207 0x119e235846702e6) (w 0x1c221b7c36f08e1 0x1a04354446b864e 0x1dc05c4a958962 0x2a662838472952f)))) (q (q (q (w 0x12e454dc2c10d51 0x2a7e16086aa953b 0x63c0a24aa18972 0x289e51386009547) (w 0x1b42552c2c11529 0x1ffa553c5cb05d2 0x147c497c3b1125e 0xb5e16b83108a3f)) (q (w 0x2a188c6c508d5 0x92c04f446b80e2 0x2aa603d814a8497 0x1212555c4b90582) (w 0x63c5554aad8216 0x2ac602b89e5155f 0x16a2559c41b1061 0x1a0c35445a99562))) (q (q (w 0xbf45384ab18572 0x2a5e1408a9694e3 0x21e255ac4b7153d 0x2ae63518ab78966) (w 0x14c437f4abb8cbe 0x16ac34985a91576 0x16ae44285a910f2 0x18b255dc52b0ab5)) (q (w 0x3545574abd8b82 0x221438a8878957f 0x160a2d5c5a90b56 0x1a045454ac18cae) (w 0x192c1e886449517 0x2b1632a85a09587 0x19dc2ca4ac7890a 0x19cc10c82a49593))))) (q (q (q (q (w 0x5f2565c21d0dc6 0x25c05c4acd813a 0x2b462f886f6959f 0x2b4e349856b0b65) (w 0x122256ac08502e5 0xa8a56bc4510a42 0x81a56cc3510432 0x168a56dc2f30606)) (q (w 0x20a43e34add8ace 0x2b7e25986a88f8f 0xa8a570c1ab06a1 0x100430e4ae38362) (w 0x17ec2fe898695cb 0x2ba62f88adc95cf 0x13f4575c42b0ac5 0x2bbe295856095db))) (q (q (w 0x1572578c4ff0ac5 0x27a2579c52109de 0x170c3684af580e6 0x2be633f86a895ef) (w 0x1cac3554afb8d26 0x2bfe07b82a295fb 0x5b2580c5010dc9 0x175c3714b0382aa)) (q (w 0x22842f8889e960b 0x268612189a0960f 0x2682584c04b0b65 0xd4415382ad051a) (w 0x26863378700855b 0x2c2e33086770549 0xaa2586c6970b65 0x192a587c6610cee)))) (q (q (q (w 0x1d340034b11886a 0x2c4e294848a8e9b 0x5fa58ac69b0b65 0x24c05c4b17812e) (w 0x2c6e21a864c9633 0x18b253dca7b0551 0xb6c5714b1d8be2 0x2c7e2b385a495c7)) (q (w 0x2c862e086af0dd1 0x1c02591c0990815 0x10d41d34b25948a 0x68448d834e964f) (w 0x2cae27c84729653 0x2cb62ec83630b19 0x2cbe18282f5040d 0x2c9a598c4b30d55))) (q (q (w 0x18345224b338716 0x1f2259ac7070e06 0x280e1af83b11406 0x2cd259bc5c30b92) (w 0x1a5c30283111276 0xbf413d83509673 0x81c19387029677 0xab41a54b3d948a)) (q (w 0x199c38342ad8602 0x102447a47058e0a 0xa601488ee8e0f 0x2442027c04f0495) (w 0x1a5451d424b8936 0x23d63958b3091df 0x277a248c1210921 0x1ac4e849118562)))))) (q (q (q (q (q (w 0x277e34589ec93a3 0x2a3a4f6c6851505 0x1a4c56f4a3b8d16 0x2a3e1858aca9507) (w 0xfb2565c5b715d1 0x1a0c3a743ed8a32 0x1d263a480068e9f 0x1a3a0c741000d)) (q (w 0x1e5c10040078e8e 0x1e5e3cc82008e8f 0xa2a100c79d0401 0x1eb414547998f56) (w 0xa2e3d7828a8f3b 0xec23d5c7d90761 0x1f7c1d847ad8fb6 0x1f663f083b08f5f))) (q (q (w 0x11221d8c7e30761 0x1fcc22447db8fe2 0x11263f784488fbf 0x15a23f0c80b0ad1) (w 0x20242b447e3901a 0x1aee41586ba8ad3 0x1e323b0c8270ec1 0x209c3e7478d904e)) (q (w 0x1d1e41387468f9f 0x11223d5c8270f55 0x209c2b44449904e 0x1d76414875c8ad3) (w 0x1d023c2c8290f09 0x20a43cb47419052 0x1eb641487ac8f2f 0x1da23aac8250ea9)))) (q (q (q (w 0x20943c34769904a 0x1e4641287908f0f 0x1f4a3e4c8250f91 0x209440847d3904a) (w 0x1e6641287988fdf 0x1f823edc8250fb5 0x207c3d347e1904a 0x1e40f80068f4f)) (q (w 0x1eba100c81f0401 0x20143ab47af903e 0x1d7e402875e8eaf 0x1f2a3bec8050ef9) (w 0x20143ea47cb900a 0x1fae40287ea8fab 0x200a3f8c8050ff5 0x20143a447f3900a))) (q (q (w 0x1f6640287d88e93 0x1d923e0c7c30f81 0x1f0c3c547658f86 0x1e563e187948f17) (w 0x1eda3acc7c30eb1 0x1f0c3c047b78f86 0xa2e3e1828a8f03 0x119a3e1c689151d)) (q (w 0x195c14f44678322 0x1b542e085948ff7 0x201629683b89007 0x11c422783690015) (w 0x202634384f908e6 0x202e144828713f1 0x203621a83670751 0x204621a836b0751))))) (q (q (q (q (w 0x1b92402c5231009 0x19c440fc5e9044e 0x1a1c239847107aa 0x732412c4f9120a) (w 0x76c4e881f50432 0x70c14782a8904f 0x20ae30286449053 0x21a2482c2630675)) (q (w 0x2362547c86d0b7a 0x21fa574c8cb0b7a 0x228259fc87b0b7a 0x23325a0c89d0b7a) (w 0x1b825a1c5b90b7a 0x109c2ac481f903e 0x113c0054b458a5a 0x176c0ec8a44968f))) (q (q (w 0x181441587010b5e 0xa925a4c56b0d2e 0x1f141ae4b4b8056 0x160c32786ce969b) (w 0x110c22089f6969f 0x2d4e11185e896a3 0x1b8c37282a507b2 0xa725aac6670cda)) (q (w 0x8744ca4b579396 0x1c0a4cac6e70dca 0x9bc1034b598d7a 0x143c4e2426f84f2) (w 0x103c20a83b084f3 0x2d6e2e283b0938b 0x27145aec6b70ded 0x2d862e2862a96bf)))) (q (q (q (w 0x2a025aec50f16b9 0x11445044b63851a 0x34a504c6bf0a6a 0xa3c069c453023e) (w 0x1dc25b2c0ef02a6 0x2a5b3c113000e 0x20642ea4b698126 0x6045214b6b8fb2)) (q (w 0x134c287854e96db 0x2dc634c8b5896df 0x196a5b9c5330771 0x1b0437245758aea) (w 0x1ece10087b296eb 0xc945b842ef85de 0x1daa5bbc7110a7a 0x125c239476b800e))) (q (q (w 0x2dee1c283a096f3 0x141c5bec10508e5 0xf643724b7f8d12 0x2e0e1c088f09703) (w 0xee25c2c50312b1 0x2e2629d8b878a6a 0x2e2e2b385f10b41 0x1bda5c6c57f0c65)) (q (w 0x2ea590c62b1642 0x2d625c7c08300de 0x19458c4b918e22 0x2e4e2e0862a9633) (w 0x2ea5cac3250699 0x20c03783b9084a 0x24c04280b0972f 0x2e6e20a85529733)))))))) (q (q (q (q (q (q (q (w 0x18aa5cec3ef0c55 0x4844b14b9f8be2 0x2e8626d855292c7 0xbaa5d1c6b115ed) (w 0xb2c175c7470f62 0x170c26d8b4e974b 0x1b545d286ce974f 0x26a609089a8974b)) (q (w 0x1b4a5d4c53b0915 0x1a643844bab8d6a 0x2e3c58c800a975b 0x47c090800a975f) (w 0x2ece21c8b8e9763 0x2ed611882350df1 0x2e525dbc71112c1 0x1c6c5ca4bb98326))) (q (q (w 0x107c3d587e4972b 0x1a6c1c384889777 0x174e10785d2977b 0x6c1ae874d0f99) (w 0x112c24b848c977f 0x2f0e38689f49783 0x2f1616687990f35 0x2eaa5e3c20d0da9)) (q (w 0x6745ca4bc985be 0xef453786ce972b 0x1dac0734bcb8b9a 0x1dae29e889681cf) (w 0x2b725e6c0410b49 0x160a5e7c235045e 0xd545a84bd18ace 0x16825e9c45f08c6)))) (q (q (q (w 0x2f325eac3e907de 0xf042e94bcd807e 0x2f6629e88de97af 0x192a58ac3871629) (w 0x159c2c04bdb8c0a 0xebc1d6841e97bb 0x21cc393887e97bf 0xf1c2c44be19106)) (q (w 0x3642734be38786 0x1f743d787430ff2 0x2f9e18c86f897cb 0x1b925bcc44b16f1) (w 0x206a5f4c2ab0ce6 0x174e2e98beb8f42 0x2fb618a86b90df5 0x2fbe38687111121))) (q (q (w 0x2fbc44b872711b1 0x225438d88de97df 0x16025f7cbef11ae 0x1a245f44bf1878e) (w 0x2fce34788a497d3 0x18145fac3870b59 0x2fe62b38bcc97ef 0x1bda5fdc4390745)) (q (w 0x2ff628a855107ce 0x196a5ffc3150671 0x300e3658c018aee 0x2212602ca6f0da1) (w 0xbc0054c078a7a 0x364064845e805f 0x2f1e1078bc69813 0x1c0c38486050e75))))) (q (q (q (q (w 0x112c24b894c9817 0x2fce3448bf2981b 0x27aa607c1b10b11 0x1bea4f5c3bd0782) (w 0x1ae437c4c118a2a 0xc2c2ef89609827 0x1c344984c158d12 0xf0447649318d12)) (q (w 0x9ec1a64c17877a 0x1c6c1928193166a 0x1f6440c85d09833 0x2142ef822a9837) (w 0x307e17389f8983b 0x2ffa610c6050b5d 0x6445d74bff85be 0x1ef63de831a975f))) (q (q (w 0x1172611c66f0e11 0xf40514c258882 0x9c418f8b24984f 0x1802592c71b04f6) (w 0x6741a64c299042 0x18145614c2b8506 0x30b638d8605164a 0x2ef624b844b1779)) (q (w 0x16cc2d6824d040d 0x177c33786c1185f 0xe9a618c6e70dca 0x10b41dc4c33870e) (w 0x1b043714c358846 0x11742bd86ce986f 0x30ee1f2854e9873 0x2dc44fa82511679)))) (q (q (q (w 0x18242da4c3d982a 0x28042ef86e2987f 0x19bc2d74c41840e 0x1c4c30286ff1887) (w 0x1bfc33785ac988b 0x1c4c62286050b52 0x311e1948b34988b 0x312628a850f0fb1)) (q (w 0x312e28a850f0fb9 0x229a626c30d17d1 0x12642394c4f8a7a 0x1c2c4b04c518896) (w 0x31562e3862a98a7 0x154a62bc4db0a9d 0x316626c8417882e 0x9ee13d8271040d))) (q (q (w 0x220a60acc15063d 0xbfc1514c5b89b6 0x317e1c083b898bb 0xea2630c3bd0b01) (w 0x1b3a631c42f06ca 0x14ec2444c658d66 0xdc41d24c678702 0x1bc6314c69933e)) (q (w 0x19421c83a680df 0xe9c012839e98c7 0x31b61b8839e98d7 0x186a5a5cb4b054d) (w 0x2dc44fa8c6f84a2 0x2e065c08c5296e3 0x2a638c4d11325 0x140c4834c7388a6)))))) (q (q (q (q (q (w 0xca43804c758bba 0x29cc1534c778c1a 0xfec30e4c79820a 0x31f65e7833a98f7) (w 0xdf25eacbd50aa1 0x1f2c40c4c7f8086 0x6c640c5d106be 0x23b2641c45f042e)) (q (w 0x154a642c5cd06aa 0xf8c2d04c3b9876 0x2f565ea8c8787ce 0xcf2644c6050c8d) (w 0x16e443e4c8b84be 0x323e2e086d4991b 0x2a648c5330911 0x84c0dc4c93823e))) (q (q (w 0x2fde34c8bf6992b 0x325e1ad80df08c5 0x1bb42d685ab0b5d 0xb9436845ab8d22) (w 0x1c3b881109933 0x327639686aa9937 0xa9a64fc4ad0d55 0x10842b04ca181ee)) (q (w 0x27a652c52f1947 0x329e0bd8179049e 0x2732654c403071d 0x59c05949cd8e2a) (w 0x32ae1ff838e82cf 0x52a656c5c30c59 0x2b62657c07301f6 0x2b6638e831f05fa)))) (q (q (q (w 0xab639486890559 0x1202658c7250dc1 0x13e42384cb38a16 0x32de2eb86e0996b) (w 0x2c9634b86051649 0x1932584c0491611 0x170c36a4cb98bb2 0x1c445464cbb85ca)) (q (w 0x32fe20d8632997b 0x154a660c0690015 0x4640a44cc38836 0x514023814a998b) (w 0x33263588c38998f 0xe8a665cb0f0b25 0x1f141af4ccd881a 0x1ae44c34ccf8e7a))) (q (q (w 0x1bf437d83eb0bf2 0x27c0bf4cd18902 0x176c0e4858e813f 0x335634986a499a7) (w 0x335e2d685a90b5d 0x163a66cc4d10a9d 0x1c4c3524cdb8ad6 0x337e38f86a499bb)) (q (w 0x24a2670c4050c35 0x18b2671c3070a0e 0x335a672c5ef04ae 0x1bda673c6930ad6) (w 0xfb41fa4ce98bee 0x33ae225846e87eb 0x2b6a676c4a10d51 0xc941a58705048e))))) (q (q (q (q (w 0x1c0a677ca490326 0xd9c2374cf18e2e 0x160a67ac4a719e7 0xcf267bc5670b6e) (w 0x158267cc2e7178e 0x117a67dc49b086a 0x25d267ec4bf098a 0xb42394cff855e)) (q (w 0xba680c68108de 0xbe15182a7051e 0x18343824d0388ee 0x1c14129817e9a0b) (w 0x342625a855c9a0f 0x1562564cac90555 0x11c2685c4350936 0x156a686c10306d2))) (q (q (w 0xe0c2d64d0f886e 0x344e34b86111a23 0x345615a81c30545 0x345e34b86050dfd) (w 0x2fd268cc40d0ab5 0xd9c23a4d1b8d36 0x20a634688289a3b 0x278a68fc3070dcd)) (q (w 0x9fc4c849e384fe 0x1a6c4a64d218e36 0x70c15782a2929b 0x34962c584769a47) (w 0x31b2472c68711c9 0x126c2ee8c6d98d6 0x1b8a693cb1b086a 0x179434286bd060a)))) (q (q (q (w 0x34ae3c381ba9a53 0x1642696c56b13bd 0x1a1c5954d2f86ce 0xaac33b85929a63) (w 0x34d635e8c769a67 0x123269bc1990695 0x24f269cc6950932 0x1c84580493d8d22)) (q (w 0x65c03b81409603 0x34ee34986a2832f 0x34f633e84a91655 0x73c0d8825703e5) (w 0x34fe0d5855e839f 0x350624480550919 0x126422586951351 0x35161ea85e89a87))) (q (q (w 0x35026a3c2b719d9 0x352634a844b0932 0xe926a3c6831a8d 0x4842494d4b80d6) (w 0x127439586a29a9b 0x175c2c74d4f8d2a 0x354e029848e9aa3 0x15626aac1950ab9)) (q (w 0x19ac3514d578a5e 0x1bfc63787029ab3 0x192a637c6910dff 0x1a2c68e4d5b8502) (w 0x2e163438b849a3b 0x292a6aec44b092e 0x3e454c4d5f830a 0x246c1a34d618d0e))))))) (q (q (q (q (q (q (w 0x359621183a89ac7 0x19c44d24d6786e2 0x35a629d8962934b 0x2c3265bc685196d) (w 0x2c361c5856b03b6 0x35ae295849b12c5 0x156a6b6c1190281 0x17c44af4d6f8856)) (q (w 0x35ce17f8d229ae3 0x35d60d582ff02d9 0x256a6bbc27f0c99 0xd9c2384d7981aa) (w 0x35f622784729af7 0x192261bc5d7186d 0x8a42f54d7f8486 0x360e2278d1c9b03))) (q (q (w 0x156a6c2c56b0b25 0x1a145824d878a5e 0x338e3438ce2960b 0x36261fc83fb0e09) (w 0x1b826c5c07b074d 0xf341e8846f0ce2 0xe1c2da4d8d8d0e 0x66c2ad4d8f8d36)) (q (w 0x364e0ca85629b23 0x156a523c2e7148d 0x196a6cac4ff032a 0x89c2f54d978d62) (w 0x366e27784ce9b33 0x1a9e34a84a10d4d 0xe926cec4531299 0x1a7c1534d9f83d6)))) (q (q (q (w 0x21c05d469f8cda 0x1a92219c4331b43 0x2c12159c6830566 0x192a6d1c6bd061a) (w 0x369e3078da58846 0x36a632683fb0c89 0x30f269ac70d1a69 0x142c2a84c3d8e1a)) (q (w 0x36b61b3839e9b57 0x19126d7c1b10b21 0x76c0fa4db18c1e 0x36d626d845c9b67) (w 0x1232675c36719d5 0x12326dbc4510a6a 0x10d41d44db988a2 0x36f60768d829b77))) (q (q (w 0x1b826dfc0690291 0x1a1435e85d70e1a 0x370e11c86029b83 0x337a6e2c67d0d51) (w 0x1ec1d44cdf8cfa 0x11ba6e4c4351b8f 0x1ba26e5c4f90d0e 0x3ac1544dcd89a2)) (q (w 0x5226e7c68d0386 0x374e25a8dd180f6 0xb624a1c56b1285 0xb9419c4dd582b6) (w 0x31ac1ea83709baf 0xc9c5b14dd9873e 0x2d8e1038a4514e6 0x122c246838d18e5))))) (q (q (q (q (w 0x24c4b24c738d36 0x91c30e4965871a 0x70c14682a49bb7 0x25c613489709bbb) (w 0x283c304826d0c89 0x9b40fb4ddf8dce 0x12e46e24de183b2 0x10fc2424dc58d26)) (q (w 0x1004025838e9bc7 0x16b26f2c39f0752 0x12fc1d84de78d2e 0x1a6c6064de9878e) (w 0x181434b85b4981b 0x24de25489369bd7 0x16842d2823903a1 0x37be2e185809bdb))) (q (q (w 0x1b9a591c4251645 0x1d326f8c3070e4e 0x29d26f9c0db01c6 0x10ac1dc4df589b6) (w 0x81a6fcc4211bef 0x1b841138dfb85aa 0x7c0f74dfd8dca 0x202c14e401f804e)) (q (w 0x202e3458cea804f 0x324634c84511921 0x326a675c2e90da5 0xa741508289003a) (w 0x13dc4ac4dff88b6 0x380e695879a9c03 0x186a702c2130da9 0xa6a129c2530812)))) (q (q (q (w 0xdfa30dc2e91c0a 0x1f6435d4e0587c6 0x381e25684728d77 0xcea4e6c4b31399) (w 0x1ec0fc4e098626 0x38360c285509c17 0x383e384850b0905 0x1b8a4a8c9510905)) (q (w 0x1aaa708c4fd0bd2 0x125c68e4e138972 0x1a5c5464e158896 0xb6c3744e178c0a) (w 0x18cc19e84d10b82 0x98c20d81890aa6 0x259603189649c33 0x1f7a5fac56b17e9))) (q (q (w 0x91c47b4e1b8f5e 0x387e34a8cec9c3b 0x388635885130ded 0x2422711c7170565) (w 0x17443684e2589b6 0x38a634b87029c4f 0x27fa61fc1d9187d 0x38ae2c7859307aa)) (q (w 0x3772716c1991ac5 0x38be157868d05e2 0x121a718c5ef0c55 0xd9c23b4e33824e) (w 0x182c6d24e358d16 0x38de1c585b29b4b 0x1c5c3514e3983b6 0x38ee34084ad0d22)))))) (q (q (q (q (q (w 0x163271ec3d10751 0x18142d54e3f87a2 0x390e25986a29c83 0x25e23a2c4d10e89) (w 0x8a42f44e45896a 0x2aa2724c3dd1c8f 0x1ec0a04e4b896a 0x2e6a727c10b1c9b)) (q (w 0x19c423b4e5189b2 0x34de15d8d369ca7 0x50a567c26b159d 0xfe42b14e5580f6) (w 0x39661df84e69caf 0x158a72dc5131449 0x281a72ec435094e 0x397e5fe83e30ca2))) (q (q (w 0x142c730c40d0aa1 0x2a6606a8a989cc7 0xaf4732c4a10d55 0x39a61b983a49ccf) (w 0x39ae17284db1205 0xe92676c67f19d9 0x45c6ce4e6d86a6 0x1774218864c9b3b)) (q (w 0x39c61838b049cdf 0x112c34384951655 0x39ce18389a69657 0x360254cc6871531) (w 0x19f46294d8187ba 0x18a63148bd698a7 0x34e25ebc68118a1 0x1c446944c518896)))) (q (q (q (w 0x34e63868e169a53 0x36f2405c4971015 0x1a447114dbd895e 0x36762518d9c9c2f) (w 0x2032711c7271ce5 0x1c645a2480d894e 0x2c7e2dc8b1e968b 0x2fe2739c5b915b9)) (q (w 0xa0c5ca4e758b72 0x311634b8c44972b 0x33d266bc69319ad 0xf3c6c64cf58d16) (w 0x33c63488cf09b1b 0x368a61bc685186d 0x4844b24da38e1a 0x37763468ddc92cb))) (q (q (w 0x1a7a6e7c2b51b9d 0x129c404469f8cba 0x2e2e2db8b8a9013 0x32125e8c5b917a1) (w 0x1af45c04c8589be 0x209e00488269703 0x30b25aac65d16a9 0x1a3c63c4c2d8d2e)) (q (w 0x2dc634c8b7098f3 0x340a60ac71b1829 0x16f46f74d038d1e 0x31063448c409bdf) (w 0x349a605c6971815 0x19a42da4d278e4a 0xa3c6e745b18b62 0x2e063858b808b6b))))) (q (q (q (q (w 0x27aa413c06b104d 0xefc5e549eb877e 0x305e26f8c169797 0x31a261ec6991879) (w 0x21026e7c3a5005a 0x16e441e4e7780f2 0x1ac005483b9076 0x134c26c83b09cf3)) (q (w 0x2fa43388d249cf7 0xc3428386e50dce 0x183c1dc4d25820a 0x17a40f483970c96) (w 0x11dc153820707aa 0x1b0435f822308e6 0x2fa437386710ce6 0x141c082830d1326))) (q (q (w 0x39240b94e7d8d0e 0x6dc14f4e498dce 0x3a0638789f49cff 0x1b84741c4d108bd) (w 0x3a1e3f588189d0b 0x157a15cc2b91c25 0x1c447144e13886a 0xc2c3734e298d7a)) (q (w 0x129c2ac430b8bbe 0xad46504e89886a 0x3a2e08684829943 0x4344fbc37513ed) (w 0x1472746c8eb0902 0x16023ffc7ad0ffe 0xe442394e8f8b8a 0x124a083c10708ee)))) (q (q (q (w 0x1172748c69908a2 0x1d3466783b109ae 0x137c52e845c9d27 0x1b4c00d8c1e9d2b) (w 0x39260fc45f08ba 0x39323b3c73d0ece 0x3ac0a24e97856a 0x6bc0a54e99822e)) (q (w 0x184c2d84e9b8956 0x3a7e30987089d3b 0x2a502ca0515ed 0x395c2ae4ea1822a) (w 0x3a8e38589f49caf 0x3a9621884ff0abd 0x3a9e26084c50a99 0x3aa611782390c61))) (q (q (w 0x157a674c65119d1 0x2daa755c4210a5a 0x2dae3158631041e 0x2b32645c1831915) (w 0x8946fd4acd8652 0x25dc0b5816d049e 0x15c245422582f6 0x12c245497780a6)) (q (w 0x171c4c34dfb808e 0x3ab62c28583078a 0x2b5e34d838715ad 0x3abe35b85170ded) (w 0x261a758c7d706fd 0x1baa759c5170a32 0x19d423b46eb850e 0xefc2a74eb58cc2))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c49a4eb78aa2 0x103432649358d2a 0x1a4c43e4eb984ae 0x1c7c4504ebb8d52) (w 0x12c44504ebd914a 0x323443d4ebf90ae 0x3b0e3d787f89d83 0x34b44564ec59cb2)) (q (w 0x97c4c34ec79156 0x1cf43a84ec99776 0x1a44442475180c2 0x1e440e84ecb8d4a) (w 0x1a447514ecd8f36 0x3b4628c86fc9d9f 0x1aea769c5130a9d 0x1aee32d8bd30986))) (q (q (w 0x3b5628684d30a9d 0x3b5e348869311a5 0x2b8276cc9c91325 0x255c1f94ae195b6) (w 0xc043888c15065a 0x30564ab834887e7 0x8742f48e2f040d 0xcb476c8617182a)) (q (w 0x2edc1ec86bd0e22 0xfcc49983010d12 0x305629f83b887e7 0x1c441f987050996) (w 0x1a245db893307b2 0x19321f9c3250602 0x216a5dbc4350bae 0x3b6626884db0dd2)))) (q (q (q (w 0x3b6e0fb802303e1 0x3b76114822702e5 0x3b7e3d587f509c1 0xa6c14e801911e5) (w 0x89c10e834c9dc3 0x1bdc1f2862a9dc7 0xa642c44ee58bee 0x76c1c685b29dcf)) (q (w 0x2fc3b3438d8d36 0x144428687dc8ecf 0x3bae11a86009dd3 0xda407e84af08e1) (w 0x16bc02b85ac9ddb 0x1f743e9837e9ddf 0x524066814a9de3 0x32b62f88cac9de7))) (q (q (w 0x33b277ac0e10261 0x172c4c34ced8d2a 0x1c5c34887009def 0x3bee1b98ccc9df3) (w 0x3a6e03980fd1d35 0x502758c74d1d61 0x1a5c65e4efd81ea 0xb4067800a997b)) (q (w 0x1ec07b8140805b 0x85c2c14eff856a 0x16dc6564f018422 0x3c0e26d8a32995b) (w 0x65a782c1870675 0x1b3a0cbc0e9022a 0xa92783c6b309ae 0x354a784c65d0cda))))) (q (q (q (q (w 0x129c5934d5380ae 0x3c3602b81dc9e17 0x3582787c6b10da1 0x1a445454d618cd6) (w 0x3c4e26a8ae69e23 0x261a78ac5130a99 0x196a78bc5c70b8a 0x32542c04f198192)) (q (w 0xa1c14d4c958b0a 0x14542fd86f69e37 0x14ac24a855a9e3b 0x135c612449589f6) (w 0x3c8607082a09e3f 0xec2791c379163d 0x1a1c5bc4f258a32 0x3c9e0708b5696f3))) (q (q (w 0x1e82794c3151825 0x126c55d4f2b8472 0x3cb625384709577 0x3cbe35984bf0d9d) (w 0x3cc647581271211 0x153c2a884d51389 0x434087874c9e67 0x1ad417086d09e6b)) (q (w 0x3ce610689869e6f 0x154279dc6b115a1 0xd4c4ad4f3d938a 0x375e0c38dd69e7f) (w 0x1fe63d787f909c9 0x129c2ad4f418a32 0x3d162538d309e87 0x18ca7a3c3c30ff1)))) (q (q (q (w 0xefc3154f49877e 0x18aa7a5c5c90d9e 0x17243154f4d8b86 0xc543cf4f4f938a) (w 0x39d46f14f51862e 0x3a5621f8e949ea7 0x347a7aac3eb0761 0xdba7abc7290a02)) (q (w 0x1e540e8436f8206 0x3d6e15a8e4a9eb3 0x2b447aec64f0b45 0x1c477e4f5f8be2) (w 0x105e26e84169dfb 0x168a7b0c50d0761 0xe827b1c237047a 0x128c6e84f65881a))) (q (q (w 0x3da62518e549ecf 0x3dae1f783e50c61 0x1d9a7b6c1831209 0xfa424247678082) (w 0x1c3c5ac4f6f91d6 0x3dce108879e9ee3 0x3cd43a683790909 0x305c2e486329eeb)) (q (w 0x3de67a88ed09eef 0x1e7416682c9066d 0xd545f8845c9ef7 0x2c7c1f5860297e3) (w 0x1c942808c4c9efb 0xce40938f6e989b 0x196c26b82cd0fba 0x1e7c35a8bc905be)))))) (q (q (q (q (q (w 0x37c21f87490e86 0x130c32d4f6f81b2 0x3e061f5894e9eff 0x3d4a7c1c5190902) (w 0x60c0304f5386f2 0x100c049838e9f0b 0x13927c3c3a30172 0x3cd467e8f898ffa)) (q (w 0x11841e184850902 0x12ea7c5c43f08be 0x3e361d283a3086a 0xdfa7c7c3af09c9) (w 0x1f5c3fe84e5075e 0x16c098810f1e6a 0x49423d83731f1a 0x3e4e70284809f23))) (q (q (w 0x3e5626b86b30da5 0x153c1f184d30fb9 0x10fc2a884811d6e 0x27ae4f585529f2f) (w 0x3e5c2888ee91cf6 0x61c0878f350e86 0x3e662e786d09f2f 0x37e27cdc2cd0f39)) (q (w 0x1c740bd855f02ae 0xee27cec1a10a62 0x3e862778f9f89fe 0x3e2c3fa83e90f55) (w 0x11841e18cfd09ca 0x39ea7c5c43f08be 0x14440978fa39e6a 0x3e9621f845f0a8e)))) (q (q (q (w 0x1ca42808e131c91 0xc947144fa78356 0x1ba435786f69c53 0x205435a8e269f53) (w 0x3eae35a86d09c4f 0x157a718ce310e11 0xf0c6674fad9bf2 0x3ec60098cce9f5f)) (q (w 0x4c41f480131405 0x4c09a4fb3890a 0x117c7d285471f6b 0x3eca7d2c43f08c2) (w 0x11841e188eb19fa 0x18ca7dbc43f08be 0x1b341504fb984c6 0x1c642988e129f77))) (q (q (w 0x1ece3d982ec9f7b 0xb1c7dfc23d0631 0x3f06510894f11d2 0x3e9a7e1c7490f39) (w 0xc0c59a4fa7860e 0x3a541d84b359832 0x306628b85190d62 0x154a7e2c4210771)) (q (w 0x6d41504fc7830e 0x3d527e5c2e31f93 0x3d4437d86fd0986 0x3f2c79a8f558e92) (w 0x4341e180e106b6 0xec7c24fcd821e 0x3cd42428131025e 0x365c7c547598eb2))))) (q (q (q (q (w 0x1d341bf82890ace 0x1f4c24281310076 0x14641d887dd1e6a 0xd6c67e845f0786) (w 0x365e21f80e108c2 0xec47c2c7c10631 0xb9c7cc4fcf847a 0x3f463928e449f33)) (q (w 0x3ef27e9c7191c25 0xc947ce4fbd832a 0xdfc2cf865a9fab 0x3f5e1d784c31d5e) (w 0x1f8a7ecc5230771 0x130c1bf865b0faa 0xb7c7d54fdb875e 0xc0439483509fbb))) (q (q (w 0x3d563a68f549fbf 0x264c39c863d073d 0x1a242a184d11db2 0x3b6626d885b061a) (w 0x280c3ba80030221 0x1bdc1f58fe19cf6 0xf0c1a98ed90d5e 0x1bb4269804106e6)) (q (w 0x134c1e18fe09db3 0x3f8e1f58ef09fc3 0x211c42d83f310b9 0x3f963578ad087e7) (w 0x285e3728a170695 0x1b9c5f485c1181d 0x21e438789d2981f 0xca458b49d38d7a)))) (q (q (q (w 0xf8c1f5862a962f 0x3fa635b83b09fcf 0x3fae37e86fb07d6 0x1bf435b83eb0ff1) (w 0x17e437e4fed8df6 0x3e6c1f587d89fdf 0x3fc63298a850dee 0x3fce35c82c70df5)) (q (w 0x3fd6302856b1bcd 0x21ca7fbc7e30cb5 0x135c3ee4ff9860e 0x175c2c84ffb89be) (w 0x3c6e1708f1a9ffb 0x11827c7c3ab1f1d 0x2427d7c45f1f5e 0x194c36740918476))) (q (q (w 0x39c6738886c9fff 0x1174240801b0ecd 0xa8a3b3c43f11d6 0x32dc43f50018562) (w 0x1c3443f50038d7a 0xee2801c87b2006 0x1c9c44550058d7e 0xf1c7a450078e4a)) (q (w 0x3d267b584bf0ff2 0x1392804c5010ab9 0x3c92805cbe3097e 0x15ac6104f258a2e) (w 0x4442424c218d2e 0x1c1d8877107d2 0x36c071843f1be6 0x21447098856800f))))))) (q (q (q (q (q (q (w 0x403628888788ee3 0x1bbe37785f11fed 0x3fde1af87cb0f11 0x21fa807c66f0b19) (w 0x3a02808c8790e4a 0xd2a809c6970c26 0x405615881af15b2 0x21aa80bc56b0b19)) (q (w 0x38a643088711c52 0x29c280cc0bf1935 0x6bc80a834f048e 0x280a158c71d0562) (w 0x68442850158036 0xac4382501b8332 0x1c7467742b195b2 0x2d3c57186d495b3))) (q (q (w 0x286c145857495c7 0x15d636585748517 0x17a2365c2ff0695 0x24c437483dd1dba) (w 0x313443f493182e6 0x1af43448930989b 0x12d48044931861a 0x3dc0c78930a03b)) (q (w 0xd547ba83b0a03f 0x325c22f845d01b2 0xbfc5ca5021887e 0x2e56439887f1062) (w 0x2e9c36a82110371 0x2e5444190238b86 0x121401d8133030a 0xec43c387431e6a)))) (q (q (q (w 0x117406c83550fba 0xa4c21f8c9708be 0x2214424850d0a22 0xfa41f7891e972b) (w 0x10fc22e83550ffe 0x409e19286caa04b 0x65415790298e3a 0x24b40c986caa057)) (q (w 0x21e443982af0e3a 0x1e4c0ff81d08d97 0x168c1bc87491f86 0x3f0a816c567123e) (w 0x180c0ff82391e46 0x3047ba8823205a 0x10fc32d8c9708be 0x40b432d42398ace))) (q (q (w 0x1b2c4424f238ace 0x1c6c45d46cb972a 0x29cc1514b958e3a 0x40be14c86d4a05b) (w 0x40c64248a391211 0x28b442e46cb8d96 0x70462e503390e2 0x3a5c08a81190016)) (q (w 0x170c5714c5d8332 0x33bc38d887e95c7 0x40bc81150358a16 0x1e1c44185c3174e) (w 0x11741ad83551dd2 0x1b2c15d843f206a 0x2e5467750239212 0x1ffc1f28b9c972b))))) (q (q (q (q (w 0x22fa5cec5c31e5e 0x11741aa8b9d1c96 0x406c285843f172a 0x35436581252046) (w 0x21cc36582bb1212 0x9fc59d8b288d97 0x1b2c4424b298e62 0x2cee8178b4e8d97)) (q (w 0x2c9c0a383731559 0x2312556c4b500f6 0x280a5a7c0d51ae6 0x8d45d250239ca2) (w 0x2cdc7bb862b178e 0x152459bc01b1406 0x143428882932046 0x2e9621f8db50036))) (q (q (w 0x40be0e1868d1995 0x2d3c38d8193204d 0x23225a7c2af174a 0x117c06a8b4f1ae6) (w 0x3548174b4f887e 0x232c6da8e2506a6 0x1b2c21f8b4f11be 0x35cc45b4b4f855e)) (q (w 0x35415781932052 0x3546b988ca974b 0x2d3c3658ba51ae7 0xc7a5a7d0311212) (w 0x2e961a5835104e6 0x40a60df85db0b1d 0x40d600d8f771405 0x3a5c0f7811908d5)))) (q (q (q (w 0x1c0c3848345049a 0x29c43368673063e 0x348c4b882a905fa 0x16d471781c30d1a) (w 0x7be15d850b118a 0x10fc22e8b371191 0x19cc2e08e3085fb 0xaa42ca833f0cda)) (q (w 0x70c3468d23161e 0x6042a4902705fa 0x11741a9801b2046 0x142c21f85110a1a) (w 0xbf615d80d50526 0xac638e81af0561 0xb6c22e83531005 0x70c3468d23161e))) (q (q (w 0x10fc17e88b7117e 0x142c15d80d50562 0xac469081ee8563 0x383a0f7c0d50576) (w 0x42c08c866d0e0e 0x5540bd817d05b2 0x9f41398971148a 0x69415d834704d2)) (q (w 0xf1450142b1864a 0xac416d86d505b3 0x10fc288850d1b6a 0x38c5ca88d70a16) (w 0xbf615d850b10da 0x9fc19fc2bb1321 0x2d3c0f782fd0e36 0x10fc15841ef8d96)))))) (q (q (q (q (q (w 0x1e0412e818a85fb 0x1ad41e283b1130e 0x40d436986d5178e 0x10fc22e801b2046) (w 0x49417e82db1106 0x2d3c28585110a1a 0x12120c5c1ef0d96 0xf143ff83e91c9e)) (q (w 0x117436986d5098e 0x142c15882db0576 0x2b6445f41ef887e 0x69415d850b03de) (w 0x62e5a780d50316 0x7be0df85db0b21 0x1ad41e2861b130d 0x1b4c36a822d0ca6))) (q (q (w 0x7bc71682db15b6 0x36d41a9902f10e2 0xaec21f85110a1a 0xac6465827f01aa) (w 0xac446087311491 0xac615d88d904fe 0x1ccc81a82571491 0x1a742a185110a1a)) (q (w 0xac422e86210576 0x62c3658b4f11be 0xb6c40142b1887e 0x6bc72542fd961e) (w 0x3540c582b11182 0x62e4848b4f0576 0x70c34682fd0545 0x2704725888a8563)))) (q (q (q (w 0x62e0c5887285fb 0x1c444968ff914b1 0xabc8108e28868b 0xd1636483f3068a) (w 0xd141f9c0e11091 0x62c288850d1212 0x1c4467743458a16 0x3547d388668b2b)) (q (w 0x165615785948b6b 0x16d62b6850b0b6a 0x16d40708fa710a1 0x24242b6850b01aa) (w 0xd1a1a2c18b068a 0x64c48d85b592e2 0xa8c15381bd051a 0xc0448482af01aa))) (q (q (w 0x10fc1a290330d12 0x170467243458316 0x64c3718705069a 0x1a147388307064a) (w 0x2124070859510d2 0x242438886bd0a16 0x117a2cac18b068a 0xd142ca90331ae6)) (q (w 0xbd44b84345887e 0x1c440cc8991174a 0xd14365c2bb0b2b 0x25c41a7418b8316) (w 0xc1417a8345863e 0x2a383c711174a 0xa8c14781190382 0x7e2401c2a71d2e))))) (q (q (q (q (w 0x264615d8e2d037e 0x265471786c11c21 0x33fc13487c312e2 0x1f0e34483011fbe) (w 0xe920c5c18b1109 0x62c43949c180f2 0x296663b8b3c8317 0x25ba538c3291a09)) (q (w 0x2624384496f8cba 0x217a4c4c673051a 0x33e43cf4ad987e6 0x2fc0724b379792) (w 0x1ec1d18373090a 0x49400d8353087e 0x37b2072c7690526 0x1dc5fd4769979a))) (q (q (w 0xc25a7c3531062 0x2f1e0e08b958106 0xce2682c57f0375 0x348659b833d0462) (w 0x1f6442f888305ca 0x143428883bd0a92 0x2a6b9c43f08ba 0x65c14080331766)) (q (w 0xec442f88311be6 0x6240c0850d0a22 0x2ece17286d4832f 0xf146dac85f1106) (w 0xa6c2bf85d09c1f 0xb9436986530c36 0x20644ce88831b6a 0xad428685110fb2)))) (q (q (q (w 0x38460c5843f08ba 0x4cc3a6803b0909 0x10fc0c380d91e6a 0x14441d888491c53) (w 0x10fc22e801b0a1a 0x216c15888529c5b 0xd4c1aa83bd1f8e 0x10fc22e80d51c5a)) (q (w 0x392718c18b1212 0x10fc22e8553081a 0x2f1c00540e59212 0x20c408a811900ee) (w 0x3940c081891d2e 0x11741a9890901aa 0xdcc1d140e5887e 0x62c0728ee8978f))) (q (q (w 0xac443d40e59c62 0x3941aa82b19106 0x11741a9890901aa 0x194c14d40e5887e) (w 0x172c36981bb1c63 0x36d443f82e50b86 0x1e1c727c85f1106 0x117400d8ee9032e)) (q (w 0x35cc2a98e0f087e 0x117448480e52062 0x2122072c18b087e 0x38b41de81979f8e) (w 0x242421f845d056a 0x18847274d738316 0x6c7748e110f0e 0x40c4484843f08ba)))))))) (q (q (q (q (q (q (q (w 0x35cc707818b1ae6 0x3940c5843f08ba 0x38a41de83b081cb 0x10fc22e801b1f8e) (w 0x63c74b4d739212 0x3a9430286429c1f 0x654708c4350e32 0x15b4571887d10fe)) (q (w 0x142c43c82b1204a 0xd4c48480d501ca 0x38b6441843f08ba 0x8e438c8b3910f9) (w 0x21241588a3115c6 0x11741a9829310f2 0xa8c0de81c3087e 0x242406a86d305b6))) (q (q (w 0xebc072850b1e5e 0xe8a59cce2d098e 0x2ce44414e2d80f2 0x2b8c556887e9673) (w 0x242406a88790562 0x39421f845d06a6 0x22fc0cd8e4a955b 0x3540728b39155a)) (q (w 0x21f2556c8851212 0x409443f8b399c22 0x1f341af856d173a 0xfa42428f35032a) (w 0x117400d850b0ffe 0x21240728879087e 0x8e459c4e119212 0x142c2b68b9d1462)))) (q (q (q (w 0x3960728879032a 0x21ec0e1868d1591 0x3e542e082db01ca 0x38441d784c71e5e) (w 0x242406a82931092 0x221421f845d06a6 0x3965568293133a 0x70c34682db1a65)) (q (w 0xd541e2887b0daa 0xd4c48480d501ca 0x396441843f08ba 0x8e62bf859110f5) (w 0x1b4c329829b0362 0x217c6da82e50b82 0x62c072845d06a6 0x12d472a40e5887e))) (q (q (w 0xb74171879e898f 0x3960728882955b 0x219a564c07b0749 0x1b4a59cc85101c2) (w 0x3fdc0dd4db59c62 0x12d403d8b269c23 0x14442868d729c9f 0x35cc4e980e49ae7)) (q (w 0x35ce442818b1092 0x200a738d02f10f5 0xad4344830d031e 0x200e6b980e501aa) (w 0x24226b9c4b51b91 0x159c2c248039006 0x1c14129817e9b93 0x2cf41038697064e))))) (q (q (q (q (w 0x341e1948d069f4f 0x332a7e3c3290e09 0x6542af4ccb8386 0x21a407088529fbf) (w 0x3f1e7e38a0ea043 0x17a2812c8032061 0x5cc3748085010e 0x4ec7348484a04f)) (q (w 0xe0c1d1413b8216 0xca474f502f884a 0x27248134e9f8d2e 0x21fc70c8831205e) (w 0x81c044800aa04f 0x5cc0b6815502a6 0x1c3436c90268113 0x13d41dc861113ea))) (q (q (w 0x3a7c50780890a12 0xcc7a9887d0d2e 0x15b41aa800700f6 0x4941a980d50a16) (w 0x1e0c7850d0d7a 0x24c1dc84250171 0x55c319800b04ae 0xf7404185c102a6)) (q (w 0x63c0b986e902da 0x1c241948a0e8db3 0x3f1a813c6bd0cd2 0x17bc813858d0dba) (w 0xd4c50183c50c56 0xc4449d46dd8d0a 0x164433481bf0e12 0xc9c103493b8b1a)))) (q (q (q (w 0x17943828fc78652 0x18ac2f7893b0db6 0x1b7450186d9078a 0x38642a4883100ee) (w 0xd4c06a850b2046 0x10fc22f845d0036 0x1a1428685110d7a 0x19a452c46dd90f6)) (q (w 0x1c342eb81ef0b1a 0x21ec34286dd10fe 0x117c285885f000e 0x1af421f845d06a6) (w 0x62c0728803204a 0x1c3c0d3901c800f 0x394812850b10f2 0x341c7d34007800e))) (q (q (w 0x1e003888481cb 0x21240c5c0df1c51 0x1344441893310e6 0x1c2888e7b09b6) (w 0xc3468a901e8dbb 0xc3468a89309007 0x220c06a88029277 0x1c26d84d10dba)) (q (w 0x200e7d288488dbb 0x5f4122804f003d 0x5840418329159a 0x704473803114e6) (w 0x45408c800b00e2 0xad407b818f1d2e 0x1b7423083531006 0x21ca00fc50b087e)))))) (q (q (q (q (q (w 0xee2027c8792056 0x1f40528831010e 0x1f60b6817302ae 0x1f8c0528b9d04cd) (w 0x169c0fe8f6f0102 0xcf411881d10636 0x1efc03e82db0672 0x1d243ad87a30f26)) (q (w 0x4a408781950e7a 0x212443c80df024e 0xfc41f283e109a2 0x378c05f80d507de) (w 0x137c25f87ff07d2 0xee2027c04f000e 0x248a045c00b0116 0x2e74315887b0b82))) (q (q (w 0x21e40ca8fd310fe 0xd4c1f783e50a16 0x10fc3ff804f08c2 0x1c26f84bf09a2) (w 0x586366862c809f 0x7c4e9804f1105 0x91607b8e4a809f 0x35449d8f5b117d)) (q (w 0x1ffc26f83c308c2 0x1c25f84d1087e 0x7e027801f031e 0x1b76085818f1dfd) (w 0x13c00f83e91bc6 0x13e25a8918803f 0x170c2c4475b80ce 0x24660e18d848f27)))) (q (q (q (w 0xc0c1a249238d1a 0xbce38e8ba505e6 0x2c21a2c1a7098d 0x7c42f493b812e) (w 0x296602e8132803f 0x2b3600384db10f1 0x2e761368277040d 0x7c1498ad91005)) (q (w 0x12fc80687f89007 0x2ce421f84610786 0x7c14980071006 0x345c43e4803959a) (w 0x400c43f8f530e1a 0x283c0444d078d7a 0x386458b88309a2b 0x21ec24286850216))) (q (q (w 0x3a7c43e8f5306f2 0x1b2c4398d071a2a 0x10fc441818f0d7a 0x8f418d4b178066) (w 0x241419e8631058e 0x2c5c6f94d0784c6 0x200c2888e7b01aa 0x1c268801f159a)) (q (w 0xb7435d4e298a16 0x21f414e85670d77 0x1c343a18d170512 0x1184801887f06b6) (w 0xa7274bc8830d7a 0x159c3a182890d76 0xc6a35dc46106b6 0xb6c19c829d050e))))) (q (q (q (q (w 0x21ec2fa86850db2 0x134421f86bb16d6 0x220c00384bf0fba 0x554103431b80ee) (w 0x5cc0b680850db3 0x21f474f8b6b941e 0x20c435e818f0636 0x13447148e971a0e)) (q (w 0x1b2c439843f0a16 0x151c3e08acd1106 0x39ec26c87dd0a8a 0x12fc00f88030a22) (w 0x9d4058431b800e 0x5540af8329040e 0x464049817902fe 0xc6c07480f50016))) (q (q (w 0x3a5c683883100ee 0x1514268850b087e 0x63c71487c10a8e 0x2b3444186cb10e6) (w 0x144473d84d90fba 0x7c00384bf1006 0xcc4f28b1680ef 0x2b34268850b00ee)) (q (w 0x1de43c80071006 0xf0c4038df308c1 0x2c625f87ff0a3a 0xbca0afcfd510e5) (w 0x212c4a4831b832a 0x1214085815e8a3b 0x1ffc1f484d1087e 0x150c00384bf09be)))) (q (q (q (w 0x84c2cb415f80ee 0x74368873d0afe 0x3c9c14e82a10ca6 0x165e070810f021a) (w 0x57c1728de31092 0x7c25f87ff07d2 0x1c26f80770a86 0x29c10682ec82bf)) (q (w 0x1edc3c0818d050e 0x1ff409a829f0542 0x3e3c009801d002e 0x2c423083e507e2) (w 0x10fc0708f8b0002 0x1dc2a1801f000e 0x1d1c0ea823e802f 0xcd419882e30f1a))) (q (q (w 0xfbc3fa82870b42 0x1fec15083e907e2 0x1fe42728135053e 0xf0c009801d0002) (w 0x38423080171f16 0x12fc21f815f1092 0x1dc2a1801f000e 0x2c61798872802f)) (q (w 0x37420afc947031e 0x57c00b41d592ba 0x35426342f380ee 0x1b442e0823887e3) (w 0xa841a986530362 0x42c1f88461053a 0x10fc3ff83e9090a 0x5c0c78543097e))))))) (q (q (q (q (q (q (w 0xb9400384df00ee 0x342200fc2f3003e 0x142c00f88830e1e 0x1dc00b818f09a2) (w 0x12d46874007800e 0x21cc3838882802f 0x1de2b38dec803f 0x912003c0071109)) (q (w 0x1ec4b54239834e 0x1fe41e18460848b 0x16d60aa85b485e7 0x326a383c2af10e5) (w 0x153c00d80411e62 0x242405f845d0902 0x21ca3c0c43f11d6 0x136c26888831266))) (q (q (w 0x217a3ffc78110be 0x3ed423047078e0e 0x62e21f818b1e6a 0x62c2a883e31cf5) (w 0x120442481870317 0x10fc3c087ff11d6 0x28b44244781800e 0x38142a847ff887e)) (q (w 0x4c79a8e8d0fae 0x200e0878181026a 0x118400f843f0902 0x10fc42480e111d6) (w 0x1ffc26c84db09a6 0x252200fc0070f02 0x200e21f84811006 0x9fc0f68dcf1c91)))) (q (q (q (w 0x1c44494834d0d0a 0x25764968883060e 0x4d42a8805b1ec9 0x4d40c2883292d7) (w 0x25741d2805b00f2 0x12041a983731006 0x252447580e108c2 0x134c26d84d9003e)) (q (w 0x1c21f87ff09a2 0x115c34e847b0976 0x406200fc7810a86 0x10448487ff81c6) (w 0x200e475843f0902 0x37cc4ad8353073d 0x154420683e31cf6 0x115c34e847b0976))) (q (q (w 0x10fc24083730a86 0x256c1a989c092bb 0x25740c4882d0ffe 0x1a7423d84bb1006) (w 0x1041b9854308ae 0x7c475843f0902 0x28b24aec0070f02 0x12044ae81870316)) (q (w 0x10fc3c0801f11d6 0x1994540401f800e 0x10fc3b3845e8317 0x39324aec1250f03) (w 0x242406a854f0302 0x4944a488eb0216 0x25242ca8882959b 0x2b3426d8873024a))))) (q (q (q (q (w 0x30522cac007003e 0x200c3c04acd8a6e 0x21fc55985508f03 0x3bfc38681810346) (w 0x42c42f86bd1326 0x26c02c48039106 0x136c4014b1783ae 0x23ac092878109a2)) (q (w 0x3982401c01f000e 0xd4c5a783a30312 0x1043ff4b4f80f6 0x342621f8d078902) (w 0x15425a7cb4f10fd 0xd4c2408373199a 0x1182666c43f08c2 0xdcc0928d09169e))) (q (q (w 0x200c475843f0902 0x2d3e00f80070b2a 0x3bc43ee86bb1fc1 0x37fc19a863107d6) (w 0x136c26980410a96 0x333235dc46109b2 0x23ac68486bb00f6 0x1e04401843f0902)) (q (w 0x16545a7801f024a 0x6ac058401f800e 0x1c1c00f887910e6 0x16564e988828163) (w 0x1b241588ae310fd 0xd4c48480d50e32 0xac643c843f08ba 0x25bc15181bd1679)))) (q (q (q (w 0x348411682db0a62 0x3544248f31166e 0x6c24080410e92 0x242405f843f08ba) (w 0x21e405882b111d6 0x7c2ca8007003e 0x172c12d8f6e8563 0x3d3431586310fc6)) (q (w 0x3a341d883e307d6 0x10406f8f350e92 0x23ac086843f0902 0x38141f58f4c8b97) (w 0x3cd474687d70762 0x1204475804106b6 0xd4c73886bb887e 0x212443f85cb08c2))) (q (q (w 0xf441d14781887e 0x70c035859113fe 0x3bc080887b0016 0xdcc424887f0d76) (w 0x11841a986c90902 0x2a401c43f01aa 0x1e024e9c0ef0202 0x137c26b8fbd1006)) (q (w 0xac443c859509a2 0x217c058801f000e 0x1e0635984c88563 0x1e6c12d8f770b95) (w 0x5343c08f3119f2 0x10406f87430ef2 0x43422f8bc90902 0xee23c0c43f11d6)))))) (q (q (q (q (q (w 0x3e340f688039b4a 0x1c647de8ea509de 0xd4c0ca878110fe 0x1a7423d845708ba) (w 0x14c421f848106e6 0x10dc71647819092 0x3ec409a81831062 0x172c23083530d76)) (q (w 0x137c26b8fbd10fe 0x1041b9878109a2 0x2124086843f0902 0xb0c43c859511d6) (w 0x7c003869d0562 0x23aa058c0b1065a 0x19c4d742b18dba 0x8960a0822500e2))) (q (q (w 0x3a407a875b0015 0x1182112c1a7044a 0x35409e813f1cda 0x219c2988225068a) (w 0xdcc4ae84d10562 0x10fc475810b0902 0x2c6003801f0162 0x165a09fc19b07e1)) (q (w 0x747d7422585ca 0x7e00f887887e3 0x3eba2cac1250ffd 0xa2400e86d10afe) (w 0xa7415084610ca6 0xb942ca85cb887e 0x38428e45958082 0x21cc4968f9c8a3b)))) (q (q (q (w 0x23ac085845f09a2 0x7c28e843f000e 0x1ffc2e5451d8162 0x172e02082e5044a) (w 0x10435dc0e10ffd 0x10fc3adc4810dbb 0x1e06058800711d6 0x1b9c41885c11f71)) (q (w 0x157c187840d086e 0x3ef40ca887f01ca 0x220c298870f0216 0x117c26884810b96) (w 0xe8a072c8eb087e 0x1e0407245cb83ce 0x1c058801f0a3a 0x3940af801e81cb))) (q (q (w 0x4fe085813e82bf 0x3aac2ae8aed1fb1 0x1344441870f096a 0x16540c7843f08be) (w 0x39400388eb0902 0x57c21f8781003e 0xb8c47940078162 0x1c442401f803a)) (q (w 0x283c5818206800f 0x39626d87668163 0x3adc79a83e30761 0x49c06f855116de) (w 0x144c072415f8a26 0x604525885681cb 0x18c1a38727105a 0xd2404d81d700b2))))) (q (q (q (q (w 0x25c4103800b1236 0xa3414781bd0382 0x1a2418082a70546 0x212c4ab80e510b6) (w 0x42c06a815f108e 0x281c1b9851311d6 0x30ba072c43f000e 0xa9c43e8677051a)) (q (w 0xd6c74688830d12 0xa8c4b7887b037a 0x21cc21f82ff1a46 0x352c005451d9092) (w 0xbfc1a988e701de 0x150c25d851d10e6 0xdcc22b869d08f6 0x144c4758a070082))) (q (q (w 0x134c23083c31c4a 0x1c21f80e508be 0x35d2072c85f0e0e 0x21ec0a98a6709a2) (w 0x2ca4691800b10fe 0x35443c82ff11ce 0x145c3ee87430066 0x37c06c8e950a32)) (q (w 0x39435888490326 0x3cd460c451d800e 0x147628e88728b2b 0x6c4533845b0f25) (w 0x35469182a310a6 0x406c594885705fe 0x16d23b3c6b110a2 0x5b40de85b59236)))) (q (q (q (w 0x117c26882ff0546 0x5ea3c0c193087e 0x16d448d817d009a 0x35c44e8887c809b) (w 0x13413983470626 0x21e40058b2910fe 0x3bc08082ff0a16 0x3943c080070326)) (q (w 0x5b228ec8730a3a 0x147442f47818b6a 0x9f4046451d8e0e 0x1e040b4834707b6) (w 0x7041edc5b51236 0x21e23c0c2a3037a 0x1ca43e147938342 0xab615688828f87))) (q (q (w 0x64c43c87c31105 0x21cc072851d0fff 0x3f0228ec70710be 0x37c3a187bb1ff6) (w 0x10405f82af0ece 0x1ac437b83eb11d6 0x1c1e21f80070902 0x21e415781930559)) (q (w 0x1474072870701aa 0x196c2cf87e2855b 0x3fcc7d582cd0aea 0x3f3a166c6b10dee) (w 0x10fc24086f707d6 0x1bdc1f587d9059a 0x137c26b84610902 0x10fc35888e91212)))))))))) (q (q (q (q (q (w 0x3943ff4575800e 0x14741568575055e 0xab62e0858281cb 0x39642f80e510e5) (w 0x7e228ec0f718b9 0x15d60e18e2f12e2 0x19c08c84b5124d 0x3944c1851c8e0f)) (q (w 0x1d9e0338d6c8a3b 0xbf6003851305f9 0x3ec005811903a9 0x222c0cd82fd01d6) (w 0x144c07289830a3a 0x260c72541d5800e 0x144c07289bb10ce 0x246a17ec1d5000e))) (q (q (w 0x34dc1a8851d84e6 0x3a4383800a8f77 0x75443382fd01ea 0x3944c180070a26) (w 0x75415880e483ab 0x1f541bf40e590be 0x116c1ad875883ab 0x144c43c42b1887e)) (q (w 0x1d32383c00705fb 0x3eca3acc0d901be 0x306428b89090562 0x1c3588e95087e) (w 0x280c5e4828a8fc7 0x1f8c06c80df08b6 0x10fc60c85190a2e 0x1c35880e51d2a)))) (q (q (q (w 0x25c53980888517 0x157c39a82810172 0x60c4188079086e 0x1344019803b0266) (w 0xa2c230845d0eb2 0x142c19686ed0d3a 0x10fc2428c190d92 0x212400380e5032a)) (q (w 0x1854205428b8e0e 0x3454045809d0842 0x1d647ba803310fa 0x37c06c8373087e) (w 0x34ca30ac501032a 0xd4c1aa887b0386 0xdfc5cf90108fff 0x5b40ab80331f5a))) (q (q (w 0x5fa423c1950a02 0x274210840b04a2 0x211c68a808b0246 0x1ffc22e8de9077e) (w 0x54c30a87d70762 0xc340b6817302ae 0x10fc23d81950a02 0x146428b85130a16)) (q (w 0x1a24003884906e6 0xf0c15883b08117 0x22c48484611f6e 0x1c24285190a2e) (w 0xa2c4418849087e 0x21f2045c70701ca 0x164c2b2856b1bda 0xd6c43d868d0386))))) (q (q (q (q (w 0x1e543ac846106a6 0x1c21f8c190b2a 0x3d22091c10f08fe 0x303c0dc90110416) (w 0x1bba0dcc8832016 0x3134155862b050a 0xefc0dc887b0386 0x220c344845d078e)) (q (w 0x1ff41d887830ffe 0x1404186873d0e92 0x1a2442480df0eb2 0xbcc48441b99106) (w 0x43408781230372 0x145c289843f1092 0x22c38380070a32 0x10fc3f184608117))) (q (q (w 0x1fe406a88490246 0x145c48483c30a26 0x10fc06a84610a32 0x22e072808b000e) (w 0x21e2091c5f90df1 0x63c15a81b99c96 0xa2e04580070a26 0xbce43c819b0371)) (q (w 0xa2a027c07b009d 0x383a045c08b01ee 0x3fec60f428b8216 0x23a408883170ede) (w 0x12040208bed0d62 0x44600388eb087e 0xa2e045828b11d5 0xc5c37881d115b9)))) (q (q (w 0xa2e07b828a8b2b 0x135c1d880df1e69 0x11743588e950222 0x23ac21f8461017e) (w 0x12044a783eb000e 0x2fc2088c007087e 0x2e7c62646158ace 0xefc30a887b0386)) (q (w 0x3e3c2728eb1078e 0x3f0c3eb87fd1fae 0x21e444180df0eb2 0x2fb406a843f1092) (w 0x117414584810082 0x23ac21f8461017e 0x3940458111000e 0x223))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,567520080482197589),(11,8302034753243592204433),(15,247608864225815885632141148166),(19,18135842856281024290144260),(20,108313439240333),(22,108312298430598),(23,73751743860435318383739014),(38,67102504278602267642560647),(39,123707407409302),(55,118761014304901),(59,10847153946334090280966),(62,4462640200924970216509539453353992),(68,8117414164830398611590),(69,54708357918054401754964020),(72,1216014784571498502),(79,549707644132965457773498335366),(88,9335043388884110278804),(105,968371786755506323),(114,4464580488033418608692),(115,3099287203109908037636),(131,73752592523266994566766726),(136,448170868064706162776292753460),(145,572024230469156911),(157,59244191145557867337801810),(159,123705325969429),(172,1126021967399051411),(175,314466089639728558409993347093),(176,37783101322570959925256240),(179,66800826099900788803485832),(197,1126034609769251003),(203,684600475848933441),(220,828750302635262048),(227,101167217877125),(231,74770079342629),(234,1824013929413140486),(247,132506520682669),(256,220455974060076),(274,37782141979267693182918679),(284,123707407638681),(290,118759605084310),(293,123709488226454),(297,131957436235919),(311,106115355779217),(316,69825498669118),(317,132504104681649),(325,54709538586241260633890868),(337,846777897163456660),(342,1067410293070250020),(344,1012665480943872591865578004505),(345,1153058410314866869),(348,140754199945369),(358,67128589962671338353355842272172171323),(363,9298023808193998979227),(364,4021840617514677608452),(373,2361457992901419450412),(375,4575067281746565644332),(377,101165338624096),(382,123153825914967),(389,9445872508950931742893),(392,1148553160883421371),(397,140202833617080),(399,140200686117036),(401,69825297276990),(415,1153061705292841113),(418,123705327009940),(439,1031445275444158597),(454,127008761372807),(472,224306412503116),(493,58337607600934472645771396),(502,69824827482127),(504,247613700556319662654749818886),(505,83568588398613),(506,38387453479846891496267846),(523,563003284902903825),(537,8892253978219376681096),(548,14351972260597132320786),(563,8006846303025088307334),(565,84122438541446),(568,990910679573102740),(572,9261364524272049627284),(581,999917878962077846),(584,140202229817479),(586,1013428127954239648),(611,1013397887357468820),(614,628941247698974383220416757902),(654,12953575601),(655,4649007398023202455628),(692,213861857525859),(698,1031430429889437832),(712,129757741613220),(714,5963342897421875931073786283548678),(715,37782141979264944403849239),(724,1121523314164293729),(725,1148554810150936802),(728,130857387475110),(730,7121289990348446367899),(741,936857587299066023),(745,307042983687456031321362907180),(778,3837386693624248025165),(781,563000534513369133),(788,1639378441399312433),(801,77380550699847784177729740),(847,9187591057124946780308),(851,1153058410180829368),(853,140754200232120),(854,140754200232129),(861,382835106928304134),(869,140204712665241),(876,11678351515),(878,382845004546236437),(883,1153060608667254972),(885,382838957635182617),(895,633902378359595187678180262094),(898,1153061708313116862),(926,213856219611140),(927,9408965512754617868478),(928,216055242866692),(929,218254266122244),(930,121509256011858),(931,213858904293420),(932,222652312633348),(933,3318039),(934,224851335888900),(935,77682782190775290553606280),(936,81073589989720068),(938,3252489),(939,3318025),(940,1842018978516606982),(941,28412966877263662927765525),(942,3219725),(943,3318029),(944,3186959),(946,3350799),(947,828750302635262087),(948,10847153946333888954391),(949,1004420927289540672),(951,3252503),(952,633892403614391364610530476056),(953,1153060608666992819),(954,3350807),(955,3219739),(958,3318043),(960,7121289990349050347668),(962,3219749),(963,3252517),(965,3350821),(966,3186983),(968,3252519),(969,12953329760),(970,3350823),(971,216057927548972),(972,1787960941393371154),(973,217707194990636),(974,1819486138784964626),(975,222105241501740),(976,224854020571180),(979,3285297),(981,213861052039244),(982,216060075294796),(983,220458121805900),(985,4575080794195117850668),(987,3350845),(989,9445602263833815285913),(990,1801509124409081902),(992,3350847),(993,9335065917328413073568),(995,3219781),(996,3252549),(997,3318085),(999,3187015),(1001,3252551),(1002,3318087),(1004,222657145061452),(1005,14647120165776485146642),(1006,217709342736460),(1007,14757800630218742456338),(1008,218259904036963),(1013,3318097),(1015,3252585),(1016,3318109),(1017,3318111),(1020,4575224926977527496780),(1021,54429382639636),(1023,73751411787496996567883845),(1025,9445881516150052454576),(1026,140202833862860),(1028,1139534415078260870),(1029,125908847091925),(1030,1085493419378909320),(1032,8892362091552226476165),(1039,633901773896676373164203933900),(1042,633901773527669425848832401556),(1043,1040456870597656711),(1044,1031425481885515923),(1045,9445881516151260635312),(1053,8486529173794392449040),(1074,141304224751680),(1133,1157494381789249600),(1136,463924093772251215),(1137,131956831363177),(1138,1139548160517644476),(1139,103366442524805),(1140,69827377741886),(1141,51682885672982),(1142,563009333223923780),(1143,140754200223957),(1144,9408812373322977894598),(1146,136905372737720),(1147,130857387319462),(1148,1153061708313116883),(1149,123710025089228),(1150,15101321420),(1151,51682885394454),(1152,117107988676740),(1153,563000534983155732),(1154,508942496181780497),(1155,9445881522748330311893),(1156,50583374045204),(1157,1148536666665402521),(1158,84122774159492),(1159,10268893316),(1160,972883634532065416),(1161,9002984002601855647877),(1162,101712879157272),(1163,1157564209166024768),(1164,1099005318040944821),(1165,12953575596),(1166,7969862735735947444360),(1167,495453140528439366),(1168,119305065365528),(1169,127008962543797),(1170,119305065463832),(1171,65288783350142316036489280),(1172,9408979022452780179644),(1173,8117540287063797440665),(1174,12953575550),(1175,192970331111500),(1176,77078356079875580388180116),(1177,1148557007965921461),(1178,1139547611097399511),(1179,1153058410315129045),(1180,77077323035185857238147232),(1181,6494042131851214160008),(1182,1148557009912496344),(1183,4686017992406457778224),(1184,54432134520902),(1185,9335151512112766689493),(1186,977386682524008512),(1187,12416393280),(1188,12415664152),(1189,1108012517094514854),(1190,1040450275608510614),(1191,69827377872990),(1192,572017632124526614),(1193,118210855846020),(1194,1004421478052577416),(1196,9003002018649834406093),(1197,47834460618772),(1199,69827377872958),(1200,9445881522748867313852),(1201,122060287959175),(1202,127008022601863),(1203,9408979022453115945148),(1204,8412724170455587283040),(1205,534849946030915780637762986004),(1206,855768601864618126),(1207,1112492474403037332),(1208,12953534641),(1209,990910679573176468),(1210,9445818439364976771232),(1211,999917878961823879),(1212,9445818456959310561440),(1213,96113661366432238636785710),(1214,81606071852660375899201542),(1215,139104663568468),(1216,1121526064957112516),(1218,139104663273524),(1219,3320765255823988736044),(1220,631423777865780787003830722732),(1221,1098981675520925843),(1222,9002970478057333629075),(1223,118761551667348),(1224,8449478083852962570376),(1225,1153060609606779061),(1226,77380587606836832189685934),(1227,572019281996005438),(1228,1139529467276443796),(1229,14832804046),(1230,12416393268),(1231,118761014739080),(1232,9445881518900173889726),(1233,12416393336),(1234,1153060607593439420),(1235,1153060609002676412),(1236,1108004270019068039),(1237,118761551667347),(1238,8855464059666629992472),(1240,604181237950540163048856125588),(1241,8449599694787602456724),(1242,1148557009912496312),(1243,9297843613625530097688),(1244,140754200477877),(1246,7822144650911939199040),(1247,1085473625417744520),(1248,118760544960657),(1249,1013428677844189334),(1250,1837530776884428881),(1251,84122639843460),(1252,16980353230),(1253,46733808001044),(1254,1148554810553540792),(1255,9445881507353825247385),(1256,127005942481031),(1257,12147925126),(1258,1144045712428294318),(1259,9445818464105330745541),(1260,77379554463061318557016224),(1261,1153054011597389997),(1262,1153060609002700973),(1263,125909249728676),(1264,1085473625417760904),(1265,9445872508949119828121),(1266,10268876934),(1267,9482747966750613733440),(1268,7969822190145161461893),(1269,31435797989182994966487072),(1270,1139536614974136484),(1271,74357940935341590908985522),(1272,45633759518740),(1273,33854018585810625662386222),(1274,9445881522749001547998),(1275,255042852133805447216663412740),(1276,2140029502323630850052),(1277,76171329727819428086251716),(1278,130304477339784),(1279,9298240007366002540680),(1280,139100905971886),(1281,3689754181594427990020),(1282,37783101313563761207377956),(1283,572010484829143110),(1284,16980336855),(1285,9335151505515361181892),(1286,76473634987712128386293907),(1287,16980091054),(1288,71334740861516985945653381),(1289,99515802632324),(1290,572010484829167686),(1291,42540427918928269018173453686568640606),(1292,572025879736918108),(1293,69827377856604),(1294,314473646348514927369418973228),(1295,1153027620231151792),(1296,69827377725500),(1297,9445881521099734106327),(1298,436900847075991577),(1299,33854018585804027250196524),(1300,16712114228),(1301,963839046244278292),(1302,414377900465627161),(1303,4612122919273994133529),(1304,131956697178221),(1305,4612100396326712680473),(1306,1153054011731607725),(1307,77380144857956366622785709),(1308,98961750958101),(1309,1031448573777313925),(1310,1153058410315284693),(1311,140754200477909),(1312,1153058410315284564),(1313,83015275585556),(1314,140204578291884),(1315,563017031214440493),(1316,140750441873584),(1317,508960090515308561),(1318,16711622708),(1319,140754200477748),(1320,73752924623181822760534108),(1321,572025878327337013),(1322,414377898519330836),(1323,4686035998007666155573),(1324,144128933447737351),(1325,77380550699847784177467564),(1326,563017029805252677),(1327,15369281588),(1328,81919790981188),(1329,99517815898244),(1330,127006076666023),(1331,563017031214735452),(1332,67623992074260),(1333,75566940623001156505264275),(1334,563009333223923732),(1335,554002134774620228),(1336,1153061708514443439),(1337,12685058222),(1338,563000536661000252),(1339,1126021967399051474),(1340,140202498285778),(1341,9002839869819446468756),(1342,382835108740366361),(1343,139104933036225),(1344,1126004373065261234),(1345,1121530463137833144),(1346,69825297104947),(1347,4612122915425703338009),(1348,141304224751742),(1349,136905708183736),(1350,9445881522749001547966),(1351,8855464075059792781364),(1352,238708374114467845),(1353,990895282853150867),(1354,1121531561441165465),(1355,8892267480221696008334),(1356,1139529467276443669),(1357,1121531563521802393),(1358,136905708437657),(1359,140754200232089),(1360,17181909145),(1361,972878684850667668),(1362,136905708183705),(1363,563017031214342189),(1364,972878685320454292),(1365,136899936329876),(1366,1819489987679658030),(1367,16711360660),(1368,1121531561642467481),(1369,79172421296209),(1370,140754200305817),(1371,16711884896),(1372,1153058410315284576),(1373,1013430876867526816),(1374,1067415241476603952),(1375,16711360533),(1376,486445941139071012),(1377,1153054011731583152),(1378,495453140528291910),(1379,4058752127208035762198),(1380,118760544960665),(1381,572019281996062758),(1382,17114587340),(1383,936844940499099784),(1384,572024230469492830),(1385,1121523316177813670),(1386,8117414164280642797713),(1387,1040455223679320279),(1388,98966247743509),(1389,12953559214),(1390,495453140528439334),(1391,1121531563521876152),(1392,9445746381770670342318),(1394,1144046262788087982),(1395,38387490413869084560539692),(1396,9372026978707803414633),(1397,9445746396616225038496),(1398,9445872500154570481824),(1399,9445746394417134698656),(1400,9445746394416664912032),(1401,9445746396066469306528),(1402,972878685320454277),(1403,563017031214735420),(1404,1121531562515169464),(1405,1121523316177961144),(1406,1121528813467664568),(1407,846777897163456665),(1408,9335178538109449806012),(1410,9445872513900143747260),(1411,8855473099851636269140),(1412,1108012517093875847),(1413,1022420481855627428),(1414,140203236565127),(1415,1022418282630906004),(1416,1153054011731746992),(1417,9408852906269715513494),(1418,127008761372838),(1419,891808943554232455),(1420,936845490254913671),(1421,1153054011597529264),(1422,4685981960860727042096),(1423,544992186539229222),(1424,42041784819391696973237511897744130128),(1425,1071978770998018193),(1426,1148550411634352305),(1427,1085491219751551112),(1429,1139534415213011092),(1430,1099010815599329485),(1431,139101174472878),(1432,140754200305848),(1433,8892371098751481217159),(1434,77380661402831873436557502),(1436,8264952076524132671509),(1437,37782916828106975730901013),(1438,9445881518899099713708),(1439,131956697145449),(1440,8855464092651978825812),(1441,1080990362527146085),(1442,9408924968811891458255),(1443,117112149426308),(1444,77380661380308378211303600),(1445,9002857885867424759941),(1446,1747442840008957956),(1448,3136320334185749331972),(1449,1080994217999302821),(1450,633901773785977887723682726069),(1451,382843355748802580),(1452,9445881522749001416894),(1453,15053052130835049431118),(1454,69826371133531),(1455,123315119582654135588864081),(1456,4169459613798752714829),(1457,140199880671404),(1458,14429888659),(1459,387322213545590788),(1460,80274080784516),(1461,9335043388883304874129),(1462,88520819679252),(1463,572010485097603104),(1464,633902378470248625024578281678),(1465,1148540514956067020),(1466,9445872510600199241915),(1467,140204712845505),(1468,1139531666433941652),(1469,7969930302377627287687),(1470,9003002018649834406069),(1471,1139529467276443829),(1472,9408979025203169960124),(1473,1148536666665402575),(1474,1139529467276443853),(1475,122609976590540),(1476,14967038156),(1477,572019281996062790),(1478,34155991781788153232621605),(1479,936845490254913669),(1480,9408979023552426025150),(1481,1067415241476603984),(1482,7231862348606625349765),(1483,8043699247229109936261),(1484,6494033124651959386247),(1485,508960090381459488),(1486,16174760113),(1488,563003285440167968),(1489,572025879736918076),(1490,9445881489759759958176),(1491,37783101295547713162223652),(1492,972895730905170070),(1493,68725651243067),(1494,9408965508355497582782),(1495,114361021644945),(1496,14429642884),(1497,563009333223759925),(1498,69827176046639),(1499,9445872508951536083120),(1500,1153061705292939440),(1501,4132476041012858945552),(1502,127008492937429),(1503,3099395315889445421062),(1504,1108007568553975958),(1505,9408979023553701462238),(1506,2324523968508660645906),(1507,114362363740231),(1508,68725651284027),(1509,563007134804615245),(1510,468430992672219143),(1511,468430992873758767),(1512,544994935452770340),(1513,30528771529027799841030148),(1514,3837386691975785865248),(1515,1121517267924459668),(1516,1135029716073300092),(1517,9445881516150924902576),(1518,486445941273698372),(1519,1513271053555212304),(1520,141295566585920),(1521,468429892825489444),(1522,2515249074903823188992562502352900),(1523,96114288681857373589422126),(1524,77380587498732848476881044),(1525,200664764760108),(1526,69825297129531),(1527,1157494381789184064),(1529,134702322122836),(1530,1108016365720871127),(1531,1148550411634622679),(1532,468430992873545735),(1533,1085476375001964680),(1534,572024229395554336),(1535,572025876515348512),(1536,4501496501875354517541),(1537,37782953708079925550268453),(1538,4612172464368527114300),(1539,14967038078),(1540,414377896640176147),(1541,5172638446277990141194655717916862),(1542,127008023158934),(1544,572024229395554366),(1545,69826370846779),(1546,140202699604172),(1547,68725181653069),(1549,33853944789827131569438764),(1550,76473450268042321884119185),(1551,20771662115917615945649282286008549382),(1552,1148550411634647206),(1553,9408947493957323702462),(1554,50583642480708),(1555,14508290530588405591506951),(1556,14905473675745324285998),(1557,9445818439365111021713),(1558,1148550411634450625),(1560,5192923330552647033851778346565820),(1561,1040450275608494216),(1562,16175022289),(1563,9445872508951535780027),(1564,37783433341444639225978962),(1565,53332488609824),(1566,9408979020803647135925),(1567,1108018014988058799),(1568,77380587633869974691815598),(1569,1130538762374013094),(1570,9408961006405741690977),(1571,77380661402831873436410028),(1572,1824027674583752780),(1573,1783495277937418316),(1575,1004420928631717972),(1576,1121518367436087446),(1577,1148557009912430780),(1578,4169459613798752714797),(1579,563003286044188704),(1580,436895898266763281),(1581,138544975421525),(1583,119861197504711),(1584,3984965149814424215629),(1585,1085486270740832391),(1586,68726725247067),(1587,1108004270019068111),(1588,8412688191692588777604),(1589,118761216065669),(1590,8412688191693260423366),(1591,633902378359608698477062373582),(1592,1153060609606459485),(1593,8523395679932774531204),(1594,9445881522748665798861),(1595,9445881521099734130863),(1596,959367887847833774),(1597,1144046262788169902),(1598,31435871794158843363450912),(1599,1468220762757849127),(1600,33853944789819434383802372),(1601,2271899776764091374508365482336317),(1602,68726255427661),(1603,468430992672694351),(1604,9408924974859943542960),(1605,292766964148019217),(1606,126451958227045),(1607,130300517253180),(1608,1148538315999994054),(1609,118207634522244),(1610,88255422209552704338296836),(1611,454914145603756037),(1612,563017030878896181),(1613,108099036648620036),(1614,1121528812863496376),(1615,140754200207544),(1616,1098981675319574681),(1617,9445746397715736682656),(1618,1153045214162182304),(1619,67102983767830900373586054),(1620,1035945575395221638),(1621,1035950524204638342),(1622,4686036006804967432240),(1623,7969822201690503454853),(1624,76473782561672966145056988),(1625,122601385640006),(1626,9335065929974743072916),(1627,9445872513900143747292),(1628,9445818459157528420528),(1629,4612194980716792520757),(1630,9408979019154983493822),(1631,4169450606599229276177),(1632,84122438541444),(1633,508960090381090833),(1634,7969822190145161461895),(1635,7969822190145161560199),(1636,38388006931716396070641746),(1637,9003042540049418068116),(1639,3689691126247949647876),(1640,2576145822525718206518734099038252),(1641,9003096601389706944685),(1642,1153058410180960440),(1643,1121527164602957921),(1644,121502545199136),(1645,1099008066954502308),(1646,9408961009155393331384),(1647,1139547611433148600),(1648,1080995317645303982),(1649,140204712829121),(1650,1076457625304793192),(1651,1121527164602982497),(1652,572019281391935567),(1653,563017029805056045),(1654,136904567349432),(1655,1153061707239137464),(1656,9408965514402811355326),(1657,9003042553245705347282),(1658,1031448024491663570),(1659,508966138433806372),(1660,563000535318634528),(1661,9445818456959444770976),(1662,52232909922324),(1663,9445818439364976746656),(1664,9187469459386929922181),(1665,544758000333941088814342766726),(1666,10773389469341865779204),(1667,232759024658543926704322306069),(1669,9445818456959444811991),(1670,120960776315013),(1671,8302034753247350358161),(1672,1108016365720846543),(1673,140203236540623),(1675,9445881521099398504670),(1676,8302034753247350358097),(1677,130857387704535),(1678,1031443076219551892),(1679,1153060608667254977),(1682,9445872510600803426485),(1683,626470506071762926246175490224),(1684,1148557008569901229),(1685,1787984030600568836),(1686,127008962683044),(1687,129757741752484),(1688,9335065929974743187604),(1690,1148557009711145135),(1692,1148557009375518910),(1693,1153058410180960472),(1694,9335174021313602404500),(1695,9445746397716005126337),(1696,9076798002144061571207),(1697,136903627808903),(1698,1080994217999245484),(1699,136905708200117),(1700,1121518367436087431),(1702,9076798001593970114695),(1703,1121530463808921815),(1704,9335151512112632447140),(1705,9076770979996205637767),(1706,1153045214564942040),(1707,9445746396616225063119),(1708,1153058410180837587),(1709,1153054011731607697),(1710,139102651064525),(1711,508960090515251217),(1712,1139546509908025497),(1713,7121289990348714901664),(1714,1085486271345229960),(1715,596756015677219643141009768580),(1716,118761685901447),(1717,15101255815),(1719,8302034753247350726816),(1720,572025879736934462),(1721,132506252247193),(1723,1153054011597390017),(1724,81919455436868),(1725,1031445275444158612),(1726,9003002018649833898131),(1727,77380144857966262831538351),(1728,138554573168781),(1729,1031443076219043987),(1730,1099005318040944804),(1731,8302025743848535875744),(1732,1153061706366836926),(1733,118761216065689),(1734,9445872495206566863053),(1735,130857387614374),(1736,8302034753247350751385),(1737,1153045214430691536),(1738,1013431976446263501),(1739,314467298897634611162333487129),(1740,1135039063399170237),(1741,9224385468831423414426),(1742,127008022667411),(1743,972886384318029989),(1744,7674768869354546274440),(1745,1148557009375502517),(1746,1153061708514320560),(1747,1153054009650970799),(1748,1153054011597381808),(1749,122602056712224),(1750,1031443076219535558),(1751,129757741613093),(1752,9445818463005751771311),(1753,1040432679999307911),(1754,563000534983155748),(1755,1108005919353659542),(1756,9076798003793396162710),(1757,1085491219751534728),(1758,125908376821907),(1759,7969822190145161576583),(1760,1148557009375502556),(1761,13503584177088541343783),(1762,1139547610426048665),(1763,118761216049305),(1764,468430992873914404),(1765,9335065929974743187652),(1766,9335178535360133562461),(1767,8412688191692588884104),(1768,972878685320454294),(1769,1013411081966788758),(1770,9224227824150620029075),(1771,4612122903329531928601),(1772,8744783630414852522182),(1773,1144046262788145329),(1774,1031427681311719605),(1775,9445872508952005894364),(1776,1085494516138762376),(1777,47834460635158),(1778,8818579613909079687364),(1779,1148548762367180998),(1780,1837528577726980174),(1781,1148550411634393254),(1782,10847153946333888954374),(1783,4612231016111485501508),(1784,1139543212715376833),(1785,1842018980395655174),(1786,563003285440069692),(1787,123709689569486),(1788,15101280465),(1789,999917878961578119),(1790,77380587633871626241040558),(1791,230282539526668469289428901894),(1792,9003024536647971258573),(1793,3689610048812018343940),(1794,1468229559052197894),(1795,9187577547977010069652),(1796,105007722922016),(1797,101166882259097),(1798,436900846270357521),(1800,3689691126249694732292),(1801,9445818456959444811936),(1802,125908511531156),(1803,140204444229813),(1804,626473226744648405331644784657),(1805,27204004159657838140555282),(1806,1040429932092973222),(1807,136905573982392),(1808,572025879535558743),(1809,139104395829441),(1811,960679253549839124742575448108),(1813,623995533130296754881231618184),(1815,125907034923189),(1816,67623992074276),(1817,3468379737510098706453),(1818,1031445275242807444),(1819,1108012517094113415),(1820,135255434215559),(1821,140204444393665),(1822,1067471872701530248),(1823,9003042556543770403012),(1824,1148554810352263394),(1825,1153058410315284705),(1826,9445818456959310102681),(1827,1080994217999302797),(1828,633901773527669423098173849748),(1829,1013411081966788756),(1830,828750302635278484),(1831,132506252263577),(1832,508960089911697440),(1833,9261364524271848161428),(1834,972865490711134356),(1835,9445746396616225054880),(1836,12839492372788973043793),(1837,4685909894469454929945),(1838,9445818456959310536864),(1839,4685909891720273322016),(1840,114905475432480),(1841,122609573044256),(1842,140754200223928),(1843,140754200223937),(1844,118760410251335),(1845,4612122914324849532948),(1847,9445872508951267483824),(1849,544996034964398118),(1850,544992186538844167),(1851,136348636741648),(1852,9799016580),(1853,1837521980522930254),(1854,1153060608130326709),(1855,454892702778163205),(1856,9408979023553500029150),(1857,121501739794452),(1858,633901773896676370955582980116),(1859,2990417),(1860,9445818456959444811989),(1861,423386199231766547),(1862,17115717215089039464917264092310323204),(1863,4169432590551519699012),(1864,9408839397120100843670),(1865,2535548814157015163209898149330948),(1866,563017029469773901),(1868,65289927187903518518485139),(1869,8301994206005149507717),(1870,1148544911861473446),(1871,1148555359436914863),(1872,84122774061188),(1873,9408979025203304448222),(1875,53332421533776),(1876,508963937866604583),(1878,2292169807269803029477903456124964),(1879,69826371084375),(1880,3763487110841554223108),(1881,38386900045993434027507756),(1882,1022438075987951764),(1883,53332622811168),(1884,1153054011596349489),(1885,1121530462130864230),(1886,9482747966750479745108),(1887,9187559531922454118424),(1888,126459139006569),(1889,191870819483724),(1890,37480131907821365780660300),(1891,7896165820435117408342),(1892,2271852729299684337512623165022254),(1893,1153058410180575358),(1894,261234070108037126),(1895,1148557009912447198),(1896,572017631654699070),(1897,572010485164728352),(1898,436899197473169440),(1899,136905774579814),(1900,1520397224468075519031094883529473915611323520839191822359),(1901,101166882275461),(1902,1067474069577007252),(1903,3542193746401240399948),(1904,30225359338372845508116486),(1905,9445800424966601416864),(1906,4686022496006420889679),(1907,32644834507263269157642261),(1908,1783478785128718412),(1909,13503521126143398363185),(1910,120960574496901),(1911,1108016365720846471),(1912,3763541157889266212870),(1913,7969822190145161552008),(1914,382835107062530056),(1915,309519165997544756920166334510),(1916,9408965514403885097150),(1917,107761266991175),(1918,828750302635278469),(1920,468429893160902701),(1921,4612122914324849532953),(1922,436884902143983641),(1923,68726725238869),(1924,1112492474403037348),(1925,1085491219550224520),(1926,126457193283751),(1927,69827377856572),(1928,140204444393656),(1929,2576175538225075449395465706487852),(1930,572010485164728400),(1931,34156176249234388490338350),(1932,549493033964593171),(1933,68723436593188),(1934,572024229798355023),(1935,68725584339012),(1936,382838957232390169),(1937,20272958258299030483378026887560445956),(1938,1837538473331581004),(1939,382843355748802585),(1940,69826370871355),(1941,1842033274382549031),(1942,1013430876733210772),(1943,68726725271643),(1945,15053106176229332729888),(1946,1842020078028251140),(1947,68726724976693),(1948,27203708975711765798461486),(1949,572025879736934494),(1950,15053052124237509902368),(1951,108307734503444),(1952,314474250221097398578958753868),(1953,8302034753247149424800),(1954,1139534415078768788),(1955,4575224926977527496773),(1956,37480869840641306955325488),(1957,4612235519711716900941),(1959,1010196855158192875277879296077),(1960,1819524072808636460),(1962,21103401209868102256751613842127110148),(1963,139104060448961),(1964,224853215207430),(1966,554003234286264358),(1967,4685981958661636603942),(1968,15052980065543490486348),(1969,468430992672546863),(1971,968375085693083798),(1972,968361891083763860),(1973,508963938873499696),(1974,508942496181723153),(1976,9408979023552627589310),(1977,1819487788455018533),(1978,123616465476733266517180420),(1980,122106193749516061940129836),(1981,14905261974123822055442),(1982,7423673912400549904965202289737766),(1983,441403896880578610),(1984,572025878461669447),(1985,572025877991931983),(1986,1842007436194955310),(1987,569517103277352646072343863432),(1988,15053101663283588055116),(1991,1567320846489067599),(1992,185597648134286818692051575238283742876854478375649284),(1993,98531217857769513719308294),(1994,68725584339004),(1995,17282012708760540060641942222846181380),(1996,563017030409134125),(1997,1819488887564034066),(1999,123709890969806),(2000,15101305038),(2001,240188478356786131135161884676),(2004,626471413061253009550160543838),(2007,30226281806164425760096260),(2008,3689691126247949672454),(2010,310765968152494085),(2011,3689740674640413638676),(2013,4612176961917619044372),(2015,1432205708694642746),(2017,2140056527769685770244),(2018,123709689569484),(2019,17114325164),(2020,454896551270391828),(2021,454899300049461268),(2022,1416234809803246058619917554695154723790725143),(2024,9335137992517052792985),(2026,1148541614803132566),(2027,6612379995671306050116424070217734),(2028,1148541615004565708),(2029,252569994591212212169598189574),(2030,68726725025851),(2031,1153045214564942032),(2032,2028481148843450010019420191252486),(2033,4095636601008636354566),(2034,1130473333042503774),(2035,508966138500735047),(2036,1837538475210555468),(2037,15053115172981817532478),(2038,314474250221092894978391728190),(2039,572019281391763503),(2040,314465183056003779485535461394),(2041,69825297096763),(2042,1148550411634647238),(2043,1319609671501783044),(2044,16980090944),(2045,1783494178157273166),(2046,1139543212245418148),(2047,68726725247027),(2048,7121289988698641997972),(2050,139105066926284),(2051,1157564208629153856),(2052,9445872500154973225120),(2055,1130537662728151236),(2056,141304223629408),(2057,9408979015306290380975),(2058,3689754181594427990037),(2059,1099008066954502340),(2060,108099036849946628),(2064,8412526029114077519893),(2068,1099010815599329453),(2070,828761848916770964),(2071,1040445326530584712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716816,get4 s2716816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1184088815f1091 0x10fc045848111d6 0x307a088c28b000e 0x3fc21dfc0bf08b6) (w 0x3bc42cf865b018e 0xfac1df890909ae 0x23a44a78e95062e 0x12040208bed0d62)) (q (w 0x1c07288eb087e 0xf841f6807c877f 0x132203ec37f1c0a 0x3fac03e8e8d0b2a) (w 0xc3428087ff199e 0x21e444181950d12 0x1d343eb845b01aa 0x4a409387410f1e))) (q (q (w 0x1d0c3bc9019029a 0x10fc24080410036 0x1c5f688eb017e 0x6c22d90191cb6) (w 0x23ac21f84810082 0x4441df800701ca 0x315443f407d8116 0x3ac47c88e0507d6)) (q (w 0xac41ad87d71eaa 0x115c43e891910f6 0x10fc24080410d3a 0x24241e1835311d6) (w 0x2fe4418689000e 0x1f5c3fe8fd709c9 0x1045f6874d1f86 0x1fe2158c43f0902)))) (q (q (q (w 0xfb61ba8ad10d6e 0x220c7fe80bf10fe 0xd6c43d81c31092 0x10fc24088eb0562) (w 0x22c1df83530516 0x39403e89090786 0x212205fc111000e 0xa2c47580bf021a)) (q (w 0x3e5c64d40bf8116 0x4d2158c43f1f5e 0xd6c76c83bf830e 0xac4196869d0026) (w 0x150c25d8849021a 0x44403e8909017e 0x1a7423d84570516 0x23ac21f84810082))) (q (q (w 0x217c00380e50116 0x1be4312833680fb 0xb943688aa71ea2 0x3d444af408b8d62) (w 0x98c3648f48817f 0x6e415d89470e6a 0x10d443f846101aa 0x5c2ad855d1062)) (q (w 0x12d4285869d09a2 0x1bb40cd845d10f2 0x2b6423040e590f2 0x1f4149843f01ca) (w 0xcda072c0070a26 0x9fc5244111976a 0x2432158c7310517 0x6e46e980cd01ea))))) (q (q (q (q (w 0x1c28988790336 0x15fc10985d08b2b 0xb9404586d10542 0x1f422d8595128e) (w 0x1ac474a87d91032 0x39400385170a32 0x3544a381b88b2b 0x1654510890905ca)) (q (w 0x144c43c819b00fa 0xf0c7a041b9800e 0x144c07285170372 0x4ec26341b9800e) (w 0x242406a82f300f6 0x10fc43c819b0372 0x3941a980070a26 0x84c00e8d048373))) (q (q (w 0xbce17286d10542 0x384a2cac5f90c59 0x2ed42ca887f0e62 0xba417086cd0f3e) (w 0x3edc112859710e6 0x1fe43ec81950d62 0x28b46cb84d10786 0x6e443c884915b2)) (q (w 0x142c03e8293087e 0x1c28c85170a26 0x1d0c7fd40e581ca 0x118422e80db01c6) (w 0xb3417983188373 0x1eb43ec87870f72 0x3a5422d84d71ff6 0xfac0dc823d0d62)))) (q (q (q (w 0x10fc2408041129e 0x36c07189f88373 0x288422f8ceb1fe6 0x253c020823d0372) (w 0x1ac447488eb0902 0x39403e8007087e 0x23ac3ad84608373 0x896072807d087e)) (q (w 0x32dc2eb8685201d 0x7419882a0859b 0x4347d88faf026a 0xf0c22d843f1f9a) (w 0x14bc1dc42f38082 0x1dc44d388fc8a5f 0x37fc392819505b6 0x3fb4179885b10ae))) (q (q (w 0x1042a183c309a2 0x3d7c7c7837e8b2f 0x3d4476687d50fe2 0xc5c1798dff05c6) (w 0x1c5f68fed0b2e 0x1042a183c300fa 0x394475843f0902 0x1e5c3dc831885e7)) (q (w 0x215c16688528b2f 0x6ec14f42cd90b6 0x3d4457386fc8ddf 0x1c1c1718dfe8e0f) (w 0x1041ba83c30fb2 0x1bf41988dfe8e0f 0x3bc41f183eb0aa2 0x1e443ee47078e0e)))))) (q (q (q (q (q (w 0x39a4240475b83a2 0xd4c072843f096a 0x1c1a3b8c07b044a 0x10426983c317da) (w 0x2f844f1887e8e0f 0x16c23bcc8731106 0x27440ed83e11bb6 0x1f8e1b9887d1de2)) (q (w 0x3d7c73d82371eb1 0x18843f18375132e 0x3d4074800b0ef2 0x251c43981a51c9a) (w 0x42c24080410e0e 0x1dc443c84d311d6 0x1c376843f024a 0xf0c0dc80e500fa))) (q (q (w 0xa1c18c4707844a 0x384c73788fc8ee3 0x1de60d0872904fe 0x8f47ed87c10ee1) (w 0x3abc1ad87d70df6 0x3bc4758837f0d6e 0xfb47ab85c11fce 0x220c1e1807d000e)) (q (w 0x150c072843f0902 0x21cc3bc887f10e6 0x220c11284d105e6 0x23ac087810d0372) (w 0x1e07287071092 0x25ac0c289c11061 0xdcc00388790976 0x116c38388490902)))) (q (q (q (w 0x11ec22b822506a6 0x1e072869d087e 0x28b40728d0711d5 0x1f4003843f08be) (w 0xa7410881ba800f 0x63c15d8e4c80fb 0x6e613d834c81cb 0x2cc2112c26915b5)) (q (w 0x12dc0a242f38e2a 0xd4c1d14145834e 0x16446c0803087db 0x1d22383c36b038a) (w 0x57c2404771821e 0xbaa0afc43f11d6 0x3742175c23d042e 0x136c22f47798972))) (q (q (w 0x1f8e0df89ec8f83 0x16ba3c0c2ff0f01 0x184c62147ff8c12 0x211e0ec86971d3e) (w 0x23ce13681d703ed 0x157a3fcc3550ff1 0x14c440f86e107a2 0x19222afc6bd0e1e)) (q (w 0x280436f826d0c1e 0x23f605c88408dbf 0x32da484c0631731 0xc3457f49478e4a) (w 0x25762f2820692af 0x81a4c1c1c312ad 0x1c44049af93da 0x377458589ae9377))))) (q (q (q (q (w 0x7d40fc82411402 0x27065378a66935f 0x7da2d5c6130b55 0x1c466049e384d6) (w 0x27e607b902c93db 0x359a516c3710751 0x7dc02b838f0766 0x29cc0e0826d18d2)) (q (w 0x244465082a90e6e 0x244603d823901ee 0xaa41208f0d1b9d 0x12e403d8e0b03ea) (w 0x1a0c54e86930cda 0xecc1fb8a2c94df 0x1d3c4884a2d98d2 0x19b434886930d56))) (q (q (w 0x2a7403d84b90cd2 0x26ec341847b08ae 0x2b8e6ed85ac9223 0x2a8a4d7c1c3135d) (w 0x28b41c7805501ee 0x26bc53781c118d2 0x244403d84b91b8a 0x24464dd847b08ae)) (q (w 0x28b643e8b8b10fd 0xec2537cbb50b29 0x1c7c3554aff8eb2 0x2ca634986a89607) (w 0x10fc06c80df1e45 0x1d405e800a966f 0xd6c1d2874300d6 0x1b3c2308ffb06a6)))) (q (q (q (w 0xdcc1bc8375166e 0x28c451686b10be2 0x220c43d888510fe 0x10fc488884910fa) (w 0x23d42598b310e42 0x26ec34182f31506 0x2a0e0358db2945b 0x31ec1d983710745)) (q (w 0xe2c2d882471bb6 0x2cde03581db13a2 0x2d3e348870b1371 0x21fa488c9111091) (w 0x1ac426d887b14ce 0x2e662898a2e94cf 0x1f0406a82ff12dd 0x2e64439872d0566))) (q (q (w 0x10fc441887914ce 0xa340de82068567 0x29cc533c2a70546 0x28b415989ba9733) (w 0x9d448442b39222 0x7e40d88ba69213 0x117c06a8b9904d6 0x61c661883100f2)) (q (w 0x1c4c38b887f10e6 0x21ec765888509b6 0x21e4341843f1106 0x26ec51689110566) (w 0x2e7e1ba84868567 0x21e40afc51302bd 0x1a4c66f8b36974f 0x303e1ad846097e3))))))) (q (q (q (q (q (q (w 0x144c26c8c199d1a 0x307e0c3843f1daa 0xcc5f8887d0a9e 0xc34473898b0016) (w 0x1bb4341845710f6 0x2e9c43c81870a26 0xab25d3cb4f110a 0x3c242b386e30362)) (q (w 0x1a9418088b90cce 0x22dc48b888b19aa 0x60476942ad8d06 0x2d543728cff09a2) (w 0xc0439186a50cce 0xd2248bc68310e6 0x3c2413f81bd1236 0x236c18086a516aa))) (q (q (w 0x2e9c1568917112e 0x244415986c9169e 0x26ec3418007145a 0x163c1b18d98855b) (w 0x19a478485930567 0x70c3418adf11ea 0x1d3e1cd874e9223 0x1aa40e18ccb161e)) (q (w 0x246248bc9b90d06 0x1d3e341856b0e9e 0x245a48cc5c91ded 0x70c34182a90cda) (w 0x10fc3e08882922f 0x245c43c80d5145b 0x245e15689bb1222 0x20a256fc7211661)))) (q (q (q (w 0x1ac03a800b13a6 0xab448b8829935e 0x245e33e89b4855b 0x1c22156c2ad10bd) (w 0xadc44049b58c2e 0x1a8a156c007055a 0x35525d3c6910e2a 0x30be3908bf18a02)) (q (w 0x217a621cc471679 0x12dc57e42ad855a 0x1b7e21386de988f 0x31362ec83630b21) (w 0x337262ac3271739 0x177c48d4c5d8d22 0x1b8e1a486e318d3 0x326e1038a650ffd))) (q (q (w 0x328627684fd0771 0x39e2665c2970b09 0xc5c0884ccd80ea 0x337648781488223) (w 0x12dc0a28cc71d41 0x19e0338cc4828b 0x2bd40a280e90016 0x16520a2c4b7031e)) (q (w 0x1ac4442459584b6 0x3416395887e998b 0x331415682e515ed 0x2e8a57bc7151a0a) (w 0x34161568cc585ca 0xe941d483f7071d 0x34262f785b09a0f 0xec25cfc519173d))))) (q (q (q (q (w 0x2bdc4414d159e6a 0x2a57bc87b1376 0x94c3844d2180aa 0xdac2c84d2382fe) (w 0x2bd40054d33838a 0x12dc69bc119022a 0x118225bc1951346 0x2d5a4d1c59306a6)) (q (w 0xec47ba8d4b803a 0x268c2b5887d173e 0xa7415082890362 0x2b6451984df09ae) (w 0x10fc25b8b9f9092 0xb9433f8293000e 0x12de442810b055a 0x2e7a027c2c1009d))) (q (q (w 0x2e7e1728293087e 0x15ac4d181b10541 0x268e172867f087e 0x195c568847f0b41) (w 0x268c43e85f1053a 0x13c43f8b9f07e6 0xab4172867f0d62 0x2bdc027c4b7110a)) (q (w 0x220c4dd872b0e2a 0x19743348592896f 0x2bde0e2836b1347 0x240a5cfc189083d) (w 0x136c15682e5157e 0x359e4dd84b710f2 0x91616084b90489 0x21e26b6c1891985)))) (q (q (q (w 0x3c0c42444b7896e 0x359c25b82ad1aeb 0x4bc0878c1e896f 0x153c0c382ad01c2) (w 0x12de25b8882983f 0x7726b3c0390b49 0x7760fc81f50482 0x13613983430099)) (q (w 0x5ba6cbc56b1c55 0xd0e13983430b6a 0x366626f84d7130d 0x12dc4dd872f10e5) (w 0x15e42304db390f2 0x2fae5f585d09ba7 0x77225bc4b710e5 0x365e33f81c51b2e))) (q (q (w 0x3d4074890d1239 0x66425c807b1556 0x373c1b984849bb7 0x1c46cb84b91556) (w 0x66408c81150016 0x42c15e843f08ae 0x26ec25b872d1092 0xaf40cc8778822b)) (q (w 0x45442489bb096e 0x12de0c28cc2822b 0xab408a8a871105 0x27646b941159b66) (w 0x15323bcc4351c9e 0x10c42b14cc39f26 0x311e1608c469b2f 0x15842b185251f3d)))))) (q (q (q (q (q (w 0x1c4928435194a 0x12cc4bc4db38a86 0x36cc4398a3309a2 0x6544dd8115055a) (w 0x37666ec8b1a9b67 0x2ad26d9cdb31105 0x2ad642489bb022a 0x12cc6eec5311aa9)) (q (w 0x341451984d1110a 0xab44dd811510fe 0x12cc5d3804e9a0b 0x26ec682887b0cfe) (w 0x220c55a8db310e6 0x2ad65508848809f 0x1a92682c9bb022a 0x19fc66a4db38cfe))) (q (q (w 0x382e78188789bff 0x21cc02782ad1a0a 0x61c2898c1e809f 0x13e0278882983f) (w 0x1c15e89250d55 0x24964dd804f022a 0x16ac56d81931749 0x335c2f78e2110ba)) (q (w 0x2a8442a8cd50cc2 0x17c471045ab857a 0x13c15e828a974b 0x33c2145c9bb022a) (w 0x9a418f8ef919c2 0x1a9432f8a4904e6 0x215c5d2885d0d22 0x16ac2cc8aa10516)))) (q (q (q (w 0x13c15e8115124a 0x2cc443c428b9376 0x13c15e81150b57 0xa2c07087c11376) (w 0x13e44182ad087e 0x27da08ac2bd1661 0xdcc684428b86f2 0x3ebc00e84608d4b)) (q (w 0x3bf44e34925853e 0xd0a4fbc1a51c9a 0x15041da84f5011a 0x1342da896d080e) (w 0x2644139827d0682 0x1360d28efd060e 0x236376847b13ee 0xd062c9856b03b9))) (q (q (w 0x280a1a1c1891209 0x117c001840789b2 0x2e22dac92508c2 0xb8c0dd496d8132) (w 0x117a4fbc29d053e 0x101a3fcc4610ff2 0x3b5479e44078002 0x338617183310f42)) (q (w 0x236c39485131179 0x29f2678c6c91126 0x7e070829d003e 0x118422f835b1f45) (w 0x1fc47bc4d05887e 0x34267a384e50bee 0x117c1ad8f351f11 0xeac070843f08c2))))) (q (q (q (q (w 0x1b2407088eb0ff2 0x1fe621f82ad009e 0x1d247e58f510df5 0x38421f846106b6) (w 0x1fe435b810f021a 0x34123fcc2ad11d6 0xdcc4b54e0f81c2 0x3896207855092d7)) (q (w 0x3ec2707c1871c1e 0x23ea714c10f021a 0x32fa715cbf1194a 0xc1c3dd4cbf84c6) (w 0xca454647bb834a 0x3542546c6970c26 0x38b634289470cde 0x2652734c2db02e5))) (q (q (w 0xdac1a04e6d84d2 0x36c21a0c1c500e2 0xbee17d8a0f173a 0xbec61b8b9d1b51) (w 0x17c79a42fb8bae 0x39e602f8a909ce3 0x144c707ce0f025d 0xa82746c0e1030e)) (q (w 0x1b821f8cb5707e2 0x1a142f18363201e 0x3a9610887b29d2f 0x1c8443c4eab858e) (w 0x2a22765c9bb009e 0x13c4dd8ecb0a26 0x35455789ba9513 0x3b66156829315b2)))) (q (q (q (w 0x13c4dd871f10fd 0x2a2654488ea9def 0x42c4dd82451091 0x3ed47d742459512) (w 0x3bdc21f8e8d08c2 0x61c097810d021e 0xab4765824501c2 0x26ec027870b110a)) (q (w 0x914432804e848b 0x283c61842459376 0x2ad44dd4865987e 0x39bc1b84a89848a) (w 0xe7c0f581ed1aa2 0x30c621a8b2718d6 0x2ae643e86931571 0x1204259850b17e1))) (q (q (w 0x1a8c3348c3106e6 0x21fc43c85ab0966 0x30fe33e843f08ae 0x3b2e02789bb048a) (w 0x1a4c4328373140d 0x144c2a784d10cfa 0x401465b4865887e 0x21ec17d8ef79d2e)) (q (w 0x1344432887d183e 0x91455a81870a9e 0x3b2c289804f1376 0x12cc69d42fb90fe) (w 0x43c1bc8ac6983f 0x3be61308ecc9d97 0x142c43c84b317e1 0x3bf64dd804f048a)))))))) (q (q (q (q (q (q (q (w 0x12026cfcd9f1345 0x11841a98d9f06e6 0x1fe4259887b0d46 0x2ad477e88790b56) (w 0x13c4dd867d087e 0x4d22d5ced9048a 0x4bc74684611c52 0x2a240c3854f09b2)) (q (w 0xab476c851305f6 0x390a17dc5ab087e 0x19f444288790d22 0x1fe67418dfc8b57) (w 0x38a62858d9f96b2 0x19f444286bd1dae 0xbec54480e1087e 0xab402789bb048a))) (q (q (w 0x3a3650786e49d07 0x61c741854f09a2 0x16ac33e88850d7a 0x26ec12282fb1512) (w 0x21f44428a8d009e 0x3a0e027824505f6 0x1a4433e843f1c51 0x2a2407088850d7a)) (q (w 0xbec15689bb048a 0x31dc6cf4e29809e 0x283c5c04d9f8d7a 0x10fc63b8d9f159a) (w 0x38444286bd0d22 0x19f412282ad1512 0x3b5e17d804f1376 0x38a45ac82511d45)))) (q (q (q (w 0x91444286910a16 0x383c4dd82fb009e 0x16ac0c38ed710fe 0x91417d8a8901c2) (w 0x383e156804f1376 0x142c5ac83290ff1 0x1af4348867d087e 0x1af42eb8e849c53)) (q (w 0x3a8c30b8c6e9daf 0x3a5c3728acd141e 0x38a476b854f09a2 0x1a4435e8e0f10f6) (w 0x61c7418599110a 0x10fc54480e10b56 0x13c4dd867d055a 0xd2a027c2fb048a))) (q (q (w 0x64c122ca490a3a 0x21cc28ec30705f7 0x9160d082448c2f 0xc7a544ccd510f9) (w 0xc1c4944c6f9a52 0x1c042028b589a53 0x246c1a64e0f8d7a 0x3a0e3c990089c53)) (q (w 0x329274bc2db0541 0x23ec7414ca58f26 0xee2652caed194a 0x181c2d844cb8996) (w 0x3a8e2ef831e9d07 0x118276bca81040d 0x1e45674ed98afa 0xaf439186169dfb))))) (q (q (q (q (w 0xaf4391851c8c2f 0x185e30b88729dff 0x81a786c6070c95 0xf64265409b8136) (w 0x3c8e30b89ba8997 0x245430b87bb10b1 0x34e475186449e63 0x164a751cb250c0a)) (q (w 0x22027a0c36b0396 0xc1448d4f4d8c2e 0x36143a289949ea7 0x1a141a681e904d2) (w 0x14764a4851c83d3 0x117c6618df30fad 0x19842d64745887e 0xd3437286390cba))) (q (q (w 0x154418986af0302 0xfac1f18ed10dee 0x136426986e71de2 0xdcc020874509a2) (w 0x10fc2898a0711d6 0xd8c6d483b88c73 0x26562c686bf04f6 0x2b8a6a8c6851aa1)) (q (w 0x1b941a6865d0cc2 0x154418986af0302 0xfac1f18ed10dee 0x13642698ef107c2) (w 0xdcc020874509a2 0x10fc2898a0711d6 0xaec3dd4ae38dda 0x36a64b881f68f77)))) (q (q (q (w 0x2c1461b866f1329 0x32f24cac5d70d0a 0x184c2d74cbd8c26 0x25c453281f09be7) (w 0x15ac71781c30fc6 0xdac0e28d8492e3 0x13608c804c9c5f 0xaec388872908f6)) (q (w 0x42c4754f5580f6 0x39360748e4d1eaf 0x1a147178f550015 0x69415d85131c9a) (w 0x1c9c59f872910f2 0xf6c02689c69c9b 0x69415d87110e52 0x1a14717807b08f6))) (q (q (w 0x3934574856b0fc6 0x3d3442487110e4e 0x21f41838f230a3a 0x120c085808c8a3b) (w 0x231c03d8729087e 0x23544dd85b7122a 0x3cc439388db19e2 0x147430b86c910b2)) (q (w 0x215c4ca8852811b 0xf6a463c7bb0c2f 0xd04139800b01d2 0x11ec0cc8991009a) (w 0x1a1415d87290e22 0x1c9c42b88c500f6 0x1c2dd85b9118e 0x21ea026c51d011a)))))) (q (q (q (q (q (w 0xc1c026408d8bae 0xc1418f8cbc809b 0xa247d74305965e 0x21fc4ca887a863f) (w 0x134c7f186f68683 0x117c3298a0706ae 0x10fc4ad89251f5e 0x6e648d81b886af)) (q (w 0xd0228ec63910f9 0x21fc003851d0b72 0x277448d451d90be 0x1e4c43c834d086a) (w 0x39b41a6463984fe 0x147431c887e918f 0x1344185891a8a3b 0xd2467f81810a9e))) (q (q (w 0xc2e43f827f055e 0x1474185879319fd 0x22ec15782449323 0xc2e28e830b1322) (w 0x1c42f8ae311c5 0x256c7da8cce8a3b 0x1c2dd851c9323 0x246c0f4451d8c42)) (q (w 0x13443c98a1703d3 0x15ac34287e308be 0x1c21f88e3167e 0x14763108a390a3a) (w 0xabc4718971167d 0x1c310851d12e3 0x3a8c43e430b8616 0x1c2dc851d910a)))) (q (q (q (w 0x132a4ddc87f0682 0x24a44b087031c1e 0x1af434b868518de 0x188444288e3167e) (w 0xc2c00389bb0997 0xc2c28986388617 0x1f8c0f4463990fe 0x1e4c43c856b048a)) (q (w 0x144c21f88e3167e 0x18e400386210616 0x16e428e8b3e83d3 0x3d340f480070ada) (w 0x132c1a04245809a 0x3d340f48007048a 0x182458841e9809a 0x7a618381e8848b))) (q (q (w 0xc2e00385bd17c1 0x1bdc2ce835710f1 0x43c08689250ca6 0x1c21f88eb0902) (w 0xc2c51c885f05fa 0x1ca47a6804d0d92 0x16ec461404d83d2 0x25c402642fd918a)) (q (w 0x7a43938f4d000e 0x7a43888884809b 0x1824597404d809a 0x30dc13d41e98c8a) (w 0x136026887284f7 0x37ca185c3831d05 0xd0634b820714ca 0x3c321abc3631415))))) (q (q (q (q (w 0x134422e44cb8846 0x13d627a86e48a3b 0x344231cc5df040d 0x31dc50746458c0e) (w 0x175c34286bd12c2 0x1bdc18a8ae6918b 0x231444249618df6 0x25c621280b2918b)) (q (w 0xfc24ddcbc70901 0x10846ab49c7821a 0x285e20885509417 0x33c0ab8b970211) (w 0x179c10e822902de 0x3cd479e45e78322 0x303c0c3812f1daa 0x178c7424a39887e))) (q (q (w 0x2576360895c95c7 0x16d422f840708c1 0x144c18b8ce0880f 0xa722dac04d05ba) (w 0x2ba66688a8505c6 0x43457485b507e1 0x3b5409784d9021e 0x13421f8187144a)) (q (w 0x339c43e45b58a26 0x283a574c5ef0be2 0x2f1e7248b97951a 0x2e5e2688b970dc9) (w 0x1b9a607c3d1103d 0x257650786e512ba 0x18c2607cc0f0dc1 0x96c5564c378dea)))) (q (q (q (w 0x2576280895c997b 0x1424217808707bd 0x164a667c5e306c6 0x1cc1b581430056) (w 0x2e0633e8b8099a3 0x3a4256bc49b15ad 0x1a6c5fa4ce18a66 0x339e33f8d3a97eb)) (q (w 0x39ba678c68d1a49 0x65424a4cff8e4a 0x344603c902e892b 0x5a11cc2b50471) (w 0x19f45804017835a 0x2c0633f8e42835b 0x2eda692c68d1e81 0x14f461e4bb78e4a))) (q (q (w 0x174e10785d2987b 0x15d258ec5bb1639 0xad44c14575855e 0x244656f89109307) (w 0x1de26abc0750e0d 0x1a144ae4779896a 0x41e347810692bb 0x1e024c4c66d1311)) (q (w 0x2edc6934781855e 0x2cd61928b349a4f 0xf6a36fc7250dbd 0x4e409d43db8326) (w 0x4ee3928c308273 0x262a618cb511d25 0x17a24c5c689061a 0x11cc1ea839b11e6))))))) (q (q (q (q (q (q (w 0x340c111828d040e 0x1ba433c84770b16 0x1a2428382a70ce6 0x23ce18681050546) (w 0x3ec2678ccf11cf9 0xadc4884d038076 0x24260c889089223 0x2cd23c0c1930f01)) (q (w 0x1c8460f4b358e36 0x404c6fe4df38cfa 0xc4c7824e4396b2 0x31061938c409c93) (w 0x393650588fb0ab1 0x2892736c71f0571 0x1af4026867d172e 0x184c3fc4b978e16))) (q (q (w 0x2e5c2858ecf16b2 0x212443c86bd0e16 0x19f421f82c1110a 0x245c44247f98d26) (w 0x26ea3fcc7f9122f 0x193437081ed07a6 0x367c566842d0bba 0x1af4348867d087e)) (q (w 0x283c62949bb8e16 0x142c59e85df172f 0x16dc43f8c771376 0x13c38586bd0d22) (w 0x17945cb49bb809a 0x2b345ac8329167a 0x1c2c4dd887b15c6 0x221443e86910d7a)))) (q (q (q (w 0x245c3fc867d087e 0x1c842a185aa8ff3 0x28e42da45ab8ff2 0x18e22dac513009a) (w 0x18e637286e70d82 0x269c80247f9941e 0x3b5460c49178dca 0x43c21f8a2509b2)) (q (w 0x26ee2898187025e 0x369c4dd8ef710f5 0x219443e87f904da 0x13442da887f0e3e) (w 0x19f42898187144a 0x282c47d45b5809a 0x21ec571850117e2 0x2ae461f86670b6e))) (q (q (w 0x21e455b87210d46 0x212442f804f0b6a 0x13433e843f0582 0x217c2da887890cb) (w 0x33722dac86515be 0x16dc43d8af7031e 0x1ec38f887d10fe 0x13c6e28a9d0972)) (q (w 0x13433e8849156a 0x13e2d585b510ca 0x153a2d5cb4f1109 0x1c7c66f866718e2) (w 0x21fc2dac513056e 0x1ac4d78b3690cb 0xc344c588e70016 0xadc5a7845711cf))))) (q (q (q (q (w 0x20a443d45b58b6a 0x16d443e82ad0b6e 0x61c15b829310ca 0x2b7c2d58879009a) (w 0x16dc15645ab856e 0x16d643d887f055b 0x39b425c89831d76 0x19f415b82931092)) (q (w 0x2122027c04f0b56 0x315438245ab8582 0x1fe2414c60b1b4a 0x19bc374486594e2) (w 0x13c440498389a2 0x16c41fe861c809f 0x76c02c8b17074e 0x403c37440598716))) (q (q (w 0x3ac21fec4d106a6 0x18b24d7c5f70be2 0x310469c49bb842e 0x282e38686bd151a) (w 0x2c8a512c7491ee5 0x328a51cc53f0c22 0x16c1d14ab58a5a 0x14fc19489b49573)) (q (w 0x25c604c8970936b 0x13a51cc3831471 0x10e477e4adf95b2 0x2bde38f8d3a95c7) (w 0x13a49ec67d1279 0x1a7a55fcadf157e 0x3545818cdf061a 0xab443d469f856e)))) (q (q (q (w 0x239c151887d0386 0x115c34f887f061a 0xadc149804f01aa 0x13e4408abf169e) (w 0x16ca156ca0114cd 0xff422f469f83c2 0x25aa1fec43f12b6 0x239e2898a07030e)) (q (w 0x1aec4b5c33114d1 0xfac2a886f70dfa 0x120c503804107c6 0x3bc2534c43f0a26) (w 0x1043a284d909a6 0x281c534843f0906 0x1ba23a2c43f0a26 0x14762eb86850a3a))) (q (q (w 0x1bdc32986bb080d 0x23ac020859d1d5e 0x10fc2898a0714d2 0x10846c34407800e) (w 0xd4c186851c957f 0x2b7e1c5800a8a3b 0x28de5ce8a370681 0x345c1938de70a6e)) (q (w 0x1af43868d390c0a 0x20aa58bc8851607 0xc9c5ce82070bbe 0x22143868d391a6a) (w 0x378a193cb170cd2 0x16e4435482b86e6 0x3234003486990d2 0xc9c43d8b17809e)))))) (q (q (q (q (q (w 0x25a64b488b8864f 0x3c923bcc19b0ef1 0x3e446f184811e6a 0x117c1a983c306b6) (w 0x10fc22b80e112b6 0x1d1443c4b378d3a 0x134193885f0b32 0x2cdc3bc8848967b)) (q (w 0x1c942a1804f0d92 0x217c1938b3d0b32 0x2c5e58b8b3790f6 0x2c5c4618407116d) (w 0xc9c0038b3710d2 0x2a12203c04f009a 0x6041988e130a16 0x4344c8801f07e2))) (q (q (w 0x3edc1e184d1021e 0x4084429895b08be 0x21a421f8b170ef2 0x1341938007166e) (w 0x7e2038725009e 0x1c942eb85011bbd 0xb6c01b89c6880f 0x61c1fe8135025e)) (q (w 0x1a142b6843f01c2 0x370444243fd809a 0x7c21f845d09a2 0x221438688c490d3) (w 0x21a41a9858d0cd2 0x21a600f85d70d0a 0x1aec22f8fe108c1 0x281c53484830082)))) (q (q (q (w 0x15b421f851307fa 0x167424043fd809a 0x175c1fe88788d77 0xff642f8869003e) (w 0x2edc434c26d12b9 0x7c1fe88c58e4a 0x378407b8b98803f 0xab21fec2b500f6)) (q (w 0x16e442a42ad8d12 0x239c424495d90a6 0x11ec25d895b06a6 0xff434e843f08ae) (w 0xc9c00f868910f2 0x21221fec04f009a 0x1ec6f048e782be 0x239c15a82ad855a))) (q (q (w 0xff443c80d5003e 0xf8c6824327864e 0x4d450385511a06 0x4bc2a7810d09b2) (w 0x144c21f818712b6 0x1c1938ec087fb 0x19bc28e4327809e 0xc9c0e18d511ffa)) (q (w 0x81a193c01f087e 0x14763448a0116ea 0x140428e826d0489 0x1c9400f843513ba) (w 0x13c0038ec1064e 0x2c1436f83b8848b 0x354427684fd0cde 0x1c9412281c31c5a))))) (q (q (q (q (w 0x1a00fc01f064e 0x13c00f8245967e 0xbf65a182fc864f 0x1b7e33786610dc9) (w 0x21ae43685bb10d5 0xee4005845514d5 0x1a5c6898341161a 0x38bc1ab88850d7a)) (q (w 0x1664342804d0e8a 0x21e4193856b0fc6 0x13c00388e310be 0x7547a84745803e) (w 0x23ac2408a850082 0x221468483af0a2e 0xa7c16d82e312ce 0xf0c6c281b10542))) (q (q (w 0x117c1a9887f09a2 0x7c21f86c912b6 0x1a142cc87450a86 0x2b64026c04d064e) (w 0x38bc487834483ab 0xc9c342874503aa 0x238c42f804d01aa 0x136027801f000e)) (q (w 0xc9c0268f3f1245 0xd1603d885683ab 0xa3c0058a651c6d 0xaac717866d051a) (w 0x1f8c0e18685061a 0xc9c02680d50ad6 0x7c00388e303aa 0x2ff450e401f809e)))) (q (q (q (w 0x4ba027c653009b 0x6dc01341d5821a 0x1202193cfcb0542 0x1f543ec8e050982) (w 0x239e08784828e8b 0x26463ec87450982 0x3d4419c49c7881e 0x29a63908936943b)) (q (w 0x29ae078844f1331 0x347a58bc72319a9 0xc144944b378a0e 0x11143a689c4967b) (w 0x15442078eb1140e 0x11145034b438a26 0x1fe4138834c969f 0x397c2a84b59860e))) (q (q (w 0x2ede7df86f6972f 0x153466184451389 0x16041e184e69833 0x26bc5038655088a) (w 0x30fe00f86c90c56 0x3ea427389af169d 0x152c61f85c10b8a 0x1d343e887f51832)) (q (w 0x7c36487410e7a 0x121c4d789508a97 0x4451247f58a26 0x140c1dc49af858e) (w 0x8f43a34a2589e2 0x1c3446047b18f62 0x32f419d4c198e4a 0x31067a88c3f8672))))))))) (q (q (q (q (q (q (q (q (w 0x2640848a110771 0x2cc0ab81530bce 0xc3c042816f02e6 0x20c081817282df) (w 0x284601d8eb08bcf 0x7c476d82230399 0x80610087bc98a7 0x7ca3dec243040d)) (q (w 0x290210ec223043a 0xc9a111c693003e 0x29ac0054a4184b6 0x1641d4836918ab) (w 0x292c206883100f2 0x42c256887f0aa2 0x144c0c3801f10ea 0x1c2c38f812f110a))) (q (q (w 0x21e443981870446 0x88e00f897f1102 0x21d4534c69314d1 0x88e00f82231102) (w 0x220458bc2bd162d 0x88e00f897f0446 0x28ea130c2611ea1 0x16124bfc56b038a)) (q (w 0x28ee00880130ff6 0x3aca638c66f1bf9 0x48c2c28583078a 0x194c32b8295150a) (w 0x3b447578b5a991b 0x1d0c3cd85f90b2a 0xb746468e7f1e6a 0x2d6e087810d1f96)))) (q (q (q (w 0x43c5ad8a41066d 0x87c1034a418b7a 0x2d6e5568326843f 0x323618b8331064d) (w 0xcc4097810d0ee1 0xcf23b8c29d1cfe 0x2b32130c33904c2 0x2cf45c885038a06)) (q (w 0x32f6442892d0d2e 0xea429283610771 0x10dc253855b157e 0x6040c1805b1062) (w 0x21d427c812f0262 0x4c2c24cc3803e 0x4d432b82950b0b 0x323419387710e92))) (q (q (w 0x2cfc52083171ea2 0x3f2c087810d10fe 0x19c4658429590f6 0x10d472685dd170a) (w 0x1a1c25382950e4a 0xa5600f887509f2 0x1a5c38785311c85 0x7ec55647718d7a)) (q (w 0x1d24520cc4104c2 0x2c58480589883 0x129c67a866b089e 0xa544bf856b0216) (w 0x1a1c27c8771110a 0x7c43a88731986 0x1dc44428295080e 0x21d434384f91986))))) (q (q (q (q (w 0xa5642f8873003e 0x144c520840f0e89 0x18412c8f04880f 0x1d243a98b5b1ea2) (w 0x39fa5adcfcb0e82 0x61c7e58b5b009e 0x13c4a1887a809f 0x154475b840710fe)) (q (w 0x1a1c2cc8e5b0a26 0x43409a801f10ea 0x13e0c3812f021e 0x2cfc70c8a3b0ea1) (w 0x7c43a868710f6 0x13c4267440790fe 0x2b341dc844f02b6 0x2c341ab8d130016))) (q (q (w 0x15ac3f1897f0682 0x7c43a8687080e 0x56e35e810f021a 0x31dc68b850318e1) (w 0x140e3868b031a72 0x221435e869702b6 0x61c0978135009e 0x1a1c439829510f2)) (q (w 0x88c42f801f10ea 0x150c2538ca4809f 0x56e2a187930e52 0x26ba14ac01f10ea) (w 0xec14e829f047a 0x23fc4a884470646 0x22142898483090e 0x7c43a813119c6)))) (q (q (q (w 0x1bdc3d882ec91ff 0x195c1438a851e02 0x6dc73f82a10ca6 0x1b2443d8b3f0a96) (w 0x141c7fc887f0d0e 0x152e289801f10ea 0x38d40bb80f116d1 0x34441dc844d02ae)) (q (w 0x1f8c1b383571236 0x179c442854b0ad6 0x20c47fc8ce30a0e 0x1a1c2cc8181030a) (w 0x42c196801f10ea 0x21e447f810f021a 0x1efc5db4177852a 0x1d147f98653150a))) (q (q (w 0x4420782a1053e 0x2d0c2a8854f1d6e 0x1a1c65e454b8a26 0x2cdc6348b588f63) (w 0x6040bb87270a0e 0x5de00f88750d0e 0x18241038b2f16e9 0x2f8413f864b13ba)) (q (w 0x1034268854b10fe 0x5dc09a85510a9e 0x43408787b10a26 0xcb414a887911fe) (w 0x217c43a8687009e 0x166400f86c90446 0x5463bb8150809f 0x21220bbc2870539)))))) (q (q (q (q (q (w 0x3c4549404f809e 0xa84105833c8447 0x1b640be429585c6 0x1b663498a3c8a97) (w 0x3a3247fc07912d9 0x1b624a1c6870a0e 0x26be34386d98e16 0x20924eec1d90ff1)) (q (w 0x129c6bd4825894e 0x28f627c88251477 0x13e451d80d51049 0x3d12412c04f01aa) (w 0x65472e4a938ce2 0x21e44128b0389f2 0x2d661b683b8904b 0x209600f882510e9))) (q (q (w 0x154475b89c71481 0x21cc43f81871cb6 0x314a4e3c5130b32 0x1fe44ee85d704da) (w 0x1a1c16185071bbe 0xce23fcc825138e 0x1fe443a4825830e 0x49c62047f9803e)) (q (w 0x271e06b80dd021e 0xb0c51d88271011 0x1bb439c850101aa 0x2c24eec04f0ff2) (w 0x2c621b816f159e 0x29043a4805d106a 0x37406a805b0256 0x5be0ca850101ae)))) (q (q (q (w 0x60c41a80790161 0x140406a816f0266 0x7c45089c7032a 0x1ce44ee8887009e) (w 0x2c63fc86ed003e 0x1fe405886212021 0x25441f58a108163 0x35c06e8129090e)) (q (w 0x2d3c72c416f8a26 0x3cd43eb87fd1c0a 0x396c0b78133021e 0x1b2443981870aa2) (w 0x144c06e8599003e 0x1b92058c04f0162 0x21e47fc85071526 0x13c06a8687065a))) (q (q (w 0xe442d647f98162 0x11dc4cc86f70bde 0x1b9433386710d5e 0x1a1c7fc85070dbe) (w 0x2d0a36fc513065a 0x35c06e810f024e 0x2c436f87f892a3 0x7c43a804f01aa)) (q (w 0x1b7c39488788dbf 0x119c41847f98162 0x10f40c284771332 0x1fd424181330066) (w 0x141c43f895102de 0x3542cc8687060e 0x144c39380d701ba 0x13c00f87f910ea))))) (q (q (q (q (w 0x2c642f80b10dbe 0x141c35f844d14ed 0x119e534887882df 0x144c241843d1c0d) (w 0x21fa233c67d08ce 0x3542338873138e 0x2c4027867d162e 0x119c2568af688cf)) (q (w 0x21d4058867d0a0e 0x13d41dc40b1803e 0x2c6058885e88cf 0x221227ac4f90ee1) (w 0x1c3c51e46df8162 0x1fd602780d50dbe 0x1fe635e8a8d1285 0x21e24a8c1590771))) (q (q (w 0x1a145e347f58fea 0x1c3c2808771032a 0x7c3fa88a71136 0x1dc602780b101aa) (w 0x306458187f91181 0x7c43a80b10ee2 0x25c19482548ee3 0x95630981d904d6)) (q (w 0x28423fac19116d6 0x121624184850a22 0x283c472821d0bd1 0x38d41c883611d3a) (w 0x1af434384771332 0x11dc4cc839b0a0e 0x5c210ec5070d0e 0x283c0a988e51c8e)))) (q (q (q (w 0xd8441381d90016 0x11dc71a821d06d2 0x5c628386bd0d0e 0x61c0998485087a) (w 0x21cc67182c30b32 0x25f4055421d99c6 0x21fc131841b0686 0x1d043fa87631062)) (q (w 0x43c094812710e6 0x35c06e80d5043a 0x13c3b88ce30a0e 0x4a600f88750dbe) (w 0x4a436f870d0ff1 0x3b3a094c01f10ea 0x1b7a10ec6110a7e 0x119a242c129135e))) (q (q (w 0x2a3410e8a0f1702 0x229c38586bd0cfa 0x4a4058801f090a 0xc4c7b6882e8253) (w 0x18441c187091646 0x2a10ec86d0d2e 0x133c413836902ba 0xee42268e3508ee)) (q (w 0x140a0aecacd043a 0x386210ec6970d7a 0x20bc33a8357151e 0x1af43fa817102ba) (w 0x87443684f510ce 0xb0c67188610a0e 0x218c02780d519c6 0x2c4438801f130a))))))) (q (q (q (q (q (q (w 0x21c2027c12910de 0x218c4c2804f0db2 0x13e00f80b10252 0x145c058c4450905) (w 0xee40ca8abe8253 0x5c6027884882bb 0x2ca10ec19116d5 0x4f402c40b38126)) (q (w 0x12ac07680fd0016 0x66c6df405982e2 0x3b425580590016 0x2a02cc17101fa) (w 0x113c65a8143004a 0x50c03484ab1a62 0x5c402c819b0956 0x5c407c880880b3))) (q (q (w 0xf341fd83b880d3 0x5c408c8068827b 0x3f4486405980b2 0xaec3b3406981da) (w 0x16602c887881fb 0x66c39284f91c89 0x1660b880590233 0x1b9c36085df0371)) (q (w 0x16443c41b98dca 0x119e1608b28879b 0xf3600f83cd10e9 0x11ba076c0ed08e5) (w 0x11de34384f1089a 0x6ea242cce31121 0x29c44a14015802a 0x1af463a8acd09eb)))) (q (q (q (w 0x141c0c981b88a07 0xd220dcc3070d0e 0xee22f4c27f055e 0x6f415246d989e2) (w 0x1b8c48d8673055e 0xc0413f82af0bd2 0x19ce15e8db28bd3 0x241c40f83d508e1)) (q (w 0x18e236fc6bd0d0e 0x36c45974639965e 0x3fe448b46e384fe 0x303c25589ce8ee3) (w 0x1fd627c86870d7a 0x1fe625384210ab1 0x209e253842b0ab1 0x12a43438d591a79))) (q (q (w 0x1a1c0b18966905f 0x9c4597486189f2 0x50c2278cc090c7 0x243c2578eed08e6) (w 0xa5c5e848679dda 0xa5e19e83270ba6 0x174e07c850710cd 0x265c56882d10631)) (q (w 0x21b62578d1c90cf 0x1fac3a48e7917bd 0x9e418b8187155a 0x21be2228483021a) (w 0x247a273cec309cd 0x30a2438c5f306ea 0x144c5cb49079322 0x265c11b8866922f))))) (q (q (q (q (w 0x8f430048679ebe 0x1944191897d8dee 0x120c0208ef0930b 0x3e423849918902) (w 0x26be1b384af0a0e 0x271e343818f0ba5 0x1eea4e7c7270371 0x17c475747bb8e4e)) (q (w 0x174e34385d293bb 0x1b2444b8bef0a05 0x68c4184a118c42 0x29a63938d76947b) (w 0x29a44a283671b8d 0x12bc1d44a8d8bae 0xd16092834506ce 0x2a3e1b384af1b8d))) (q (q (w 0x3702549cce310e5 0x1c3427a4b438a0e 0x140c2424b4f8d7a 0x121637686c917de) (w 0x67403c8acf165d 0xf1c273419d9252 0x35c3a649298c56 0x26cc4984b5b81ba)) (q (w 0x25b6212896c9263 0x24c2432c70d10c9 0x24c6082830d0322 0x17a2494c9290aa5) (w 0x2fbc0dc45e98e4e 0xe8a0dcc6c9112e 0x11f42d04b6986ce 0x271c4244b758caa)))) (q (q (q (w 0x21cc0ce88309703 0x111c06e8750833b 0xde4241812f0266 0x106c0ce4bb7890e) (w 0x153c20684d1090a 0x1dc20cec6870aa2 0x2f8431c827f1b4e 0x1344364887310fe)) (q (w 0x3745f244858a9e 0x153c241812f088a 0x1a1c24247719d6e 0x1ee475787ac890b) (w 0x103c44288670be2 0x6742a88eb7090a 0x6764e3817110fa 0x21fc242c70d0a05))) (q (q (w 0x104401d87708a07 0x15445db8133090e 0x35420381348823 0x18840c88acf16d6) (w 0x3b12203c10d021e 0x2da41b98481088a 0x1b244188079080e 0x13442068eb7003e)) (q (w 0x103c3438e190a9e 0x2edc203cb810aa2 0x67434385031c32 0x39a281c6bd1702) (w 0x121c007803b088e 0x39e099812f0906 0x191a241c50310bd 0x196c12b8297011a)))))) (q (q (q (q (q (w 0xc5c2f7859f067a 0x9e4757886f0902 0x2fb476284450986 0x3adc442887f122e) (w 0x153c208810f081a 0x236364801f0aa2 0xa5e54881b70b09 0x101a046c08d1701)) (q (w 0x23420888851fca 0x2f7a046cb810d92 0x2f143f48f011916 0x217a203c65b0f32) (w 0x21f40ce8483011a 0x1802046c9c702e2 0x67613c8eaf062e 0x3cd400887fb0ed1))) (q (q (w 0x1046097813508fe 0x120e286851109cd 0x140e28685111251 0x3dd2208c7950821) (w 0x104620880dd01ae 0x104428689c50a05 0x6e446c441196ea 0x144c54988848373)) (q (w 0x142c5a74503811a 0x180643f808d0b0b 0x2343b8c5131109 0x10947c346018c02) (w 0x6440b783670772 0x95c418887b00f2 0xf1c1dd863317ba 0x11ec2a984830786)))) (q (q (q (w 0x386428589c702e2 0x180428186870d7a 0x5be364801f011a 0x189c3ec8aad0679) (w 0x10442fa816f082a 0x1434288801f0d92 0x18045c08503011a 0x21f442f808d0ee2)) (q (w 0x33c2046c9c702e2 0x5be43f808d0e1a 0xeee0468cd91265 0x1af470c89311061) (w 0x21cc2a784d102de 0x5be04686870776 0x21cc1ddc2af11e5 0x101c43d4411811a))) (q (q (w 0x26cc24083170b3e 0x111426182791d5e 0x2fb47628105061a 0x3adc2a88885122e) (w 0x39c086854f09a2 0x234149816f0822 0x101e5c086c9003e 0x245c2f88eaf1d89)) (q (w 0x153c75b8885080e 0x7c364816f0aa2 0x1046186808c880f 0x16040d883531361) (w 0x1a1c37485c117a2 0x4bc06a85070ace 0x120e0468b810822 0x1eb41ac85c517b9))))) (q (q (q (q (w 0x4343b4878f0e82 0x159c241847f021e 0x2e04203850d0a22 0x19dc08282aa86b3) (w 0x21ec0e1841113be 0x1a1c2c2887f06b2 0x221435e808d080e 0x34b21acc4070a26)) (q (w 0xeec04644078386 0x3abc11e89068777 0x7c3648ec504f2 0x153c2a8891706b2) (w 0x2e040b788851d6e 0x188439c8cf08823 0x1a740b783bb0822 0x8720b7c08d0a86))) (q (q (w 0x38644188507020a 0x1af474f887310fe 0x144c44287b11416 0x1a1c43e816f0a16) (w 0x2c82046c359011a 0x2f840b8887d0be2 0xd1c463840d055e 0x18c049891b0172)) (q (w 0x221400585131212 0x338c2f3822304fa 0x21cc7fc88310a0e 0x6044e386870d92) (w 0x2e040468185030e 0x16ec4e788d8811b 0x10b436c416f811a 0xd9c53486e3059a)))) (q (q (q (w 0x1eec4ae86170bae 0x16ec2cc86c90e4e 0xd12166c08d0b72 0x166442b82fd1cc2) (w 0x11dc1dc43458b76 0x2a341b38423085a 0xb344258945111a 0x2342dc801f068a)) (q (w 0x5be671816e859b 0x144c0b78a111121 0x5be04685bb059a 0x271c166c17110a9) (w 0xe920b7c16f068b 0x1ec6de836715be 0x6e21acc97f095e 0x3aba0dcc08d0b76))) (q (q (w 0x1034273864b0bde 0x2e5c2a8854f1d6e 0x9fc39381b90a26 0x234471801f0d92) (w 0x338c0b78125009e 0x5bc092804f10fa 0x3704760416f90e6 0x6e62cc854f09a2)) (q (w 0xb6c2a98eb90679 0x175c6e08b0509a2 0x234760870d0d7a 0x215a1ddc59902de) (w 0x2342dd83bb138e 0x16647604345868a 0xeee424808d135e 0xee4005844d01d9)))))))) (q (q (q (q (q (q (q (w 0x3bb41b0838b0706 0x103426883a9074e 0x12bc03d85510a9e 0x1a1c43e88850a26) (w 0x3b61dd82cd068a 0x2340dc850b09e9 0x281a0dcc70d0d7a 0x139c2228eaf0b3a)) (q (w 0x144c48b8e5b1d6e 0x5bc00f86c9110a 0x21fc0dc808d01da 0x494027887d0b76) (w 0x3ff2076c08d01da 0x166476081c306ce 0xab20b7c0ed011a 0x17a443940ff81fe))) (q (q (w 0xab607686870373 0x21f407fc2b501fd 0xb360b780ed1092 0x5bc0768a0b10f9) (w 0x26140ce8990868b 0x3adc08787451042 0x144c72d80e70aa2 0xb341a28885122e)) (q (w 0x7c310816f055a 0x277a073c0ed0526 0x70c18082af1616 0x16ec17e889102df) (w 0x5bc17e419d8b32 0x5be203819d111e 0x67642a85bb10ad 0x39c4718407167d)))) (q (q (q (w 0x2232073c08d01da 0x212a076c88f0b72 0x175c59b42ad939e 0x1b244398be11d82) (w 0x5c2166c621011a 0xb3407381810ba6 0xd1407f82ac868b 0x6e402742ad859a)) (q (w 0x1a1c16682ad024a 0xe9c0288ca8809f 0x12bc03d8439152e 0x21220dcc95d1076) (w 0x61c0c481b9135e 0x11ec04680e70302 0x271c0b841b9809e 0x3fc42442ad8372))) (q (q (w 0x13c0c381b9055a 0x238c046404f81ce 0x2cfc04640ff809e 0xd640b841b9809e) (w 0x23407f81b902de 0x26bc0ce40ff809e 0x101c4d6416f85fa 0x61c0b789c702e2)) (q (w 0x234073804f01fe 0x153c75b84e6809f 0x1ba406a8e96811b 0x39e33786871d6a) (w 0x3fe44885bb111d 0x5be44885bd1119 0x34b41ac81c302e1 0x303c43085628373))))) (q (q (q (q (w 0x1a1c35e870f0dbe 0x3db420e42ad89f2 0x1f643d68f510fce 0x18b431885c70b8a) (w 0xd1632b8f62859b 0x21e21acc44d14f1 0x56e0ad83bb809e 0x18ac75485c50eb5)) (q (w 0x56e0ad8872880f 0x104602789c710a1 0x157a241c7251605 0x130e27c8687032a) (w 0x1c3c2988827103d 0x104227ac85d0d7a 0xab444245038906 0x13d428184110956))) (q (q (w 0x140c20884f90d0e 0x3b341058b1c855b 0x3abc1bc8f171d5a 0x17c45c5887115ba) (w 0xc5418b856710fe 0x142c68c840689eb 0x66c56e8eaf06f2 0x17c45c5899710e2)) (q (w 0x13e425584f510fe 0x140c156884910f6 0x2572156c41102b6 0x104415682fd0232) (w 0x101e24183ba855b 0x10460878379090d 0x2212223c4471d15 0x120e20383bb0986)))) (q (q (q (w 0x3be20d4c1a91a1d 0x304c1bc82cd179e 0x21c45c58eaf15ba 0x13c27a887f0be2) (w 0x101c17e848310f6 0x5720adc15b055a 0x33d423b867506ae 0x13e434384a706ce)) (q (w 0xab66fc83a882bb 0x56e0ad815d0775 0x21f20aec70f0fe9 0x14c4432415b82b6) (w 0xb3627c86870986 0x162203cf0105dd 0x5c4027811902ba 0x38e2027c3bb02b6))) (q (q (w 0xaaa02cc6750cd6 0x202208cc6e916a6 0x4142538d3100b2 0x13e1dd815b009e) (w 0x2c2447b824703e5 0xa340058a65040e 0x13a02cc66d051e 0x462027c15b0372)) (q (w 0x19c433c88e507aa 0xc343508b7f08e2 0x1a1c283810511e6 0x14a424d84888233) (w 0x57624e8ba682b7 0x12220dcc7311a7d 0x31ac00543bb8cc6 0x130e4f8845e8907)))))) (q (q (q (q (q (w 0x326227ac0e1025d 0x13ac2ad45038b82 0xf944a0455f8a4a 0x197c0c54585990e) (w 0x167e3878b708317 0x35522e3c2db0679 0x13c44445d389da 0xa241f845e7910e)) (q (w 0xe0424445e98cb2 0x328a300c5270936 0x3a0230bc49b0a4e 0x14842e946278d32) (w 0xeee32e83ba8d43 0x2fc20adc69902b5 0x1ca424d86d98a56 0x185c5b6824a8dbf))) (q (q (w 0x14542fb86fc8dc7 0xd6627983588e8b 0x1a964a786a50901 0x3e099800f025d) (w 0x1d6e17382df1d65 0x1dc667c8bc90f35 0x1e6634c85291ee1 0x4bc09a803717a5)) (q (w 0x1af439c47b1992e 0x3752373c6e70dd2 0xec217ac6c105ea 0x4c5a847bb89aa) (w 0x4d4231845f006e 0xec2d247e9825e 0x1fd673a81330072 0x1fee12c825b1775)))) (q (q (q (w 0x20ee33686790911 0x218643b801f10e9 0x17563d0881b0ba9 0x164240dc41516c1) (w 0xa740d886530a06 0x226a432c2e50542 0x2dca433c01f009e 0x354c241486f8a72)) (q (w 0xe1c34d8d9d0946 0x21c617283368907 0x3b7a463c49f0ac1 0x24bc28d48e5878e) (w 0x189e294862691e7 0x11c447bc4d10da9 0x2c12483c3530afe 0x35ba484c6bd0e1a))) (q (q (w 0xfa44c3492989fe 0x24c6221845e925f 0x1edc17640db81b6 0x329c20181788f6f) (w 0x13dc57544038916 0x1c7429488c69267 0x25066248f50918f 0x25163cb87a504c9)) (q (w 0x26162d18c7f0b41 0x39fa4cbc4d518c9 0x4524d7c1b71582 0x13ec23841158e5e) (w 0x26ce0d08aee9363 0xb9448184d11bb9 0x13ac2ae49c781c2 0x28460ca8aba93e3))))) (q (q (q (q (w 0x299613181830679 0x1d24222851711cd 0x37407080d709c2 0xe409848e78fe2) (w 0x360473486d0951b 0x140455d4a918b82 0x270a549c437033e 0x24f24e1c49f0236)) (q (w 0x37c3a44a978942 0x93430e4aad81b2 0x11ba560c5b30b5a 0x12ac4d84add895a) (w 0x2b7e2938d409363 0x24e2575c5211a81 0x28dc6f34939835e 0x181433786c30d8a))) (q (q (w 0x174a362c7191a2e 0x38fc4fd4a378e1e 0x2bbe2fb894e93f7 0x31f23a0c0d70e81) (w 0x37da581c5671ec6 0x157472b85630a46 0x2ca590c4b30e2a 0xe0c63640b380ca)) (q (w 0x2d3e3458cda966f 0x261a5a9c4db11bd 0x38745334b619606 0x13742a94a67854e) (w 0x292411282fa96d7 0x29262e18cf6844b 0xea25b6c9a90015 0x122a5b8c46f079e)))) (q (q (q (w 0xee25b9c401080a 0x13dc6cb4b7589e6 0x85c107833c96ff 0x2e5e7b0854e9703) (w 0x1b442c3c64f0b0d 0x43c52c8266976f 0x1e7c3cb87490f4a 0x2f1619e83390462)) (q (w 0x2f1e0c7890f0285 0x5ce0b582d702e5 0x156216bc5211b71 0x36125e7c4270e56) (w 0x13cc2394bd18cfe 0x26c607c89b097a7 0x11ca5efc4fb1e85 0x2f86347844f01e6))) (q (q (w 0xa825f2c4a11269 0x2d1a5f6c20d0416 0x331c0a58473004a 0x960d384fb1362) (w 0x154a4d8c71917b5 0x10ea5a3c4db182e 0xfec59b443b87f2 0x16b62d68ac10766)) (q (w 0x36620a1c0f50285 0x9441034bf18bee 0x2dcc0ba8560981f 0x312c35b8ad096e7) (w 0x30663e887d30f5a 0x31ca614c7210d45 0x151c5424bb19762 0x34ec3308e40950b))))))) (q (q (q (q (w 0xe041c386fe9883 0x14a40ae83bb0cbe 0x57634a849b0e2a 0x19343258227181d) (w 0x268466b422785aa 0x14f459a49a18d22 0x303e38b8e64966b 0x296a629cc191309)) (q (w 0xc0e56d83030c12 0x253a304c1570771 0x7942d74a5b8bde 0x31962168cb883cb) (w 0x9c61388b2f04f5 0x2e1a13dc5d9202d 0xe6423843f987f2 0x176647c88f08733))) (q (q (w 0x1762478c4250771 0x12221fdc3fb07ee 0x23e634a84990896 0x19c437486350dc9) (w 0x2cbe33186751a36 0x383a138c72704e1 0x117a5c3c69918de 0x2e1a634c45d202a)) (q (w 0x38bc0054b878e22 0x15ac12685b298df 0x186430e869b070e 0x10e0218ecc849b) (w 0xee22cfc5290b3d 0x1a645e146198132 0x31c621c8d5a9787 0x31ce24589631925)))) (q (q (q (w 0x197c332891b1dad 0x1c9c6f886390bbe 0x14e45e14639941e 0x25f437d46658c16) (w 0x1b3c175894e92fb 0x1ac44748a21058e 0x2f0e08e8f6685d7 0x30e26280c31c35)) (q (w 0x1316035838516d1 0x2e241b0850508dd 0xe24247848b0cba 0x2da6090844b092e) (w 0x2da463ac1031201 0x3340054b699c2a 0x2e22628cd4918a2 0x8442c44c778a0a))) (w 0x31dc4b98b8898fb 0x31fe7b186f898ef 0xbae2a7818705d5 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(7,17593863946245),(10,1315106069726666765),(11,1013431976714248337),(15,16979255381),(18,73752777004220178804973716),(19,18135842856281024290144260),(20,108313439240333),(22,108312298430598),(23,73751743860435318383739014),(33,319787462467878951),(38,2576168110887034298529875203817504),(39,139102516093015),(44,69823804826316101945426052),(51,972878685320454279),(52,117108257251477),(55,118761014304901),(59,10847153946334090280966),(62,88255274419400942188396548),(68,8117414164830398611590),(69,14905541237437054328885),(70,37480279499791652702765088),(72,1216014784571498502),(77,102266125279367),(79,549707644132965457773498335366),(88,51683154124822),(89,936836693155217543),(95,14905541237436853002284),(97,28715161434176124608938005),(105,968371786755506323),(109,50583239565331),(114,106113140965524),(115,626468994877572400713564594212),(118,8486529200182671515712),(126,869282699281596551),(127,8855473088856117289024),(131,8117526774614909689990),(136,572024227247915055),(138,16711950529),(140,77682819084269485421142197),(145,572024230469156911),(148,69825095983126),(156,7231956926947981451346),(157,5132053817309163456364207484223673),(158,131406270963909),(159,123705325969429),(161,7969714099905612546181),(162,136904298659993),(168,216060075130907),(172,1126021967399051411),(173,1148541614467727558),(174,1148554810285105367),(175,4685909891720541315093),(176,37783101322570959925256240),(179,66800826099900788803485832),(183,8855464081656862548032),(184,1139537711398584407),(185,623988277804270929959900577932),(187,32989308690452),(197,134702926627003),(203,684600475848933441),(206,8855473066865884733464),(212,1013431976714764433),(214,1139548161390158012),(220,8892344075504718577857),(227,101167217877125),(231,74770079342629),(234,391830761445163027),(238,1035929080371937414),(242,9076870067985174700209),(244,633901773564598946090261651632),(247,132506520682669),(256,567488191557648428),(270,1139531663681945745),(271,103916332499109),(273,990909028627644563),(274,17181450424),(275,9445818447611515347120),(284,15100977305),(290,1080989263015370837),(293,123709488226454),(294,9372026984762030350542),(297,131957436235919),(298,140203236122769),(304,14905541230836763295776),(311,106115355779217),(312,1139543212245393585),(316,69825498669118),(317,9003096602489420095684),(325,31133160660864922755940356),(330,292763115857379348),(331,31435797993665150559920133),(337,846777897163456660),(342,1013429777422909576),(344,132506252222648),(345,623995533130296754882104238244),(348,140754199945369),(358,1148557008503054549),(363,9076811514592278274198),(364,4021840617514677608452),(373,38388006895683750760710169),(375,4575067281746565644332),(377,140204444491960),(378,9334921800491271078035),(381,140750441906360),(382,1080990369707925609),(385,633901471333121522785563680944),(386,1148557008704118973),(389,132506654990502),(392,1148553160883421371),(397,140202833617080),(399,247613700556247612757293187076),(401,69825297276990),(403,30527775292244086690578438),(415,1153061705292841113),(416,1148544913740611756),(417,508960088569397265),(418,468430990323638319),(427,1139544861513105613),(428,17114554581),(439,1031445275444158597),(454,127008761372807),(460,8117540287063730061449),(472,224306412503116),(477,1103503968993730758),(479,436884899660726280),(486,9372085527155850346583),(493,7121289990348446269572),(502,114362497957957),(504,247613700556279139054196506630),(505,83568588398613),(506,38387453479846891496267846),(508,122609976615116),(509,77380661294731738014687439),(510,38386973832974677137629204),(513,549710667369788644338594611334),(515,307040565540767977725334290478),(520,463922444504342535),(523,563003284902903825),(537,8892253978219376681096),(541,8855446084306689687696),(547,51682885181459),(548,14351972260597132320786),(563,1121530463137759385),(565,84122438541446),(568,990910679573102740),(571,1139531116745236676),(572,9261364524272049627284),(577,8523364151436378431641),(578,140204713058517),(581,999917878962077846),(584,140202229817479),(586,123709488275664),(603,508960090381033489),(609,414377898989232148),(610,1031441426616541319),(611,1013397887357468820),(613,1153054011261837488),(614,628941247698974383220416757902),(627,4575211414528975290444),(634,382835107532316694),(641,1067421839351357493),(654,9445872497403442348204),(655,4649007398023202455628),(663,123710025187532),(677,8191210148325296963726),(687,8302021240249244057760),(692,213861857525859),(698,125907034873992),(706,3837386685927398170694),(707,554002134573023268),(712,129757741613220),(714,4685981960860726730799),(715,288265014660677676),(719,77078356133924276428005582),(724,1121523314164293729),(725,16711622680),(726,5152341178370925294362630842646726),(728,130857387475110),(730,8855464032726313246772),(739,103908211294240),(741,936857587299066023),(745,9445872500154973249752),(746,37480722248663321169739820),(748,633902377916765230322947842246),(755,9335016377178527531072),(756,30226281707103378114510854),(768,1108009217821393103),(772,13826097307),(778,3837386693624248025165),(779,1153045214095073440),(780,119860458823823),(781,563000534513369133),(787,1148557009174143191),(788,1639378441399312433),(796,1139543211641413806),(801,77380550699847784177729740),(802,1108018014988288207),(818,1148557009375387855),(825,1153058410315161793),(847,9076838540037124989093),(848,9445872500154771898583),(850,69821590973803184872153170),(851,1153058410180829368),(853,140754200232120),(854,140754200232129),(861,4095650118955552137298),(866,1148550411634614494),(869,140204712665241),(876,1153060607929024727),(878,382845004546236437),(879,139103322169537),(881,9445746393866840514580),(883,5132063721736688662495436910100668),(885,382838957635182617),(887,88255274419400942658158596),(895,633902378359595187678180262094),(898,1153061708313116862),(899,9298240002964197539973),(926,213856219611140),(927,9408965512754617868478),(928,14499379546461262888964),(929,218254266122244),(930,572019281593229374),(931,213858904293420),(932,222652312633348),(933,3318039),(934,224851335888900),(935,77682782190776390266855605),(936,81073589989720068),(938,3252489),(939,3318025),(940,1842018978516606982),(941,314474552415622775944287592494),(942,3219725),(943,3318029),(944,3186959),(946,3350799),(947,828750302635262087),(948,10847153946333888954391),(949,1004420927289540672),(951,3252503),(952,14610384306913283522592),(953,1153060608666992819),(954,3350807),(955,3219739),(956,140753663434905),(958,3318043),(960,12953493652),(962,3219749),(963,3252517),(965,3350821),(966,3186983),(968,3252519),(969,12953329760),(970,3350823),(971,216057927548972),(972,1148557008301646014),(973,217707194990636),(974,1819486138784964626),(975,222105241501740),(976,224854020571180),(979,3285297),(981,213861052039244),(982,216060075294796),(983,220458121805900),(984,30528771529027800646492180),(985,4575080794195117850668),(987,15089995133836673368108),(989,15053106167432971141196),(990,105015844151468),(992,563003285440184340),(993,9335065917328413073568),(995,3219781),(996,3252549),(997,3318085),(999,3187015),(1001,3252551),(1002,3318087),(1004,222657145061452),(1005,14647120165776485146642),(1006,217709342736460),(1007,14757800630218742456338),(1008,218259904036963),(1009,139103590695085),(1012,27808430148951556166459412),(1013,3318097),(1015,3252585),(1016,3318109),(1017,3318111),(1018,299612925378856203508879925255),(1020,9445746397716005167311),(1021,27203819665191654117482543),(1023,9076883578784056729766),(1025,9445881516150052454576),(1026,140202833862860),(1028,1139534415078260870),(1029,125908847091925),(1030,1085493419378909320),(1032,8892362091552226476165),(1037,4169459613798752854093),(1039,633901773896676373164203933900),(1042,436884902144081945),(1043,9445746397716005167309),(1044,1153061708514443471),(1045,109407246131222),(1047,9445872513349314060436),(1053,999917878962077875),(1059,140203236507823),(1072,16980295892),(1073,1139543209829441713),(1074,8449491560009778503700),(1075,1139533859148005463),(1076,9445872508951536083121),(1077,8855473082259047522356),(1078,1031441426750316692),(1079,140202699579596),(1080,562985691710398512),(1122,139104396026081),(1123,77077323003654061233012889),(1133,1157494381789249600),(1136,463924093772251215),(1137,131956831363177),(1138,4021822604766240997454),(1139,8214690355266556165292223898001429),(1140,69827377741886),(1141,51682885672982),(1142,563009333223923780),(1143,140754200223957),(1144,119860794851473),(1145,3542202753600629358668),(1146,136905372737720),(1147,121504424362044),(1148,1121518367436087494),(1149,123710025089228),(1150,614081130122143145027645145104),(1151,936862533759008913),(1152,117107988676740),(1153,563000534983155732),(1154,508942496181780497),(1155,534854477731978009061391564837),(1156,1148557009375502524),(1157,1148536666665402521),(1158,84122774159492),(1159,10268893316),(1160,136904567431349),(1161,9002984002601855647877),(1162,101712879157272),(1163,572010484829118496),(1164,37783101318059662709833774),(1165,12953575596),(1166,7969862735735947444360),(1167,495453140528439366),(1168,119305065365528),(1169,127008962543797),(1170,247613700556247612207537471494),(1171,65288783350142316036489280),(1172,1013431976446238880),(1173,8117540287063797440665),(1174,12953575550),(1175,28715308972093318854197292),(1176,50583239294995),(1177,9445746394417000456352),(1178,1139547611097399511),(1179,1153058410315129045),(1180,77077323035185857238147225),(1181,6494042131851214160008),(1182,140204713124056),(1183,4686017992406457778224),(1184,38386973868998526354579500),(1185,1153060609606721710),(1186,2361444477154332344336),(1187,9335178533710396661980),(1188,12415664152),(1189,1108012517094514854),(1190,1040450275608510614),(1191,69827377872990),(1192,9224371956932157210771),(1193,118210855846020),(1194,1004421478052577416),(1195,1139511872942538905),(1196,9003002018649834406093),(1197,47834460618772),(1198,8486529178192438960152),(1199,69827377872958),(1200,314473646016437503046470606892),(1201,122060287959175),(1202,127008022601863),(1203,9408979022453115945148),(1204,8486529217774857560160),(1205,4538191810746502094868),(1206,932341890627543176),(1207,1112492474403037332),(1208,932333093527847048),(1209,990910679573176468),(1210,9445818439364976771232),(1211,999917878961823879),(1212,9445818456959310561440),(1213,96113661366432238636785710),(1214,110621398517234025747955790),(1215,127008962683013),(1216,1121526064957112516),(1217,9335151509363718848605),(1218,98531513050719486512644174),(1219,3320765255823988736044),(1220,77077913330979720920457388),(1221,139100570427539),(1222,9002970478057333629075),(1223,118761551667348),(1224,30831076793430702073430092),(1225,1153060609606779061),(1226,9445872508951535820988),(1227,68726725288027),(1228,1139529467276443796),(1229,14832804046),(1230,12416393268),(1231,118761014739080),(1232,77380661416341023655182433),(1233,135805055565988),(1234,1153060607593439420),(1235,1153060609002676412),(1236,1108004270019068039),(1237,118761551667347),(1238,8855464059666629992472),(1239,3984965149811403816965),(1240,9408924972110761820336),(1241,9445746394417134698689),(1242,1148555360443424943),(1243,9297843613625530097688),(1244,140754200477877),(1245,4169459613796068098093),(1246,7822144650911939199040),(1247,1085473625417744520),(1248,37783101313563761207640132),(1249,123709488152729),(1250,1837530776884428881),(1251,5192928275964910082230115514097689),(1252,16980353230),(1253,46733808001044),(1254,1148554810553540792),(1255,139104395894977),(1256,127005942481031),(1257,12147925126),(1258,1144045712428294318),(1259,9445818464105330745541),(1260,77379554463061318557016224),(1261,1153054011597389997),(1262,572019281995980887),(1263,125909249728676),(1264,1085473625417760904),(1265,828758549844861064),(1266,10268876934),(1267,9482747966750613733440),(1268,7969822190145161461893),(1269,31435797989182994966487072),(1270,10268852361),(1271,74357940935341590908985522),(1272,77379554490088964776173728),(1273,33854018585810625662386222),(1274,9445881522749001547998),(1275,88255274473445787856699396),(1276,828761848916770969),(1277,76171329727819428086292676),(1278,130304477339784),(1279,9298240007366002540680),(1280,139100905971886),(1281,3689754181594427990020),(1282,37783101313563761207377956),(1283,572010484829143110),(1284,16980336855),(1285,1148557009375518901),(1286,76473634987712128386293907),(1287,16980091054),(1288,123709823836368),(1289,99515802632324),(1290,572010484829167686),(1291,436900846203306001),(1292,572025879736918108),(1293,69827377856604),(1294,14905541204448148553760),(1295,1153027620231151792),(1296,69827377725500),(1297,9445881521099734106327),(1298,139103053717710),(1299,33854018585804027250196524),(1300,16712114228),(1301,963839046244278292),(1302,1134960438250479636),(1303,4612122919273994133529),(1304,131956697178221),(1305,4612100396326712680473),(1306,1153054011731607725),(1307,9408979012007554146520),(1308,140203236384913),(1309,1031448024491663508),(1310,10805780496),(1311,140754200477909),(1312,14905541230836763238432),(1313,83015275585556),(1314,140204578291884),(1315,563017031214440493),(1316,563012082741321764),(1317,508960090515308561),(1318,16711622708),(1319,140754200477748),(1320,73752924623181822760534108),(1321,572025878327337013),(1322,414377898519330836),(1323,4686035998007666155573),(1324,144128933447737351),(1325,131400163369054),(1326,563017029805252677),(1327,15369281588),(1328,81919790981188),(1329,99517815898244),(1330,508942496047505425),(1331,604184561574152852549521424532),(1332,1139543212715278529),(1333,139102718173331),(1334,563009333223923732),(1335,4686022496006420889647),(1336,1153061708514443439),(1337,12685058222),(1338,563000536661000252),(1339,1126021967399051474),(1340,140202498285778),(1341,9002839869819446468756),(1342,382835108740366361),(1343,139104933036225),(1344,1126004373065261234),(1345,127005942382727),(1346,4685909895017532907553),(1347,4612122915425703338009),(1348,1153058410180575334),(1349,136905708183736),(1350,175654130839355399),(1351,125908377272473),(1352,623994324093756107126853312634),(1353,139103322169489),(1354,1121531561441165465),(1355,140204713124055),(1356,1139529467276443669),(1357,1121531563521802393),(1358,136905708437657),(1359,140754200232089),(1360,17181909145),(1361,972878684850667668),(1362,136905708183705),(1363,563017031214342189),(1364,972878685320454292),(1365,136899936329876),(1366,1824004580007124998),(1367,16711360660),(1368,1121531561642467481),(1369,79172421296209),(1370,9445881507353825239200),(1371,16711884896),(1372,114362498449417),(1373,1013430876867526816),(1374,1067415241476603952),(1375,1013430876934627488),(1376,76775866424604137023455430),(1377,1153054011731583152),(1378,495453140528291910),(1379,4058752127208035762198),(1380,118760544960665),(1381,572019281996062758),(1382,17114587340),(1383,936844940499099784),(1384,572024230469492830),(1385,1121523316177813670),(1386,8117414164280642797713),(1387,127008694296791),(1388,98966247743509),(1389,12953559214),(1390,9187577547977010069700),(1391,74357239914028594649227399),(1392,9445746381770670342318),(1393,132502896509073),(1394,1144046262788087982),(1395,38387490413869084560539692),(1396,9187509942848597123169),(1397,74357239927539943622721671),(1398,9445872500154570481824),(1399,572025879736860751),(1400,9445746394416664912032),(1401,9445746396066469306528),(1402,972878685320454277),(1403,9335174031760842088664),(1404,1121531562515169464),(1405,1121523316177961144),(1406,1121528813467664568),(1407,27203967239144241109311494),(1408,1153058410315161825),(1409,3837386693622905561120),(1410,9445872513900143747260),(1411,8855473099851636269140),(1412,1108012517093875847),(1413,1022420481855627428),(1414,140203236565127),(1415,1022418282630906004),(1416,1153054011731746992),(1417,9408852906269715513494),(1418,127008761372838),(1419,1139547611298848961),(1420,936845490254913671),(1421,1153054011597529264),(1422,4686017992406793510960),(1423,544992186539229222),(1424,1148554809278431392),(1425,1071978770998018193),(1426,1148550411634352305),(1427,1085491219751551112),(1428,1121530463137759416),(1429,1139534415213011092),(1430,1099010815599329485),(1431,76473450461721297935818940),(1432,140754200305848),(1433,8892371098751481217159),(1434,1148553161084690625),(1435,69823878770936528099729612),(1436,8264952076524132671509),(1437,37782916828106975730901013),(1438,9408979022453518598337),(1439,131956697145449),(1440,8855464092651978825812),(1441,1148557009375502549),(1442,9408924968811891458255),(1443,563003285440143392),(1444,77380661380308378211303600),(1445,9002857885867424759941),(1446,1747442840008957956),(1447,1062976521022120100),(1448,3136320334185749331972),(1449,9372080965826292457557),(1450,633901773785977887723682726069),(1451,382843355748802580),(1452,1031444175731146949),(1453,1842001386330562566),(1454,69826371133531),(1455,123315119582654135588864081),(1456,17282053283484174114425687844971708448),(1457,140199880671404),(1458,14429888659),(1459,387322213545590788),(1460,15369691349),(1461,563003285104599072),(1462,9076770979996205465732),(1463,572010485097603104),(1464,73752444949314405293129864),(1465,5192888661883874720889247201091775),(1466,121510330745036),(1467,140204712845505),(1468,1139531666433941652),(1469,7969930302377627287687),(1470,9003002018649834406069),(1471,77380144799408472895103136),(1472,59927746158624),(1473,1148536666665402575),(1474,1139529467276443853),(1475,9408979014206107541697),(1476,14967038156),(1477,572019281996062790),(1478,34155991781788153232621605),(1479,936845490254913669),(1480,9408979023552426025150),(1481,1067415241476603984),(1482,7231862348606625349765),(1483,123314012683421475182051360),(1484,1098979476296286356),(1485,508960090381459488),(1486,16174760113),(1487,831929559901757939104627564577),(1488,563003285440167968),(1489,572025879736918076),(1490,4686036006804967399511),(1491,1148554810553540824),(1492,972895730905170070),(1493,68725651243067),(1494,9408965508355497582782),(1495,114361021644945),(1496,1040453574210543748),(1497,563009333223759925),(1498,69827176046639),(1499,4612172462717045014564),(1500,1153061705292939440),(1501,4132476041012858945552),(1502,127008492937429),(1503,3099395315889445421062),(1504,1108007568553975958),(1505,968375085693083783),(1506,18610956671574681050394325957069651972),(1507,972861642084778116),(1508,68725651284027),(1509,563007134804615245),(1510,468430992672219143),(1511,75264524615086170844102863),(1512,1121523316177797284),(1513,9002997515050207035540),(1514,3837386691975785865248),(1515,1121517267924459668),(1516,1135029716073300092),(1517,9445881516150924902576),(1518,486445941273698372),(1519,1013431976244936864),(1520,990910679572979859),(1521,468429892825489444),(1522,139104932995287),(1523,96114288681857373589422126),(1524,77380587498732848476881044),(1525,33853944789819433645621292),(1526,29140346839060),(1527,1157494381789184064),(1528,2576175538829833489089161882615852),(1529,134702322122836),(1530,130857387729111),(1531,1148550411634622679),(1532,468430992873545735),(1533,1085476375001964680),(1534,572024229395554336),(1535,572025876515348512),(1536,4501496501875354517541),(1537,37782953708079925550268453),(1538,4612172464368527114300),(1539,14967038078),(1540,414377896640176147),(1541,5172638446277990141194655717916862),(1542,127008023158934),(1543,1148554808607121592),(1544,572024229395554366),(1545,69826370846779),(1546,140202699604172),(1547,68725181653069),(1548,98834371735454046510235724),(1549,33853944789827131569438764),(1550,76473450268042321884119185),(1551,1153058410180960481),(1552,1148550411634647206),(1553,9408947493957323702462),(1554,50583642480708),(1555,14508290530588405591506951),(1556,9335174032860554993880),(1557,9445818439365111021713),(1558,1148550411634450625),(1559,1139547610023706840),(1560,309515236103133249538357248004),(1561,1040450275608494216),(1562,16175022289),(1563,38387564205351728073662512),(1564,37783433341444639225978962),(1565,53332488609824),(1566,1148557009375387829),(1567,14905478154053499658272),(1568,9445881520549642690776),(1569,9445881518900375175340),(1570,9408961006405741690977),(1571,136905372737689),(1572,1824027674583752780),(1573,1783495277937418316),(1574,132506520756388),(1575,1004420928631717972),(1576,9187478466036428349572),(1577,21103786617748996635670169237431369804),(1578,1139529467275821188),(1579,563003286044188704),(1580,436895898266763281),(1581,138544975421525),(1582,1148554810553671864),(1583,119861197504711),(1584,3984965149814424215629),(1585,1085486270740832391),(1586,1153054011127603376),(1587,1108004270019068111),(1588,30226540096645993136242764),(1589,118761216065669),(1590,8412688191693260423366),(1591,1099005318040535174),(1592,140753663541393),(1593,999917878962077828),(1594,14295408774),(1595,1004421478589571220),(1596,959367887847833774),(1597,1144046262788169902),(1598,3984965149812410785837),(1599,38387896273771601955930159),(1600,33853944789819434383802372),(1601,2271899776764091374508365482336317),(1602,68726255427661),(1603,468430992672694351),(1604,9408924974859943542960),(1605,292766964148019217),(1607,130300517253180),(1608,1148538315999994054),(1609,118207634522244),(1610,88255422209552704338296836),(1612,563017030878896181),(1613,9076883578784056819884),(1614,1121528812863496376),(1615,140754200207544),(1616,139103322218702),(1621,1035950524204638342),(1622,4686036006804967432240),(1623,7969822201690503454853),(1624,76473782561672966145056988),(1625,122601385640006),(1627,9445872513900143747292),(1629,4612194980716792520757),(1631,4169450606599229415441),(1634,4686036006804832919605),(1636,38388006931716396070641746),(1637,31435797993673398306627605),(1638,1196169),(1639,139103590523025),(1640,604183958513339698478453014661),(1641,9003096601389706944685),(1643,1121527164602957921),(1645,1099008066954502308),(1648,1148538315932745878),(1650,1076457625304793192),(1651,1153058409308528856),(1652,572019281391935567),(1653,563017029805056045),(1654,136904567349432),(1655,1153061707239137464),(1656,140754468642997),(1657,9003042553245705347282),(1658,1031448024491663570),(1659,508966138433806372),(1660,563000535318634528),(1661,9445818456959444770976),(1662,52232909922324),(1663,1139543211977056432),(1664,9187469459386929922181),(1665,3689691127350883926025),(1667,8486475169086804394118),(1669,9445818456959444811991),(1670,120960776315013),(1673,140203236540623),(1674,27204041026120535947534340),(1675,9445881521099398504670),(1677,130857387704535),(1678,1031443076219551892),(1680,109411541598340),(1681,5172633493308612027649046307143830),(1682,125909249466501),(1683,76473450434696951191093424),(1684,1148557009576755393),(1685,1787984030600568836),(1686,127008962683044),(1687,129757741752484),(1688,9335065929974743187604),(1689,15839568005),(1691,972878685320454295),(1693,1153058410180960472),(1697,136903627808903),(1698,1080994217999245484),(1699,136905708200117),(1701,3136216737647807332357),(1702,9076798001593970114695),(1703,1121530463808921815),(1704,1139543212245663908),(1707,1135039062861840517),(1710,139102651064525),(1711,508960090515251217),(1712,1139546509908025497),(1713,7121289990348714901664),(1714,1085486271345229960),(1715,3837386691973973352455),(1716,118761685901447),(1717,15101255815),(1718,508960090381361169),(1720,572025879736934462),(1721,132506252247193),(1722,5608373201693143736373),(1724,81919455436868),(1726,9003002018649833898131),(1727,77380144857966262831538351),(1728,138554573168781),(1729,1031443076219043987),(1732,1153061706366836926),(1733,118761216065689),(1734,9445872495206566863053),(1735,130857387614374),(1736,8302034753247350751385),(1737,1153045214430691536),(1738,1013431976446263501),(1740,37782363340203724858834988),(1741,9224385468831423414426),(1742,127008022667411),(1744,7674768869354546274440),(1745,1148557009375502517),(1746,1153061708514320560),(1748,869296995013279880),(1749,122602056712224),(1750,1031443076219535558),(1751,129757741613093),(1754,563000534983155748),(1755,1108005919353659542),(1757,1085491219751534728),(1758,125908376821907),(1760,1148557009375502556),(1761,13503584177088541343783),(1764,468430992873914404),(1765,9335065929974743187652),(1766,9335178535360133562461),(1767,8412688191692588884104),(1768,972878685320454294),(1769,3726688205987186515988),(1771,4612122903329531928601),(1772,5192893614550836907584111668412592),(1773,136902151176345),(1776,1085494516138762376),(1777,47834460635158),(1778,8818579613909079687364),(1780,1837528577726980174),(1781,1148550411634393254),(1782,10847153946333888954374),(1783,4612231016111485501508),(1784,1139543212715376833),(1785,139104932913377),(1786,563003285440069692),(1787,123709689569486),(1788,15101280465),(1789,999917878961578119),(1790,77380587633871626241040558),(1791,1153058409308528824),(1792,9003024536647971258573),(1793,3689610048812018343940),(1796,105007722922016),(1797,8264704341708907126809),(1798,436900846270357521),(1800,3689691126249694732292),(1802,125908511531156),(1803,140204444229813),(1804,626473226744648405331644784657),(1805,27204004159657838140555282),(1807,136905573982392),(1808,572025879535558743),(1809,139104395829441),(1810,508960090515693600),(1811,960679253549839124742575448108),(1812,9445602263833278513312),(1813,9445872500154570473632),(1815,134155922612357),(1816,67623992074276),(1817,3468379737510098706453),(1818,1031445275242807444),(1821,140204444393665),(1822,1067471872701530248),(1828,860240859504181273),(1829,1013411081966788756),(1831,132506252263577),(1832,508960089911697440),(1833,9261364524271848161428),(1834,972865490711134356),(1838,9445818456959310536864),(1840,114905475432480),(1841,122609573044256),(1842,140754200223928),(1843,140754200223937),(1845,4612122914324849532948),(1848,15089828479207433445385),(1849,544996034964398118),(1850,544992186538844167),(1851,136348636741648),(1853,1837521980522930254),(1855,454892702778163205),(1859,2990417),(1860,9445818456959444811989),(1863,4169432590551519699012),(1866,563017029469773901),(1868,65289927187903518518485139),(1869,8301994206005149507717),(1872,84122774061188),(1874,4575080794195117850661),(1875,53332421533776),(1876,508963937866604583),(1877,4575080795294830805029),(1881,38386900045993434027507756),(1882,1022438075987951764),(1885,1121530462130864230),(1886,9482747966750479745108),(1887,9187559531922454118424),(1888,126459139006569),(1891,7896165820435117408342),(1892,2271852729299684337512623165022254),(1893,4058752127208035393543),(1897,572010485164728352),(1899,9224227824150016016556),(1900,3874271165776117669908),(1902,1067474069577007252),(1903,3542193746401240399948),(1904,30225359338372845508116486),(1905,9445800424966601416864),(1906,4686022496006420889679),(1907,32644834507263269157642261),(1908,1783478785128718412),(1909,13503521126143398363185),(1910,120960574496901),(1911,1108016365720846471),(1913,7969822190145161552008),(1914,382835107062530056),(1917,107761266991175),(1919,16980582593),(1920,468429893160902701),(1921,4612122914324849532953),(1922,436884902143983641),(1923,68726725238869),(1924,1112492474403037348),(1925,1085491219550224520),(1927,69827377856572),(1928,140204444393656),(1929,2576175538225075449395465706487852),(1930,572010485164728400),(1931,34156176249234388490338350),(1932,549493033964593171),(1933,68723436593188),(1934,572024229798355023),(1935,68725584339012),(1936,382838957232390169),(1939,382843355748802585),(1940,69826370871355),(1941,1842033274382549031),(1942,1013430876733210772),(1943,68726725271643),(1945,15053106176229332729888),(1946,1842020078028251140),(1947,68726724976693),(1948,27203708975711765798461486),(1949,572025879736934494),(1951,108307734503444),(1955,4575224926977527496773),(1956,37480869840641306955325488),(1957,4612235519711716900941),(1959,1010196855158192875277879296077),(1960,1819524072808636460),(1961,139101174489277),(1963,83019436843093),(1966,554003234286264358),(1969,468430992672546863),(1972,968361891083763860),(1973,508963938873499696),(1974,508942496181723153),(1978,123616465476733266517180420),(1981,14905261974123822055442),(1982,7423673912400549904965202289737766),(1983,441403896880578610),(1984,572025878461669447),(1985,572025877991931983),(1986,1842007436194955310),(1991,1567320846489067599),(1994,68725584339004),(1996,563017030409134125),(1997,1819488887564034066),(2000,15101305038),(2004,626471413061253009550160543838),(2013,4612176961917619044372),(2018,123709689569484),(2019,17114325164),(2020,454896551270391828),(2021,454899300049461268),(2024,9335137992517052792985),(2026,1148541614803132566),(2028,1148541615004565708),(2030,68726725025851),(2031,1153045214564942032),(2036,1837538475210555468),(2039,572019281391763503),(2041,69825297096763),(2042,1148550411634647238),(2043,1319609671501783044),(2044,16980090944),(2045,1783494178157273166),(2046,1139543212245418148),(2047,68726725247027),(2048,7121289988698641997972),(2051,1157564208629153856),(2056,141304223629408),(2059,1099008066954502340),(2068,1099010815599329453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fcc4c382e70631 0x1ac437d894f047a 0x2dfa3dfc7d90f7e 0x13cc53b4c8d8e62) (w 0x11bc01684ce94ef 0x148429383b8805b 0x325e106833a899f 0x1bfa049c093016d)) (q (w 0x1a0456e40b78d86 0x37f412889f48dff 0x2f5a128c6bd0e06 0x112c24c8d0118a2) (w 0x28c20c80808e07 0x15ac3f140818156 0x2ae160885a8147 0x7ac2d9839317a1))) (q (q (w 0x2b76349856b03ce 0x24723a0c0dd0e81 0xf8c2c24c518236 0xb5410d87bc87c7) (w 0x2ce21780b28b0b 0x121c24086550ed1 0x13a41d684e28ed3 0x115622a89ee89c7)) (q (w 0xc2274c68d19a5 0x7c42740318202 0x2d642c647bd909a 0x12fc4f949ef8d16) (w 0x1be411a862507de 0x32641e383370df6 0x2d661728a210d62 0xea2651c19b0abd)))) (q (q (q (w 0x261a652c361085a 0xce436a82310782 0x2f2667c8bc9067a 0xa9a0d0c1a10f85) (w 0xa8c34681cb14c6 0x2c7c6e1891e8397 0xcdc10786d08f87 0x8f44a7433785ce)) (q (w 0x19f458b4a6391d2 0x2bde33e8af6962f 0x2632620c7131881 0x148c51b498d8d1e) (w 0xd5e34283568a47 0x209a07ec19901f9 0x129c700482789ee 0x231e0d788c6946f))) (q (q (w 0xbd2653c2bd137d 0x114457542f5863a 0x20be390882e95d7 0xfea654c4ad1b59) (w 0x113453b43fb8a72 0x2656393899494ef 0x1762113c585044d 0xecc59b45d98a72)) (q (w 0x1fee3fd8ec88767 0x1fd22d6c6930b59 0x12d41d347f58b72 0x16e44644b3780f6) (w 0x3cfc1d24cb591a2 0x3d406a800b00aa 0xaec0a48ef30296 0x1560d784b500f6))))) (q (q (q (q (w 0xc6c63d83ed12b5 0x6be005806b01aa 0x299c4b786610b65 0x16c413482f1035e) (w 0xe2c0ed89d11b52 0x2c035857505fa 0x23420d7c2af000e 0x3bc3c042f18b76)) (q (w 0x15d412241af835e 0xe8a0d7c1af00ea 0x1f342158f351056 0x1d4699835f13fe) (w 0x15b41a9801f001a 0x4c46818de287db 0x256c21f845f0786 0x1f64091879e8aeb))) (q (q (w 0x146455382c90626 0x24941f8817b0d62 0x217c441888510fe 0x142c087843f003e) (w 0x12041f587be8f03 0x135c35887810dee 0x217c441888507e2 0x3340678575021e)) (q (w 0x6ac1f68109017a 0x256c21f845f0786 0xc6c59f856d01aa 0x1540d78457003e) (w 0x2f602a8849000e 0x3340678fd50f01 0x3400181090aea 0x115c0d589911406)))) (q (q (q (w 0x117c1e184d100aa 0xc6e21f80d512b6 0x3f54442878115dd 0x4242ba80cd019e) (w 0x115c0d5800d0006 0x256c1e184d100aa 0x220c26b831b10fe 0x10fc06a845f003e)) (q (w 0x2cfc2b688e30b32 0xfa4475400d800e 0xd7c3e68f351bc6 0x166426b831b001a) (w 0x2cfc471856d1106 0x1c4ad845f0786 0x2f44a4843f003e 0x3619681af01aa))) (q (q (w 0x280a05ec01f1105 0x15d4475800307d2 0x1a7c1ed40cd9bc6 0x6fc32e800b0716) (w 0x5b42c8858d02a6 0xfc432982db1522 0x334087810d124a 0x15b46ab81ab0ad6)) (q (w 0x7c59f885f11c6 0x13441a9800d000e 0x2f426b84610786 0x212421f845f035e) (w 0x6bc02a8ad900aa 0x15679f8864801b 0x17046d7410981c2 0xd4c22d8bb31b6a)))))) (q (q (q (q (q (w 0x3b740b9416d85ca 0xa40b941af9b02 0x197c4a8890c8053 0xc6e471800682e7) (w 0x355c0df817319b5 0x6bc014831b167e 0x267c2688421086e 0xdcc285845d166e)) (q (w 0x4e46f188eb06a6 0x10fc72584c70216 0x12d400f800d000e 0x235a014c23900f6) (w 0x21ac17e805505e2 0xd4c1d2838b01fe 0x3a407a895b0016 0x1c11c802901aa))) (q (q (w 0x1ec25a801f001a 0x15443940298336 0xa405e83f300ab 0x43c0664139801a) (w 0x256c1e1857d0bd2 0x28cc7ca82a1053a 0x5bc4d682e501c2 0xa405e80070272)) (q (w 0x248c42f400d801a 0x3542688edc8053 0x256c22e85eb032a 0x248c2c7835306c6) (w 0x15ac21f868d0386 0x914003801f11c6 0x220a006c00d10be 0x378c1bb845d1ff6)))) (q (q (q (w 0x1d6479a843f003e 0x16fc3f7881301be 0x342cc856d0c42 0x256c4918353000e) (w 0x792066c92306a6 0x217430289b10d2e 0x35e41544139856a 0xb6c787416f86a6)) (q (w 0x216c4ad80d50556 0x3340b782b50272 0x336c1a980590b82 0x70c49184e91a4a) (w 0x3421a801f0d1a 0x4fc6f140598ad6 0x35cc1b9835312b6 0x336424800d1c9e))) (q (q (w 0x4e63628d131fb1 0x4fe4d881df1841 0x220c08482b110e5 0x1640f0885f003e) (w 0x1a920b7c00d019a 0x220c52a8ffb0a32 0x10fc00f885f01c2 0x18842df87ef02e7)) (q (w 0x22142cc80070ada 0x10d40d8813f02de 0x4fe0668059001a 0x31342b581391109) (w 0x120209cc00d027e 0x12f474a87ad0a32 0xe0c44183b90d62 0x5be21f801f06e6))))) (q (q (q (q (w 0x1cc413f85cb15c1 0x4244ad887306a6 0x38421a801f1106 0x16442f816f03b2) (w 0x33409f8c4d0272 0x3431085bf101e 0x4fe2cc80070ada 0x256c74a801d06bd)) (q (w 0x4fc0b988830d62 0x1fbc00f885f01c2 0x18842df880f0f8e 0x1664003856d001a) (w 0x16609c80cd00b2 0x145c63484d10371 0x9ea09cc43f0a16 0x280c4ad413f86c6))) (q (q (w 0x36420b7c0030182 0x320c6124173896a 0xeb426b8f951e0e 0x14947ef41af887e) (w 0x142c0b941e589de 0xdcc634848109a2 0x1ac474a8e4f1f06 0x10fc00f88491106)) (q (w 0x12f42b6800d086a 0xcac1628ae68473 0xc4c127895f066e 0x5e6358817b02f2) (w 0x257c32d816f1f35 0x42c6f1859d0b36 0x6e4439810902f2 0x1c292819502ae)))) (q (q (q (w 0x21f42b6800d086a 0x12f421f8f830fb2 0x220c27786b11d2a 0x1644428239003e) (w 0x1c6421a81e482f3 0x5ca0bcc179001a 0x1d6c713417389a2 0x2fc2fe87ab15ce)) (q (w 0x1aec4a740bf8fb2 0x79638c87788373 0x9fc56c805510bd 0x221202acc4d0386) (w 0x221211cc00d0e32 0x3463281791006 0x382438242458472 0x20c4305852d0306))) (q (q (w 0x5e444288730772 0x14b4414424f801a 0x154127885d0772 0x91412b827f0502) (w 0x8e405e8179001a 0x8e614088fe80ab 0x2582122c2e71915 0x8e44188245017e)) (q (w 0x6540e18c4d0772 0x5e421a810910be 0x6bc3588e951f06 0x10fc2b6800d0c42) (w 0x296c58840bf817a 0x10d4398827f0272 0x21cc05f887c8213 0x342b680590212))))))) (q (q (q (q (q (q (w 0x2f47c186b11d2a 0x15602a8849087e 0x10fc24083731c9d 0x5ca02cc055001a) (w 0x142c02a800d086a 0x11741a98d72817f 0x3421f8059017e 0x3b04003405580aa)) (q (w 0xd4c55c405980aa 0x378c1b9895b0262 0x6bc2bd8c24817f 0x42600384d71e0e) (w 0x2d6464c85cf1ea1 0x14c436241398d62 0x5e66648c6882e7 0x38a20d7c9d70c85))) (q (q (w 0x19342f081ab0606 0xc4c4af88828387 0x70c2f642399dc6 0x193402a801f0472) (w 0x17bc0c98059086a 0x34398827f1622 0x326416f879c8387 0x3dea11cc6b11e1e)) (q (w 0x174410782131e42 0x196c0b782390d9a 0x1eac3ec87e1102a 0x3a540bc888d1ff6) (w 0x10fc0848f830d62 0x31c05f416f800e 0x22205fcf7b0182 0xcc116833b0302)))) (q (q (q (w 0x1d6416d875b1dd6 0x256c5db895f01aa 0x15cc2b7881d1ea2 0xec43d687d90ae2) (w 0x32147c185990cb6 0x1c21f8cc909a2 0x257a044c6b11f32 0x4e47a880bf1dd6)) (q (w 0x4243d687d9103a 0x3e64642843f1f06 0x3e0c4c880890d62 0x10fc0848c850b32) (w 0x3421a862110e6 0x220c0e180cd00b2 0x5bc4644089803e 0x188400f81c30112))) (q (q (w 0x1642cc8055001a 0x9042d74055819a 0x22634b866f148a 0x26c404485311a2d) (w 0x3421a86050e32 0x22602a888500b2 0x28d202ac0551109 0x22402a86050e32)) (q (w 0x36006843500b2 0x208c1d8851712f9 0x1a546a340559fd2 0x1acc25f86d280b3) (w 0x2fe00f889c8113 0x224c443800d1111 0x31e1b585928183 0x33634d856b1295))))) (q (q (q (q (w 0x35f2059c0870165 0x13c44f413981e2 0x1754315416f803e 0x70e67e88f282f3) (w 0x233c39084a91c55 0x22b400f889f02de 0x155c2e98fc48473 0x12a43908d8d0472)) (q (w 0x7c44f816f119e 0x199c51f4239915a 0x8e42b18163035a 0x233c25485010e42) (w 0x22b400f889f02de 0x5bc44f88cf105e 0x1b620d6c8ad003e 0x6b211cc49d0e42))) (q (q (w 0x3f142ad424f8a56 0x6b428081951412 0xac629083b884f7 0x9ee0d684cf04f5) (w 0x9ec12781951251 0x93c24d81ac849f 0x93e1f48f80835b 0x9ee1f383e5129d)) (q (w 0x8f611b823d0b4d 0x11ec15ac04f10c1 0xbc629289f0858b 0x10142f682030c3d) (w 0x32a40f686431636 0x10d42548d3b1e16 0x24dc3358681146e 0x2c01581dc8607)))) (q (q (q (w 0xcae08d81488637 0x50a19bc4fb1d11 0xf4c636407380e6 0x13ec6864143873e) (w 0xf6e4948c5e86ef 0x33d20abc1571b35 0x210a1f3c44d09d6 0xc945a443eb830a)) (q (w 0x26821f6c27f0e36 0x217a1f8c7130c0a 0x6f4541442196c6 0x116e5cc8b6313a6) (w 0xe9a263c71b17b5 0x6c467b44cf870a 0x2daa2abc5c30552 0x144428683b1138a))) (q (q (w 0x3e40a5456f9e66 0x8a41ee85ec8ae3 0x173c7808f0e8453 0x15ce2898a6287bb) (w 0x3a222bacf2b1045 0x1eac5a6457d8e32 0x16760c38ba08b37 0x52457a8ef31a41)) (q (w 0x169e0f68b1a8293 0x36ea2dfc19515e1 0xf4e1e983d90b4e 0x7d410c802b0399) (w 0x2abc6e785a903ee 0x10f465987088057 0x1af439d42198ce2 0x16a60ca8bde8b4f)))))) (q (q (q (q (q (w 0x154a2e5c4a706ed 0x13ec2be45e19792 0x17a61b48d068afb 0x13742a683c10d9d) (w 0xa0c21c8b188d3f 0x5ae0a9816a8507 0x197c36390291935 0x14c42d446a58ad6)) (q (w 0x2de1db80b68b53 0x25121edc49b07b5 0x1aee3158631041e 0x109c38285850c91) (w 0x13f41dc852d0c16 0x251c2eb8b0509da 0xc0442f44278d7a 0x14b61e18a5c8603))) (q (q (w 0x16165758adf0771 0x13a2324c01b0b35 0x13c05f46c58ad6 0x1b1e0c3833c817f) (w 0x3a82367c2911501 0x14cc05b406780ce 0x1cee08189128db3 0x27846538249043d)) (q (w 0xd4416a8227073a 0xaf413f86ab069e 0x36ea10fc87f0e5a 0x10d44ec8cab0096) (w 0x87e0c9821e844f 0x2a124c51318ad 0x14940ab42d59ad6 0x2f0433680d282af)))) (q (q (q (w 0x34e08f80f102a6 0x343432e8c671335 0x258c069800b0e76 0x2282069c4970896) (w 0x254a1cec04f003e 0x566361853302b2 0x3202292c4fb0ab9 0x13dc4b943c5878a)) (q (w 0x3a645e1800a8a67 0x47c125475b995e 0x39407e8ea08497 0x1ec2072d0010382) (w 0x3ba450b40fd9876 0xf642f647798762 0x1e061c38c6a87b3 0x126c21a87311365))) (q (q (w 0x1f1e0708a548f3b 0x17043f0c3531b5d 0x14862908d0a8fdf 0x227a299c4a70a65) (w 0x261a401c8ad001a 0xc1c615480f9e6e 0x205610982a09027 0x174240ec2e91e1e)) (q (w 0x20a61e0841f1d0e 0x2a415c4d11c69 0x5bc456482f8042 0x210e43388a882df) (w 0x3c4a05fc0bf1155 0x1ac464c486789ba 0x6fc2c785c1110a 0x15ac3f188830cfe))))) (q (q (q (q (w 0xaf443982b710be 0x277c43a486b95f6 0x21ac5d388791e06 0x19fc0df87e31106) (w 0xadc42f85ab0ad6 0x21ae57d82bd10e6 0x2f442c7836d0bd5 0x17aa1b6c56b0cfe)) (q (w 0x26022c5c58b1c7a 0xdb40f5858b06ce 0x21e44418f0310ea 0x15ac33f8ba7127a) (w 0x21cc15b885f0b56 0x162e4358afb057a 0x113423980d50541 0x1cdc0d8867f09d6))) (q (q (w 0xadc42f82e519ce 0x220c57d82bd10e6 0x140c4f748c98b16 0x217c44186b11192) (w 0x221415e8873056e 0x16bc56984010b16 0x15ac3498afb03c2 0x21dc1c68c548a07)) (q (w 0xb042b5850302e2 0x140e4bf8afb056e 0x2f5c00580d10cf5 0x5c443b838d0896) (w 0x163c1b686d70db6 0x19fc349897f0a06 0xadc1608ce70ad6 0x1222068c86b15f6)))) (q (q (q (w 0xe1c126845312aa 0x2bec349800b15ba 0x335c717856b071a 0x17ac390886110f2) (w 0x19fc5e8858f07aa 0x162c4358ce70ad6 0x2c54430436d81a2 0x2bec1b681e101a2)) (q (w 0xb94150438d8ad6 0xdb40d8838d1106 0xb04068887515b2 0xaf443982b710be) (w 0x388443b40d195f6 0x19ec142829a86db 0x27bc0d886a5089a 0x18d430388750b1e))) (q (q (w 0x21e41728cd71e06 0x34438f872b1106 0xaf42d5885f10e6 0x15ac33f8693056e) (w 0x2182068cafb19ce 0x344142c4ad0942 0x140e55b80d0871b 0x217c2c5cf0310e5)) (q (w 0x37fc4dc86730b56 0x140c1c688830d26 0x128456c8a2a8b5f 0x21d42d7874f0972) (w 0x140c1c6888301a2 0x1baa068c0d1095a 0x11541dc438d85ba 0xa7406b8ee088ab)))))))) (q (q (q (q (q (q (q (w 0x16be3298c988a07 0x153c285884708b5 0x61c42f8683056e 0x21d442484db1e06) (w 0x21e444184ad0972 0x326442f445b90e6 0x26e443986078d62 0x1a4c22d88850e6e)) (q (w 0x21ec43f88830b86 0x136c50d445b81a2 0x385c56c845e8ce7 0x136c21f8673110a) (w 0x12b4250887510ee 0x220c2e1845b0972 0x21e443f80d110f6 0x19ce6248a4088b7))) (q (q (w 0x2ada22dc28508b5 0x286222dc45b0a86 0x21e443a867b89b6 0x1c5c3978681110a) (w 0x2c5c3568ebb1106 0x34443d8599057a 0xaa352c45b10fe 0x217c781884900f6)) (q (w 0x115c2cc8ebb0d06 0x3c0c42f402b81a2 0x220c01582b70b56 0x1a9443c887308b6) (w 0x19d4521894c8057 0x16ac56c85ad030e 0x2ca454e8059070e 0xac33e893d10c2)))) (q (q (q (w 0x21cc22d80d10d26 0xae22b86a510f2 0x4b402d83f9074d 0x35745de810b1532) (w 0x21dc60683870896 0x2a94424818702e2 0x1a9443988790d26 0x21d43408b29056e)) (q (w 0x4f2096c45b0056 0x16c41d383a506b2 0x4e400581db00d6 0x5c636a84d11a1a) (w 0xed456688f70059 0x21ec2e18bd30d86 0xd845b843f985ca 0x11ba1fcc3f90772))) (q (q (w 0x170c1fc839311ee 0xcf21c9c2e510f6 0x1bc41883f984c6 0x113c226800b0772) (w 0x5c41c583830726 0x220c39b85c305ca 0xadc0c3885f025a 0x2a945948d3b1092)) (q (w 0x21e401588750d02 0x21fc068887b0d26 0xae352887308b6 0x21fc0688ba310f5) (w 0x21cc15b885f05ca 0xac6f988830d4a 0x1a044e3887480df 0x1bc4428ba70e2a))))) (q (q (q (q (w 0x220c22d82b710be 0x1a94439802b1be6 0x1a0c303888480df 0x16640378ebb05e6) (w 0x34443d85c308b6 0x21fc0158df31106 0x522037c6a510e6 0xbcc33085ad0336)) (q (w 0x16ac2338aa500f6 0x344349806f1092 0x2a015c02b08b6 0x153a037cd0d0272) (w 0x16bc14e412d8a1a 0x5c63a6856e8293 0x2812179c50717ad 0x13446c943938b86))) (q (q (w 0x1a0c439885f1466 0x12cc60f821f1106 0x21d431084351be6 0x21e4015872b126e) (w 0x311c424445b8d26 0x116e015887908b6 0x2a233c0471925 0x123c33a84531612)) (q (w 0x30d4619878108ce 0x12841c386930a6a 0x30ca233c02b10ee 0x114458a8c3503ce) (w 0xeec24486a90cea 0x21dc250838708ce 0x21d2233c02b0d26 0xe0c50a83b906c2)))) (q (q (q (w 0x16ae1d483a706e6 0x16b626d843f08b9 0xd841dc81e70615 0xd4c2d688751516) (w 0x30d42d58693073e 0x116c2338c45110a 0x8448045af8056 0x28541dc8875131e)) (q (w 0x16bc1b9804b0706 0x119c62288850b56 0x860158c3508b6 0x12e443a8a2f1091) (w 0x144c10f8873095a 0x31b42068f148b5f 0x21d426d8a1506e6 0xe9c31d85b08c0f))) (q (q (w 0x2c1c5806b03b6 0x1a04279873b0272 0x11340158693147e 0x841da86070d07) (w 0x34462288850b5e 0x119c22d802b0c42 0x1a0e25686828043 0x30d418581e70b55)) (q (w 0x1c4c44286830a82 0x1a4c5458a3f095a 0x11ec015845b0a86 0x15020f3c02108ce) (w 0xac0688c410766 0x2d8a1d9c45b0a86 0x217c3258a350486 0x3c0c389860507e2)))))) (q (q (q (q (q (w 0x12e42d78849110a 0x87c4398c350766 0x11ec22d802b0c42 0x79c43a802108ce) (w 0x3c0c3898a4e8043 0x12e42d78849110a 0x188410f88730d26 0x21d4233845b0056)) (q (w 0x181c442424383ce 0x841da82431882 0xac068846703ce 0xa1457b402188b6) (w 0x8601580211106 0x28b2015c72f0d59 0x127401540d1803e 0x2c628680b08057))) (q (q (w 0xe9a0f3c5c31381 0x4f61d285b1027a 0xbcc53581030015 0xbce553880e8487) (w 0x2ea20a2c2c10289 0x11345e943b38236 0x30144838392876b 0x12fc27343938b86)) (q (w 0x1c2c12843f18aa2 0x12e425087bc84a3 0x119e6fc8c6a88b7 0x11e02380530279) (w 0x27d2029c6b711e5 0x246209ec6110a72 0xa4422a44bf8bee 0x2c8455a8fa088ab)))) (q (q (q (w 0x15060ca84b30e2a 0x167c31383fb16e5 0x742cd459f8a52 0x21f479d88848b57) (w 0x150443f850b0042 0x45443945af9106 0x33d45c2881e822b 0x21dc00f887509f2)) (q (w 0x1a8c333866b0d2a 0x16bc33e87210966 0x1b940b18e5c8b5f 0xdc2303c4f908e6) (w 0x32c465b8dbb0bba 0xe3c2aa800900d6 0x181c09d83ff044e 0x1a8c33386690cd6))) (q (q (w 0x23d4010867d126a 0x275209dc72b0966 0xf540d7864d048e 0x36ec59388fb06c6) (w 0x12cc395802100d6 0x15042d7813b086a 0x2c6c1ea88fa844f 0x32ac593839f03da)) (q (w 0x23d421a8021044e 0x12cc2d7872b1a9e 0x2c9c0f68b10844f 0x89c1b1c3ff080a) (w 0x16bc39584b311ea 0x80c2f68b1a844f 0x190c4ea8371848e 0x37921c7c43518da))))) (q (q (q (q (w 0x91c58d83d50a56 0x89c33f838f13aa 0x842a0872b0276 0xf562d784350966) (w 0x192c0d781ed1b75 0xf546ec41af886a 0x19fc0d7861f048e 0x1cac0108363044e)) (q (w 0x4ec21a88f50966 0x187a0f6c5410b5e 0x1ac40681af06e2 0x19ac65583ff146e) (w 0x1a0451f88ef0606 0x12cc47a813b03da 0x16bc39585410042 0x209c3fc83b88277))) (q (q (w 0x220c39084f90ba6 0x5160a28848835f 0x2aac0108bc30635 0x7b6160807b1de6) (w 0x1562113c5411109 0x2bf421a838f07a6 0xc0e25980210e56 0xa74368857f1395)) (q (w 0xb9435880e10542 0x24a455f83b88637 0x19fc18d887a86c7 0x1344519431b9106) (w 0x12cc21b819f0ab6 0x67c5328830833f 0x51409d887f05ca 0x13440d88a50833f)))) (q (q (q (w 0x2c042ac82a10cd2 0x67c39584350606 0x220c35882e50636 0x89c259813b0a82) (w 0x4ec617814501c2 0x21f208ac1150966 0x16457e88770b6a 0x45442f82b71222)) (q (w 0x30a202cc4b30042 0x16443a41158cfa 0xab20cfc4fb00b3 0x2922156c36707ce) (w 0x21f45658cad039e 0x1ac156887b10fe 0x67c1bb81390016 0x12cc34082270042))) (q (q (w 0x1cac19b419f80b2 0x6bc09d8059033e 0x166259813b00b2 0x87c43b8ae91c41) (w 0x220c43c82bd19da 0x21cc02c86ad0e46 0x31c4571861e8277 0x67e0c081851066)) (q (w 0x87a0d7c02110f9 0x21e439188830cf6 0x21cc15e86ab00b2 0x286426e8c52839f) (w 0x1ac42db85671e3a 0x227c02c889b044f 0x265c2d542b78042 0x229471082b68607))))))) (q (q (q (q (q (q (w 0x840e78b071136 0x1c8c64e821f00b2 0x21ec43982bd0d56 0x17c4113413b8276) (w 0x89e2838d0c839f 0x11ca05bc699016d 0x1afc2788687005a 0xade61e885e805b)) (q (w 0x217a18dc621043d 0xc74540433785fe 0x207a17fc2ff051a 0x14442a6431d99e6) (w 0xdde07c898e86e3 0x394a1c7cb4b10bd 0x128c1d943d38cbe 0x218c1a543b38702))) (q (q (w 0x15fc231434b869e 0xf9c2538362869f 0x19546e98a7c87ab 0xdf21f3c0e10cae) (w 0x41442f43ff87c2 0x10de2938bce820b 0x13c63068d7f0e01 0x217a2a0c53d1885)) (q (w 0x3dc42f45558aae 0x155e172890281ef 0x26d22d5c5c90da9 0x217a2d7cb830ce2) (w 0x13542a7428f851e 0x17e45da86308b6b 0xa1c5d185028bdb 0x181e3588aa705c2)))) (q (q (q (w 0x1d4a19dcc370675 0x84c58e415182a2 0x32641058e308c1b 0x82e1718b81067a) (w 0xfee463871d07f5 0x217a184c30910bd 0xa9442f41bd837a 0xaa6154885e854b)) (q (w 0x217a0e3c1c710bd 0xaac42f42a7854e 0xa8e151885e8557 0x217a080c10110bd) (w 0x3ac42f40ef81de 0x3ce079885e81d7 0x217a07dc0fb10bd 0x1a3c42f461f8d12))) (q (q (w 0x190e346885e8c4f 0x217a157c2af10bd 0xa3442f41c18382 0xbde17b885e851b) (w 0x217a17cc2f910bd 0xa4c16141c98392 0x73614981cc8587 0x217a186c30d10bd)) (q (w 0x264c42f464d9256 0x19ee539885e8ce3 0x217a33fcab110bd 0x280442f468394f6) (w 0x1a36585885e8d13 0x217a347cb0f10bd 0x2d5442f469396ca 0x1a965f9885e8d47))))) (q (q (q (q (w 0x217a35fcbe910bd 0xbc42f46d798f2 0x1b6e6d1885e805f 0x217a083c10710bd) (w 0x3c2442f46e599e2 0x1c561498b388e17 0x217a39dc98910bd 0x27e442f474f93a6)) (q (w 0x1e064ab885e8ea7 0x217a3deca1310bd 0xae442f47f99316 0x2036505885e8573) (w 0x217a407cd2510bd 0xa4c1e6451d8a3a 0x46608c885e8527 0x217a1e6cbe110bd))) (q (q (w 0x68442f481f931a 0xc6018885e8343 0x217a274c4e910bd 0x39442f41cb8396) (w 0x1d6e3ad885e81cb 0x217a362c6c510bd 0xbfc42f482796fa 0xd6c4e58e7e85ff)) (q (w 0x118432c8a7c86b7 0x217e0098011108f 0x218e4518021113d 0xbca063c56b018d) (w 0x170c7728f0714de 0xbce2de8c850d62 0x21ae0718d4b0541 0x3cbc1638bb51e71)))) (q (q (q (w 0x257c7878ee50c5a 0x23263588f4b129e 0x1a5c38485a70e09 0x218c00f88ac8b4f) (w 0x1c3c24d859e8e0b 0xd540f3459f8f32 0x170c7838d99130e 0x19ec56a842083cf)) (q (w 0x233e24d8c3290c7 0xaaa46bc2e514c9 0xb5247ac28d05ee 0x2b5c05b48f78d26) (w 0x14a42b08cfb1bf2 0x2bcc6fb8562816f 0x23ee30b849b1f42 0x9247fc68f0b25))) (q (q (w 0x106c47e40258956 0x19d468948fd881a 0x240e1c3869b0912 0x24022d5c4dd0b55) (w 0x125c5c149079a1a 0x170c464490d8896 0x10ae21584949223 0x3c424d8d0d05a9)) (q (w 0x2c1588950892b 0x180432f847106d2 0x1254239865d0b0a 0xac624d842b0896) (w 0x13dc275824b0771 0x37ec417424b8562 0xb52215c46d0742 0xeec215847506d2)))))) (q (q (q (q (q (w 0xee46fc8c5f0a4e 0x13dc275844b0936 0x317a125c24b0562 0x21da158c4ed09fa) (w 0xb5643c88750496 0xb54162c2c51105 0x2bb42e983b885ab 0x14ac215c49b0c2e)) (q (w 0x21e443b87290f26 0xb5444180bd08db 0x3da216ac31710e6 0x24e223ac11b031e) (w 0x125629488c7079e 0x1b4c64c83c70ba1 0x2ff44c344eb85ca 0x13de52f859089db))) (q (q (w 0x13f61d68c811e0d 0x25d2293cc350751 0xd2e393834b1ea6 0x155c172816d1be9) (w 0x3dc153416d89b6 0xa3c1534585861a 0x20dc2068e0c8ba3 0x21b22e9cc710c96)) (q (w 0x194c368461781f2 0xf441fb83b88c97 0xd9c345858d074a 0x27b42268675095e) (w 0x2dea1e8ca8f1b7a 0xf4430b43f7884a 0x185e13f8c6487a3 0x185a27cc4f91085)))) (q (q (q (w 0x35941dc46178e36 0x2c59686d380d6 0xdbc09c8675089a 0xdbe1b3868b08de) (w 0xee400584230989 0x240468e44c5889e 0x141427986d3098a 0x149a369c36706de)) (q (w 0xdbc27986d300ea 0xd44439436f86ce 0x1ac47878c9905b6 0x1b4e28988768a4f) (w 0x220c29381810aa2 0x18dc31e85b103c2 0x22142e085d70c82 0xa46968ff5202e))) (q (q (w 0x103424b83670d16 0x2222014c36f072a 0x212a1cac51305f6 0x15440c08351033e) (w 0x1bb4211840d072a 0x1ac464c863d0c82 0x67e2e08f0f05b6 0x1b4c2e98f830f7d)) (q (w 0x67c4a4829f0cb2 0x137426a8e3501aa 0x286c7878c9909a2 0xdbc24b802907a2) (w 0x17043588a5f0362 0x67e31e86370c82 0x35441e881d10cd 0x13442a88eb5030a))))) (q (q (q (q (w 0xd4678a85131c42 0x20dc0c28dab14ed 0xd463378f1b06a2 0x219c75a80d51039) (w 0x215478a8e2109e6 0xee478d8351109e 0xf44345819f0b1a 0x10b421c840d092e)) (q (w 0xdbc01483670846 0x20c2014ca5f0362 0xd641dc419f830a 0x36d406a882a86a3) (w 0x108c2168350872b 0xa82014c029110a 0x67c4244395872a 0x149e2858a76833f))) (q (q (w 0xee4293819f0aa1 0xf4401489df0cde 0x108c2168439081a 0x67e1f5885a8053) (w 0x13c4278185106d 0x6c4073419f833e 0x175c7fe84f70b1a 0x237a073c3670d16)) (q (w 0x22cc1dc851306b2 0x154c2a884d101ce 0x67c211842d081a 0xdbc24b84390052) (w 0x11341dc402987a2 0x39c014887881cf 0xdbc253842d0846 0xdbc25388788053)))) (q (q (q (w 0xe561728394833f 0x102c188809d040d 0x164204ec60b0a7e 0x308a188c5db0392) (w 0x13121f5c53f0cd2 0x323c2c8440b889a 0x191c2f7836c889b 0x220c13f8a1b0b82)) (q (w 0xa41b78497110a 0x36945ba436d833e 0x13441b6871b0c2e 0x175c534436d84fe) (w 0x21ca1b6c02906da 0x16440d88883072a 0xdb4283836708ca 0x2ecc439439586de))) (q (q (w 0x141c1ca85c11106 0x1efa1b6c4d106da 0x170450d43958d3e 0x2214027888309ee) (w 0x134424b836710ee 0xaaa232c36d06de 0x1cec5e482db14be 0x154c28585110a1a)) (q (w 0x21cc0c38fc70a9e 0x29c421044c59092 0x1c6c1b383110a4f 0x14fc2828acc8a7f) (w 0x21dc5a18883098a 0x67c2688469092e 0xc4434583d106de 0xdb6232836706da))))))))) (q (q (q (q (q (q (q (q (w 0x41475a8a5f13bd 0x862232c36d06ce 0x100450388851f8e 0x176c01183a306e6) (w 0x19ac21e80e70816 0x38d44ef858d165a 0xa41b3868b1d6a 0xdbc24b887706da)) (q (w 0x185c5664023833e 0x246c02884cd02fe 0x42c02d81ef0746 0x20c40c2812f026a) (w 0x2c43981930506 0x35408180f110ca 0x13c44184650046 0xf441b388771092))) (q (q (w 0xa41b784a7092e 0xdbc2568881033e 0xa630786468047 0xfda0cfc0f11b05) (w 0x2b1424041ef80ca 0x86628885f306ea 0x5c6208800f02e1 0xaaa02acf8500a9)) (q (w 0x2ffc27641c98392 0xcf426e84d5041e 0x288464c81870222 0x1562107c6b105ca) (w 0x1a4412842839bf2 0xdb660c837c84a3 0x55a16ec2dd02ed 0x3fba1b7c6c308a2)))) (q (q (q (w 0x3eec3e343f7862e 0x6c4423440181c2 0x3842c6858f06a6 0x17b47548f5c8817) (w 0x325c19c44658be2 0x2ed41178f5c88d3 0x133621a8a10898b 0x280a276c6530c35)) (q (w 0x117422f83bd01be 0x118c1de87e888bb 0x14fe53082aa877b 0x2ecc6fa857f1b69) (w 0x283a2c6c4db05ca 0x10b42ee89a709e2 0x317c30585d8885b 0x174e06a82aa89e3))) (q (q (w 0xd6a17fc6c105fd 0x85c63e40e381c6 0x1766366846286b7 0xa0a2eec3871385) (w 0x126c294870f0a46 0x14ac394842a8507 0x13c02c88dc8be7 0x1b7c45a801f114e)) (q (w 0x150634c85408c17 0x3d2c79483171d65 0x291c2f88d711e76 0x14641fa460f8d62) (w 0x13821fac27b0bf6 0x136c53645198ffa 0x186e3428e2e8c2f 0x26fa31bcc5b10e9))))) (q (q (q (q (w 0x3544441463d8576 0x203a320c1c50ad6 0x5b443a46478ad6 0x1c431e897f10e6) (w 0x18f63238641038a 0x15ac2c986850c6d 0x19061b5897f038a 0x1a2e453801f1169)) (q (w 0x17044418a1b1109 0x1b0630d86411a66 0x38453685c11a65 0x212407a8d568da7) (w 0x25fc43a86410da6 0x3d6310861b1106 0x18f41f6858b1091 0x220c43a80f510fe))) (q (q (w 0x191c30d897f0d82 0xfb6006887681eb 0x186e43c858b90ea 0x1820adc38702b5) (w 0x1c2231ec1130006 0xe82320c73f182a 0xcdc15143a1986a 0x198433b82a68c8f)) (q (w 0x198c33c82a68d83 0x3ac14782a88da7 0x3ae07585d08dbf 0x123a2e8c953091d) (w 0x4740a3804b0da6 0x123e2d680bc8097 0x1a072c33701c9 0x3dc07245ad8b76)))) (q (q (q (w 0xafe15f8dda81cb 0x230209dc4b90275 0x279a369c72f0e2e 0x9209dcaa10276) (w 0x128c628402581f2 0x1ca66ce800a8e13 0x2b0c2638d890771 0xc9438086c3164a)) (q (w 0x131e38d86050d2e 0x3c02361c2c71825 0x3a943d9829f0cae 0x1af434c8a228e03) (w 0x35740168c5e8e5f 0xfea016c3890896 0xfbc51343fb893e 0x1cfe16a81228e77))) (q (q (w 0x20e2029c3c100a5 0x21421e0c82d030e 0x146a415c1830312 0x1154005482f99fa) (w 0xd5c689834108ab 0x1a142b580a3161a 0x3d44718b3f0d2e 0x21da051c8e3167e)) (q (w 0xf1c2a940f5856a 0xd0604485b4856b 0x37d423182db0ba5 0xa4417a45d389b6) (w 0x116e256845a85eb 0xf02382c16f0e09 0x64405943c19056 0x1b6634c86d88167)))))) (q (q (q (q (q (w 0x2f2415ca870179 0x129c49942498492 0x209e3138826908f 0x240a09ec6970279) (w 0x126c05b45398a72 0x94633e8250816f 0x12522c2c61f0b09 0x315c05e4495893e)) (q (w 0x46608c86e490cb 0x1d6a436c30f1839 0x1c3c213475b8946 0x16be34c85ae884f) (w 0x349a463c64311fd 0x8460548ff8496 0x42608480bc9203 0x169a262c2350989))) (q (q (w 0x17e425f45a78042 0x5261728148897f 0x4b23e1c5b90f85 0x1ac4088412d89aa) (w 0x218e0c888628223 0x217a1fac37507e9 0x159c3fa485f81be 0x190c52f85928feb)) (q (w 0x244e2518ac89207 0x31fa491c07917f5 0x243c0a049258bfa 0x15fc2ec8f26921f) (w 0x160a2ecc0e10802 0xa7c15086570d9a 0x60c1228a1c8d9b 0x24ae40e8596848b)))) (q (q (q (w 0x1dc413384dd0ef1 0x1d043a1874d0f4a 0xd0419380dd01ae 0x375c118818705ca) (w 0xf9404485e0864f 0x286c28f40898aa6 0x1d0c3b84341932e 0xa7a2f0c7f51606)) (q (w 0x1dc606e81310022 0xd7a18fc659063d 0x233a3bcc4610786 0xe477a48cf886a) (w 0x2f545b049339cea 0x61c07e84d909a6 0x189c15549378ace 0xca430985a69273))) (q (q (w 0x2ab449887488653 0x124c1c8848c8b4f 0x123615e86a68723 0x2222353c67d0e46) (w 0x21fc10f889517ca 0xd261578348928b 0x14542a285ed130d 0x247a4a3c6b109ba)) (q (w 0xafc447494b8bf6 0x2eca4a6c02110aa 0x12bc2f4495189b6 0x127421b45e98012) (w 0x25562958898886f 0x191e15781050c8d 0xa744abc0190375 0x1e5c17082871e36))))) (q (q (q (q (w 0xa2414f495b8f0a 0x104098496181ae 0x266c686496f8076 0x3244279815892e7) (w 0x2f1a0acc90d12e6 0x272437344f380f6 0x25f63898a9e92eb 0x3540708e151135)) (q (w 0xe2c0ed85b092ff 0x4dc33c85d09303 0x3ac15182a501f6 0x4de52686a881d7) (w 0x249a2e8c2bd0d51 0x163a493c2bb00f6 0xa8a31fc1f90c7e 0x4da07dc0fb0382))) (q (q (w 0x8840e641379452 0x14402b81f3016a 0x2421c8c630502 0x2d613b81f880a3) (w 0x54c0aa809b0015 0x5da04dc17b02fe 0x17f44af415385c2 0x3d8c4974155862e)) (q (w 0x2b9c37c891f129e 0x160a0bbc6b10ace 0x10420bdc5cf036a 0x8c45d417f8a26) (w 0x88645c89690b76 0xd2213bc6991669 0xee21a4c27f064a 0x1af4216ca09085a)))) (q (q (q (w 0x22fc42186990cca 0x26263028980925f 0x12410381bd03f1 0x7a44ca404983ae) (w 0x1ec38441e98bae 0x9c40f447098576 0x9c60ec87fe83d3 0x160426885c11be1)) (q (w 0x14d424947ff88c6 0x21140c2812f0216 0xf9c3ff83531246 0x2c4a3ffc45101c2) (w 0xa0c158849b02ea 0x276a0bac0b70f32 0x15d43e142838bb6 0xee22bacb1f123e))) (q (q (w 0xfee1fd86d9092a 0x14ba024c04903e1 0xbc65bf81f185e2 0x125616d84d10985) (w 0x2014292c4a70a49 0x7c42b0452f908e 0x9d411545db991a 0x21da0dfc1bf010a)) (q (w 0x1b6643a822b800e 0x205a3ccc1bd0ea5 0xf123e1c1bb0f0e 0x3c1c06c80df0bc2) (w 0x18d45d648179e3e 0xc4433785411f8e 0xc4629e890309ee 0x7e2260c4c11efd))))))) (q (q (q (q (q (q (w 0x23d4136804908d6 0x190c36f80f70ea6 0x118a235ca5f133a 0x13de3e386170fde) (w 0x150645f870d125d 0x2e404380950771 0x1f0c27540938126 0x26743cc8420812b)) (q (w 0x9cc134842089d7 0xabc0c98337068e 0x6944f44635864a 0x16340b6887a8f33) (w 0x1c34332842c8f87 0x27246e0442d8d7a 0x238c0b688830cca 0x199643988791d82))) (q (q (w 0x124408d89e51ca9 0x1fbe0c784918946 0x18c2216c6990859 0x348c12d81911566) (w 0x13d414a810b0402 0x21241f98187071a 0x2eb42f783130dda 0x211629e86990626)) (q (w 0x1d5c42f803700c1 0x38427a8c3f026a 0x21141a18849030e 0x220a1a1c6bd10fe) (w 0x21cc1a188491e06 0x27da1a1c8790fde 0x234449b88459fee 0x24c423084d9085a)))) (q (q (q (w 0xdc5b382890886 0x13d409a829510be 0x61c0708f03071a 0x10b6439847b1092) (w 0xa842ec82130789 0xb940a4886b1e4e 0x222c42887150a82 0x1fbc1a18621085a)) (q (w 0x136400e88448687 0xd0a216c45f08c2 0x1c3c0ba43438cca 0xd0c0d3849082eb) (w 0x84c2bf8e108923 0x21ac1508b5709be 0x3841728a330292 0x21242a0c8830427))) (q (q (w 0x37e455d417582ea 0x19960ca836f0bb3 0x12440ba471589a2 0x10f430041758686) (w 0x19942688fa108be 0x124442580e10d32 0x5d643a834302ea 0xd0e0a98beb0291)) (q (w 0x80435a80951e35 0x99c20b834301ba 0xce4118895b0f4a 0xb940c3820b0d8e) (w 0x22bc0b680bc812b 0x5b446842679176 0x99c2dd88b90e0a 0x222115c22b05fa))))) (q (q (q (q (w 0x99e05e886509b6 0x123c4a888e105b1 0xb6605e843f0212 0x2f444189091155) (w 0x21da1a1c2db05ca 0xd0c435862105b2 0x5b446142d98b72 0xb6438288d10b1a)) (q (w 0x5d411586d910f2 0x794109884e8457 0x22bc45584271106 0x3436c85bb0b72) (w 0x21cc0ba822b1006 0x6fe2f281be82eb 0x8020bac17510e9 0x7960a9829d068a))) (q (q (w 0x1fe407d804b0015 0x128c4ce80f7061a 0xdf46f6404b8d32 0xee2109c5670fea) (w 0x6fc5048421136a 0x1af434c830d199e 0x109421786088457 0x2eb412980b902fa)) (q (w 0xce419e831304ae 0x1dd4089417d8322 0x11045a883b1001e 0xb24165865b0886) (w 0x1fd45ea817d080e 0x8ac43d85671606 0x3944603883100f2 0x212443c81871c32)))) (q (q (q (w 0x1bb435e861f0096 0x220c310800702ea 0x154c20d8a3c801f 0x60436488790c6e) (w 0x2a025c99d0eb6 0xcc38382ab051e 0x21ec6188a5f0c86 0x35406c80df0bc2)) (q (w 0x20c41de82db00f2 0x394425b83e50112 0x18dc0c38ba118ae 0x1b24310884910f2) (w 0x21f40ba800f0096 0x21fc15b8882801f 0x2a025c00f02ea 0x47408b81dd0382))) (q (q (w 0x3dc0a34089933a 0x1ec251899d0112 0xef440b851e8113 0x315c1f28c1719f2) (w 0x2244248197030e 0x1b2400388790c6e 0x2d60de80b481b3 0x5d437680d90095)) (q (w 0x3e439887d001e 0x19e43a783891a99 0xe42025c2a50546 0x240c407800b0242) (w 0x36633b8679051e 0x272009c0131b91 0xe5c33a83b909d2 0x13f204ec49319c2)))))) (q (q (q (q (q (w 0x147c1de8f1f0036 0x315c5a38cf907ca 0x48404e401b8b3a 0x1a4c4a9800b18e6) (w 0x14f404ec31106d6 0x45e34c8a5f189a 0x147c1f78b930dcd 0x3a3a08ec4d109a6)) (q (w 0xd4c2e9414786aa 0x297c321831101b2 0x3c36c40d98d32 0x23dc3a78d56801f) (w 0x19dc29f417d9ad6 0x190c2c8858f06a6 0xaaa115c5c1032f 0xeec41d85af0cf6))) (q (q (w 0x1d3c1ed83b90382 0x24a46b5836f11ee 0x94e24d8529032a 0xb2e0ba82b70b3d) (w 0x13fc27784f10771 0x14a438c8d0b0936 0x3c0ba825285b3 0x95c2e3400f8db2)) (q (w 0x1d6c0fc818101d6 0x1a6403d84a3133a 0xbf43218a5f01fe 0x238a075c175001e) (w 0x67207fc00f0c42 0x362075c00f01d6 0x224428895d0a7a 0x3ac15b8883001e)))) (q (q (q (w 0x2f6404e408982ea 0x1bb465a8a5f189a 0x136c00d409d8d32 0x1bb408b8969030e) (w 0x15ec78f401b88f6 0x16741f2851f0682 0x25a40c384db0a9e 0x27400d856d190a)) (q (w 0x238c15b847b0dda 0x2240ba800f01fe 0x1bb43b580d88037 0x6c445889501da) (w 0x3c0ba88e3056e 0xb640be82fc8037 0x6c165800f02ea 0x29d41a9844c8037))) (q (q (w 0x276471800e8113 0x5bc36d85b91155 0x11ac42440d9803e 0x315c1f2845c81d7) (w 0x61c2ce843f0212 0x3ac43c887709b6 0x220c3108ec10ada 0x6c007817501b2)) (q (w 0x149a04ec873013a 0x297c1418c4d100a 0x22bc45584350e32 0x3440185bb0b72) (w 0x5d4007801b013a 0x15c0ee400f90ea 0x1c24007401b83ea 0x21fc2dd80578db2))))) (q (q (q (q (w 0x1d9c3838ea0813b 0x3440cc80d50282 0x22e43848705115a 0x3c15d807b013a) (w 0x27417e8056813b 0x341fd887680af 0x15e00780570e3a 0x276441863709ed)) (q (w 0x2e1c34289c91a51 0x3661f98849013a 0x3ae43c800f00ae 0x2ddc4418a310c2d) (w 0x3ac07fc87907e6 0x1b6202bc057001e 0x2da02bc05711c6 0x1c7400688770356))) (q (q (w 0x8aa02bc00f00ae 0x15c31a40b785b6 0x39c409a4057801e 0x15c43a40eb825e) (w 0x45e007827700af 0x1c6c13f833f1091 0x186a0a0c00f00ae 0x50408b88771056)) (q (w 0x1c6c1a4411790ea 0x3c02b8117066e 0x154408e8552801f 0x212202bc69d1ca2) (w 0xd5c1dc8c910946 0x244c1b58728822f 0x47606681db070e 0x21440b6811710b5)))) (q (q (q (w 0x11445068c6e822f 0x1a143f183b9040e 0x7640ed856b06ae 0x45c2a08141819a) (w 0x1a5c2b58d13023a 0x267c1dc4117870e 0x1ec2518c910a72 0x5d6424816f870e)) (q (w 0x346c0fc857f19c9 0x110c33a81b108c2 0x42c5b3849312c2 0x4d4097805b006e) (w 0x21ec0c380e3180e 0xe1c23d887f10f2 0xb0c0ba8b3f01c2 0x1a5c376869d022e))) (q (q (w 0x3b64216411782de 0x3c08b887282eb 0x19e45078ed6822f 0x29e429b83291f8e) (w 0x1f8c1ab89c90772 0x5b468988830d7a 0x5b643c800f0ad6 0x5b40becb3f0db1)) (q (w 0x2a08bc873022e 0x2c4c2338453008e 0x126c56b838702b6 0x3c08b858b02b7) (w 0x220c386872e822f 0x5b600781170c0a 0x128c2418c911869 0x19d41c386051b1e)))))))) (q (q (q (q (q (q (q (w 0x35d443c419d97ee 0x45c0ce816d0457 0x21da0b6c873001e 0x1f0c43c419d817a) (w 0x5cc439816d033a 0x2cf208bc00f022e 0x1c4409e86851392 0x45c0b780ff1106)) (q (w 0x36451840ff801e 0x5bc08b83f30c2e 0x36643c80ff001e 0x2ee46af827d106d) (w 0x213c1928b910a16 0x22bc38883050d96 0x1a5c05e88831152 0x3fe06c8117001e))) (q (q (w 0x81c56d86cf0015 0x9a40e2838b148a 0x7dc0fa85b304e6 0x2a09ec56b0d2e) (w 0x2a040c58291018e 0x9cc0ef8a45040e 0x76c0ec8adb068e 0x1bb40d2892d027a)) (q (w 0x1b6459f807b0576 0x4f606c8117001e 0xfcc424809d167d 0x4f443c86c90db2) (w 0x185a04ec0ff01b2 0x131c04e40d981c2 0xfb204ec117001e 0x276007809d02b6)))) (q (q (q (w 0x2c10386131ddd 0x3ec360828d037a 0x3dc2c287f90f02 0x3ee4ce8697061a) (w 0x1a5c2b58d130281 0x76c3a7886281ff 0x344c2d986131392 0x4f61c386971a36)) (q (w 0x4bc0858c070925 0x50643c8873030e 0x16c42e0861112e9 0xaac0d881e10b06) (w 0x15940a080d50d82 0x21ec09e86770cea 0x3864418830d01fe 0x21cc43c88490146))) (q (q (w 0x1bb434e86bd0c3e 0xe1c04e887f0d2e 0x28e441800f02de 0x164c2e0835311d9) (w 0x15ac52f86430b1e 0x10541a08c5681ff 0x3fc5188553081e 0x21e442481870c6e)) (q (w 0x5bc364887f10e6 0x11ec04e800f0146 0xa9c1c787bc8147 0x7843a782aa827b) (w 0x198433b867b027a 0x26246c78bf703b2 0x27400780a30c0a 0x4f614682a48147))))) (q (q (q (q (w 0x64404282750175 0x10843098640810b 0x15ac3f183571f8e 0x1b9a05dc6bd0d2e) (w 0x2141d489c91a8a 0x20dc20680791472 0x22ac2de8e1900ae 0x213c0c3830d0176)) (q (w 0x1af430f80fb0976 0x2f444188af1112 0x27400786ed0d3a 0x3fc0be40578146) (w 0x274007805709b6 0x220a02bc8790146 0x3c02b809d101a 0x344c22a82068177))) (q (q (w 0x190c09f80c704e2 0x1a5c2b586c514be 0x378427540c79312 0x240207dc99d00f6) (w 0xb7c3fd86af1c92 0xf946428c390a16 0x61c5d08c5704ce 0x21ec07d88490212)) (q (w 0x1b6443b843f018e 0x1884051809d001e 0x2ec26d86c900ae 0x18d202bc87910e6) (w 0x3a02bc057013a 0x15c2c5805702b6 0x170c4ab405790ea 0x1e847ee8f1b02a6)))) (q (q (q (w 0x15bc105825b0f16 0x27617281870d8e 0x28e14f87e108c5 0x2ee00589531a99) (w 0x31e32183090391 0x3ee19b874f0395 0x2bb46fc88050ac1 0x2e6a07fc70f0a46)) (q (w 0x394424410989ba 0xd3c30b413f90e6 0xb845d5414189b6 0x5b61f8855282b7) (w 0x5644a989ab18bd 0x566486849712e6 0x112c34c84970912 0x306c79b416f80ae))) (q (q (w 0x14f40b7417d83fa 0x62e03d8ca482df 0x11c1e789070731 0xe1c60683a5073e) (w 0x2e2023c361092e 0x2e60c884330c32 0xee20d2c7271025 0xa0421980b90852)) (q (w 0x7267f986ea838b 0x7140f5886d1235 0x9f4504834b034a 0x1bdc4b586fc834b) (w 0x77e36187b28397 0x7ae14e8eab053d 0x22120fbc18f0655 0x3892129c881152e)))))) (q (q (q (q (q (w 0x1f6452042678a2a 0x61c26c84d304ce 0x21241428a9a84cf 0x220434a82738cfa) (w 0x99e43f825304ce 0x22020e2c1910389 0x289a133c26717ca 0x99c43a4235846a)) (q (w 0x12646a1824284cf 0x99e44082670487 0x28fc1b0886f0e6d 0x1ec0fb42758d2a) (w 0x1a540788b6c83ef 0x2f5c680844b0942 0xa0625082778896 0x21d20fbc2c103ed))) (q (q (w 0x220426884db0502 0x2152133c2671106 0x3e4429428181f2 0xa1607c885c8507) (w 0xa462b585d70815 0x14820d6c1ad1171 0x353c43c42ab8e56 0x10c42df42b78d02)) (q (w 0x10dc39582ab0772 0xc3c0df42ab893a 0xb0e1338878837f 0x12940fb42398472) (w 0x6a446b883083ef 0x14ac155887f1092 0x69c0f641a9893a 0x220c161849d0352)))) (q (q (q (w 0xd8a0d4c4d10472 0x7b629581951412 0x6a42688267117a 0x6a413388bd0936) (w 0xaae21a8aba8473 0x1332031c0630015 0x6a413388bd09a2 0x22f40ca88fa8587)) (q (w 0x8e4161873504ce 0x8e6376832d0352 0x22f411c871511b9 0x55a0d4c2670352) (w 0x8e622882d70cce 0x14ac08d855b1bf2 0x9de268827684cf 0x6a413b831b110d))) (q (q (w 0x222c26d889484ef 0xb0c39686ac8587 0x9de0d4893504ee 0x188423d86c91289) (w 0xb0c44342cb8352 0x1264165831b0587 0x24ea13bc1a904ee 0x1a9c439426b84d6)) (q (w 0x23ba16cc1a90597 0x1bb40d482c30e6e 0x126434085d085fb 0xb6417e83058d2a) (w 0x26dc426427784ee 0x97612e863085fb 0xb6413b863710f1 0x225c3b5825084ef))))) (q (q (q (q (w 0x236c33e84d1091a 0x1c0a128c1a90d92 0xb0e26882c30ed6 0x33ba16ccb53114d) (w 0x33ba184c2d9189e 0x1c5c18484db17b2 0xb0c15e830505b2 0x94613b81a904a2)) (q (w 0x94444586d31ccd 0xd32128c1a904ee 0x81a13bc1930642 0x220204bc09705ea) (w 0x21404b425184a2 0x39dc13e8baf11fa 0x64c206841b1082 0xc1c13b8638812f))) (q (q (w 0x17e45f8427784fe 0xb6601588808587 0x6a60d4887304a2 0x94617082e90f35) (w 0xda41db83810741 0x44a03ac97300ea 0x290401b874b1812 0x3840c3813509ea)) (q (w 0xbd66db83b885c3 0x23fa182c1570771 0x1c943508cff18be 0x14040f643078936) (w 0x35a400541ed8936 0x23bc2e887368613 0xc3e25086950d02 0x221423d81cf10f5)))) (q (q (q (w 0xaf467681af1106 0x73e43988790596 0xae0e7802b10e5 0x90c0e7c2e110e9) (w 0x6a4139825310f2 0x90e23d88810d2a 0x212444281cf10f1 0xac23d8243061e)) (q (w 0x220a0e7c1a91102 0x73c442811514a6 0x128434a81a90056 0x11ba015c87f1102) (w 0x5644cd88f904ea 0x56615e8c0e822b 0x128449e815d0229 0x1a04225890d02b2))) (q (q (w 0x5660ac8872822b 0x73e250893d1105 0x73c781811510e9 0x564424815d10f2) (w 0x1cda015c8810056 0x399415f8125028a 0xb0425086a90cfa 0x1aa4331890b0d2a)) (q (w 0xac25086950582 0x8ac441402b9102 0x87c439411590ea 0x220401581458c42) (w 0x155c5f2888282b3 0x3544cd8bd682bb 0x128434a8c6702ba 0x2f942a181150896))))))) (q (q (q (q (w 0xadc519887482bb 0x5645f2815d1106 0x2124440802b0352 0x1602015c88103ee) (w 0x277427383c70786 0x2e2a0acc567017a 0x298c2cb415d86ea 0x11e20d4c51711d2)) (q (w 0x6ac29741cf8cbe 0x170c5ee41ab8e3a 0x19244d7859a83ef 0x5c20fbc5c303ee) (w 0x16a20b8c12f01ae 0x176a115c3591bf2 0x90e3988435094e 0x1b42129c18514b1))) (q (q (w 0x9d63588a2111ca 0x91215bc05f0e91 0xb2e172805f0e92 0xb8619c8c8b1ea1) (w 0x1a648e80690295 0x26a0a5c4af0ae1 0x141c10e409b9236 0xc3e38e852e843b)) (q (w 0x199c3358b850639 0x2172188c67d147e 0x212218dc897057e 0x4ec42642bf857e) (w 0xc7602c88808277 0x12b435687231105 0x11dc0f783b88643 0x2204190887283df)))) (q (q (q (w 0x229477f88868643 0x220443b80bd0642 0x1adc3ec43218056 0x5740ac854e8653) (w 0x7bc1b3887b0b6e 0x144c6af88310166 0x1bc49e8885030e 0x21e425686810a0e)) (q (w 0x566440802b10ee 0xea437f867513f5 0x576256868106ce 0xc840d781591105) (w 0x358413941599102 0x21dc05e89211092 0x7be01581591102 0x12c4139c18f1551))) (q (q (w 0x7bc42d80ab01f2 0x2292055c88102b2 0xac43b80bd10c2 0x2f443a40ab8156) (w 0x2ae055887e82b3 0x3e40f7c2c104e5 0x1c8428083108643 0x2ac44088830952)) (q (w 0xac43b80bd10ea 0xc4638b82248157 0x56a195c02b10ed 0x2e9443c433d89aa) (w 0xcac44080ab035e 0x21cc71d8884835f 0x67f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,66527433515093),(6,123703179010133),(7,140203169316985),(9,3837386693620959092741),(10,1315106069726666765),(11,1013431976714248337),(13,1035937328051552392),(15,16979255381),(16,2040039),(17,16175112405),(18,1099002018432221337),(19,18135842856281024290144260),(20,8892393607403165581487),(21,14429388853),(22,9335052419175995318471),(23,73751743860435316169031732),(24,7231862344207974834228),(33,319787462467878951),(35,1040451375120163021),(36,6863017554519419576372),(37,609140251994726333643394154548),(38,2576168110887034298529875203817504),(39,139102516093015),(40,72846193319936262564536373),(41,314473948469262345536983933006),(42,21103766315527213498263997697036337198),(43,17114497145),(44,2040033),(49,80274080735364),(51,7969822190145161584772),(52,65289853441461269594054792),(55,1098999269854716038),(57,972865490711134341),(58,1085486271882240133),(59,10847153946334090280966),(62,88255274419400942188396548),(64,5435965562736259462538561948024836),(66,114360820310152),(68,8449347444823514849340),(69,14905541237437054328885),(70,37480279499791652702765088),(72,1216014784571498502),(73,65894131807253458274287751),(74,311998672964299872240641941529),(75,76473708544946561602035793),(77,8191223658023862059140),(78,37783101264014817041489945),(79,549707644132965457773498335366),(81,71335072380426778801750036),(85,131949717815349),(88,53332421566486),(89,13758505095),(90,1085468676876992564),(91,69217054195936639607873588),(92,8892312542607792283784),(93,9076798001593969688708),(94,8322211925),(95,1139536064412590180),(96,9150598488138068787264),(97,28715161434176124608938005),(99,1031422182813761588),(102,127008962699430),(104,53332153114644),(105,14899929301),(108,4612172460519162552345),(109,50583239565331),(113,55531041890309),(114,12953264180),(115,117112150016204),(117,15089828483055858384913),(118,8486529200182671515712),(119,10000425012),(121,117107988783156),(122,16980295801),(123,10268876852),(125,1031430429889052724),(126,30528956027997583424299028),(127,1148557008301654176),(128,10000310324),(130,14295408692),(131,8117526774614909304884),(132,563012082338471968),(136,572025876515356719),(138,9298167936024578629685),(139,9408794346274111004725),(140,9335174029560946270260),(142,127008962699417),(145,572024230469156911),(148,69825095983126),(150,563003285842878496),(155,136905708208180),(156,1098999269854716051),(157,1121512861085466648),(158,9002857887516893413428),(159,4295393304),(160,4612140935321770827796),(161,8412710711890688999622),(162,16712081472),(163,4169432590551519764557),(164,563009331411722260),(165,959367886438342792),(168,145691330953243),(169,68723436593172),(170,572025879065534511),(171,137454054760658),(172,14228095063),(173,68725651234869),(174,76171514195260164779188360),(175,4685909891720541315093),(176,37783101322570959925256240),(179,66800826099900788803485832),(181,990879888885047436),(182,37480279454750158468251680),(183,17114521721),(184,20771479601469491165173610907164680214),(185,140203907670241),(186,2129893194443745983889866337067028),(187,2576175536109455283082613892792364),(188,20605326119329653072569700807524859948),(189,4612154448320548741165),(190,309518863434048459936100737077),(191,4685936918815997894663),(197,1085486271747956889),(203,71335072812815776356147252),(206,14362312789),(207,125908578640019),(208,1139534413736378420),(210,9335137987017682714769),(212,38388006868658302826790956),(213,140202833780929),(214,139103656788064),(215,8855446031524158119989),(220,38388006931717495716503634),(222,11611185204),(223,139103590260881),(224,11074052148),(225,29017724939481407440912404),(226,132505782067336),(227,101166680678452),(228,4685896379820402974745),(229,38387453479834795056046100),(230,1026915284114505781),(231,1130524467246309524),(234,391830761445163027),(238,1035929080371937414),(239,38387970060725903742582828),(242,2555893126505803441505386583392276),(243,2535581006341135234067634657280044),(244,9445872508951670333633),(245,37479061875050856176795668),(246,16980386007),(247,136903694426260),(248,77379554494590914934702240),(251,20771479603947184890741738277058478133),(256,567488191557648428),(261,562985691106353184),(263,4686035998006323879961),(265,54172004156271720790790975113199353881),(268,4169432591650964299855),(270,1139527815391248529),(271,16711688304),(272,8486511197329034125408),(273,990909028627644563),(274,17181450424),(275,139102718173317),(276,138554371768461),(277,17114603733),(282,33854018585804027250221100),(284,1013430327178879126),(286,468430990793498671),(289,1085491219550183584),(290,122106193817057960447385617),(292,572010484829167648),(293,15101255893),(294,9372026984762030350542),(295,69827377619015),(296,1783494176009527342),(297,436862909226819591),(298,140203236122769),(302,4169459613797343158289),(304,14905541230836763295776),(307,8302025743849005252761),(309,788217905451991176),(311,106115355779217),(312,1108018014988288175),(313,118759605084308),(314,38388006891177951573426236),(315,1153060609002799297),(316,69825498669118),(317,69827377635407),(320,1035945022283628568),(321,1026937823028871192),(322,1144031413340717080),(325,31133160660864922755940356),(326,12550823988),(327,12013690932),(328,626471413245770012420326465561),(329,9372085527150213128245),(330,292763115857379348),(331,31435797993665150559920133),(337,846777896022474804),(338,9002857885867223318580),(339,9002857885867223187508),(340,9002839868169239298100),(341,1085491220020125856),(342,1031448024223228040),(343,12953526324),(344,1139534415615680711),(345,623995533130296754882104238244),(346,490945691066671136),(347,14941975299592166645766),(348,140754199715892),(351,16711688216),(353,314474553079813658336079331372),(354,8322490455),(357,2576175524320583525119450425663494),(358,1148557008503054549),(362,4686031507602916499503),(363,9076811514592278274198),(364,123709488111736),(366,35738087759892),(368,122106193546839232147038225),(373,38388006895683750760710169),(375,4575067281746565644332),(376,77380144799412321387192480),(377,38388007003780587782316085),(378,9076770979995937505430),(379,12685107252),(380,139100906020916),(381,140750441906360),(382,9298113859840010592280),(383,139101174456372),(384,139101174472756),(385,309517654397521359266904580133),(386,1126023615995297996),(387,1139543211977138352),(388,972895730904744068),(389,132506654990502),(390,16980090932),(391,1148541614333370528),(392,140204444229816),(397,1144051203006005272),(398,1843320),(399,30226281675577079130800132),(400,136903694917785),(401,69825297276990),(403,170159794701173777186882925672218870620166),(404,1824027676328443980),(405,8053768245),(411,12953559092),(413,314470925970241356379577516064),(414,563003285842649141),(415,136903492878400),(424,140202028417228),(428,17114554581),(429,468429891147636781),(438,2576145825246059550562883025297414),(440,436899747228942415),(443,118761551667353),(454,382841706414252057),(457,534854477731978015660810477628),(458,314474553411792001818159595581),(462,1139542655241158743),(472,224306412503116),(473,14430101657),(474,1098998720098902164),(479,436884899660726280),(480,1008889889078911009),(482,4132561619850535206916),(486,990910679572701236),(488,15369674905),(489,1130524467044843668),(490,8449622217735689380000),(492,1135037413527888044),(493,8302034752147771941024),(494,4686036001857030864941),(497,468430991934496847),(499,454917993894682649),(501,1148548762098589886),(506,572025879065714767),(507,572019281391788079),(508,508942496047562769),(510,38386973832974677137629204),(511,1468287283748200454),(512,4612176957519572533273),(513,549710667369788644338594611334),(517,73753182891143735751909401),(520,463922444504342535),(523,563003284902903825),(528,140199410892852),(533,9445872500154973216928),(541,8855446084306689687696),(547,51682885181459),(548,14351972260597132320786),(557,139104932798488),(562,4685981958661636489263),(563,1013429777422925957),(564,35738289020960),(565,132506520330292),(566,139101173710934),(568,990910679573102740),(570,14429659284),(578,140204713058517),(581,999917878962077846),(586,995399427202392084),(603,508960090381033489),(607,38388006967750691788636218),(608,53882311630898),(609,414377898989232148),(610,572014334193311791),(613,1153054011261837488),(615,972891882613964935),(625,1567320846489067604),(627,4575211414528975290444),(630,563017579560869933),(633,118757524668548),(634,382835107532316694),(636,9335047914476721348704),(641,30225359338372845508173830),(652,15052975560844552863820),(654,9445872497402972569652),(657,1148557008301678808),(658,1153045214564884640),(662,68727664648261),(665,123709353992340),(677,8191210148325296963726),(682,4949363559028124375493191234527284),(683,563000535318700052),(687,8302021240249244057760),(692,213861857525859),(695,15053106176229332672544),(697,572025878663061551),(698,20937795382504471522075606384950853676),(702,1148550411231936725),(707,554002134573023268),(714,4685981960860726730799),(715,288265014660677676),(717,3320792278522472734724),(718,4612122914325856264217),(723,14942277077601376845828),(724,140202833780944),(725,563012082338471996),(726,544997684231725141),(728,130857387475110),(730,563003286044237856),(741,15101239429),(746,37480722248663321169739820),(748,1013430877068910752),(750,127008694263961),(752,170161290143531123540902925155333061099524),(755,9335016377178527531072),(756,8486466161334908158085),(758,4686022496006152257583),(761,1139534415212847264),(771,38388006967722100727685126),(772,13826097307),(773,1144053408674095230),(774,38387859393793699971702821),(775,38388006967746843095261249),(778,3837386693624248025165),(781,117661972242528),(783,16980549684),(787,16443416628),(788,1639378441399312433),(794,17114341428),(795,138552692973661),(798,84030084731409859696730118),(799,636374933560044045777641963656),(800,9408965512754617745598),(801,16443547700),(802,1108018014988288207),(803,117110941712436),(804,3320792278522472734741),(805,68726724984883),(806,8117540287063797211188),(824,1153060609606778932),(825,314470925711986937148620578848),(829,12685000756),(831,1121531561642238004),(833,9002839868169843277876),(836,139100905914420),(837,1144053407936053374),(838,1022420481855488052),(839,1022418281489924148),(841,14429610036),(847,563017030140936269),(849,633901773785977887723682725940),(850,134698496589876),(853,140754200232120),(861,279807698175818434919547650064),(863,77380587498732847335899188),(865,69826370838587),(867,436884902009765913),(870,37782769240639186508480532),(875,959367887646474292),(876,117661972242536),(878,382845004546236437),(879,9002839860471919697972),(881,9445746393866840514580),(882,140754468642868),(883,5132063721736688662495436910100668),(885,382838957635182617),(887,88255274419400942658158596),(896,2515276312908716894928926325194772),(900,14429986969),(901,1112492474402897972),(925,33854018585813373099032620),(926,213856219611140),(927,38387970114800438842490927),(928,1769943792292634630),(929,218254266122244),(930,572019281593229374),(931,213858904293420),(932,222652312633348),(933,3318039),(934,224851335888900),(935,10000318516),(936,81073589989720068),(937,828757999954894900),(938,3252489),(939,3318025),(940,1842018978516606982),(941,968375085693083700),(942,3219725),(943,3318029),(944,3186959),(946,3350799),(948,10847153946333620658246),(951,3252503),(952,238718269719232517),(953,1153060608666992819),(954,3350807),(955,3219739),(956,97926681156481205154250756),(958,3318043),(962,3219749),(963,3252517),(965,3350821),(966,3186983),(968,3252519),(969,12953329760),(970,3350823),(971,216057927548972),(972,7969862735735947329669),(973,217707194990636),(974,132506252402881),(975,222105241501740),(976,224854020571180),(979,3285297),(981,213861052039244),(982,216060075294796),(983,220458121805900),(984,30528771529027800646492180),(985,4575080794195117850668),(987,15089995133836673368108),(989,15053106167432971141196),(991,38388006882170751916015677),(992,563003285440184340),(995,414377898519330841),(996,3252549),(997,3318085),(999,3187015),(1001,3252551),(1002,3318087),(1004,222657145061452),(1005,14647120165776485146642),(1006,217709342736460),(1007,14757800630218742456338),(1009,139103590695085),(1012,27808430148951556166459412),(1013,3318097),(1016,3318109),(1017,3318111),(1018,4464575992126815543303),(1020,139100570148916),(1021,277325772619590373231521382449),(1023,1557204809069111587814628761097212295254620851473637351449),(1025,8486515701484524347494),(1026,140202833862860),(1028,1139534415078260870),(1029,125908847091925),(1030,1148557009375518772),(1032,8892362091552226476165),(1034,490925348289355796),(1037,4169459613798752854093),(1038,572025875709927444),(1039,959370087072161844),(1042,436884902144081945),(1043,990910679573217332),(1044,33853944789822183766851600),(1045,436896998315434009),(1047,105784551419031454325784596),(1057,1139533865389334624),(1059,1153045213960839328),(1071,382835107062423557),(1072,16980295892),(1075,314474553005990655443782287404),(1076,9445872508951536083121),(1077,46733271146501),(1080,562985691710398512),(1122,139104396026081),(1123,8449491592452016078900),(1124,4686036006805437251688),(1127,1085494518890553480),(1136,463924093772251215),(1137,131956831363177),(1139,8214690355266556165292223898001429),(1140,69827377741886),(1141,51682885672982),(1144,119860794851473),(1145,3542202753600629358668),(1146,1098981124422664244),(1147,123709487611956),(1152,631425591586592153365460287678),(1154,508942496181780497),(1159,6789122479188067025028),(1160,4686036006805437218917),(1162,101712879157272),(1163,572010484829118496),(1164,37783101318059662709833774),(1165,12953575596),(1168,119305065365528),(1170,4686022491058282971183),(1171,7969862718693315444800),(1173,314474551271816547086828421140),(1174,12953575550),(1177,299612623073542241224168251399),(1180,7859159749997756579892),(1183,4686017992406457778224),(1184,38386973868998526354579500),(1185,1153060609606721710),(1187,21104030014091880470053096371689832492),(1188,12415664152),(1189,4685941425715100115014),(1190,136896043286552),(1191,69827377872990),(1193,118210855846020),(1194,1013432525932642388),(1196,9003002018649834406093),(1199,69827377872958),(1200,29139474259987),(1201,122060287959175),(1202,127008022601863),(1203,9408979022453115945148),(1206,932341890627543176),(1207,39034340671495),(1208,932333093527847048),(1211,999917878961823879),(1212,9445818456959310561440),(1213,96113661366432238636785710),(1214,1148554810352140441),(1215,69219268282609242130817045),(1216,15973802119),(1217,9335151509363718848605),(1218,98531513050719486512644174),(1219,3320765255823988736044),(1220,140203907670151),(1223,118761551667348),(1226,1139543212245393596),(1227,68726725288027),(1228,1139529467276443796),(1229,14832804046),(1230,12416393268),(1231,118761014739080),(1233,135805055565988),(1234,1153060607593439420),(1236,1108004270019068039),(1239,3984965149811403816965),(1245,4169459613796068098093),(1246,7822144650911939199040),(1249,123709488152729),(1250,1837530776884428881),(1252,16980353230),(1254,1148554810553540792),(1255,139104395894977),(1262,572019281995980887),(1263,125909249728676),(1264,1085473625417760904),(1265,828758549844861064),(1269,31435797989182994966487072),(1273,33854018585810625662386222),(1275,88255274473445787856699396),(1278,130304477339784),(1281,3689754181594427990020),(1284,16980336855),(1290,572010484829167686),(1291,436900846203306001),(1292,572025879736918108),(1293,69827377856604),(1295,1153027620231151792),(1296,69827377725500),(1298,139103053717710),(1300,16712114228),(1304,131956697178221),(1305,4612100396326712680473),(1309,1031448024491663508),(1311,140754200477909),(1312,14905541230836763238432),(1316,563012082741321764),(1317,508960090515308561),(1318,16711622708),(1323,4686035998007666155573),(1327,15369281588),(1329,69827377741871),(1333,139102718173331),(1335,4686022496006420889647),(1342,382835108740366361),(1343,139104933036225),(1346,4685909895017532907553),(1348,1153058410180575334),(1349,136905708183736),(1350,175654130839355399),(1353,139103322169489),(1354,1121531561441165465),(1361,972878684850667668),(1363,563017031214342189),(1366,1824004580007124998),(1367,16711360660),(1371,16711884896),(1374,1067415241476603952),(1375,1013430876934627488),(1376,76775866424604137023455430),(1379,4058752127208035762198),(1383,936844940499099784),(1384,572024230469492830),(1387,127008694296791),(1394,1144046262788087982),(1395,38387490413869084560539692),(1404,1121531562515169464),(1407,27203967239144241109311494),(1409,3837386693622905561120),(1410,9445872513900143747260),(1423,544992186539229222),(1425,1071978770998018193),(1427,1085491219751551112),(1429,1139534415213011092),(1431,76473450461721297935818940),(1432,140754200305848),(1433,8892371098751481217159),(1437,37782916828106975730901013),(1439,131956697145449),(1440,8855464092651978825812),(1442,9408924968811891458255),(1447,1062976521022120100),(1451,382843355748802580),(1453,1842001386330562566),(1454,69826371133531),(1455,123315119582654135588864081),(1459,387322213545590788),(1460,15369691349),(1463,572010485097603104),(1468,1139531666433941652),(1476,14967038156),(1477,572019281996062790),(1478,34155991781788153232621605),(1479,936845490254913669),(1482,7231862348606625349765),(1483,123314012683421475182051360),(1486,16174760113),(1487,831929559901757939104627564577),(1489,572025879736918076),(1490,4686036006804967399511),(1496,1040453574210543748),(1498,69827176046639),(1501,4132476041012858945552),(1502,127008492937429),(1503,3099395315889445421062),(1506,18610956671574681050394325957069651972),(1509,563007134804615245),(1510,468430992672219143),(1514,3837386691975785865248),(1518,486445941273698372),(1521,468429892825489444),(1522,139104932995287),(1523,96114288681857373589422126),(1525,33853944789819433645621292),(1526,29140346839060),(1527,1157494381789184064),(1530,130857387729111),(1532,468430992873545735),(1536,4501496501875354517541),(1537,37782953708079925550268453),(1542,127008023158934),(1544,572024229395554366),(1548,98834371735454046510235724),(1549,33853944789827131569438764),(1555,14508290530588405591506951),(1558,1148550411634450625),(1562,16175022289),(1571,136905372737689),(1572,1824027674583752780),(1573,1783495277937418316),(1579,563003286044188704),(1580,436895898266763281),(1582,1148554810553671864),(1583,119861197504711),(1584,3984965149814424215629),(1589,118761216065669),(1590,8412688191693260423366),(1594,14295408774),(1595,1004421478589571220),(1597,1144046262788169902),(1602,68726255427661),(1603,468430992672694351),(1604,9408924974859943542960),(1609,118207634522244),(1610,88255422209552704338296836),(1615,140754200207544),(1616,139103322218702),(1617,8302021240249244057753),(1618,1085486271747956872),(1627,9445872513900143747292),(1629,4612194980716792520757),(1631,4169450606599229415441),(1634,4686036006804832919605),(1637,31435797993673398306627605),(1638,1196169),(1640,604183958513339698478453014661),(1652,572019281391935567),(1653,563017029805056045),(1654,136904567349432),(1659,508966138433806372),(1661,9445818456959444770976),(1662,52232909922324),(1667,8486475169086804394118),(1670,120960776315013),(1673,140203236540623),(1674,27204041026120535947534340),(1677,130857387704535),(1685,1787984030600568836),(1687,129757741752484),(1688,9335065929974743187604),(1691,972878685320454295),(1704,1139543212245663908),(1707,1135039062861840517),(1710,139102651064525),(1711,508960090515251217),(1713,7121289990348714901664),(1715,3837386691973973352455),(1717,15101255815),(1718,508960090381361169),(1720,572025879736934462),(1733,118761216065689),(1735,130857387614374),(1738,1013431976446263501),(1744,7674768869354546274440),(1748,869296995013279880),(1765,9335065929974743187652),(1766,9335178535360133562461),(1768,972878685320454294),(1771,4612122903329531928601),(1776,1085494516138762376),(1780,1837528577726980174),(1781,1148550411634393254),(1782,10847153946333888954374),(1783,4612231016111485501508),(1788,15101280465),(1793,3689610048812018343940),(1797,8264704341708907126809),(1800,3689691126249694732292),(1804,626473226744648405331644784657),(1805,27204004159657838140555282),(1807,136905573982392),(1808,572025879535558743),(1809,139104395829441),(1817,3468379737510098706453),(1832,508960089911697440),(1840,114905475432480),(1841,122609573044256),(1845,4612122914324849532948),(1849,544996034964398118),(1853,1837521980522930254),(1855,454892702778163205),(1869,8301994206005149507717),(1874,4575080794195117850661),(1875,53332421533776),(1876,508963937866604583),(1882,1022438075987951764),(1886,9482747966750479745108),(1887,9187559531922454118424),(1888,126459139006569),(1891,7896165820435117408342),(1893,4058752127208035393543),(1897,572010485164728352),(1903,3542193746401240399948),(1906,4686022496006420889679),(1907,32644834507263269157642261),(1910,120960574496901),(1917,107761266991175),(1920,468429893160902701),(1921,4612122914324849532953),(1922,436884902143983641),(1927,69827377856572),(1928,140204444393656),(1931,34156176249234388490338350),(1932,549493033964593171),(1933,68723436593188),(1934,572024229798355023),(1939,382843355748802585),(1940,69826370871355),(1942,1013430876733210772),(1946,1842020078028251140),(1947,68726724976693),(1949,572025879736934494),(1955,4575224926977527496773),(1956,37480869840641306955325488),(1957,4612235519711716900941),(1959,1010196855158192875277879296077),(1960,1819524072808636460),(1963,83019436843093),(1969,468430992672546863),(1972,968361891083763860),(1973,508963938873499696),(1974,508942496181723153),(1978,123616465476733266517180420),(1982,7423673912400549904965202289737766),(1991,1567320846489067599),(1996,563017030409134125),(2004,626471413061253009550160543838),(2019,17114325164),(2020,454896551270391828),(2021,454899300049461268),(2024,9335137992517052792985),(2041,69825297096763),(2044,16980090944),(2047,68726725247027),(2051,1157564208629153856),(2056,141304223629408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9468383851335 0xd9c0cf8ccd02ba 0x133a0aec4ad0042 0x2ce05983b9084a) (w 0x67e44081af067d 0x16ac43d85b703ed 0x6be288850d05ca 0x8640b881b71a29)) (q (w 0x16d443d85b71492 0xcac2d5887d035e 0x84015818702ba 0xb9422b86c91102) (w 0x21fc43c80ab033e 0xa0425881ee82e3 0x9ca0cfc02110aa 0x9ca0d7c85d050a))) (q (q (w 0x214a0fbc8530506 0x6ba0fbc1f70582 0x6be1608a950d22 0x12b443c85131092) (w 0x2204015817110ee 0x1a4415f87368503 0x5c448a8a8b0d56 0x220405586c9095a)) (q (w 0x1bc2688cba8507 0x1a0405580790166 0x20b2037c881095a 0xd6403783c107f2) (w 0x7dc79d81af10ba 0xb9425686c902ba 0xac141819f0502 0x1be055888102e2)))) (q (q (q (w 0x3e422b8ebf03dd 0x5c4037888110ae 0xee202cc88100b2 0x20ac43a406f8abe) (w 0xa2a059c32b00b2 0x57626e8547088e 0x117a059c0b310f1 0x212c25c827301aa)) (q (w 0x136c21f89150622 0x4ec4a68ba50636 0x2ac015887700b2 0x2ce05988791102) (w 0x2cc781805910e9 0x374209dc8790156 0x63c16081719a6e 0x22044268921033f))) (q (q (w 0x35413941af80b2 0x2cc73581ae83df 0x4ee055813b10f2 0x2ac02c86c90229) (w 0x4ec06a8aaf0166 0x155a02cc87f1102 0xc7402c40ab83de 0x2ce440814500b3)) (q (w 0x18a08ac691147d 0xbc42ae406380da 0x1b6254819509f6 0x9b40eb81cd03e5) (w 0x250c666800b0406 0x199c011822714d6 0x220402c84ad147e 0xb2a09dc8751106))))) (q (q (q (q (w 0x20c409a814583aa 0x11cc019805101aa 0x4e43358ccd0016 0x12b40118a3f1a1a) (w 0xcac02c8ed309a2 0x2cc4408681030e 0x6bc08a8884835f 0x220443c88750276)) (q (w 0x4540368874822b 0x2f2036c88100b2 0x45619580b31c16 0x13440ca8ab712f1) (w 0x3c0c02c88811466 0x454059832b017a 0x5141df406d80da 0xec41f080e68277))) (q (q (w 0x4ec06a8b5b08e6 0x329401980511062 0x343409c8ccd0016 0x134426e84ad0046) (w 0x1a042898ed30b6a 0x220c08a887510f2 0x164036871f0e56 0x14605988810656)) (q (w 0x2cc028818710f1 0x220402c806d0e56 0x22040368713110a 0x1c7c64f405180b2) (w 0x2ce07c827280db 0x220449083211091 0x67c426411580a2 0x1444908881022a)))) (q (q (q (w 0x4e60288848822b 0x4ee2a78b9f0a99 0x9240c08f571ba1 0xb044be831b0a26) (w 0x454015887700b2 0x4e444080510972 0x136c055405190f2 0x220416084b9017a)) (q (w 0x21dc08a813910f2 0x4e462380510056 0x26ea015c0591102 0x3a9c2244051841a) (w 0x6ec3c185690cb6 0x17dc28a86f680b3 0x45634d887c8157 0xcc419a8f490645))) (q (q (w 0x384793846108c6 0x2fb430682a08273 0x380c15041458056 0x10c2d1419f8dd6) (w 0x195c14380438b42 0x5120d7c1df053a 0x21d2028c5f100a2 0x73643b81459656)) (q (w 0x21c412d86250085 0x165a0eac65703ca 0x54c6b8881d047a 0x6a4087860683df) (w 0x7ce3588aa70252 0x7de43e8b4f10f5 0x22b2101c64b0539 0x2212124c8d302de)))))) (q (q (q (q (q (w 0xa42139c87702de 0x5bc45942818d0a 0x386c601428391be 0xba42e78f0e850b) (w 0x257c39d88e88523 0xafe40e81530b2e 0x2222160c20f10f1 0x2302165c89702de)) (q (w 0x15f2178c8a902de 0xac46988030a62 0xc6e4e788828623 0x56c26a828502f9) (w 0x5f61438f1b1e6e 0x23a43f985fb105d 0xa162cb879f12be 0xc7626283171e09))) (q (q (w 0x80a07ac0f51105 0x7a2101c2e9102a 0x2fd443d41e98e4e 0x9e2190c87d10ee) (w 0x99431989c50b2e 0x1e7c2ea8c491abe 0xc8e3cb87a50f42 0x1bf43158de9096d)) (q (w 0x17bc190432b8d76 0x10542cb832b067f 0xc8e3d083230756 0xcae09581270089) (w 0x74c1bd84c10a9e 0x15a44e2808f1892 0x10543b0878d0f9e 0x1e0c3c4878b0836)))) (q (q (q (w 0x6406b81bb00b2 0x1bac14d829d0a06 0x6635c80ab050e 0xc8c00c833f03bd) (w 0x261c35b8be68033 0x18ac31682650826 0x1e5c3dc87a50baa 0xc6428d86fc80b3)) (q (w 0xd0623688828647 0xc8a0d6c1ad11a1 0x17bc02c83ab075a 0x1e5c40387b90642) (w 0x21e202cc0190f42 0xa7444180d5039a 0xc842f786c30dd6 0x6600c8059050e))) (q (q (w 0x15ac3f1891b0a95 0x1024441887b0326 0xc8430e8059880a 0x8b4376862110fa) (w 0x44c3b840198032 0xc8e4e28632839b 0xf0c25b43439e2e 0x3c5c1a1858104ca)) (q (w 0x1e5c3d287a1130e 0xc6618c8278868b 0x1ee414e8657068a 0x196a1a2c7970f66) (w 0x106c064816d07ce 0x4d401b80610226 0x4c21a3ce7f025e 0x1f7c00280c900c2))))) (q (q (q (q (w 0x15dc23180058cb6 0x152413286330afe 0x1e8c1a381850a8e 0x1eac3d787550ede) (w 0xd1e14f8e7f0fba 0xd262b28d1b10ed 0xd2e2a983c30b02 0xf2c1aa85790009)) (q (w 0x1e9c3ae875700fe 0x151c13287a50f52 0x1714319834b030a 0x3fcc13c8347082a) (w 0xa7414f81eb10fa 0xd1414386b91cfe 0x162fb85ef0032 0x94c1e4803d0149))) (q (q (w 0x9940c284b700ba 0x1e844c389c50686 0x1ee418c87970f4a 0x1fe3cf87970e92) (w 0x53c2c4829905a5 0x166c0b6877b0c46 0xd2a052c2870f5e 0x17bc05284150b8a)) (q (w 0xdec0478044814b 0x1d0c3b1808f83a6 0x1f743d687910fa6 0x1e343e7808e829f) (w 0x1e8c3a0808f8ec2 0x171431982650f4a 0x6142a4814f03a7 0x1bec052812b024e)))) (q (q (q (w 0x1fc43e86b901c2 0x17dc00280dd01ae 0x10540e940a58032 0x2340958127029e) (w 0x38405286f51abe 0x17dc00280dd01ae 0xd2426040a58032 0x2efc04787c4829f)) (q (w 0x188c32a858106ba 0x1534264812b024e 0x357c167814f0a9e 0x2941d6850f04f2) (w 0x1fc14386b910fa 0x1407080dd01ae 0x1600c85ef0bee 0x194c14380ab0689))) (q (q (w 0x15dc316408f853a 0x1ea432d84b704ca 0x143c62480c309ce 0xa1c35c829b0dee) (w 0x374070881b00fe 0x1fe0ef808f01ae 0x2ac6af82d10d75 0x1fc28a840f0e8a)) (q (w 0x4d2002c019000a 0x300414f407f806e 0x1fe03f812e811f 0x332a052cc010535) (w 0x141a040c38cae 0x53e20d825c800b 0xa720e9c0030225 0x1f6432987b505da))))))) (q (q (q (q (q (q (w 0x7fc3a2812304f2 0x1bdc2a4829684bb 0xa5e73f86530cae 0x1d5409a807f00c1) (w 0x271214ccc4b0a92 0x194c35b829d0f6e 0x18c414b82990dee 0x206c0ff825d0462)) (q (w 0x8fa14bc5f9029e 0x8fa01fc03f007a 0xfc0998039006a 0x11201ac16d0c52) (w 0x152475486310466 0xdec01a812b024e 0x160440c8b5b0fa6 0x193c3ec83b10fba))) (q (q (w 0x48c13c86fd0c92 0x3842fc881b0e8a 0x1bcc195808c806b 0x30c176837b014a) (w 0x1ed45ad87d30fb6 0x1f641d887dd0c92 0x103c5ae80d701c2 0x8ec118862d0c62)) (q (w 0x206c14b8035046e 0x21f201ac5f903fe 0x15fc2308875177a 0x142c43b83e50c56) (w 0x1714630862a807f 0xa7c01f88f2808b 0x2ef40d6403f8032 0x11401f80e110ea)))) (q (q (q (w 0x194435b86fd0a16 0xb5443b86530c9e 0x142fc80350e7e 0xaa002c02b0032) (w 0x141c5bc401984e6 0x5bc30588c0806b 0x6201fc28310ee 0x114c6664005800a)) (q (w 0x37e42958489074e 0xe1c34d849b15ae 0x160028872811b 0x98c525841b0675) (w 0x4d403f863c814b 0x1adc4e240c3825e 0x19cc5af862a8257 0x8ce79487a10baa))) (q (q (w 0x8cc20a82b50c55 0x87443a4233867e 0x8fe0ec88831062 0x21f411f8d8f10ed) (w 0x4ac2a842b58bde 0x206c3d086730dee 0x38411982b51e52 0x1d2c05280c301aa)) (q (w 0x4ae0c38a410eae 0x138c20c84c90fb1 0x196c04783e70c66 0x32406286f50de2) (w 0x44c1318f6d0512 0x17dc3a587570186 0x17bc190807f025e 0x8fc63a8874818b))))) (q (q (q (q (w 0x21dc1c389810b62 0xccc5c682a08467 0x70c35b86fb0662 0xf9c0a387d9083a) (w 0x60c19082330272 0x6b42f785f7018a 0x23c2098328818b 0x18b431889f70b8a)) (q (w 0x98c02f82890192 0x1d2c3ab80c30226 0x1e1c03f8135025e 0x22a427c83d4811f) (w 0x220c43a8bbd1156 0xeac1f281788273 0xac09c8cfd0a36 0x2ef443b41398a16))) (q (q (w 0xcd4261417990ea 0x33f43ec84e51ed6 0x4e40bc83e7028e 0x23c0c081cb0a16) (w 0x1fb43fe8807018a 0xb743d0879f0f36 0x202047c12b035a 0x98c02e8133007a)) (q (w 0x29043af87490466 0x35c070812b035a 0x8ca01ec08f01ba 0x4ac0d6803d0306) (w 0x3ea201ec08f01c2 0x1bf416d832f157a 0x1b8440487388103 0x1141ae85810b82)))) (q (q (q (w 0x193c040829b0376 0x1bdc512897b0d5e 0x142c20286870dfa 0x1a74441817910ea) (w 0xac376832d0c42 0x1ee401987870bde 0x1e5c3cd87cd0e92 0x17bc79487a10f3e)) (q (w 0x38406e80d7007a 0x4ac0d6808f01aa 0x232c0b788aa807b 0x80448280c2808b) (w 0x2063cf874b0eae 0x9ca047c0030399 0x14a01ec02b007a 0x18c47b581231e0a))) (q (q (w 0x16542fc83f7062e 0x1401e801904b6 0x21fc18d8872800b 0x272413b4019800a) (w 0xf613f87270996 0x21f443f8019110e 0x27ca00cc883000a 0x1ae416384d91822)) (q (w 0x2d9c3d981df01b6 0x1fc5b7885f004e 0x14e070812f026a 0x165c14e8a850985) (w 0x21ea062c0e10f66 0x151c4f9846306aa 0x7ac37c8c110a1e 0x31414386b90392)))))) (q (q (q (q (q (w 0x3982029c0e100a6 0xd4c3da83a31892 0xa7423084d905da 0x2d9c14480c901b6) (w 0x4d403f805b10be 0x20c2062c0e1025e 0x712095c873034a 0x614095413980f2)) (q (w 0xe1c43f80c50302 0xa0402981ff10ee 0x21f400c888310fe 0x1e7445c4019800a) (w 0x35745c44053911e 0x23443c40c5977a 0x6443b887d028f 0x1ffc71183b88033))) (q (q (w 0x1141c389cf114e 0x9fc01f81e90996 0xa0c165869b02de 0x64124887717de) (w 0x66002802b10fe 0x5e64c38c49142d 0x153c06a84d116f1 0x2ef4085850b025e)) (q (w 0x398c24941a5981a 0xb6c1a98b2f0746 0x36c14e846109a2 0x42c5b382890192) (w 0x4bc03f805b10be 0x69443a80e1026a 0x21dc08a8883070e 0x6960c3887f10fa)))) (q (q (q (w 0x716457808d1175 0x4d402d88cf10f1 0x14ac67d41c981c2 0x7240c088792022) (w 0x71444180c510ea 0x140d281ad10ee 0x5bc46c40058032 0x92c4504019915e)) (q (w 0x29ac18483b8818b 0x28246ae849700ea 0x2584064817480eb 0xdc42f8b670512) (w 0x5d607084f5026a 0x93443981d900b1 0x5bc59f80cd17ea 0x16601585bd0c42))) (q (q (w 0x21cc01ec03d10fd 0x14d402383b8834b 0x220a023cbbd0a76 0x21f40028059034a) (w 0x21d40c3817480b3 0x1402c804702eb 0x282409c400590fa 0x51a0d2c3c100b3)) (q (w 0xb1443b887d000a 0x18441f540058056 0x10142a541ad9a26 0x2fd456081d90812) (w 0xe1c34d856b019a 0x21ec3808fc8819b 0x64c31080cd167e 0x824439803d1236))))) (q (q (q (q (w 0xac0b781fb03fa 0x38443a403d90fa 0x1fda01ec03d019b 0xd7c67e84e50f92) (w 0x2d5c2f786f70786 0xc8432981b30986 0xa74150818710ea 0xb8c23d82951f96)) (q (w 0x21f4023803d019a 0xac23d8273000a 0x1601580f51106 0x20fa01ec42f11e1) (w 0x6ba0e2c8bb1526 0x354028887b052e 0x17c428389991016 0x125c225802b0b76))) (q (q (w 0x1d443f41c9800a 0x1d601582730392 0x6ba0e4c96d0771 0x17c401585bb00a2) (w 0x8f44b7837c835f 0x1054207825d1832 0x16ec02881af08ca 0x14600280cd0056)) (q (w 0x4ac268818501f9 0x21fc393819304ee 0x21fc7fc899510f6 0xb6c6e6412b81c2) (w 0x19bc070829d0146 0x21aa0d7c6850816 0x134c50186e905b6 0x118422f83c309a2)))) (q (q (q (w 0x6bc32986591e3a 0x1a142eb840b0cde 0x6be070887f10f6 0x1eb43ca87d10425) (w 0x2f543d884d91cf6 0x2e20e5c56716de 0x16441940b99412 0x6ba02cc87f030a)) (q (w 0x6be070802b0396 0x28c20582db1305 0xc7c34285d7053a 0xdc0d785b901da) (w 0x16427a813510be 0x21fc43a80e10256 0x1403a859900a2 0x21dc01582730056))) (q (q (w 0x84a028c02b058a 0xa244fb856717aa 0x1e44061811300be 0x1d5c3a587d50f0e) (w 0x4d403f879f0f36 0xac16e8295025e 0x35401a4059830e 0xd623d831d00b2)) (q (w 0x16e4283880b10f5 0x14028802b006a 0xc740668058806b 0x14028803508f6) (w 0x14423d803502ea 0xd6015847b04e6 0x64410e803d159d 0xaa028c07906b2)))))))) (q (q (q (q (q (q (q (w 0x15c345405981ea 0xd601a805880eb 0x122c08f82270015 0x125c5c4802d12c6) (w 0x1f453e402d9aba 0x21e202cc0e1063e 0x32da03ec8730be6 0x102c3378b05092a)) (q (w 0x21ec80386850bae 0x3842dc85bb10fe 0x3243bc40a38056 0x1e2439e87cb0b4e) (w 0x16607080590f06 0xfa475282d50df9 0x3d1c35c8ae71296 0x185432d81b50982))) (q (q (w 0x258406d829d08c2 0xac07082890192 0x217c02c8b670ace 0x384097813500fe) (w 0x25bc4998b1e8187 0x1f2064c02b01c2 0x11ec05180c30302 0x21d203ec02d10ea)) (q (w 0x21dc00680a3809e 0xac03e80c39086 0x1f401f82ca80fb 0xfe01580c308f6) (w 0x10c6f685fb06f9 0x44c3b8865700fb 0x1f543a580030002 0xb743cb878f0f3e)))) (q (q (q (w 0x2f3454685a48187 0xa243a480db92de 0x1e0c06189f70cae 0x30e16e879f0e8e) (w 0x36c5b387510261 0xa8432b82890366 0xa541718183053a 0x1f5403e40c38186)) (q (w 0x1f63cb878f0f3e 0x36e01f847b0185 0x51408fc97f116d 0x2c7a06dc0db01aa) (w 0x2fe44b781310072 0xb747e5803980fa 0x159c015803f08f6 0x51606a81448257))) (q (q (w 0x4ac0a2802d1135 0x36e002803501b6 0x261428d87d31001 0x193c35b85a107d2) (w 0x17f418b86f90dfa 0x1f67e5807c8257 0xe3406185670192 0x4ac06d80e10187)) (q (w 0x1401a803f08f6 0x51625382ac81b7 0x1f62b382dd00f9 0x1f4407383ff00ed) (w 0x1d04698898f0f1e 0x514455807d01aa 0x172c666800b0066 0x210c44c84a714d6))))) (q (q (q (q (w 0xada03bc03f0056 0x4bc09a807f021a 0xac051807680fb 0x1dc051812a80ef) (w 0x30a03bc02b007e 0x1dc00680e10256 0xfc01580db1086 0x226a03bc005006a)) (q (w 0x21a418340a38442 0x314392824b113a 0x16e401a85990146 0x1401580770b76) (w 0x217c01b80588147 0x166070812f026a 0x158a061c1a51175 0x1c9421a86e31942))) (q (q (w 0x60c061849b038a 0x28c07080590302 0x16ec2dc8035007e 0x28e002802b00ee) (w 0xe72061c8c5115d 0x210c05f80c3118a 0x1dc2dc85bb0146 0x1de00280350056)) (q (w 0x229a051ca090bb1 0x2fe0b788c10496 0x156440281630a65 0x148c38780ff1bf2) (w 0x13e425388b512ce 0x1d4421804f0d0e 0x28a03ac02b017e 0x180a051c5010302)))) (q (q (q (w 0x2043f888231f1e 0x1e7c3d080430b4e 0x159c07180c91606 0x28c02c82950b72) (w 0x115c08b868b1182 0x38401582dd017a 0x1dc01f832d00ea 0x164418005006a)) (q (w 0x129c292884703e1 0x2c0328092806b 0xfe01e826f171e 0x19643e804710ed) (w 0x9e425f89471435 0x74a03ac95f11d2 0xa6403f812f0ede 0x253c0a785491896))) (q (q (w 0x165c2fc85ed1e96 0x20740a986b100ea 0xf1428a8ce880eb 0x504296801d1406) (w 0x364200844108c6 0x19443a87c109b6 0x7600286b1103a 0x1de24b8c7701a5)) (q (w 0x74070806510e9 0x2060a9892a803b 0x1f745d18d2b1e35 0x2ac0f987bf0b2e) (w 0x374358869f154e 0x15cc28988e90102 0x93c71989168127 0xcf402a40a38a26)))))) (q (q (q (q (q (w 0x20404980a313e6 0x15cc71088e90d3e 0x14358801d0a26 0x9cc00ec005041e) (w 0xf46d040558056 0x15ba049c27d00f2 0x24c418818501d6 0x64c1dc8c2d10fe)) (q (w 0x21cc1928359035a 0x94c3a640a3910a 0x20c40c2856f1e6a 0xee4616809310fe) (w 0xd644968193035a 0x37406b888510e6 0x7402a887d0146 0x15c45340a3800a))) (q (q (w 0x15441580a30157 0x20f2051c02b003a 0xc9c09c810f04a6 0x2741ac8095119a) (w 0x1b1c41580ab11a6 0xac0c3820b05ca 0xf7c043883e8187 0x103408782531912)) (q (w 0x142c04a8551064e 0xd841e98901013a 0x20ac05585430d92 0xc4c0c3820b065a) (w 0xb9436382571bae 0x6b41a840878056 0x30c4428087018b 0x3cdc06a84d10b82)))) (q (q (q (w 0x8c4100815302b6 0x375c363820b0626 0x2ac05182e5030e 0x1400e80551056) (w 0x16ec03a401d8056 0x249401c40558056 0x1664760887b0ace 0x54c02a887f0046)) (q (w 0x74358802b103a 0xec0994039800a 0x119411e85490082 0x1d0c0dd8f1b0b2e) (w 0x312462585c30f12 0x2b445538f4b1192 0xac2dd85f11ae2 0x173459d403b8d62))) (q (q (w 0x1e8443382790762 0x159c49280430b2e 0x3c742cc8ec110f6 0x5f2020c6b10056) (w 0xa44020815b09ba 0xec43f802310f6 0x3c7401c80dd01ae 0x115c002801d0d62)) (q (w 0x11042968c1a8073 0x364200814108c6 0x15443a87c109b6 0x1ac478e80cd103a) (w 0x9cc00e8039000a 0x2f540be40398056 0x1142dc85670b86 0x13740d885c11a5e))))) (q (q (q (q (w 0x56c78d8f3701ae 0x80401580ab02a6 0x1b1c1058231041e 0xb940c38f031bae) (w 0xe600e80050072 0xec412884d51441 0x20406e8b5b0e86 0x83c22388e90d3e)) (q (w 0x5fc78e85730a26 0x8bc0b0403b8d62 0x17d423f85a30a9e 0xba432b87a11bda) (w 0x3cd400882a1053e 0x4bc09a807f0f2a 0xac0a985bb0ade 0x10e26e87ba8083))) (q (q (w 0x1acc26484470299 0xc8a022c50d088a 0x99402180451232 0x1e7c3a3877d0f46) (w 0x24c0e440558f42 0x20c41ac827d00f2 0x20ac0558873110a 0xec01581850302)) (q (w 0x1400e80390082 0xde432a8d668083 0x3cd45ad8f750266 0x37401585bb0ade) (w 0x574243407581ae 0xa2a03fc0b10a8e 0x3b2c5638b5b1e9e 0x2c406b80dd0b76)))) (q (q (q (w 0x21e0158075024e 0x15448c82e90da9 0x1fc0ad80870bea 0x1d40c281270162) (w 0x864002804101ba 0xac00e80390b76 0x14441f185508083 0x11fc32b8dec80ab)) (q (w 0x107c0088551053e 0x1e540758f350fca 0x137426a80430f56 0x154097810f026a) (w 0x20a47ff829e80eb 0xec2008c05f0022 0x4479a8751082e 0x154c286847f0aea))) (q (q (w 0xec02a80750a9e 0x434087813502a6 0x21ea008c02b025e 0x1d643f805f8046) (w 0xec05580110b72 0x1b32008c02b1056 0x10c3a68075036e 0x16842ff879680eb)) (q (w 0x23843b486550f1e 0x1044223807506ea 0x20ac01d80ab0a8e 0xac101801102a6) (w 0x4e0db801280eb 0x18414481510195 0x11f409880130ea2 0x4e1bc850d08fe))))))) (q (q (q (q (q (q (w 0x107c02287770fcd 0x4c2a68bcb1776 0x80c0a9803b0aea 0x321c1b840138056) (w 0x17c2b38013008b 0x20ac01d80ab00ea 0x80c008818510fe 0x16e402f40118056)) (q (w 0x20ac01d80ab0022 0x94a008c87f0056 0x4e06e8b5b1e6a 0x105c0098043172d) (w 0x19546b381328027 0xa2c5ad8f751e6a 0x37426e84d50086 0x17a021c05501ae))) (q (q (w 0x154c2868bbb1796 0x15400980430a9e 0xac415803b0156 0x2aa009c01110fe) (w 0x21fc415803b00be 0x4e01580130b72 0x15d459d85cd0515 0x35c06e887f00be)) (q (w 0x33aa02ac02b02b6 0x11402a406189da 0x18402f85b90ace 0x4c09380b100fe) (w 0xec055801101ba 0x10443f802b1056 0x4600e8039000a 0x27402185b90129)))) (q (q (q (w 0x54c0ad802b030e 0x1b1c10582310402 0x4417281871bae 0x1400e80390076) (w 0x22a40d588b48023 0x2ec2009c0bf0156 0x23445a401d88ce 0x4c22b80571182)) (q (w 0x3c6201cc2490596 0x217c1f38b670512 0xdc032887500b2 0x14358812f026a) (w 0xde01580110072 0x18bc05380150801 0x8ec67e851b04f6 0x17e4091818d129e))) (q (q (w 0x1e5c403877f176a 0x1db43ba876f0f0a 0x38c42f81310226 0x80c35880030002) (w 0x137c231400182a6 0xf841d181c306a6 0x8b4572861d18f6 0x17bc4af894f0102)) (q (w 0xbcc01540038dda 0xe40018320802b 0x8b404f40038056 0xc4c040850b07c2) (w 0x137c4af894f11e6 0x54c10184d70586 0x54001806b00f2 0xee310802b0072))))) (q (q (q (q (w 0x1f1c23185c91c21 0x4c4085803b1436 0x400a800300b6 0x80c310806510ea) (w 0xac0088039000a 0x22b2000c0370302 0x51c43b400380a6 0x44000887f0006)) (q (w 0x22b4125889e8003 0x563ce88868007 0x22e445480471135 0x126c4aa801c806f) (w 0x761258ad7070e 0x2afc0e780e70609 0x65427d84a70a66 0xc00e88990073))) (q (q (w 0x3540708011006e 0x23c0dd40018002 0x1f5c14f87850eea 0x3d8c1be86570fa2) (w 0x7bc040824f12de 0x23242e18d710406 0xe01585bb0be2 0x9ca00ec23907b5)) (q (w 0x52001c02b0006 0x21ca00ac8790496 0x60443c8cfb0e62 0x8dc2858e7300b2) (w 0xa142fe895f129e 0x21dc1018153002a 0xde001887f0056 0x5bc165879d1181)))) (q (q (q (w 0xc43f8877006e 0x92c08f40038056 0x23242e180cd10ee 0x1400880030be2) (w 0xde01580010b76 0x21da009c0130595 0x4c01b887f002a 0xac000800301c2)) (q (w 0x186a000c011000a 0x3c3c2e081b103ee 0xe015847b0542 0x129c1118ccd0559) (w 0xc16d887b09f6 0x4343a140038326 0x1f40508131021e 0x2f2c3d1863304ca))) (q (q (w 0x3b7c3cf879b0e8e 0x28644d78ee514de 0x54c10185c30b7a 0x186a009c6b10056) (w 0x6a423d80130006 0xac006820302a6 0x4e39a80348007 0x21e400181950182)) (q (w 0x11ec364869d0dda 0x2212001c6210056 0x225a00ac193061e 0x3405580150456) (w 0xe015800310f2 0x1cc443a87930a49 0x142c43c800d10e6 0x21fc01582bf14c6)))))) (q (q (q (q (q (w 0x1e4c12140158006 0x223c0b98896806f 0x21e400680ab006e 0xac001887f002a) (w 0x21e401c88748007 0xc00ac0d501c2 0xe0008011000a 0x11fc32b87710ddd)) (q (w 0x2d6c3d081ef1ec6 0x1f741d886070f0e 0x23247a58ecb0b86 0x27742f88f3b154e) (w 0xfd435885bb1ae2 0x5dc446403b8056 0x1664011803701da 0x17345ee404190fe))) (q (q (w 0x104076888d0a5a 0x21e430d8023006e 0x11ec10181530352 0x21fc35885990056) (w 0x221201dc0150076 0x2ac43c80418456 0x10e01d802b0b5a 0xdc21a85a9112d)) (q (w 0x10c43f88790c36 0xc01d847b0056 0x600880050002 0xe447808d1111) (w 0x11c41c983531dcd 0x28ec46585c301aa 0xde06a84a709f6 0x4a4240810f06fd)))) (q (q (q (w 0xee1d78517088a 0x1384070886b033d 0x17243ea87f10076 0x2e8c787808b154e) (w 0xb9435881111442 0x3402080aa8087 0x10c43c80418056 0xac2dd860e8087)) (q (w 0xde1158036808b 0xb7410181d50539 0xac2dd82e50292 0x11c01b8878808f) (w 0x16ec2d680450156 0xe201bc02b0086 0x3443a804381aa 0xec27040458056))) (q (q (w 0x80c3d087d70ffa 0x444006804505ba 0xb945108f0f078e 0x236201dc2c10056) (w 0x2ccc18840458456 0x3c4666800b008a 0x2ac25380390206 0x116015847b001a)) (q (w 0x21e2023c1390781 0x401b803b008a 0x20d201dc0050022 0x239c25e82450272) (w 0xfd402188a104ea 0xb945108f0f078e 0x10e01b802b001a 0x261c28b8411004d))))) (q (q (q (q (w 0x80c1508beb036e 0xf1c1fa815505ba 0x9e1728a211e1e 0x12f412281391071) (w 0x10c45d827511ce 0xfd41e3802701c2 0xdc1728a211e1e 0x13041e38518804f)) (q (w 0x1fd41438f3716b6 0x4e41e08bc50bc2 0xb9406e80d706b2 0x22dc2b3817b08ae) (w 0x15c11088bb0046 0x9c02085991182 0x400880370076 0x11a021c02b000a))) (q (q (w 0x10c0f2833906b2 0x88445b856702f6 0x230445d80570046 0xec2cc80270082) (w 0xb94008802b006e 0x52013c0050002 0x329403740158022 0x2afc6668735086a)) (q (w 0xe40ca80f1006a 0x67a01bc4a709f6 0x2d5c150857f0222 0xb9443582030292) (w 0x1a7401b88748077 0xac376832d0d92 0x1400080150076 0x9c139801110f2)))) (q (q (q (w 0x31ac64940018056 0xaac2778c5f0916 0x14ac6b581951b2a 0x2122002c4350936) (w 0x19744ac40018002 0x14d44d4899b0772 0x1dc0698c750a76 0x6e2008c4970896)) (q (w 0x5605e8007087e 0x170c1c980d50291 0x1774000402785ca 0xde43c887d10ee) (w 0x328a01dc7090001 0x62c1c183b90956 0x12ac03d8435164e 0x21fc43c80418002))) (q (q (w 0xac01b847b0c36 0x1a7419680128087 0x40cd802b0dda 0x11e1498882808b) (w 0xdc027804510f1 0x4a022c6210056 0xac31086ed0d3a 0x249a009c0010336)) (q (w 0x3a6c029c2bb00ce 0x13c0cd80130576 0xdc43c84ab0056 0x4e02180450002) (w 0xdc3768cc5008d 0x12d43cc8052808b 0x26f406082bb00f6 0x10c009889d008a))))))))) (q (q (q (q (q (q (q (q (w 0x21e4006847b0d3a 0x4e01580370002 0xac00680410155 0x10601b88790026) (w 0xac006822b0155 0x10446c803710f2 0x2cfc01340418026 0xac23d80f510f6)) (q (w 0x8ac39a40278c42 0xcb4015869d006a 0x201ac0010336 0x188401a404381f2) (w 0x4c055804f0082 0xac01b8879001a 0x225c15d80b2806b 0xac00680ab0956))) (q (q (w 0x21e2020c00110f2 0x2ac01a80410456 0xdc43c800d0026 0x3600083d10056) (w 0x11ec006861b0055 0x3032006c87d006e 0x4e00088770236 0x4e419c81891061)) (q (w 0x62c06283590626 0x3d401382e510fe 0x1664006847b110a 0xf44257802b0026) (w 0x3e427940278002 0xb9451084d11dda 0x11ec257802701ea 0x4e01580010026)))) (q (q (q (w 0x664257807b00d1 0xd60098872804f 0x4940098949004d 0x892009c0350002) (w 0x15c44240278e66 0x23aa01ac02b0026 0x285428980d10dba 0x4c2cc800d10ea)) (q (w 0xbd2006c877006a 0x267c251811b0766 0x454251807b070e 0x360008599001a) (w 0x12bc07c84f30001 0x1ec00685e90002 0x3c44240138002 0x3e015800d0026))) (q (q (w 0x144c43e801510e9 0x3c0158013001a 0x21dc01580130c36 0x40218474801b) (w 0x254c4cf400f801a 0x3da403983b901d2 0x46c0c783b31412 0x3403d84a31106)) (q (w 0x295c43a40138002 0x3423d801304e6 0x3e439802b001e 0x40442068263127d) (w 0x5c215855b1062 0x270c0cd852b0562 0x127c23d80370056 0x220c000800d10f2))))) (q (q (q (q (w 0x2e2c4464013801e 0x224432e866919a2 0x3f4406782d70016 0x3da400b84030bb2) (w 0x46c24f8d6b0562 0x270c1b9852b0336 0x4c44588950002 0x3423d800f006e)) (q (w 0x560d382668027 0xa0c178849f0a02 0x3c01580010026 0x52009c00d08f6) (w 0x21e4510849f09a2 0x56006800105ca 0x270c08d852b0039 0x54445849f034e))) (q (q (w 0x34009800f0002 0xac006847b04e6 0x401d800c8003 0x150c39c86e48003) (w 0x36000832d0d3a 0x32007c269040d 0x129c6e5400d8dda 0x168477d862a8027)) (q (w 0x3f1c03c86410bde 0x3445a8cbf106e 0x3602788af0b76 0x179c18082af0d19) (w 0x159400988a9001a 0x17942f1866f0cea 0x268c76389df0b82 0x15b401183671a5e)))) (q (q (q (w 0x13c5b48a5f08ae 0x2be2006c0011106 0x2202009c001149a 0x268c545400d801a) (w 0x45268a5f06ce 0x23d4103400d801a 0x5e346858e802b 0xaa200ec2db0b82)) (q (w 0x191a015c28f01e6 0x14142f540358002 0x1b2408280c71d6a 0x277c0008677001a) (w 0xaa006c3671a5e 0x8c006402b8002 0x65a006c00114be 0xc3400086431b9a))) (q (q (w 0x8e2eb8d510cde 0x2dc50d40378002 0x220c17e803b8112 0x213402b885d006e) (w 0x297c006899d10b2 0x1243a740378002 0x1a3c34482f904da 0x452f8d510d1a)) (q (w 0x2c03881dc8083 0x116000846a8087 0xbf450d801d0111 0x190c022884d10ba) (w 0x1044418a5f001a 0x216200ec001006e 0x3400e805708d6 0x2674424401d8002)))))) (q (q (q (q (q (w 0x2bc21d40378002 0x6c4bb83a7133e 0x1d6c02181f903ea 0x190c36f811d00f6) (w 0x6e251800114be 0x6a01dc0010075 0x21dc00e80370a86 0x3dc551401b9092)) (q (w 0x76000811b0946 0x9e02b8543004d 0x238c3a981d903e9 0x11ec00686d900f6) (w 0x114000899d14be 0x6e44088490036 0x190c10d89fd002d 0x5e0008a5f03f2))) (q (q (w 0x8e0008a5f0045 0xde00688750c6e 0xdc01d80231105 0x297c006887504e6) (w 0x57c1fe40238002 0x15c43a8885006f 0x3400d80230083 0xee429d80ba8047)) (q (w 0x1afc33385e30202 0xc3433886e7134a 0x432186931412 0x59c12380148087) (w 0xf4591809912da 0x14240df819118be 0x297c3218a091392 0x18da00ac00100f2)))) (q (q (q (w 0x150c00684d10086 0xb6c00a86be8087 0x220c3f4826101aa 0x142c28a8c491062) (w 0x10c2a784b70076 0x21dc196873914be 0x21fc1398e510a86 0x15c020802310ea)) (q (w 0x400d8187001a 0x41578026802b 0x8e00082fe8037 0xa340fc8017001d) (w 0xcdc07d82a500d6 0x41578a5f0c86 0xfa007c01510e6 0x64c3498a090046))) (q (q (w 0x3c44040158002 0x1aac00f8ebc801f 0x34676845b10ee 0x3c0008a4d1106) (w 0x297c03d863e803f 0x2be433480010c86 0x452682b90972 0x19fa013c00f1092)) (q (w 0xae425c87370d22 0x150c10f802710ae 0x400f86c9001e 0x220c5f28860803f) (w 0x4f2013c00f001a 0x21da01dc00105ee 0x317467688851da6 0x18dc0078643149a))))) (q (q (q (q (w 0x61c000800d0d92 0x3c00f821f10e6 0x231a00fc87f004e 0x297c035839b0e9e) (w 0x90410340278002 0x9c0fc801703ea 0x452f86430076 0x1a440008a4d15f2)) (q (w 0x21dc0ce8ba5110a 0x21f400f8a4d19da 0x3c00688750042 0x4152400f8002) (w 0x7e00081c6802f 0xa8a013c001054d 0x4082403b8002 0x10e000828e8083))) (q (q (w 0x187a022c0011451 0x431340478002 0x14e0008642809f 0xc0202ac0010519) (w 0x432640598002 0x17e000867a80b7 0x1a4a030c0010d05 0x435140658002)) (q (w 0x1a600086a480cf 0xcda037c00105dd 0x436b40718002 0xbe000802e80e7) (w 0x1c2a03ac001020d 0x421040778002 0x1fe000875280fb 0x1472040c0010ff1)))) (q (q (q (w 0x408c40878002 0x22e00083cc8113 0x682046c001103d 0x4018408f8002) (w 0x24e0008c948063 0x155204ac00105d5 0x441340998002 0x27e00080ee813b)) (q (w 0x2032050c00101ed 0x43a740a38002 0x2be00088f4814f 0x2932058c00111ed) (w 0x452f40b38002 0x2ee00080e4816f 0xaba05fc0011339 0x40e040c18002))) (q (q (w 0x31600081bc8187 0x12a063c0010c69 0x405a404b8002 0x3260008136816b) (w 0x24e2024c0010091 0x409f40cb8002 0x1cac0598b308003 0x1dc15989a2819b)) (q (w 0x204400540cf8cd2 0x126c0328d6b199a 0x34e007887910fe 0x220206bc071004d) (w 0x34069861b019a 0x34e007887910fe 0x4a06cc055040d 0x2dc02980b3019e))))))) (q (q (q (q (q (q (w 0x2ac45140138966 0x2ae02f816880a7 0x2c405381ed1aad 0x21e406986211ad6) (w 0x188400940b1801e 0x2204430887901a6 0x3c00680b10c36 0x19403180b8801b)) (q (w 0x63c0b8400f8872 0x257c60882348027 0x4443a40b18d62 0x7442440b790ee) (w 0x24a00ec849017e 0x37c55684590f12 0x159c3fa81cb0cb6 0x2e626c89ea8127))) (q (q (w 0x1b0c608809313e5 0x96403786b90592 0x2dbc441800f1062 0x209443d80b910fe) (w 0x3c1412b818708d2 0x30443fd4093801a 0x24c358859d05be 0x2e45b78f05104a)) (q (w 0x24e006818710f6 0x1fd40e58bd515fd 0x33e05c8b6f0ace 0xcbc12f817905c1) (w 0x34e18a8317030e 0xe8c31d89c9010d 0xd4c68d82710c8a 0x824780835b0aca)))) (q (q (q (w 0x20c406986c700de 0x21ec4418a090272 0xc5418b8065199a 0x2502043c00d070e) (w 0x1ac426d80951f32 0x33c43e8115010e 0x61c5b780b90126 0x21e006887b10fe)) (q (w 0x1b0c6088c5913e5 0x20c412c806f0d72 0x21fc5b78883001e 0x2c2007c20d04ae) (w 0xce4106800f05be 0x242007c1871e0a 0x24605680a900ba 0xe8c37b83530b0d))) (q (q (w 0x1d94048840d0a8a 0x285a048c9f30762 0x309c12940938a2a 0x24407e875900ba) (w 0x84410a80930762 0x34c363806f042e 0x282409c883118b2 0x21fc0c38b6f1106)) (q (w 0xc5c43d8065199a 0x176006800f062a 0x315c7cc8c851281 0xe1c007805d0d62) (w 0x61c0438ec10b72 0x7443c800d10f6 0x1824055400f816e 0x2e544b8826b06ca))))) (q (q (q (q (w 0x2c05380c30106 0x194031819112ca 0x294067883110fa 0x18840c3887b167e) (w 0x740078879001a 0x21dc4398881016e 0x1c40c98d62801f 0x1541038269003b)) (q (w 0xd403880c5004e 0x9e02780c10082 0x287a02ec0c113c1 0x18e02c827f0e4e) (w 0x1be00580c30075 0x20e03581d700b9 0x9e05d80271099 0x314399827f0039))) (q (q (w 0x2f541b6408785f6 0x12a048c5671716 0x2f8c0d8804b80ee 0x24c20d850b02da) (w 0x20d40c284b71abe 0x16444e8069007e 0x282403280230326 0x345a088a1114a)) (q (w 0x1a6053806e807f 0x30417d8727007d 0x9c00888a500b2 0x1c40434011801e) (w 0x1ba013c0c1006a 0x1b24013403f811a 0x124005406f8dda 0x7410280c5003e)))) (q (q (q (w 0x6c13f80c100ca 0x3c00886c900de 0x13c02080d68023 0x226c01680268037) (w 0x4600786ed0022 0x1ccc13f80b50039 0x3040328225199a 0x1ac0ed805c803f)) (q (w 0x7e376801e804f 0x333403481db1b51 0x16406080650046 0x177c3b980168047) (w 0x1c9c031891b018a 0x5e02c80470182 0x242000c32d0001 0x21f4019818518b2))) (q (q (w 0x5401180691062 0x16400080c100ca 0x21ec00b887f167e 0x3c008801f001a) (w 0x81a000c87710f2 0xfc06280550106 0x10401a80710036 0x7c45840118182)) (q (w 0x154200fc00f0002 0x2102011c8d5012e 0x2ec42c8185002a 0x26c062804a802b) (w 0x8c28581930242 0x1a40048047002a 0x22f406080590102 0x7c00088b1002e)))))) (q (q (q (q (q (w 0x11470f4001801e 0x21dc00080098166 0x39c1c2800a8003 0x3bb46c5805b0116) (w 0x1ca007c4af0316 0x566f080b501b2 0x400bc2c51101 0x219c3f5813a803f)) (q (w 0x17ec1ee869f1ea2 0x159c474894f062a 0x8e35885130b72 0x243a019c00d10f6) (w 0x378403f818f0186 0x28405f887d00f6 0x21cc019884910fe 0xce000801f1102))) (q (q (w 0x61c0118f990099 0x1ac4289887310f6 0x7c0008033001a 0x1b444140239102) (w 0x21d4011887f0166 0xce000847b033a 0x266c1ec84230051 0x1cc04e806104da)) (q (w 0x19ac336800d0082 0x2cc02284ad1516 0xcc011887f0d92 0x212425c80128053) (w 0x4c01b88748027 0xa443980010166 0x3d444040138046 0x4c008887e8047)))) (q (q (q (w 0xa60ac80008023 0x29c00e80c50075 0x9fc01380c100e2 0x11ec43f86d91d82) (w 0x40088881001a 0x46009821f0026 0x3b945d189970729 0x3443d40138b7a)) (q (w 0x1ac42898012803b 0x400e88810b86 0x220a009c01f0022 0x4400986210112) (w 0x2cc355401f801a 0x1b2439b8013095a 0x1bb40088621003e 0x2e9454440278052))) (q (q (w 0x4c02280010166 0x188401386c90e6e 0x6a013c6ed0022 0x1bc00f401b8cda) (w 0x6c545401f804e 0x6e013801f057a 0xaf4391806714fd 0x220c02c82c51146)) (q (w 0x443108001017a 0x2e94006801b004e 0x8443e80010022 0xe2000c8790026) (w 0x1400040118082 0x2002c87f10ee 0x4430d40138022 0x1423d80010a86))))) (q (q (q (q (w 0x21fc00080cd1102 0x220c0f68000800b 0x92c0f388748037 0x3b942fc82df05ce) (w 0x2cfc51888c91e1e 0x14310800110f6 0x220400d800d0d62 0x23a00dc8770012)) (q (w 0x7e43988830182 0xe000801b0005 0x7e000801b003d 0x17c42dd89110039) (w 0xe001801f000a 0x304038806500d1 0xe00180011ad6 0xb6400d80091125))) (q (q (w 0xe43b80010006 0x459f80110db1 0x14310800308f6 0x5aa001c881001a) (w 0x31b466683d7013e 0x37e41cf83a70286 0x324333866b02ae 0x2e2c1b98195156e)) (q (w 0x42a1887b10fa 0x4c0018021000a 0x1ec0a54001801a 0x3df47394003817e) (w 0x10402840058002 0x121400c8e19106e 0x22d435e85b9009e 0xb34000802d1086)))) (q (q (q (w 0x34141802d116a 0x4e00e80170002 0x15c00bc0011109 0x9ca009c8810026) (w 0xba00cc8810002 0x362c1d48165070a 0xed41dc8423001e 0x12bc1bb800300f6)) (q (w 0x3e020804f017e 0x21fc5188cbf1061 0x34001800f0346 0x13c009802510f2) (w 0x16e400c800700a6 0x442480bf003a 0x20840e880048007 0x4b41d887d90f2a))) (q (q (w 0x21fc09c8831082e 0x4241814005830e 0x142e18def19ee 0x1fd42b38bd5000e) (w 0xd642dc81871606 0xee2002c001110a 0x129c29983b5168a 0x104442804f10fe)) (q (w 0x3cb2007c00109f6 0x13ec0078def06a6 0x1443c85670082 0x16e400380530006) (w 0x400c801d0026 0x266c03a40039102 0x32a002cdeb0616 0x140f081d900be)))))))) (q (q (q (q (w 0x26240208043089e 0x2e741148c88800f 0xda461a80af0062 0x1c666800b0186) (w 0x34020804f1312 0x954042807c800f 0x12007c079007a 0x3334227802b03c6)) (q (w 0x1c02780151312 0x1602b83590146 0x32fc4188359001d 0x28c459f801110f2) (w 0x3402b800510fe 0x5bc001887d0046 0x672001c881002e 0x75c4f140058012))) (q (q (w 0x31406182070016 0x81a003c0550086 0x7d40fc81d70436 0x154003803b03ba) (w 0x2cc02280210132 0x2cc7888016800f 0x14005c8750006 0x35406840058006)) (q (w 0x21dc4188079000e 0x21f443f80091ada 0x2c26d802110f6 0x2cc00b8c5d000a) (w 0x160068003008a 0x11444289cd10f1 0x400280030166 0x31c00b400190e6)))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3753,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),(R Z2829 u53 53)⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z4062 u27 27) u91 91),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u84 Z1227 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩,⟨(R u78 Z502 78),Z1539,(R u78 Z2371 78),Z3259⟩,⟨Z777,(R u100 Z1796 100),(R (R Z2562 u58 58) u178 178),Z3475⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R u100 Z2042 100),Z2859⟩,⟨⟨Z370,Z4120,Z370,Z370⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2257 100),Z3097⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),Z2409,Z3302⟩,⟨(R u79 Z813 79),(R u100 Z1866 100),(R (R Z2615 u59 59) u179 179),Z3525⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3915,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z2901⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u84 Z1440 84),(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨Z612,Z1641,Z2429,Z3319⟩,⟨(R u84 Z923 84),(R u37 Z1908 37),Z2753,Z3612⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4035,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1197,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨Z475,Z1507,(R Z2351 u14 14),Z3205⟩,⟨(R u78 Z705 78),(R u100 Z1749 100),Z2486,Z3382⟩,⟨(R u84 Z1017 84),Z1958,Z2795,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u101 Z2000 101),Z2839⟩,⟨⟨(R u78 Z290 78),Z4069,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 Z1245 57),Z2217,(R u121 Z2979 121)⟩,⟨Z509,(R u78 Z1543 78),(R u78 Z2375 78),Z3263⟩,⟨Z797,(R u100 Z1800 100),(R (R Z2567 u58 58) u178 178),Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2047,Z2875⟩,⟨⟨(R Z377 u136 136),Z4124,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1338,Z2261,(R Z3102 u116 116)⟩,⟨Z567,(R u79 Z1599 79),Z2414,Z3306⟩,⟨(R u78 Z818 78),(R (R u100 Z1870 100) u116 116),Z2636,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3924 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R Z2086 u33 33),Z2909⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1452 21),(R Z2299 u173 173),Z3158⟩,⟨Z616,Z1654,Z2444,Z3325⟩,⟨Z927,(R u37 Z1914 37),Z2767,Z3635⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4042,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u84 Z1213 84),Z2156,(R u121 Z2936 121)⟩,⟨(R u78 Z486 78),Z1518,(R Z2355 u14 14),Z3209⟩,⟨(R u78 Z718 78),(R u100 Z1753 100),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3415⟩,⟨(R u84 Z1026 84),(R u37 Z1969 37),(R Z2802 u117 117),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),Z2020,Z2849⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4075,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1280 121),Z2221,(R u121 Z3026 121)⟩,⟨(R (R Z533 u15 15) u27 27),Z1548,Z2387,Z3294⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1846 100),(R Z2590 u116 116),Z3501⟩⟩,⟨⟨⟨Z87,(R (R Z3902 u27 27) u91 91),Z87,Z87⟩,(R u21 Z1131 21),Z2051,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,Z1432,Z2265,(R u57 Z3106 57)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1609,(R u79 Z2418 79),Z3310⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2643 u116 116),Z3598⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1462 21),Z2329,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1658,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3351⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R u101 Z1934 101),(R Z2776 u53 53),Z3644⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4049,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1217,Z2165,(R u121 Z2940 121)⟩,⟨(R u78 Z492 78),Z1527,Z2361,Z3226⟩,⟨(R u78 Z722 78),(R Z1763 u97 97),Z2544,Z3427⟩,⟨(R (R u84 Z1037 84) u116 116),(R u37 Z1973 37),Z2811,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z2027,(R Z2853 u117 117)⟩,⟨⟨(R u79 Z335 79),Z4114,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1305,Z2252,(R u121 Z3037 121)⟩,⟨(R u79 Z543 79),(R (R Z1574 u15 15) u27 27),Z2399,Z3298⟩,⟨(R u79 Z809 79),(R u100 Z1857 100),Z2594,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3909,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R u100 Z2056 100),Z2889⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,Z1436,(R u100 Z2269 100),(R u57 Z3118 57)⟩,⟨Z599,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2425,Z3315⟩,⟨(R (R Z904 u17 17) u20 20),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2649,Z3608⟩⟩,⟨⟨⟨Z139,Z3937,Z139,Z139⟩,Z1190,Z2126,(R u57 Z2928 57)⟩,⟨⟨Z463,Z4164,Z463,Z463⟩,Z1496,Z2340,Z3196⟩,⟨(R u78 Z651 78),Z1731,Z2482,Z3359⟩,⟨(R u84 Z969 84),(R u101 Z1939 101),Z2791,Z3661⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4056 u27 27) u91 91),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,Z1222,Z2169,(R u121 Z2944 121)⟩,⟨(R u78 Z498 78),Z1533,Z2367,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),Z1785,Z2551,Z3445⟩,⟨(R (R u84 Z1041 84) u116 116),(R u101 Z1986 101),Z2815,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3755,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u101 Z1997 101),(R Z2830 u53 53)⟩,⟨⟨(R u78 Z284 78),(R (R Z4063 u27 27) u91 91),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1228,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2976 121)⟩,⟨(R u78 Z503 78),(R u78 Z1540 78),Z2372,Z3260⟩,⟨Z794,(R u100 Z1797 100),(R (R Z2563 u58 58) u178 178),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u100 Z2043 100),Z2862⟩,⟨⟨(R Z374 u136 136),Z4121,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1335,(R u100 Z2258 100),(R Z3099 u116 116)⟩,⟨(R Z562 u91 91),Z1588,Z2411,Z3303⟩,⟨(R u78 Z814 78),(R (R u100 Z1867 100) u116 116),(R (R Z2616 u59 59) u179 179),Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R Z2906 u116 116)⟩,⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1443 u91 91),(R u37 Z2284 37),(R u121 Z3143 121)⟩,⟨Z613,Z1647,Z2435,Z3321⟩,⟨(R u84 Z924 84),(R u37 Z1910 37),Z2764,Z3613⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4039,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1202,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨Z479,Z1511,(R Z2352 u14 14),Z3206⟩,⟨(R u78 Z709 78),(R u100 Z1750 100),Z2487,Z3384⟩,⟨(R u84 Z1018 84),(R u37 Z1959 37),Z2796,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3769,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1077 21),Z2009,Z2840⟩,⟨⟨(R u78 Z291 78),Z4070,(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R Z1256 u17 17) u27 27),Z2218,(R u121 Z2980 121)⟩,⟨Z512,Z1544,Z2382,Z3291⟩,⟨(R (R Z798 u14 14) u15 15),(R u100 Z1801 100),Z2586,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3871,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,(R u100 Z2048 100),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z378 u136 136),Z4125,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1339,Z2262,(R Z3103 u116 116)⟩,⟨Z576,(R Z1601 u91 91),(R u79 Z2415 79),Z3307⟩,⟨(R u78 Z819 78),(R u37 Z1873 37),Z2639,Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3925,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R Z2910 u116 116)⟩,⟨⟨(R Z429 u137 137),Z4147,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1456 21),(R u101 Z2304 101),Z3166⟩,⟨Z617,Z1655,Z2450,Z3326⟩,⟨Z929,(R Z1931 u166 166),Z2768,Z3639⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z4043,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R u84 Z1214 84),Z2158,(R u121 Z2937 121)⟩,⟨Z488,(R Z1521 u14 14),Z2356,Z3210⟩,⟨(R u78 Z719 78),(R u100 Z1754 100),(R u121 Z2516 121),Z3417⟩,⟨(R u84 Z1029 84),(R u37 Z1970 37),(R Z2803 u117 117),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z2021,Z2850⟩,⟨⟨(R u79 Z331 79),Z4076,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1288,Z2222,(R u121 Z3027 121)⟩,⟨(R (R Z538 u15 15) u27 27),Z1553,Z2388,Z3295⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1848 100),(R Z2591 u116 116),Z3505⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,(R u21 Z1132 21),Z2053,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,Z1433,(R u100 Z2266 100),(R u57 Z3111 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1614,Z2420,Z3311⟩,⟨Z900,(R u101 Z1889 101),(R Z2644 u116 116),Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R Z1470 u157 157),Z2330,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1712,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3352⟩,⟨(R (R (R Z958 u17 17) u20 20) u27 27),(R u101 Z1936 101),(R Z2777 u53 53),Z3645⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4050 u27 27) u91 91),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u84 Z1219 84),Z2166,(R u121 Z2941 121)⟩,⟨Z495,(R u78 Z1529 78),(R u78 Z2362 78),Z3227⟩,⟨(R u78 Z723 78),Z1765,Z2545,Z3428⟩,⟨(R (R u84 Z1038 84) u116 116),(R u37 Z1974 37),Z2812,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),Z2031,(R Z2855 u117 117)⟩,⟨⟨(R u79 Z343 79),Z4115,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2254 100),(R u121 Z3039 121)⟩,⟨(R u79 Z545 79),(R (R Z1579 u15 15) u27 27),(R Z2404 u15 15),Z3299⟩,⟨(R u79 Z810 79),(R u100 Z1859 100),Z2597,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3910,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),Z2061,Z2893⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,(R u84 Z1437 84),Z2272,(R Z3129 u53 53)⟩,⟨Z601,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3316⟩,⟨(R (R Z906 u17 17) u20 20),Z1905,Z2652,Z3609⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,Z1191,Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z469,Z4165,Z469,Z469⟩,Z1500,Z2341,Z3198⟩,⟨(R u79 Z656 79),Z1732,Z2483,Z3372⟩,⟨(R u84 Z972 84),(R u101 Z1940 101),Z2792,Z3663⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4057 u27 27) u91 91),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,Z1223,Z2170,(R u121 Z2945 121)⟩,⟨Z499,(R u78 Z1536 78),(R u78 Z2368 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z773 79),(R (R Z1786 u33 33) u36 36),Z2553,Z3446⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),Z2823,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u101 Z1998 101),Z2837⟩,⟨⟨(R u78 Z287 78),(R (R Z4064 u27 27) u91 91),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨(R u78 Z504 78),Z1541,(R u78 Z2373 78),Z3261⟩,⟨Z795,(R u100 Z1798 100),(R (R Z2565 u58 58) u178 178),Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u100 Z2044 100),Z2863⟩,⟨⟨(R Z375 u136 136),Z4122,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1336,Z2259,(R Z3100 u116 116)⟩,⟨Z565,(R u79 Z1589 79),(R u79 Z2412 79),Z3304⟩,⟨(R u78 Z815 78),(R (R u100 Z1868 100) u116 116),(R (R Z2618 u59 59) u179 179),Z3546⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3917,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1158 85),(R u57 Z2076 57),(R Z2907 u116 116)⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1447,(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨Z614,Z1648,Z2437,Z3322⟩,⟨(R u84 Z925 84),(R u37 Z1911 37),Z2765,Z3632⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4040,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1203 u20 20),Z2144,(R u121 Z2934 121)⟩,⟨(R Z480 u14 14),Z1513,(R Z2353 u14 14),Z3207⟩,⟨(R u78 Z713 78),(R u100 Z1751 100),Z2488,Z3390⟩,⟨(R u84 Z1020 84),(R u37 Z1960 37),Z2797,Z3689⟩⟩⟩,⟨⟨⟨⟨Z35,Z3773,Z35,Z35⟩,(R u21 Z1078 21),Z2011,Z2841⟩,⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),Z2219,(R u121 Z2981 121)⟩,⟨Z516,(R u78 Z1545 78),Z2383,Z3292⟩,⟨(R (R Z801 u14 14) u15 15),Z1811,(R Z2588 u116 116),Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u100 Z2049 100),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z379 u136 136),Z4126,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1340,(R u100 Z2263 100),(R Z3104 u116 116)⟩,⟨(R (R Z586 u28 28) u140 140),Z1606,Z2416,Z3308⟩,⟨Z821,(R u37 Z1875 37),(R Z2641 u116 116),Z3560⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3929,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R Z2911 u116 116)⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1458 21),(R u101 Z2317 101),Z3178⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1656,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3327⟩,⟨(R Z934 u81 81),(R u101 Z1932 101),Z2770,Z3641⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4046,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1215 84),Z2161,(R u121 Z2938 121)⟩,⟨Z489,(R Z1524 u14 14),Z2358,Z3211⟩,⟨(R u78 Z720 78),Z1755,Z2541,Z3424⟩,⟨(R u84 Z1032 84),(R u37 Z1971 37),(R Z2804 u117 117),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1084 21),Z2025,Z2851⟩,⟨⟨Z333,Z4077,Z333,Z333⟩,Z1293,Z2250,(R u121 Z3028 121)⟩,⟨(R u79 Z539 79),Z1557,Z2390,Z3296⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1849 100),Z2592,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3907,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1133 21),(R u100 Z2054 100),Z2887⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R u84 Z1434 84),(R u100 Z2267 100),(R u57 Z3112 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1620,(R u79 Z2421 79),Z3312⟩,⟨Z901,(R u101 Z1891 101),(R Z2645 u116 116),Z3603⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3933,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,(R u85 Z1475 85),Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1729,Z2465,Z3353⟩,⟨(R (R (R Z960 u17 17) u20 20) u27 27),(R u101 Z1937 101),(R Z2778 u53 53),Z3649⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4054 u27 27) u91 91),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u84 Z1220 84),Z2167,(R u121 Z2942 121)⟩,⟨(R u78 Z496 78),Z1530,(R u78 Z2365 78),Z3231⟩,⟨(R u79 Z756 79),Z1782,Z2547,Z3430⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z1983 u167 167),Z2813,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R Z2033 u36 36),(R Z2856 u117 117)⟩,⟨⟨(R u79 Z346 79),Z4116,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2255,Z3052⟩,⟨Z547,(R u79 Z1582 79),(R Z2406 u15 15),Z3300⟩,⟨(R u79 Z811 79),(R u100 Z1862 100),Z2600,Z3522⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3911,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1144 21),Z2064,Z2899⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R u84 Z1438 84),Z2276,(R u121 Z3132 121)⟩,⟨Z605,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3317⟩,⟨(R u84 Z920 84),(R u37 Z1906 37),Z2658,Z3610⟩⟩,⟨⟨⟨Z146,Z3939,Z146,Z146⟩,Z1192,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨Z473,Z4166,Z473,Z473⟩,Z1501,Z2343,Z3199⟩,⟨(R u79 Z657 79),(R (R Z1734 u33 33) u36 36),Z2484,Z3373⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1941 101),Z2793,Z3665⟩⟩,⟨⟨⟨Z247,(R (R Z4058 u27 27) u91 91),Z247,Z247⟩,(R u84 Z1225 84),Z2181,(R u121 Z2973 121)⟩,⟨Z500,Z1537,Z2369,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z774 79),(R (R Z1787 u33 33) u36 36),Z2557,Z3447⟩,⟨(R u21 Z1046 21),(R u101 Z1988 101),Z2824,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3757,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1999 101),Z2838⟩,⟨⟨(R u78 Z288 78),Z4068,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨Z505,(R u78 Z1542 78),(R u78 Z2374 78),Z3262⟩,⟨Z796,(R u100 Z1799 100),(R (R Z2566 u58 58) u178 178),Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z2045,Z2869⟩,⟨⟨(R Z376 u136 136),Z4123,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1337,(R u100 Z2260 100),Z3101⟩,⟨Z566,(R u79 Z1595 79),Z2413,Z3305⟩,⟨(R u78 Z816 78),(R (R u100 Z1869 100) u116 116),(R (R Z2619 u59 59) u179 179),Z3548⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3923,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R Z2908 u116 116)⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1449 21),(R u37 Z2290 37),(R u121 Z3150 121)⟩,⟨Z615,Z1653,Z2439,Z3323⟩,⟨Z926,(R u37 Z1913 37),Z2766,Z3633⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4041,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1205 u20 20),Z2154,(R u121 Z2935 121)⟩,⟨(R Z484 u14 14),Z1515,(R Z2354 u14 14),Z3208⟩,⟨(R u78 Z715 78),(R u100 Z1752 100),(R u57 Z2490 57),Z3412⟩,⟨(R u84 Z1023 84),(R u37 Z1961 37),Z2799,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2019,Z2842⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4072,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u121 Z1271 121),Z2220,(R u121 Z2982 121)⟩,⟨Z521,(R u78 Z1546 78),Z2385,Z3293⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1817 u97 97),(R Z2589 u116 116),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R u100 Z2050 100),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z399,Z4129,Z399,Z399⟩,(R u84 Z1431 84),(R u100 Z2264 100),Z3105⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1608,(R u79 Z2417 79),Z3309⟩,⟨Z822,(R u37 Z1879 37),(R Z2642 u116 116),Z3561⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1461 21),Z2325,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1657,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3328⟩,⟨Z936,(R u101 Z1933 101),Z2771,Z3642⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4047,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1216,Z2164,(R u121 Z2939 121)⟩,⟨(R u78 Z491 78),(R Z1525 u14 14),(R u78 Z2359 78),Z3225⟩,⟨(R u78 Z721 78),Z1758,Z2542,Z3425⟩,⟨(R u84 Z1036 84),(R u37 Z1972 37),Z2806,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1085 21),Z2026,Z2852⟩,⟨⟨(R u79 Z334 79),Z4078,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1296,(R u100 Z2251 100),(R u121 Z3036 121)⟩,⟨Z542,Z1562,Z2394,Z3297⟩,⟨(R u79 Z808 79),(R u100 Z1855 100),(R Z2593 u116 116),Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3908,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),(R u100 Z2055 100),Z2888⟩,⟨⟨Z403,Z4133,Z403,Z403⟩,(R u84 Z1435 84),Z2268,(R u57 Z3117 57)⟩,⟨Z592,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2424 79),Z3314⟩,⟨Z903,(R u101 Z1895 101),Z2648,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2117,(R u57 Z2927 57)⟩,⟨⟨Z462,Z4163,Z462,Z462⟩,(R u85 Z1481 85),Z2335,Z3186⟩,⟨(R u79 (R u78 Z648 78) 79),Z1730,Z2470,Z3357⟩,⟨(R u84 Z968 84),(R u101 Z1938 101),Z2790,Z3651⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4055 u27 27) u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1221 84),Z2168,(R u121 Z2943 121)⟩,⟨(R u78 Z497 78),(R u78 Z1532 78),Z2366,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z771 79),Z1783,Z2548,Z3443⟩,⟨(R (R u84 Z1040 84) u116 116),(R u101 Z1985 101),Z2814,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),(R Z2034 u36 36),(R Z2858 u117 117)⟩,⟨⟨(R Z349 u69 69),Z4117,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2256,Z3088⟩,⟨(R u79 Z551 79),Z1583,(R Z2408 u15 15),Z3301⟩,⟨(R u79 Z812 79),(R (R u100 Z1865 100) u116 116),Z2606,Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),(R u57 Z2067 57),Z2900⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1439,(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨Z607,Z1636,(R u79 Z2428 79),Z3318⟩,⟨(R u84 Z922 84),(R u37 Z1907 37),(R (R Z2670 u20 20) u36 36),Z3611⟩⟩,⟨⟨⟨Z152,(R (R Z4034 u27 27) u91 91),Z152,Z152⟩,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,Z1504,Z2346,Z3204⟩,⟨(R u78 Z702 78),(R (R Z1735 u33 33) u36 36),Z2485,Z3378⟩,⟨(R u84 Z1016 84),Z1957,Z2794,Z3666⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R (R Z4061 u27 27) u91 91),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u84 Z1226 84),Z2188,(R u121 Z2974 121)⟩,⟨Z501,(R u78 Z1538 78),(R u78 Z2370 78),Z3258⟩,⟨(R u79 Z775 79),(R (R Z1788 u33 33) u36 36),Z2560,Z3471⟩,⟨(R u21 Z1050 21),(R u101 Z1995 101),Z2825,Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
