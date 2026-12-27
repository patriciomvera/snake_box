import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 1384489) (lf 1794253) (lf 8523833403)) (node (node (lf 9887797121270329483268) (lf 109963377180726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 188022797295686) (lf 3178789)) (node (node (lf 84022336846697872777953286) (lf 15301697636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723839311925) (lf 14967070935) (lf 3195211)) (node (lf 52228882882575) (lf 1613893) (lf 16712016073) (lf 3506553))) (node (node (node (lf 4630814725) (lf 136350046027806) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 14027432133) (lf 8523604031)) (node (node (lf 927837191354310790) (lf 126456722931776) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 136903762043081) (lf 3162411)) (node (node (lf 7896026205551489900690) (lf 16644030584) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 139101174472861) (lf 6913040483) (lf 3473751)) (node (lf 35736342732825) (lf 8412670172895966150788) (lf 16980484325) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 1032227) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 7449862223) (lf 3318163)) (node (node (lf 3556974611) (lf 1925187) (lf 3556974611) (lf 3556974611)) (lf 12617949348) (lf 14967087323) (lf 3522869)) (node (lf 32437673631771) (lf 34638307647519) (lf 13208364209916567371846) (lf 3309923)) (node (lf 55528894341157) (lf 127008023044231) (lf 16040960233) (lf 86871619387416))) (node (node (node (lf 79790579942186610048679940) (lf 105565196386356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218125) (lf 1712335) (lf 3211543)) (node (node (lf 10182981059645553131524) (lf 13422805064) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 4228358203) (lf 139103053766813) (lf 3522881)) (node (lf 6241361947) (lf 4362575921) (lf 66527500738633) (lf 3342701)) (node (lf 56628003282983) (lf 128106595147913) (lf 2040021) (lf 138548666662936)))) (node (node (node (node (lf 1106053) (lf 92369580261406) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 1925327) (lf 8389615709)) (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 1540282755446259734) (lf 3309861)) (node (node (lf 118207768879251) (lf 15301853284) (lf 118207768879251) (lf 118207768879251)) (lf 68723570745373) (lf 14966972575) (lf 3342667)) (node (lf 86441664369572614550765582) (lf 46734143692805) (lf 9150634525732254580904) (lf 3309947))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 15906480325) (lf 8523849849)) (node (node (lf 82209907429028706310520840) (lf 138551351017536) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12953460881) (lf 14564368537) (lf 3309867)) (node (lf 1253401) (lf 1564735) (lf 55531981545509) (lf 3391835)) (node (lf 10625612834976808763408) (lf 56630687899719) (lf 16980484269) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 11274838056) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 14027448463) (lf 3547567)) (node (node (lf 5704687635) (lf 16912449603) (lf 5704687635) (lf 5704687635)) (lf 34638307581975) (lf 1810525) (lf 3506487)) (node (lf 10404369013426501148690) (lf 96114251527134608856825886) (lf 130857454854342) (lf 3424613)) (node (lf 95119098552453) (lf 1646665) (lf 15638077617) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 116560312827956) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 14027432137) (lf 3473689)) (node (node (lf 30238650343447) (lf 14227955796) (lf 30238650343447) (lf 30238650343447)) (lf 94905178124558541550665754) (lf 16980353229) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 106115624304816) (lf 15638257893) (lf 3342703)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 2072757) (lf 92369446043676)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 1679437) (lf 68727731888189)) (node (node (lf 25840603766799) (lf 138550679928886) (lf 25840603766799) (lf 25840603766799)) (lf 26941055115281) (lf 122060287959190) (lf 3309863)) (node (node (lf 100615582834823) (lf 15436071014) (lf 100615582834823) (lf 100615582834823)) (lf 106115557187741) (lf 14967054545) (lf 3342673)) (node (lf 999886538786652302) (lf 97926681079912863791333380) (lf 1007723) (lf 3441021))) (node (node (node (lf 2617319431) (lf 13422362659) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 15906480269) (lf 211114689265728)) (node (node (lf 936845489248256140) (lf 14227767363) (lf 936845489248256140) (lf 936845489248256140)) (lf 3959873587) (lf 16711884953) (lf 3178801)) (node (lf 119307280507017) (lf 35738356211759) (lf 13134550210374361710628) (lf 3211615)) (node (lf 417827) (lf 98531217785703672605851654) (lf 69826438291535) (lf 116557896908816))) (node (node (node (lf 22541129293831) (lf 117659019165736) (lf 22541129293831) (lf 22541129293831)) (lf 11879686309) (lf 16040845519) (lf 3244301)) (node (node (lf 5704458245) (lf 116561655005256) (lf 5704458245) (lf 5704458245)) (lf 1396149973036613654) (lf 68725718556749) (lf 3244349)) (node (lf 120407060603027) (lf 106115691372719) (lf 130857387475110) (lf 3359079)) (node (lf 125905424130181) (lf 12101424440460528091144) (lf 130857454665904) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 12080472116) (lf 92919001325701) (lf 92919001325701)) (lf 4228243471) (lf 14027399313) (lf 3326235)) (node (node (lf 47832447000599) (lf 14228111444) (lf 47832447000599) (lf 47832447000599)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3227975)) (node (lf 120958896808090) (lf 12953567408) (lf 15638257865) (lf 3424627)) (node (lf 127005338443943) (lf 745549) (lf 2039929) (lf 10469531676)))) (node (node (node (node (lf 73733) (lf 117658348077086) (lf 73733) (lf 73733)) (lf 792726454291169416) (lf 6241755205) (lf 139104060407996)) (node (node (lf 87420906365063) (lf 109964048269376) (lf 87420906365063) (lf 87420906365063)) (lf 11879702697) (lf 119311441764505) (lf 3424553)) (node (node (lf 100615985488007) (lf 16913358972) (lf 100615985488007) (lf 100615985488007)) (lf 106115557138589) (lf 14899970264) (lf 3490133)) (node (lf 18144022470673) (lf 117111478853765) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 7449747535) (lf 3227907)) (node (node (lf 417811) (lf 15301640259) (lf 417811) (lf 417811)) (lf 4094074931) (lf 8255152219) (lf 3375413)) (node (lf 118757524684936) (lf 69823350956079) (lf 61029942616163) (lf 3514795)) (node (lf 55528357437477) (lf 127008023060679) (lf 13503584176538449985582) (lf 136349106503696))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 1513254010252525640) (lf 3178773)) (node (node (lf 5704687645) (lf 13422649416) (lf 5704687645) (lf 5704687645)) (lf 12752183446) (lf 105181121517887267174711324) (lf 3277119)) (node (lf 981886983818403986) (lf 105015642808479) (lf 57731273498665) (lf 3539303)) (node (lf 1026915284316102788) (lf 12101532530700077006856) (lf 811059) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 12080627764) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 186923151433796) (lf 3522847)) (node (node (lf 30238650327047) (lf 136353804124246) (lf 30238650327047) (lf 30238650327047)) (lf 68723570860085) (lf 69825364418639) (lf 3408201)) (node (lf 52229017165847) (lf 581699) (lf 16712016101) (lf 3375481)) (node (lf 127005875298439) (lf 876635) (lf 8523849851) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 1925325) (lf 8255135803)) (node (node (lf 9887797121271134789636) (lf 116560447045686) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226767) (lf 188022797295638) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 15772450916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661785629) (lf 14967070879) (lf 3244363)) (node (lf 86440483642843358226989070) (lf 46734412161093) (lf 16712016041) (lf 3539321))) (node (node (node (lf 9463472261) (lf 138549069316126) (lf 9463472261) (lf 9463472261)) (lf 385069) (lf 14832771277) (lf 69827243532351)) (node (node (lf 1187857) (lf 12885778496) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 136903762043033) (lf 3195179)) (node (node (lf 7896026202252887867526) (lf 16912466044) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 35736342732817) (lf 1630279) (lf 15906676941) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 6375989263) (lf 3326211)) (node (node (lf 5704458259) (lf 1925315) (lf 5704458259) (lf 5704458259)) (lf 1499191) (lf 14832853147) (lf 3359031)) (node (lf 50029859676187) (lf 69823216672815) (lf 13208364209916567371814) (lf 3342691)) (node (lf 88255274378863047984037892) (lf 7896134315035445444742) (lf 16040960177) (lf 10200834072))) (node (node (node (lf 79791760533807327459983364) (lf 12080144436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 14027448465) (lf 3277079)) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 14832804045) (lf 3547567)) (node (lf 4093911069) (lf 4362575905) (lf 66527500738601) (lf 3211631)) (node (lf 30239321546759) (lf 114912455598217) (lf 2039989) (lf 10201579544)))) (node (node (node (node (lf 1204357) (lf 98966650126366) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 1794243) (lf 8389615677)) (node (node (lf 918828891648401540) (lf 12214689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 122609976533143) (lf 3326245)) (node (node (lf 87421443301511) (lf 15772467302) (lf 87421443301511) (lf 87421443301511)) (lf 95509714830349899919622172) (lf 122610245099679) (lf 3178833)) (node (lf 86441664369572064459407374) (lf 55530236715013) (lf 893035) (lf 3342715))) (node (node (node (lf 13221601413) (lf 12214255651) (lf 13221601413) (lf 13221601413)) (lf 876603) (lf 13758931085) (lf 8523849793)) (node (node (lf 82209907429036952849072140) (lf 12885934144) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691421747) (lf 119311307448473) (lf 3326251)) (node (lf 2214797335) (lf 35738356244535) (lf 59930162274341) (lf 3178845)) (node (lf 10625612834976674545680) (lf 47833655336967) (lf 15906480301) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 13087604776) (lf 13356032135) (lf 13356032135)) (lf 4094009357) (lf 14966972615) (lf 3383707)) (node (node (lf 3557007385) (lf 16913031292) (lf 3557007385) (lf 3557007385)) (lf 1396149973036711974) (lf 68725718605909) (lf 3522871)) (node (lf 87421711769747) (lf 96114251522628260181950494) (lf 130857454854310) (lf 3457381)) (node (lf 125905692598437) (lf 44535120453701) (lf 130857723298000) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 117659824472116) (lf 110511187370119) (lf 110511187370119)) (lf 4228243495) (lf 1712333) (lf 3522841)) (node (node (lf 47830836387863) (lf 15772319828) (lf 47830836387863) (lf 47830836387863)) (lf 12819341499) (lf 14832738461) (lf 3342661)) (node (lf 121508719730843) (lf 106115624304816) (lf 128108608659657) (lf 3482023)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 1876181) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 5436448837) (lf 8389501021)) (node (node (lf 25840603750407) (lf 12214845494) (lf 25840603750407) (lf 25840603750407)) (lf 35737416572945) (lf 118761685827734) (lf 3326247)) (node (node (lf 118207768879239) (lf 16643981419) (lf 118207768879239) (lf 118207768879239)) (lf 139101174472891) (lf 14832836817) (lf 3375445)) (node (lf 999903581552459926) (lf 125907840344261) (lf 1941739) (lf 3359103))) (node (node (node (lf 4764803079) (lf 14227767331) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 8707854109071898083468) (lf 3162371)) (node (node (lf 936845489248256136) (lf 14228676692) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691405331) (lf 136903761928345) (lf 3244337)) (node (lf 10268885128) (lf 35738356211743) (lf 13134568226422339960868) (lf 3277151)) (node (lf 811043) (lf 98531217821735768159698950) (lf 69826438291503) (lf 117657408552976))) (node (node (node (lf 22541666164743) (lf 125355600674856) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 14966972559) (lf 3211535)) (node (node (lf 5704687641) (lf 117661166649416) (lf 5704687641) (lf 5704687641)) (lf 11437260579116744491030) (lf 51132995575837) (lf 3326269)) (node (lf 120409073885339) (lf 106115691372703) (lf 1908841) (lf 3408231)) (node (lf 125906229436549) (lf 99135754491495030974873608) (lf 129757943038128) (lf 116558433779736))) (node (node (node (lf 110511187370117) (lf 15772057652) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 1712273) (lf 3522845)) (node (node (lf 30238650327059) (lf 125358687682646) (lf 30238650327059) (lf 30238650327059)) (lf 1548349) (lf 1826911) (lf 3260743)) (node (lf 990895282651873420) (lf 12953551024) (lf 15638257833) (lf 3506547)) (node (lf 127005875314855) (lf 876621) (lf 25233924200) (lf 13087506460)))) (node (node (node (node (lf 4630585349) (lf 125354929586206) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957412) (lf 7315497029) (lf 8523833455)) (node (node (lf 96216999387271) (lf 116561118134336) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783057) (lf 14564384969) (lf 3457321)) (node (node (lf 118209782145159) (lf 1032299) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472885) (lf 14899970256) (lf 3359063)) (node (lf 18144022437905) (lf 125907571875973) (lf 68726792429613) (lf 3506559))) (node (node (node (lf 9597689991) (lf 1925155) (lf 9597689991) (lf 9597689991)) (lf 128655344124076) (lf 6375989319) (lf 3252619)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 3557187621) (lf 6241869851) (lf 3391797)) (node (lf 118757524684936) (lf 69823350956063) (lf 61029808365639) (lf 3162467)) (node (lf 29139809902597) (lf 118210990497927) (lf 16040911055) (lf 138548129792016))) (node (node (node (lf 40133852274697) (lf 138549740404776) (lf 40133852274697) (lf 40133852274697)) (lf 15906218149) (lf 1513254010252525584) (lf 3227925)) (node (node (lf 5704687621) (lf 15772221512) (lf 5704687621) (lf 5704687621)) (lf 12282282134) (lf 14832853205) (lf 3326271)) (node (lf 981886983952621714) (lf 860289795624386718) (lf 66527500755017) (lf 3178861)) (node (lf 1026919682631049348) (lf 119310502125765) (lf 203417839222834) (lf 10201423896))) (node (node (node (lf 110512261243017) (lf 105565330604086) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 120960776315076) (lf 3178785)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (lf 68723570860061) (lf 52232641437727) (lf 3457353)) (node (lf 52231030448159) (lf 811075) (lf 15638241481) (lf 3408249)) (node (lf 819750800968704134) (lf 12175328519692063703106) (lf 8389615707) (lf 125354795368476))))) (node (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 1695939) (lf 114248139091603012690067514)) (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 188022327394326) (lf 3227941)) (node (node (lf 87421443301523) (lf 136354743648356) (lf 87421443301523) (lf 87421443301523)) (lf 68723570810925) (lf 14967038159) (lf 3260747)) (node (lf 86441664369572614550798358) (lf 55530505183301) (lf 15638012073) (lf 3187075))) (node (node (node (lf 11074084997) (lf 10604232734) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 15906513101) (lf 69826438225983)) (node (node (lf 26939175854089) (lf 15772155968) (lf 26939175854089) (lf 26939175854089)) (lf 106114751733905) (lf 14564368585) (lf 3244331)) (node (lf 7896026205551489900678) (lf 139100905906333) (lf 1876069) (lf 3539287)) (node (lf 10625612834976808796184) (lf 47834058006599) (lf 15906676909) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 100066832859176) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 14027448519) (lf 3350935)) (node (node (lf 3557007379) (lf 16643981379) (lf 3557007379) (lf 3557007379)) (lf 34638307680279) (lf 14967070875) (lf 3408183)) (node (lf 10404368998033204142098) (lf 69823216672799) (lf 13208337187768711561254) (lf 3375461)) (node (lf 88255274414894044026257412) (lf 8486430125394151096454) (lf 15906709713) (lf 92369177608216))) (node (node (node (lf 84122371432583) (lf 13087703092) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 14027448465) (lf 3293463)) (node (node (lf 30238247673875) (lf 125358553464916) (lf 30238247673875) (lf 30238247673875)) (lf 8254890043) (lf 16980353237) (lf 3178821)) (node (lf 6241394717) (lf 11806208975238779502624) (lf 57731139051561) (lf 3244399)) (node (lf 56628540153895) (lf 8560262142083443769540) (lf 2072805) (lf 86871887822876)))) (node (node (node (node (lf 1597573) (lf 100066161770526) (lf 1597573) (lf 1597573)) (lf 10920940892388331929608) (lf 1925339) (lf 68727732019293)) (node (node (lf 918828892453707908) (lf 15772074038) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941189333009) (lf 122060287959238) (lf 3211559)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (lf 95509714830349899516968988) (lf 1004422578034032798) (lf 3211601)) (node (lf 122606218076311) (lf 55531042086981) (lf 909419) (lf 3391869))) (node (node (node (lf 13221798021) (lf 12885426211) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 15906611405) (lf 8523817025)) (node (node (lf 114910844559497) (lf 13422362691) (lf 114910844559497) (lf 114910844559497)) (lf 3959857203) (lf 16711885001) (lf 3522861)) (node (lf 1677910025) (lf 35738356244511) (lf 13134568226422340206660) (lf 3277149)) (node (lf 303139) (lf 56630687948871) (lf 9298226494919463764140) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 109962437656616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 16040714439) (lf 3178761)) (node (node (lf 5704491033) (lf 1032259) (lf 5704491033) (lf 5704491033)) (lf 1396149973036711958) (lf 51133398294557) (lf 3359035)) (node (lf 102815008792731) (lf 106115691405495) (lf 1071984270166769830) (lf 3506533)) (node (lf 99517145063557) (lf 40136939708425) (lf 130857723297968) (lf 10201096216))) (node (node (node (lf 84122371432581) (lf 125356405981236) (lf 84122371432581) (lf 84122371432581)) (lf 3154436111) (lf 14027432081) (lf 3244315)) (node (node (lf 30238247673863) (lf 136353669906516) (lf 30238247673863) (lf 30238247673863)) (lf 12685107355) (lf 16980353181) (lf 3162439)) (node (lf 103364630364300) (lf 12953567420) (lf 128108608659625) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 8560262142083443753096) (lf 1876149) (lf 100066027552796)))) (node (node (node (node (lf 106662426886276) (lf 109961766567966) (lf 106662426886276) (lf 106662426886276)) (lf 97318121808009) (lf 6241787981) (lf 68726792364093)) (node (node (lf 9961593105863934074886) (lf 12885450816) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11215908654132681342992) (lf 122060220711062) (lf 3375401)) (node (node (lf 118209782161559) (lf 16644923512) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021021) (lf 122060556402896) (lf 3391829)) (node (lf 999903581552427150) (lf 112713432342661) (lf 1958123) (lf 3383707))) (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 5436465223) (lf 3187075)) (node (node (lf 936845489248239752) (lf 14362001475) (lf 936845489248239752) (lf 936845489248239752)) (lf 92484965266054652776169490) (lf 9150562459341049888920) (lf 3277107)) (node (lf 118757524684936) (lf 69823350956087) (lf 1062977070777794724) (lf 3318163)) (node (lf 1351717) (lf 118211393167559) (lf 13503584176538450182222) (lf 125353990062096))) (node (node (node (lf 40134925950983) (lf 126455112319016) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 16040714383) (lf 3244303)) (node (node (lf 3557007365) (lf 125357748158536) (lf 3557007365) (lf 3557007365)) (lf 104465886920854) (lf 68725718556701) (lf 3211583)) (node (lf 981871590655615122) (lf 106115691307167) (lf 66527500755045) (lf 3457383)) (node (lf 810742502202318980) (lf 12101532526851584983048) (lf 1007715) (lf 117657945423896))) (node (node (node (lf 110512261111941) (lf 136351522422836) (lf 110512261111941) (lf 110512261111941)) (lf 7449468943) (lf 1744981) (lf 3440927)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 35738222026805) (lf 69825364451415) (lf 3342663)) (node (lf 120958896808076) (lf 1597507) (lf 136904835915977) (lf 3539315)) (node (lf 127004935774343) (lf 745551) (lf 16712016089) (lf 109961632350236)))) (node (node (node (node (lf 303109) (lf 126454441230366) (lf 303109) (lf 303109)) (lf 1044928033423917192) (lf 5167947789) (lf 8523833439)) (node (node (lf 113810124972175) (lf 117660629778496) (lf 113810124972175) (lf 113810124972175)) (lf 12953460911) (lf 16711885015) (lf 3506473)) (node (node (lf 6715326495144419672198) (lf 1925246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557073053) (lf 14899937488) (lf 3408215)) (node (lf 35736342749201) (lf 7822338331541218279556) (lf 13429720636300764741676) (lf 3539327))) (node (node (node (lf 10134560903) (lf 16643981347) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 7449731143) (lf 3260675)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 4094074917) (lf 8255168603) (lf 3473717)) (node (lf 14496768136) (lf 34638576148511) (lf 61029808365607) (lf 3195235)) (node (lf 55528894308389) (lf 127007083520135) (lf 16040911023) (lf 9664708624))) (node (node (node (lf 40134926016521) (lf 11275321384) (lf 40134926016521) (lf 40134926016521)) (lf 12684992653) (lf 14027448521) (lf 3277077)) (node (node (lf 10182836931263069306884) (lf 136352864600136) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 104465886920854) (lf 16980353243) (lf 3350935)) (node (lf 1286173) (lf 1581121) (lf 66527500754985) (lf 3244397)) (node (lf 1368103) (lf 119311039013063) (lf 2072825) (lf 15771828248))) (node (node (node (lf 6198790635083801870468) (lf 12214362166) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 1761367) (lf 3211553)) (node (node (lf 47832447049751) (lf 14362329174) (lf 47832447049751) (lf 47832447049751)) (lf 35738221977645) (lf 69825364418591) (lf 3490121)) (node (lf 17044242358287) (lf 1614019) (lf 15638241449) (lf 3449251)) (node (lf 1035923583082487942) (lf 1695949) (lf 8389615675) (lf 126454307012636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10470015004) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 1794255) (lf 2072701)) (node (node (lf 112710479126669) (lf 125356540198966) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 1540282755446259734) (lf 3260709)) (node (node (lf 100615582834835) (lf 138553766936676) (lf 100615582834835) (lf 100615582834835)) (lf 68723570810909) (lf 14967038111) (lf 3293515)) (node (lf 86441664369572614550798350) (lf 55531042054213) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 876589) (lf 14832738501) (lf 14093884496544365527102)) (node (node (lf 82209907356971112272592904) (lf 136352327729216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12953460905) (lf 16711885013) (lf 3260715)) (node (lf 7896026205551422750854) (lf 9298010295745849426076) (lf 59930162520133) (lf 3359067)) (node (lf 10625612834976808796176) (lf 56630151028807) (lf 16980484301) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 105564391079976) (lf 11208417415) (lf 11208417415)) (lf 3020201997) (lf 14966989007) (lf 3416479)) (node (node (lf 5704491027) (lf 16644595832) (lf 5704491027) (lf 5704491027)) (lf 30239992635415) (lf 122060556427418) (lf 3473719)) (node (lf 10404369013426366930962) (lf 96114251527134608856891438) (lf 13208364209916567142438) (lf 3391845)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 15906513073) (lf 98966247473176))) (node (node (node (lf 110510650499207) (lf 109963242962996) (lf 110510650499207) (lf 110510650499207)) (lf 4228259887) (lf 14027432137) (lf 3375385)) (node (node (lf 47830433718291) (lf 126458065109076) (lf 47830433718291) (lf 47830433718291)) (lf 8254906427) (lf 14832803997) (lf 3227973)) (node (lf 6241624093) (lf 106115691421873) (lf 66527500509225) (lf 3285391)) (node (lf 56627600613383) (lf 7969930299079227113608) (lf 2072789) (lf 10469269532)))) (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (lf 10920940892388331913224) (lf 1053962173398220994) (lf 68727732019261)) (node (node (lf 17043571204103) (lf 136351656640566) (lf 17043571204103) (lf 17043571204103)) (lf 35737416605737) (lf 999917878962077846) (lf 3227943)) (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 106115557187765) (lf 14967087313) (lf 3293521)) (node (lf 122608365592731) (lf 55531042021381) (lf 876643) (lf 3416479))) (node (node (node (lf 1543577607) (lf 1597475) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 14832738445) (lf 8389599297)) (node (node (lf 936828446616682632) (lf 13423370312) (lf 936828446616682632) (lf 936828446616682632)) (lf 3557187603) (lf 14564270233) (lf 3522863)) (node (lf 1261025489527685128) (lf 69823350956091) (lf 13134568226422340206628) (lf 3342685)) (node (lf 319523) (lf 56630687883271) (lf 1957999) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 13893165199) (lf 3178765)) (node (node (lf 3556974597) (lf 1597566) (lf 3556974597) (lf 3556974597)) (lf 1396146124410372118) (lf 68725718605853) (lf 3178813)) (node (lf 120407194837147) (lf 106115691405471) (lf 127558852591782) (lf 3539301)) (node (lf 125906229469349) (lf 12101532530700077023300) (lf 130857723101360) (lf 13087473688))) (node (node (node (lf 110510650499205) (lf 126455917625396) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 1712329) (lf 3277083)) (node (node (lf 47830433718279) (lf 138552693194836) (lf 47830433718279) (lf 47830433718279)) (lf 12819325083) (lf 139103053652125) (lf 3211591)) (node (lf 120956816408716) (lf 106115624304816) (lf 16712016103) (lf 3391859)) (node (lf 88859811120685952352403462) (lf 647245) (lf 1745077) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 116558836432926) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 7315529805) (lf 14020088513050138345532)) (node (node (lf 9961593105864873598982) (lf 13087801408) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783081) (lf 14564384981) (lf 3408169)) (node (node (lf 118209782145171) (lf 16912449643) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138605) (lf 122060556402896) (lf 3473749)) (node (lf 18144022470681) (lf 125908377215173) (lf 1941613) (lf 3408255))) (node (node (node (lf 4764917767) (lf 15301640227) (lf 4764917767) (lf 4764917767)) (lf 1925295) (lf 6376005711) (lf 3195139)) (node (node (lf 188435) (lf 14362894422) (lf 188435) (lf 188435)) (lf 1482805) (lf 6376104027) (lf 3309875)) (node (lf 14496768150) (lf 35738356146207) (lf 1892455) (lf 3342687)) (node (lf 29140078370853) (lf 127007486189767) (lf 13503516619794991923246) (lf 15771762704))) (node (node (node (lf 40134925950981) (lf 15771959336) (lf 40134925950981) (lf 40134925950981)) (lf 12684992677) (lf 1712209) (lf 3522833)) (node (node (lf 5704491013) (lf 126457259802696) (lf 5704491013) (lf 5704491013)) (lf 12752183462) (lf 12839492372788972978204) (lf 3244351)) (node (lf 981886983952629915) (lf 105015911309471) (lf 57731273498697) (lf 3506535)) (node (lf 1026919682631073957) (lf 12101532530700077023240) (lf 1007667) (lf 125354526933016))) (node (node (node (lf 92919001391241) (lf 138550545711156) (lf 92919001391241) (lf 92919001391241)) (lf 91277957943850287122137102) (lf 6241820741) (lf 3490079)) (node (node (lf 47832446984211) (lf 15772336214) (lf 47832446984211) (lf 47832446984211)) (lf 33539064504349) (lf 52232909938719) (lf 3375433)) (node (lf 1302559) (lf 565315) (lf 136904835915945) (lf 3252619)) (node (lf 127005875364007) (lf 876623) (lf 16712007896) (lf 116558702215196)))) (node (node (node (node (lf 565253) (lf 15771877406) (lf 565253) (lf 565253)) (lf 1044931881915957384) (lf 7315628109) (lf 8523735135)) (node (node (lf 927837190414786694) (lf 125357211287616) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766697) (lf 14564384921) (lf 3522857)) (node (node (lf 7895918115861830975622) (lf 138555109113976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139101174472877) (lf 14765719760) (lf 3424599)) (node (lf 18143888220177) (lf 8412634141899923931268) (lf 13429788191944845393964) (lf 3342721))) (node (node (node (lf 11208302727) (lf 16912449571) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 5302181903) (lf 3293443)) (node (node (lf 1946361875) (lf 15436636262) (lf 1946361875) (lf 1946361875)) (lf 1387141674136125476) (lf 12765696389844770185242) (lf 3506485)) (node (lf 17044376608787) (lf 69823216705591) (lf 61029808136231) (lf 3228003)) (node (lf 55528088969221) (lf 127008023109831) (lf 1076488969238724782) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 14027448521) (lf 3293461)) (node (node (lf 10182981046451145162756) (lf 138551887888456) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 1531963) (lf 14832853149) (lf 3440961)) (node (lf 4093878299) (lf 4362592317) (lf 57731273269289) (lf 3309933)) (node (lf 30239724216359) (lf 128107668906183) (lf 2040037) (lf 136349643374616))) (node (node (node (lf 7379454313395251101828) (lf 13087719478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745419407) (lf 52232641372183) (lf 3244321)) (node (node (lf 47832446984199) (lf 126459138850916) (lf 47832446984199) (lf 47832446984199)) (lf 35738221977629) (lf 12913288357382577569822) (lf 3162443)) (node (lf 34636696870935) (lf 1630403) (lf 136904835899593) (lf 3473785)) (node (lf 1035927981531652230) (lf 1679555) (lf 8523833435) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202302c5910c09 0x1e3c3a349258752 0x192c38d84868e8f 0x1c6a493c12f0cce) (w 0x24ae37b89298f2a 0x199c496c7950d85 0x1e363c7878c925f 0x8b41a181df0595)) (q (w 0x18ec34086a50386 0x1c31986390c6a 0x5d4176815a9263 0x140c207493382de) (w 0xaac16649358a12 0x1e4a49cc0fd126f 0x3f424247938f2a 0x14141da848e9277))) (q (q (w 0x21dc2d0886c927b 0x178c2f4891e927f 0xd3c1aa823a9283 0xd562908540869f) (w 0x250e25884af11b9 0x250c3ef84ad0fa1 0x1c6c3ca8712928b 0x192c3b685da928f)) (q (w 0x1d543b587208edb 0x161e2c385f69293 0x5224a5c78f0e29 0xee4249494d8452) (w 0x25462838490929f 0x23824a9c4af1131 0x19840804955895e 0x255e2c085f68cc3)))) (q (q (q (w 0xb2a4acc29f0475 0xdca138c27104da 0x1b0c165495b854e 0x257e237851e92bb) (w 0x178c4b0c5dd10ed 0x25962d0861892c7 0x23b2320c6410cc9 0x21a2332c5dd0bce)) (q (w 0x1c1a4b3c5e90bce 0x8b41fd86a90e6a 0x17a42ee887492d3 0x25b62f1886692d7) (w 0x1aaa4b7c2a706d5 0x14c2355c22d0c8a 0x94411d49718bb2 0x1aee3c786ba92e7))) (q (q (w 0x1862463c8c70029 0x1c5a277c4ef0b4e 0x1c624bac74b0ed6 0xa9c11047198e72) (w 0x165c30c4977839e 0x25ee4a5877a92f3 0x123a4bec2550475 0x1e543a8497f8a0e)) (q (w 0x8b24c1c7451303 0x9f41ad46a98d52 0x11342df498585d6 0x10a621485ca930f) (w 0xdc24c4c1f305b5 0x204c00a498b854e 0x44408380149027 0xdca4c6c8cf1126))))) (q (q (q (q (w 0x1df43c8498f8642 0x264603c81348f23 0x264e13e827906d1 0x1a6634c877d0dbd) (w 0x1b2c24486490e49 0x265602e87a08dbf 0x1a944cbc7770c71 0x265c3814999800e)) (q (w 0xafa4cbc3fb000e 0x1ddc381499b8556 0x1c543c786f8933b 0x53c27084c6933f) (w 0x268615582ca89c3 0xc5618a83250475 0x190a4d1c1bd0a61 0x1c5423c46438c8a))) (q (q (w 0x1ce439146458c8e 0x82238ac6c90c8f 0x7dc18a4723837a 0x6f42b28530934b) (w 0x26a61a6836c934f 0x26ae44f83871131 0x172a4d6c2f306dd 0x172c2d685d104aa)) (q (w 0x1c5638a82ce935f 0x1a7437ec7390df9 0x19aa34ec20d07ae 0xc741a7466b8c92) (w 0x11e24d8c37306e2 0x3343f549b3870e 0x18ec31c8006936b 0x18ee325895c8c73)))) (q (q (q (w 0x16b2325c4570b95 0x25762e685d1084a 0x26de02f856507a9 0x26e6433838710d9) (w 0x1b2a34fc6490d3d 0x7c411d46cb8c92 0x192632486c09377 0x8b2360c9990459)) (q (w 0x176416546a58d4a 0x1c0e38183fa9333 0x1a5a4dec30f0475 0x1dac37d49bf8e8e) (w 0x26d24e0c6690df7 0x3a416849b581a6 0x18d431980069387 0x18d61a289c28c67))) (q (q (w 0x177c4b181bd120d 0x1a6e3b5869a938b 0xb4238ac7150909 0x3ac40649c78666) (w 0x272e15582ce9393 0x27360de85650415 0x1bda4e0c9c1025d 0x1b405749cf8f2a)) (q (w 0x27463ca8694815f 0x128c2fb46c38d86 0x2756027813293a7 0x4f204fc27f013d) (w 0x1bdc1e749d780f6 0x26f618b89bc93b3 0x11ea4edc4b10bed 0x1a7c10449dd8702)))))) (q (q (q (q (q (w 0x27863ca874493bf 0x17324f1c10d05b1 0x7624f2c5d1084a 0x175431349e784a2) (w 0x3343f649e98a82 0x27b614e837093d7 0x50e0a0814312d1 0x47e0058009023d)) (q (w 0x1d224cfc99f07b1 0x140424647498f22 0x27be08b84928f23 0x1ebe02f80590f5d) (w 0x27c618d89191379 0x27ce2f089b510d1 0xc46188831d0475 0xdca4fac2a30475))) (q (q (w 0x12c16d49f78546 0x11bc1f649f98092 0x27f6256895693f7 0xf524ffc56f0bed) (w 0x9f40fe492b9256 0x280e01f813a9403 0xb6c16c89f91401 0xc42500c1150926)) (q (w 0x28161b8837306a2 0xa7411d83111351 0x26f24d4ca050546 0xc5c4fb4a07853a) (w 0x13a4233851e93ef 0x185c3a4852e9413 0x236a3a4c59b0372 0x25d42964a0b8b02)))) (q (q (q (w 0x28362bc888692eb 0x219443989351015 0xdcc151834e926b 0x1dac3aa4a0f86da) (w 0x2846230851c8eab 0x1d22509c5070a39 0x141428e47498612 0x13ac28f4a1588c2)) (q (w 0x286626f8518942f 0x27443a84a1b8a02 0x2876039813c93a3 0x4fc04780910d81) (w 0x6640c281890282 0x2462eb8626811f 0x4fe26a894708f1 0x23ec49184fd1045))) (q (q (w 0x77407182da8283 0x28863098532943f 0x27fa3a5c76b0e95 0x9e41b8476b8962) (w 0xd341a889f49447 0x8ea4fac36d06e6 0x5341784a25869a 0x289e01282c085e3)) (q (w 0x23ba514c14d02e1 0x278438d4a2b8c52 0xe1c242853113c3 0x25ca516c5210752) (w 0x1042a7497384f6 0x28c61ad8368945f 0x1742212c4250a3d 0x28d62bd8a3388de))))) (q (q (q (q (w 0x173a321c643000d 0x28de14e8371050a 0xf6251cc5690a9d 0x18a44494a3b80ba) (w 0xd4451182d6947b 0x7e60fc82da9447 0xdcc1b883511379 0x11e40b08184947f)) (q (w 0x1e543be87130cea 0xe1c241871b0e3e 0x1c6e29085428ceb 0x1c7e0058009024d) (w 0x652370c6e30dc1 0x9fe1ac82d504fe 0x1512520c27905a9 0x29161d48a438a42))) (q (q (w 0x291e237857107d5 0x486092800f0241 0xf52092c34f06e1 0x8ea3a8c751139e) (w 0x273e18f83131446 0x219a511c4f30a31 0xc4c11d4a49895e 0x8d41934a4b863e)) (q (w 0x29041b84a4d845e 0x1b8c33c4a4186a2 0x293e08681368cf3 0x291a511c4c91445) (w 0x267437343bd877a 0x2242373c39107f6 0x27d24cec82301fa 0x241a503ca3f140e)))) (q (q (q (w 0x76251fc8df070e 0x27a523c02904b2 0x16542df40438086 0xf1e1bf83c6813f) (w 0xf0a1e2c37f0789 0xdf41d043c386fe 0xe761be839c8743 0x24f21cfc37d073d)) (q (w 0x164c2d645bf8936 0x24f62ca89868b5b 0x167a4c3c5dd1389 0x162c2ce459f8b16) (w 0x7be0d781ee8b3b 0xad20f6c1af03d9 0xddc1c842b58362 0xece1bc83b28723))) (q (q (w 0x16e21d8c3790761 0x16342da45b98b1a 0x16de2c685b68b6b 0x70a291c58f0a45) (w 0x6b40e241c3835a 0x27162ab8a44838b 0x24c24f9c5e313e5 0x18fc0034931835a)) (q (w 0x18de31b80068c7f 0x8b2003c63d000d 0x1a8c116463d8d42 0x8b6353822c8d43) (w 0x9da127c6ad049d 0x1ad415a42778d5e 0xad635b82b48d47 0xfea174c6cd05d1))))))) (q (q (q (q (q (q (w 0x1c041fd46a78dfe 0x1abe38283fa8d5b 0xfea35ac70707f5 0x1c9c25f43fb8e12) (w 0x12fe39484be8d6f 0x148a366c73f0a45 0x1cf429146ff8e86 0x1c163a085228e03)) (q (w 0x176a291c73b0a45 0x1dc42ed47078ede 0x1c9e3ba85da8e13 0x18122edc7730bb5) (w 0x1e2430247298f16 0xba63ca82e88c0b 0x12fa35bc7950d6d 0x1e3c38344bf8f1e))) (q (q (w 0x1c263be87088e0f 0x19ca33bc7390ced 0x1b8c32b46738dc6 0x93e371824e8caf) (w 0x1bb213bc6e304ed 0x1e1431e46e38f0a 0x1a9e3c286a68c7b 0x1a0a291c7850a45)) (q (w 0x1e1c31b46838f0e 0x1a863c386a08c6f 0x1c02356c7870d59 0x1ddc32d46ed8f0e) (w 0x1a163bb86848cb7 0x1bc2347c7770d1d 0x1ddc36646f18eee 0x1a1e3b386868d9b)))) (q (q (q (w 0x1a379c7670de5 0x1d9c11640078ece 0x1abe3b386ae845b 0x1ba232fc7350cbd) (w 0x1cd438746e98e6a 0x18fe39a863e8e03 0x1b6a35ac7350d69 0x1b7434546db8dba)) (q (w 0x19c636e86708d17 0x1b4a349c6dd0d25 0x230c00a46d38dba 0x101620280148dbb) (w 0x521bec37d0029 0xdd400a470f905e 0xdfe1bf801486eb 0x521ffc3ff0029))) (q (q (w 0x212c00a440b8816 0x1ce645d80148e6b 0x5239dc8af0029 0x225c00a473d9166) (w 0x1d0646580148e7f 0x523a1c8cf0029 0x21fc00a4767916e 0x1dc645f80148edf)) (q (w 0x523b9c7cf0029 0x1eb400a477590ca 0x563f980148eef 0x103a009c013081d) (w 0x44207400d801a 0x103e0d986fe8023 0x148a37fc1b30e09 0x6cc37645238366))))) (q (q (q (q (w 0x1b360d986cc8ddb 0x14ca382c5571459 0x25c415f477d837a 0x1ac1de4785837a) (w 0x159c2b188d4877b 0x1aec3a387848f0f 0x4400988c68f0b 0xfb23c4c915001a)) (q (w 0x1e2e2bd846f0736 0x1e3e088810706f9 0x1e560888107118d 0xcce19980fd0599) (w 0xb323d6c1f30a9d 0xd1449c47cf8d96 0x90c20d89688fe7 0x20be29785310b16))) (q (q (w 0x212e43383a910dd 0x219627d84f70d69 0x21fe484838711c1 0x225e47085611211) (w 0x22be472856111a1 0x22ce317862d1245 0x21b245bc4610a29 0x237a45dc8670ac2)) (q (w 0x1dd245fc9070ac2 0x2892461c111020e 0xdcc1b6829b0542 0x233e1a883709197) (w 0x25c61608a4702e9 0x28960f081e70d81 0xa6e150829b0475 0x512150c0e50c71)))) (q (q (q (w 0x79438d40bb8176 0x6bc0d68208945b 0x138628584e0948b 0x142e3d3888d0535) (w 0x394528c2b30599 0x29561a982d894a7 0x25e252bc69b0efd 0xd4c4124a598992)) (q (w 0x149c3b64a5b9126 0x297e003865c94bb 0x1cfa530c1e50a89 0x298e00680110026) (w 0x299602f838707b1 0x1d0a533c1e3059d 0x29a648e800d0022 0x20da535c35306d1))) (q (q (w 0x29b60d681b30a5e 0xb32150c0ed0541 0x8b436c4a6f81d2 0xdba116c2e10692) (w 0xac1cf46d98652 0x18fc344402b8856 0xddc23c442b838a 0x1a9c3ad859e94e3)) (q (w 0x162c121841714e7 0x29de43f847894eb 0xdba539c58b14e5 0x18f43584a79869e) (w 0x7c2994a7b852a 0x29fe121859e94fb 0xda2540c58f0a5d 0xb42541ca5b0632)))))) (q (q (q (q (q (w 0xb2a542c26704ca 0x6b41054a8784ce 0xe343224a89835e 0x38652f80e09517) (w 0x1c6a52fc0370a89 0x1dfa546c26904ca 0x14842f9852f0e96 0x2a3e22085408eff)) (q (w 0x2a4618d83191009 0x297a549c5e91245 0x17a44644a5f806a 0x2a5e3358782952b) (w 0x29fa54cc5f3025e 0xb9c1a44417882e 0x2a76290852c9537 0x22a253ec1bf14f9))) (q (q (w 0x17a448b4a9f8bd2 0x106420f85329543 0x30c05f84d89547 0x1c0c35786390e5a) (w 0x29fc3558760817f 0x2a4416044d98b16 0x107e20f852c954b 0xf5a553ca5b05b1)) (q (w 0x166c2994aa980be 0x2a062c58a809557 0x1fea556c01d0415 0x4439c4aaf819a) (w 0x8ea39cc00d0026 0x22945314ab1853a 0x2ace209864494c7 0x14b255ac2a90f79)))) (q (q (q (w 0xb3a55bc58b0b1e 0x11940584ab981d2 0x4c1bf409d813a 0xa2c14786a888cb) (w 0x16f40fb854a8517 0x3400887669577 0xdaa55ec8f70026 0x46c2494abf86a2)) (q (w 0x57c35b4ac18776 0x19a437d83d88d6f 0x14bc2ea86169587 0x1d1c121823f0482) (w 0x26fc1054ac58f1a 0x2b1e29081e50a62 0xda2564c1e50415 0x10f42a24acb8552))) (q (q (w 0x7942908559145a 0x4bc4978634959b 0xee41f5492f81d2 0x2b462348788959f) (w 0x1a52569c6cb0eb1 0x1a641b2463b8c76 0x2a244df85308d33 0x29a24dfc1ad0366)) (q (w 0x2ac2534c91d0026 0xc644034a898546 0x38c1d184949563 0x2b563a3852c892b) (w 0x119256bc2a90f6d 0xfb21ddc3b50776 0xa040fd4395872a 0xf92232c54f0a92))))) (q (q (q (q (w 0xf9256cc3eb004e 0x38c1684adb8742 0x3a440c4add891e 0xece37a83b295bf) (w 0xe161c285990a59 0xb2a2ccca711161 0xb3a570c33103d2 0x1a9431f82a103d6)) (q (w 0x10d42a042a18d52 0x21439f44398872 0x2b8e05980b50132 0xde41bb83cf1159) (w 0x2b9e210878895cb 0xf0a4e3c0e9138d 0x122e024844b0916 0x2c405980230119))) (q (q (w 0x142422e851c811b 0xf1e22583c68167 0x4da4e7c9cf13e9 0x1041e24ae9822a) (w 0x1244249850515d7 0x2546087895095db 0x3403f4aef893e 0x2bc6239846b0022)) (q (w 0x174a517c03f145d 0x4542484af38b46 0x2bde2d4861895eb 0xf1257cc1150925) (w 0x15e42fb4afb8896 0x2bfe07e848295fb 0x2c0609b803d0279 0x2c0e31986e50721)))) (q (q (q (w 0xf62582c9290905 0x11c0fe49d593aa 0x2c261248a72960f 0x2c2e24389490a81) (w 0x1212586c9490a89 0x11bc2e94b0f9252 0x2c4e27984829623 0x2c56282845d0a29)) (q (w 0x126c58bc46f0a39 0x6bc0d882ca9633 0x2c7607884849637 0x11cc1e8805b0f55) (w 0x1eae1bb837908ae 0xdcc1b682ef12e5 0x2c7e496877892e7 0x2c8626184c50a31))) (q (q (w 0x2332591c0710279 0x17844584b258bf2 0x146c22b83d0964f 0x2cae22b851a9653) (w 0x178c43180d3164d 0x2cb425887cc965b 0x2c72590cb21165b 0x13545384b2f86f2)) (q (w 0x2cce25885189663 0x2cd6240861d1199 0xdec1bc89290eda 0x5440938132966f) (w 0x13c06c87f1029e 0x115c59b86f707a2 0x22d445888ad0a36 0x146424f84a9095e)))))))) (q (q (q (q (q (q (q (w 0x130c1bb83790556 0x22e2093c87d098a 0x1584027884912ee 0xf3c1e885530ace) (w 0x1fc20a8c37706f2 0x17a40a788c91662 0x252c494893b1022 0x22b40a886f90dee)) (q (w 0x12a425788b51162 0x146c28c8457093e 0x218c26184c506f2 0x21f459088c5024e) (w 0x54631488cc824f 0x54454a43d19192 0x2a563bc85f292ef 0x5444624b319252))) (q (q (w 0x2c7445a41519642 0x34c2f388b0966f 0x25dc43181511192 0x2c8446281270f9a) (w 0x5461cc847a824f 0x168445c85610a59 0x2ce61bd83770b2e 0x146a59dc62d1199)) (q (w 0x2cec44a4b3d88e6 0x2d0623788ac967f 0x2c845a1cb3b1189 0x1e2a093c127112a) (w 0xde449d478b80e6 0x2c861db85489277 0x34044c0891265 0x24ce460837502aa)))) (q (q (q (w 0x1c41ea85671091 0x2d161bb8379009e 0x24ee49d894714e1 0x2d1e009800d06e9) (w 0x23042118b4988c2 0x2d36177836c9697 0xb020acc15905da 0x5ae0b5897392e6)) (q (w 0x29c43898b250ed9 0x23240b588630556 0xdec460815909da 0x2cd445a41598992) (w 0x2f41bc8137093e 0xdec38989290eda 0x13241bb84790556 0x17b445c416b9162))) (q (q (w 0x1bec1ea8561164b 0x12bc53888ad0e2e 0x218c0998137009e 0xde40ac80bd02d6) (w 0x56645884c906ee 0x2f40b5c4a9026d 0x2cfc2548158966b 0x22b25a7c87d024e)) (q (w 0x1bec0398b45968a 0x38c2428721027a 0x5ac5a7837506f2 0x2cfc43e8159166a) (w 0x139c0aa4b4f824e 0x22d424c8137021e 0x2cfc0ac8b35169e 0x11920acc87d024e))))) (q (q (q (q (w 0x1dec2f94b358772 0xc8430c4b4f8e8e 0x4cc0278b2896a3 0x121424080e309e6) (w 0x24a41bb8379116a 0x22b43c086fd0ef2 0x2d4e153898e9653 0x2ca6257849f1651)) (q (w 0x4e25aac04f0279 0x28741ba413980f6 0x4f405e8375168a 0xde45304b45826e) (w 0x1bf45a24b5786f6 0x2d660ac8b290f02 0x141428380bd1265 0x49c24f8519026e))) (q (q (w 0x179c1e8493382b2 0x1c8437d8b4496b7 0xde428c84f30902 0x168c2288012968b) (w 0x63c2e985d102b6 0x2d220c7c2ef0a22 0x63c28d851188d6 0x212445c82a706e2)) (q (w 0x12bc45685670ac2 0x17cc5a285531182 0x49c5ac8933116a 0x4920acc159167e) (w 0xc5c4de8157052e 0x23044b982ed0632 0x63e56c8ada82af 0x1f345ad80d31161)))) (q (q (q (w 0x5664bb886302b2 0x1c923d5c7ab1681 0xddc4d147cf8f9e 0x8c09a493386f6) (w 0x2d2c28e402382ea 0x2b6e231851c92ef 0x23125a0c6490e9d 0x124a5a2c1590bba)) (q (w 0x4da5a4c4910896 0x9ec4be4b4b8962 0x25f6460836d06e6 0x24e25acc2ab14dd) (w 0x157c5ab4b5d8d96 0x1446460851096bf 0x8a5b0c0bd1695 0x11e416684c901c6))) (q (q (w 0x1db438387130d8a 0xbb42f188630556 0xddc5b0837502b6 0xd142fc84b106f6) (w 0x5520adcb271022 0x2d2a0adc15b16c2 0x2cca0adc15b031a 0x23340ad84b112ee)) (q (w 0xca41b8415b9192 0x49c0ad887c831b 0x56e5a28159118a 0x2d5c3ab86fd136d) (w 0x15e445688491172 0xddc1bc85810b06 0x1d5e155870685db 0x218c42481571129)))))) (q (q (q (q (q (w 0x1d541558b570c56 0x120438e87210e0e 0xbb42fb849d116a 0x13cc2fc837b06f2) (w 0xaac32385da82af 0x178c45a88630902 0xdec1bc89ff093a 0x17e42798157117a)) (q (w 0x1664264851a82af 0x2c7438e894b05db 0xde424e84a7116a 0x2d5c02f875092ef) (w 0x27fc2c188bd1092 0x27f445689770bee 0x14440ab837706f2 0x25de07884888ea3))) (q (q (w 0x1d42593c49d166d 0x1f340ac88c5024e 0x2d14464887d02b6 0x2c9e1bc8b268ea3) (w 0x2d624bbc37912ed 0x141c4088b37868a 0x191c3658977116a 0xdec15585db0e4e)) (q (w 0x218a4bbc4f30bf2 0x25de4bb8b578bc6 0x17dc253851105d9 0xaac2ed42ed8aa6) (w 0xbb22edc5f906f6 0xbb64bb871d1296 0xbb459385530bed 0x49c5a288c90ea2)))) (q (q (q (w 0x564462815b0f9a 0x160c424412790fa 0x49e09388cc82b3 0x12624680490921) (w 0x14040ab415b893a 0x2334464855302b6 0x1220abc87d024e 0x2bc428f415b8946)) (q (w 0x13ac09d806900d6 0x141c28281550022 0x128c089800f1182 0x55c3e6815b098a) (w 0x17da007c5dd024e 0x3e0078127893a 0x12020aac46b0a3d 0x1c6432384791446))) (q (q (w 0x218c45888c90bb6 0x23342f185e10bba 0x22d443e837706f2 0x13242cc400f801e) (w 0x3e596800e82af 0x87a0adc05b025d 0x159c2f942ed80d2 0x55e4a58156898b)) (q (w 0x25ca2edc00f1685 0x230406c88630636 0x179c4588b3f0fe2 0x25f23a8c00f118a) (w 0x22541908619169a 0x176e3a884ed0bb6 0xf42212c4250c31 0x3e00788c50bb6))))) (q (q (q (q (w 0x176e26484e70b31 0x2cfc3a8c31902e1 0x252c2ed80d310c6 0x2c74066871d0fe2) (w 0x126c25288b51162 0x176e43e800f06f2 0x33443187510fe1 0x22c42cc80d30992)) (q (w 0x2ce415385d292ef 0x17cc2a985671092 0x1d2c3bd87ab8f56 0x22b438b894b0df6) (w 0x1bec3bc87aa92fb 0x1c7439089290e8e 0x25dc24b88b5163a 0x21f4007837912fa))) (q (q (w 0x2cec44a85db115a 0x55c59445db87a2 0xc6c4ad41578ef6 0xdc41428a4a8f57) (w 0x168415385cd06e6 0x15842b388b91092 0x22b446085f30aa6 0xf442548157095e)) (q (w 0x55e2ed87cd167e 0x17ca288c0110a21 0x55c4af45db8ac6 0x2b9422b851e92ef) (w 0x15842f987810dfa 0x17b445c8977115a 0x445a3497782ae 0x288e13e837092fb)))) (q (q (q (w 0x1442572c2990436 0x108c288c4611182 0x256c18d83d0964f 0x22d450a897c9653) (w 0x2c9c28e84f30902 0x24a42cc84db09c6 0x176c3bd87791296 0x2cec44a8b291092)) (q (w 0x23041bc85ed1172 0x55e4bb84c902ae 0x131a2ccc8c112f9 0x25ec2f949778a02) (w 0x1fc4276817092f7 0x22c4431800f01b2 0xc8459f497d82ae 0x218c4be80d90fe2))) (q (q (w 0x55e1e888b102ae 0x25f628085050b31 0x1fc20abcb5b02ad 0x1b7c3f94b2781b2) (w 0x160c2fb46df81fa 0x1fc406c8b569653 0x147c27184eb1162 0xb3259cc157118a)) (q (w 0x137c5934b3b866a 0x2d0e2fc876c964f 0x140c31383451021 0x1e64593851509e6) (w 0x166446685f90e12 0x26bc15585af0b76 0x177c43188b11192 0x15bc2f185e10bba))))))) (q (q (q (q (q (q (w 0x204228ac37b1182 0xde428188cd0dbe 0x269c5ab470989e6 0x21245af87530e8e) (w 0x15e42c188ad1172 0x145445e85f713fa 0x231443e837b06ee 0x22c228acb3902ae)) (q (w 0x17842638863164e 0x231400785110bc6 0x2d5a007c51502ae 0x111c45a85990e12) (w 0x231443e800f12fa 0x1454235851502ae 0x3e0ab88c5165a 0x25920abc301057d))) (q (q (w 0x8042c445118646 0x16661e2848c8a2b 0xf42384c1dd0419 0x2cfc00788c1139e) (w 0xde4598848487a3 0x20462d285348f33 0x2312424c4f31655 0x1c1a43ec3d10bbe)) (q (w 0x24cc0ac48b58576 0x22b20acc5531172 0x4f450e804f07aa 0x41c1ba837706f2) (w 0x1d3437e8b4b0222 0x3c258855302b2 0x17dc2f1886310fa 0x1ec1f641598962)))) (q (q (q (w 0x5641e888c486eb 0xf460208af882b3 0x4e21f6c5750bed 0x9640ea4575895e) (w 0x1fc618c87f090fb 0x1cf2037c06f07cd 0x23ac008800d0026 0xcac05b86c0915b)) (q (w 0x22e61658ae1059e 0x173245ec29712b1 0x186418a85bd0532 0x7c414c821e9183) (w 0xea410183d48533 0xd0c4b44933938a 0xc8c3f74959867e 0x32406d864292fb))) (q (q (w 0x44009877295c3 0x25da593c7dd001a 0x119c008497789ba 0x3c4241445d88ba) (w 0xbac11d44679252 0x15b62b687ac9657 0x1a1407f8a670385 0x70e35486a50c7e)) (q (w 0x24a416780390909 0x3fc3c187790d96 0x2ce621a83b0965b 0x55e0d681b102ad) (w 0x2cfe36486470905 0x17ca5a2c93901fa 0x18a441e4a97952e 0x14c25a6c5e3168f))))) (q (q (q (q (w 0x6cc0d68b57870e 0x2d365a688408367 0x2d365a685e9107d 0x21025adc62d1081) (w 0x4ea5afc83d0c52 0x2cd441c43d187a2 0x209c2b3855d1062 0x24b454a4b358aa6)) (q (w 0x17cc58f82ce952b 0x2d8e0d881af16c3 0x86a5b2c0f1059d 0x6bc5b24b67838e) (w 0x11341e14b658362 0x1a40994b698a96 0x55c4144b6b8222 0x2da43d64157969a))) (q (q (w 0x20cc2f08b5e8f5b 0x2dbe25385f696db 0x12945b8c4e70a3d 0x7241104b7388de) (w 0x2dd62f088328393 0x20e44e289830365 0x15e42b78831106e 0x276c2a981af0b02)) (q (w 0x1f0a0d7cb5f16da 0x20a45b681af01a6 0x273c41641af969a 0x20fc41d88410c5a) (w 0x24b45b2882b035e 0x158c2f2883696bf 0x20b44c787e696cb 0xafc144836101b2)))) (q (q (q (w 0x1e0c34f8649148a 0x20fc0d68b650be6 0x2d3441481b1035e 0x13b44bc8a6c96cb) (w 0xbcc06c87e70bca 0x1dec3248747057e 0x6b40d885f30f06 0x2d3441481af107e)) (q (w 0x257e257895e92f3 0x16844604a6d9062 0x156c2b08839106e 0x1f9c276895f1062) (w 0x209c4bc855301b2 0x6bc41f883b16ca 0x2d7c3e18b4d1052 0x13b406c87e69073))) (q (q (w 0x275a4bccb4d1052 0x20e441e4b5f895e 0x29b62b38a6c9073 0x263c1b682ef1179) (w 0x25e40b88a6d104e 0x1f9c5ad882d1076 0x17cc3e180d905e6 0x1ae43bc80d3057e)) (q (w 0x20fc0d681b11072 0x20f45a68829035e 0xca414489ac8fcf 0x192458d8a45057e) (w 0x6b40d886cb0d3e 0x20fa0d6cb4d1052 0x6c63f381af0bba 0x6c43f3c5e71065)))))) (q (q (q (q (q (w 0x147a0d7c1af107e 0x17fc38341b1888e 0x26c1ac81949073 0x11bc252851e8137) (w 0x6bc09388349077 0x6cc5a0815692f3 0x20cc2a985811062 0x20fc2ef88370bc2)) (q (w 0x6ca0abc9790bba 0x160c09341b38aca 0x25e60d788351067 0xe1c2b2805f137d) (w 0x128441b87c31062 0x20d42fb85df0946 0x12864bc8827035e 0x26b65a680d31051))) (q (q (w 0x26b43e184a31401 0x6cc3a781ad1056 0x16042b788371062 0x20d425085530af2) (w 0x209c0ab882d035e 0x2cd20abcb7512f2 0x20ac3878b631646 0x38c08a81130212)) (q (w 0x20f40d78835026e 0xbcc52c41ad82ae 0x20d424f81ac8367 0x34c3f341ad835e) (w 0x6b43e18b4d1052 0x169c23585d2835b 0x1286144898e835f 0x1472212c4e90849)))) (q (q (q (w 0xc84277470f88e6 0x6b60d6883e8f87 0x5d423d85eb0055 0x6b40ab8b468057) (w 0xbcc1b941579082 0x5660ac87cc835b 0x1b3237fc37b0dfd 0xdec20746cd86f6)) (q (w 0x148e1bd8522881f 0x562376c37b0dd9 0x12bc1de47cd965e 0x1f9e2aa8a42877b) (w 0x1e2a413c5550e35 0x15cc14c478b895e 0x1dfe2aa877e8533 0x2992414c49b1629))) (q (q (w 0x1184578482b8aca 0x20c62ac8ac6905b 0x28b241ac5731181 0x134454548378ab2) (w 0x20fe20a8ab2907b 0x23fa416c46f1059 0x268a420c55d0ac6 0x13b428848c18a42)) (q (w 0x1ebc4ca87d08a23 0x15545a788c08f5f 0x26cc0d9877c92f3 0x1dec4a587470f0a) (w 0x1b024cac5610be6 0x99c17080b714be 0x26841678209057e 0xaac365869f0c92))))) (q (q (q (q (w 0xafa360c15703ca 0x192436082090482 0x1b060f282ab0d3e 0x2a34139863b0411) (w 0x18ee41b81e50ab2 0x7c52f80b70c7d 0x1d1c4968531059e 0x3c15586970d2a)) (q (w 0x15640de85210586 0x1b024d1c15703ca 0x1b06161800f0032 0x106c53f85fb0e4d) (w 0x1d3c298852f105e 0x268c10582090d82 0x3c354863d0eb6 0x7942ac8acd0586))) (q (q (w 0x6f4155863b0a42 0x18ee0ab88370b1a 0x1c9a3adc6030e4d 0x1d6c20d8a730bfa) (w 0x14c429782430c76 0xb0c00786c10e9e 0x82441b858d159a 0x14840f285590416)) (q (w 0x20be207876c8eb7 0x267e1c3899f08f1 0x1fba4d1c1571605 0x24cc29849ad89da) (w 0x1c5c4c086fb0e96 0x24ce29089b30e26 0x146428d846f0969 0xb8417182ca937f)))) (q (q (q (w 0x26664cc8542945b 0x1502521c26904ce 0x1ce22a0c5210752 0x39c24147399206) (w 0x29662b1885c948b 0x120407383ad132d 0x13fa4cbc1570906 0x246c52fc6ad0e62)) (q (w 0xea42424a65919a 0x271456982ce94db 0x2a2e265847894e7 0x190c4d18ab387f6) (w 0xacc1674ac782ae 0x196406e4acd81ee 0xf5a578c1570c66 0x2c0e1d28481086e))) (q (q (w 0x116a58dc23f0389 0x30c2154b2f8522 0x82c11f80d101a6 0x10ae0ab805f041a) (w 0x1de259ac109026d 0x2d0607885db160a 0x4f25a3cb310905 0x18a45344b4d8952)) (q (w 0x2454314891c969f 0x2d8e314882496b7 0x4400680130eed 0x6c428c47778f6e) (w 0x3dc07f8af08363 0x13ac28d4b6581e2 0x9745954b6d88d6 0x6440b781710506))))))))) (q (q (q (q (q (q (q (q (w 0x12c247416f8326 0x1042474283808e 0xee43c8448f807a 0xd1407e82d09657) (w 0x1be1cc806e96eb 0x2dde07584f70905 0x190c5bcc6f50761 0x4bc0198b7b81a2)) (q (w 0x2dea5bec1570186 0x5ec1688a530072 0x19ac4948b1d16fa 0x2d1c3c187790d96) (w 0x294e0ab80eb0be6 0x55c27a84f912d1 0x11b4231800c96f7 0x2dfe322877a96fb))) (q (q (w 0x50a047c157011d 0x55c512414382ae 0x18ce0ab8632944b 0x18da003c157000d) (w 0x55c321463782ae 0x18e60ab86388c87 0x1aa231fc1570c7d 0x55c35546a982ae)) (q (w 0x1a960ab86a48d57 0x1a8231ec1570c79 0x55c4b446a182ae 0xa2e0ab828a92d3) (w 0x2fa53dc15714f5 0x55c07040bf82ae 0x13660ab84d881c3 0xa82116c1570459)))) (q (q (q (w 0x55c45c42a182ae 0x25660ab89589173 0x70a570c15715c1 0x1a440f6415782ae) (w 0x2540c341c38c7e 0x2e0607d8482812b 0x2e0e47981bd10a1 0x2304297841b0b3d)) (q (w 0x19325c2c1bd0a42 0x190c1fd4b878c66 0x2e2e18883729713 0x260416785d90a85) (w 0x2e363c187790d96 0x2e3e23785a10ba5 0x86a5c8c6290fc2 0x23425c9c21f004a))) (q (q (w 0x67c3f24b9581a6 0x32c3fb4b978336 0x147a5cdc0d31733 0x97c0ba4b9d893e) (w 0x26ec2a64b9f84c2 0x97c12a836e9743 0x13e41d2848084ab 0xeac570840e9747)) (q (w 0x18dc3304ba58752 0x2e9e05b8af08cc3 0x31c5d4c3831711 0xeac1d2847901ae) (w 0xaac07882cc9757 0x13f40758482975b 0x12c40698b26975f 0x2ec620684090806))))) (q (q (q (q (w 0x21cc5d885e111d5 0x2b5a5d8c9ff0bc6 0xa2434f820f00ba 0x17ca5d9c1bd0ac2) (w 0x2ece2b08bb30f06 0x2ecc5dac2a710ad 0x24625d9cbb1122a 0x2ee648e8bb78c52)) (q (w 0x1e405e808b02d9 0x2c0409e81370dba 0x3643ee8801143a 0x236c201823301a6) (w 0x172a03cc3671766 0x2f62c9859508de 0x15ae03c89030ad6 0x15240ee83a30d39))) (q (q (w 0x159c02e85950a96 0xa9c2e5885708ae 0x165414487770ad2 0x164c20684090806) (w 0x15ac46d8bb1122a 0x1e615480791206 0xf0a2b5c5671769 0x2a5449c40418082)) (q (w 0x24645d88b5a8d3b 0x1e603c88eb0bce 0x236c2e583dd0a91 0x164c2ca85530ad6) (w 0x6f429a890287bb 0x7741ed8209036a 0x164c2ca854b0a92 0x15c42f987830d3e)))) (q (q (q (w 0xa24153891510ae 0x2ec448a807907ba 0x240c2b4854a87b7 0x83c10681bd03ba) (w 0x16542f987830d3e 0x2d6e0de820e8dbb 0xaa43bb805d0db9 0xf6c46d82a710ae)) (q (w 0x100c144807907ba 0x2ec448a840d0812 0x152c025854880f3 0x17a45dc404b8b2a) (w 0xf7643983db922a 0xf7236ec21103f5 0xec203ccbb100f2 0x1e0a1eec7030de2))) (q (q (w 0x236a4efc5db13be 0x17bc4758705095e 0x10340e98739036a 0x2ece16084090806) (w 0x2af4087811506b5 0x4cc09e80e31766 0x100c11c8237144e 0xf6a11cc40d0812)) (q (w 0x8540ec4bb38962 0x8e411982c1027a 0xd9c5d980791216 0x1b0c10641d98bda) (w 0x215c0f289a10467 0x154c144804f042e 0x79411982cc842f 0x85c09e42338556)))))) (q (q (q (q (q (w 0x6f43828a0a842f 0x17842ef88eb0e72 0x8e620684090806 0x154c11c8b471229) (w 0x2d1a11cc13701c6 0x8e42fb89150aba 0x13f45da813701c6 0x45448e881f11ee)) (q (w 0x21cc03c890b06a6 0x8ca11cc13703b2 0x17dc48a855d16aa 0x22341538857042e) (w 0xa2409b80e30472 0x21cc03c890b0652 0x17945db41d983b2 0x8ce0f289a0842f))) (q (q (w 0x24642e585130c31 0x24742c985950c52 0x76211cc1d906ce 0x8e448a45138962) (w 0x85c2c442398a26 0x85e2f8891d095e 0xa9c10b84b11229 0x1e611c81d900f2)) (q (w 0x2b5a0ecc1e51385 0x21ca10bc20d00b2 0x17a411cc8eb01a6 0x103403c8b270bce) (w 0x144e5dc84030812 0x2c9c2f185e10471 0x100c204840d00f2 0x4ba03cc513122a)))) (q (q (q (w 0x17945dc42398336 0x144e48185df122a 0x18ea2c4c1e50419 0x8cc15f833f049a) (w 0x260449686bb0556 0x1a5c3a3852f0d2a 0x18ee2ac8521037a 0x1b0e16b8b0705b1)) (q (w 0x18a44e1c5e91231 0xf6e2f183da95af 0x14dc03c82370d85 0x2d5631d8208960f) (w 0x6f4583888d03ca 0x156414483db10e6 0xa9c48e88570a26 0xf6c1f6890a87b7))) (q (q (w 0x8340ee82d687db 0xf6c2b7890a8a27 0x12c09383c2960f 0x10242ca8b070a92) (w 0xfb2025c3db1216 0x1532025c04b095a 0x1eda1f6c1dd0746 0xf5c42b805b054a)) (q (w 0x12c48a856b1552 0xf6c2a4890a960f 0x192c5834bb38b2a 0x164c2f987810dfa) (w 0x245446d856b0b2a 0x2f45d983a30096 0x100c204840d164e 0x84410b8856960f))))) (q (q (q (q (w 0x8462a9828903ba 0x154210bc64316f1 0x17cc3c1869f0422 0x154c2ca83db1216) (w 0x2c9c0258915160e 0x8462018409081a 0x23ac24b8b1d11ed 0x215c39c89b7070e)) (q (w 0x102420182a70ad2 0x236c1ed890b081a 0x24a410883a307be 0x17cc3c086fd0ef2) (w 0x24545838553111a 0x10242068b270096 0x17bc43942118806 0x83c1c381bd11d6))) (q (q (w 0x215c39c805b136e 0xaa415385690eee 0x1e0c34f828911b6 0x242c2f987810dfa) (w 0x2454583855307b6 0x10242068b270096 0x242c1d185710806 0x18d21efcb0707b6)) (q (w 0x141c2a8881f03ba 0x24a4589481f8b2a 0x147407885f30ef2 0x12c48a85530b92) (w 0xa0c36e45c9911a 0x172455e881f0aa2 0x1e0c365823707be 0x242c48e888d0be6)))) (q (q (q (w 0x2c1c2a9859507b6 0x1034593804b122a 0x84610884030812 0xaa42b887af0a25) (w 0x242c03c828910ae 0x844583855307b6 0x154c2f98a57054e 0x12e0258915160e)) (q (w 0x154c2b580bd11b5 0x1dac48a40798be6 0x12c1ed890b00f2 0x1ce402e8b5a80f3) (w 0x154c2b8856911b6 0x84620684090806 0x17410683ed07ad 0x2f422b88db0ad6))) (q (q (w 0x270c43982110b96 0xaa4153877710ae 0x24743b589150c52 0x102420185950512) (w 0xf6c4858593081a 0x1bf43c1869f0096 0x120a025c0790f02 0x11c501407981ee)) (q (w 0x2294316891c808f 0x139c28d40bd8096 0x1de44948b1c8423 0x127425683c2846f) (w 0x1f9c23f82d08507 0x7940de8b5487b7 0xabc51243df8ab2 0x1242cc42af855a))))))) (q (q (q (q (q (q (w 0x100e1c388c087db 0x1212031cb8700c5 0x2d02204c3af01fe 0x1e0c36581e507b6) (w 0x4d21edc7791302 0x1da2206c48301c6 0x22922b5c5b90d56 0x18ac48e45c98c5a)) (q (w 0x2f448a85dd1232 0x24ca025c04b114a 0x16542e640bd8abe 0x23da36ec04b0b26) (w 0xea444687dd15f2 0xf4c418882b0746 0x1edc3a6805d0dfa 0x115c23988c1037a))) (q (q (w 0x160c2e7838710ae 0x12c2c985951416 0x2ec448586dd0aa6 0x23ac2f185f510e6) (w 0x240a2c9c6dd0bc2 0x164e36e85930af2 0xf122cac1bd057d 0xe1c5454045808a)) (q (w 0x6fc1c785308beb 0x79c1d787e68dbb 0x1a940f186388f5f 0x39c07786428f6f) (w 0x1f9e0198b1c8fbb 0xcbe19c832f0d51 0xb0219cc35306e1 0x2b5c48a481f85e6)))) (q (q (q (w 0x22c0ba48578b26 0x9e013847a911b 0x17262c985c91229 0x12c4c780d91001) (w 0x179c475885710e6 0x20062768b508097 0x24542e4804b176d 0x11cc2e7404b8b26)) (q (w 0x12e025891c8b27 0xf5a2e4c5d50a85 0x1b04105485780ba 0x832360c1bd0a42) (w 0xec401988738072 0x190c24286f5114b 0x2e9a46dc053025a 0x24a45a38481006e))) (q (q (w 0x23ae0ac85f30ef2 0x18da47bc43b0909 0x236c377820d03c6 0x30c241843b114a) (w 0x1f340788b1d01a2 0x236e4d184788f9b 0x1f7432183af0909 0xe4425b8478875f)) (q (w 0x11e2481c6eb07f6 0x1db220fc38d083e 0x8ae2c8822b0d46 0x242e37583911565) (w 0x163454082030e35 0x265c1d68a8e922b 0x1c31c822b0e06 0x135a48cc9811252))))) (q (q (q (q (w 0xfa2357c6af0e5a 0xfd426b43e988de 0x24762f488b28e5b 0x190c242805310e5) (w 0x163c11548738fba 0x2adc25b80be8457 0xe1c4d983ab107e 0x1dec3a3894b1056)) (q (w 0x10ec06887810dfa 0xfec2fa83b0817f 0x265e32189338dea 0x2e224dbc38d08f1) (w 0x79441b8acd0b1a 0x20fc55b89969387 0x85c4158387017e 0x1bf43bd87471296))) (q (q (w 0x30c068843b0f02 0xb541448708817f 0x208c5488a6b06a6 0x25f2384c8911152) (w 0xb64449483f8636 0x18a4455497d94b6 0x295441149979152 0x265a501c8911152)) (q (w 0x17a4501862912fa 0x2d1c07580e3123a 0x83c13281ee92fb 0x20fc1604a0b8416) (w 0x7742dc871a94ab 0x1c6e3bc898105ae 0xa242858059041d 0xc6430b836f0a56)))) (q (q (q (w 0x296c38d87ed1122 0xb7c11485e91156 0x11e43b682b505c6 0x12dc25e84f50ec6) (w 0x18dc31f83f516ee 0x107c06680c31232 0xadc29087af0dba 0x252c3c1869f123a)) (q (w 0x24a43bd878d0e8e 0x25f42f987791302 0x142e21d86a685c7 0x121438dc0390415) (w 0x282a3b1c0ef00a6 0x18dc242868d025a 0x1e0c34f8763017e 0x30c06887791252))) (q (q (w 0x33452a89969233 0xb8c48e8919036a 0x135a52bc5f312fa 0x2ac41604a6b8c52) (w 0x6d45528629036a 0x295c2f980cd1232 0xb02171c97d05c6 0x14c406681b50fe2)) (q (w 0x1d1c1bb837b112a 0x1b545bb834886f7 0x9cc31283fb0562 0xebc20f82cf0c6e) (w 0x7943d783db106e 0x252c3c186cb0a42 0x10ec4c0877b0e8e 0x24a40788483163a)))))) (q (q (q (q (q (w 0x30c06885f30ef2 0x2dec36a834887b7 0x294c133841f0d42 0x1764158820d0372) (w 0x14c3b183ab05a2 0xf6c05f81e3165a 0x252c3c1869f0d96 0x2c7421d877b0e8e)) (q (w 0x1de449480f10906 0x1b6416840538be6 0x2fc3e681e30512 0x1ffc41b83870632) (w 0x14c2c68ab71146 0x3c458e8483019a 0x24a44c0837b05c6 0x1de4365869f0e8e))) (q (q (w 0x24742f987830ef6 0x291c4b9816c80a7 0x12c29283190582 0x211c06687e9017f) (w 0x26fa029c053123a 0x18a442e42e389da 0x1cfc0338ae286f7 0x71411282b480cf)) (q (w 0xf6e31488a8856b 0x259220fc5111211 0x52c03346a18992 0x1ea4276847102e2) (w 0x268c209841d014e 0x226404b86a108f2 0x7841d483ad0512 0x74c1058a0b041e)))) (q (q (q (w 0x1a7c52a883f036a 0x1dec4a587830cae 0xde431b868d0ca6 0x17cc3bc89290902) (w 0x19e44f87ef101e 0x714106822303dd 0x265a0e9ca0b1636 0xd2c1b2406780ce)) (q (w 0x7141128223048a 0x107c403434b9636 0x107c3178922883f 0x4b4033862d083f) (w 0x14c06680d10256 0x3ac07780e701e2 0xc6c1b94067968e 0x1a86541880688e3))) (q (q (w 0xdba36cc1b50581 0xc6436c820f0512 0x18a436cc80714b6 0x33409685e90e12) (w 0x3c4075806706ba 0x1e0c34f8b4701c6 0x10dc1fd40678be6 0x1c4d1822b1552)) (q (w 0x39c07883770fba 0x2ec17440e788fe 0xdde31788aa8177 0x252c48184d709f2) (w 0x1cac32180cd0ef6 0x1de4003822b0c66 0x3c407780d10186 0x11dc1ea84b7056e))))) (q (q (q (q (w 0x4b42f987810dfa 0x26c045472b88fe 0x52c0a6873f0476 0x29540b8802904b2) (w 0x1fbc454832302ea 0x26e025887b101e 0x104426884ff0c5a 0x132425b872b07de)) (q (w 0x38c066806709e6 0x30c31b873101d6 0x14c07880ef01a2 0x83c149845a8647) (w 0x13d455488ab0696 0x3ac07389a307ea 0x1a2438686d508fe 0x3c407786370c7e))) (q (q (w 0x13b4454434b856e 0x18a431687ef0136 0x3ac07184f309fe 0x3c407786370e62) (w 0xd2c1f783f10822 0x1de4029832308f2 0x252c3c1869f0dc2 0x17cc3c086fd0ef6)) (q (w 0x30c06880cd00ce 0x1b6204dc12d0256 0x4ae25b83fb09f2 0x71412482450c2d) (w 0x1c243508289041e 0x39c25e84f50bd2 0x38c15b812b08f2 0xd7407580ef01e2)))) (q (q (q (w 0xd742f4870881cf 0x1e0c34f84ff0c52 0x39c1f883ef0be6 0x1cc4344822b0136) (w 0x18dc31f80070c86 0x1a7c3bc8053056e 0x1dec3c6894b0f06 0x19c2f987810dfa)) (q (w 0x38c06180d1019a 0x4b407580ef01e2 0x1d8a04dc053164a 0x1a2c43986431636) (w 0x1c0e2876281cf 0x24a4113822b0d0e 0x4ae2f6889e81df 0x11f423a85f1137d))) (q (q (w 0x13cc2648129044f 0x1a240e9432380ce 0xd2e31b863f0d1a 0x240c02f83a90756) (w 0x4aa350c4ff07e2 0x18b4350412b80a6 0x10ec3bd894b01de 0x1e640738737090a)) (q (w 0x1de449480d10186 0x3be2f987830d3e 0x17a4350c5ed147d 0x83c12482450c2e) (w 0x77c15886a90516 0x103c31f842b0eda 0xf2402f83a90756 0xfe41f884bd1206)))))))) (q (q (q (q (q (q (q (w 0x4ac077862d09fe 0x19c242843b0f1a 0x26c3cc80e70e6e 0x1de449480d10186) (w 0xadc02987830d3e 0x1dec4a5832308f2 0x2c6c10540ef8be6 0x85c34481e50b12)) (q (w 0x15ec1f4412b8c7e 0x22ac066841e8647 0x19c02980ef09fa 0x1fec171890681df) (w 0x1b56268841f8bda 0x17c436a872f14d5 0x13cc094847d08ea 0x121421d84b709fe))) (q (q (w 0x24a43cc80e70e6e 0x17cc3c1869f0ef2 0x34406180cd056e 0x13fc314841e8dab) (w 0x11d42f8839107e2 0x10ec279812908fa 0x39c39b86eb090a 0x1a7c3bc89290f32)) (q (w 0x252c23c82b70f06 0x245a20fc5f30ef6 0x24043ff86290a22 0x2a2288c4f507f6) (w 0x1aa4148820f048e 0xfe425e876d0562 0x77c04b851109fe 0x1a3434481a703a6)))) (q (q (q (w 0x18fc21586530cfa 0xeac097840f0c6e 0x17c1d483830796 0x19ac36a8479083e) (w 0x3343bd894b0cae 0x39c39b84850876 0x24a406880c30f32 0x17cc3c1869f0ef2)) (q (w 0x2402054c35d056e 0x2c6c10640e78bda 0x17b448441a78416 0x3bc05484fd0797) (w 0x14e02980670136 0x19e00d83cd1345 0x26e31485e910b5 0x21e2029c05310ba))) (q (q (w 0x24541fd40a98c52 0x26043bd8747042e 0x21e2077c3790ef2 0x10ae430841f8c5a) (w 0x1dd2288c05301a6 0x9342cf467d8026 0x5c40a68a88849b 0x21dc276832106de)) (q (w 0x12c405885f06a6 0x3c406989b50152 0x14c2888b4701d6 0x2a605488768a23) (w 0x11f423a85f105c6 0x34c4da84f30252 0x1b6659e87a48dab 0x19f600680110cf9))))) (q (q (q (q (w 0x14e02986d50a21 0x13c1f4c57107d1 0x1b5631687ca8a23 0x2182384ca9f10c1) (w 0x11bc1f2472b8c5a 0x12bc09b47638ae2 0x1f823d4c8e10f33 0x1f763e387cd8bd2)) (q (w 0x28fa3f8c06b0e81 0x2d1c07185e90f32 0x257c4dc47998a4a 0x149402987dd0f32) (w 0x1f7618c89708f33 0x18a43f0483f900e 0x1a0434981d290e7 0x2e22349c523081e))) (q (q (w 0x264244ac389074a 0x257c4334915895e 0x25c616d88929233 0x11c643c84711245) (w 0x201c3a8831912e5 0x246a4bec8790096 0x39c43849918c5a 0x265e550887081cf)) (q (w 0x35c26684d31711 0x295600c8aac948f 0x295e00c801d041d 0x296e31685e907b5) (w 0x163e2c8858f0ed9 0x1a940dc83ad081d 0x163c104876d148e 0xcc416282c90c0a)))) (q (q (q (w 0x59c0b283650656 0x18e432184d5099a 0xdc05b80d70c7e 0x296c48e88aa82cf) (w 0x18163468a0a858b 0x18a440285ed0fb9 0x247616285e90992 0x4dc1d284af11bd)) (q (w 0x17a43f08917148e 0x120401b891d09aa 0x1de407180b71252 0x14c0ac85f3168e) (w 0x17fc2db8626923b 0xe0c1fd4a5b87ea 0xf6e31683da94d7 0x1a82146c28d0d49))) (q (q (w 0x38c09b84af0c52 0x2d1c439894b08f2 0x296a350c5f30ef6 0x69c44a81df0592) (w 0x1a7c1c383830752 0x190c3b487930f06 0x120401b863f0d12 0x2d1c2f987791252)) (q (w 0x2a0e314891694b7 0x247402985e90d41 0x1b5602986d48d43 0x83a395c6a10e55) (w 0x18b4451491d8486 0x25944d2854e9517 0x2654450889f0ad2 0xe8c4af88990752)))))) (q (q (q (q (q (w 0x120423b804b09da 0x21ec2f987791252 0x26aa4d2c0d90fde 0x11e4276895f0bca) (w 0x1dec4a587ef134a 0x269631680d90be6 0x22545d285ff0ed9 0x2a3e06483870706)) (q (w 0x6f42998417041d 0x135c25c876d174a 0x2a3c23c83d9082a 0x4dc0998953009e) (w 0x2b843b0872f01b2 0x14c0ac82ab0c5a 0x252c3c1869f01c6 0x1e0437e877b0e8e))) (q (q (w 0x2d1c4948481006e 0x1cac2f987791516 0x1b5439589a5082f 0xe1c1a546d58c0e) (w 0x128452b472b803e 0x11e452388eb0fd6 0x219c1d283a90e56 0x4dc09984af009e)) (q (w 0x1e0c34f80e302b2 0x120401b877b1296 0x1f1c2f987791252 0x12865a380b710e2) (w 0x189c0f2843d0b6d 0xcfc15886010596 0x137433e49a58452 0x1e642578a090166)))) (q (q (q (w 0x202c30385251372 0x14c3e384a115fe 0x12c2f987791252 0x11bc2bd83e48cfb) (w 0xf3452d4799895e 0x17cc3bc89290902 0x1034027812a94b7 0x219c1c884af07de)) (q (w 0x190c375867d14b6 0x1e0c34f8159003e 0x1de44948481006e 0x2d1c05b88710be6) (w 0x1a8436a87c70942 0xe9448c440d80a6 0xdc0ac8ba7148e 0x17cc3bc89290902))) (q (q (w 0x2d1c05b88710f8e 0x2e7c1a7467d8992 0xa24400832106de 0x19f406b8a570fd6) (w 0x202c20684790992 0x1a8402984a115fe 0x1dec4a587830d3e 0x1b542f987791252)) (q (w 0x17943eb440d8096 0x1f642888a0a8cfb 0x6f44d9877f0fa2 0x6f4299838108ee) (w 0x13b419089650fae 0x32406d86370d1a 0x1efc400859702b2 0xd3c1b6451181b2))))) (q (q (q (q (w 0x2e7c2888aff0f82 0x1efc400832109da 0x1e0c34f805301b2 0xe8c3bd87471296) (w 0x1de44948481006e 0x14460258b470be6 0x282c1078a7f0efd 0x1a7c1c68133009e)) (q (w 0x1dfe3b085f30f06 0x11e43be81b30f09 0x252c0de877f0367 0x181c2f9877b0e8e) (w 0x12c4e788868eff 0x1a343bf85e5110f 0x2b8406480db0c6e 0x1de44948481006e))) (q (q (w 0x1dfe5a380e30be6 0xf3448cc3a91415 0x1dfe0ac877e92cb 0x83c52dc0ab00c5) (w 0x564120824b14ff 0xcfc30086268497 0x10f421f824b0616 0x18e43688b39042e)) (q (w 0xe1c4ca443d82b2 0x6f43ad82bf087a 0xafa4cac2ab0c0e 0x1a9404b81b70496) (w 0x85c1198343067e 0x2a3c1c883ef0826 0x18e432a8ae10dd6 0x163c0ac80c901b6)))) (q (q (q (w 0x6dc4984a8b8556 0xd3c5654aa58556 0x1742f2881b0f6a 0x83c10481e5087a) (w 0xbcc185823d0482 0x26544d28aa5057e 0x2bfc15581a50b1e 0x1da433f86d10efe)) (q (w 0x32457086390dea 0x56428880d901b6 0x192434f86cb00a6 0x1e4c4c087830cae) (w 0x1de44948481006e 0xd743038b470be6 0x1036025840d0daa 0x21da288c1bd1549))) (q (q (w 0x103435086d58c52 0x10542ff87028d43 0x2e9423c83d90eda 0x13c46f83a5151e) (w 0x1f8409b8133095e 0x56406d80c90c72 0x38c0de82bb0c52 0x2a0c3c086fd1296)) (q (w 0x1de44948481006e 0x1dfe5a385f30ef6 0x12bc027891911bd 0x1ed63f081370266) (w 0x18dc346877f0c52 0x38c0ac80db0192 0x120401b87830d3e 0x17cc3bc8b471252))))))) (q (q (q (q (q (q (w 0x1dfc20b87e08eff 0x105e02986a1081a 0x2143a080990099 0x13240b881750296) (w 0xf3402e84790f76 0x13c0ee81e5087a 0xc2c120820f0412 0x201420b835d034a)) (q (w 0xafc17986291046 0x19fc36889a50a22 0x2b8431c86f50ed2 0xaac07b80d901b6) (w 0x1a84541877f15fe 0x12041d18037081a 0x195c4a589290f26 0x38c365869f0c92))) (q (q (w 0x2d1c3c1877b0ef2 0x13602981590be6 0x248c042c5e51211 0xea435a86fe8133) (w 0x18bc04c440d874a 0x1e1221ec1bd082f 0x105c5518533049a 0x17cc3bd8747087a)) (q (w 0x56401b8ae10ec2 0x1bfa126c62f08ee 0x1824485876d075a 0x1ea43f1443d89a2) (w 0x10f621e86308d43 0x1dfe26884cb0e05 0x18e41d287a98c62 0x32406d8ae10f3e)))) (q (q (q (w 0xa36148828c9217 0x246c0ac890b0d41 0x93601b80e3049a 0xd94077817f097d) (w 0x18c0f7819d075a 0x167c10782090446 0xab415c852f0516 0x1a7c37085d70bb2)) (q (w 0x1d8431f86610f06 0x56401b86370d1a 0x1dec3a381bd1502 0x2ce413680aa81df) (w 0x2e1404186a500c6 0xbf417a820f0412 0x3bc15f836106c6 0x6f41c3838d1502))) (q (q (w 0x1a7c06c862f082e 0x1d1c3c186570c92 0x194457087610dea 0x36c06480370c72) (w 0x1204126847902b2 0x252c5a387791252 0x18c2077c5f30ef6 0xe0c381876d0bf6)) (q (w 0x5fe15d83a5174a 0x1f42136c1330fad 0xe8c19142ad8266 0xe043bc89290902) (w 0x13c3bd894b08f2 0x834027826d055a 0x1a94512854304d2 0x18c430b85fd0baa))))) (q (q (q (q (w 0x1e343c1869f01c6 0x106c48d86391302 0x11e44d183ef042e 0x2d1c01b877b1296) (w 0x1de4494848102b2 0xaf40bf82698be6 0x36c0648639036e 0x56401b8ae10f3e)) (q (w 0x24a4240824d08f2 0x1dec4a58b470ef2 0x9b6077891b0be6 0x246c13482f91449) (w 0x11e44d183ef042e 0x2d1c01b877b1296 0x1de4494848102b2 0x93a156c6310be6))) (q (q (w 0x106c10482ad060a 0x1a344b289a3083a 0xdc3c1869f0c6e 0x2d1c3bc89290902) (w 0x1dec4a5847902b2 0x18a127c6310be6 0xab417c820b051a 0x259448d863904d2)) (q (w 0x11e40ac86370d1a 0x2d1c01b877b1296 0x1a7c3bc89290902 0x93c31885f30f06) (w 0xd1c0d5809484d3 0x8941118291028e 0x198433c824f04d2 0x19fc33686550dae)))) (q (q (q (w 0x268c1f883ef0c72 0x1a7c31b868d12ca 0x24a424080370f06 0x252c23c8b470ef2) (w 0x9b40ac85f30ef6 0x36c01b8ae10f3e 0x120412681590192 0x17cc5a387791252)) (q (w 0x1a8204ac0d901de 0x93423c8095070e 0x1204071877b1296 0x2d1c2f987791252) (w 0x82a04ac04d00a6 0x1a94146826500c6 0x21e2077c1590c72 0x2540d5c04d058a))) (q (q (w 0xcdc352424d86ba 0x10fc0c3424f865a 0x5860b28161148e 0x185c2fd8bab0d41) (w 0x564321879f0c62 0xea41e6872a830f 0xd1c0b0818684cb 0x89411182450492)) (q (w 0x1b5c344822b038a 0x198431c863f000e 0x38c0ac801d174e 0x252c3c18679016e) (w 0x120401b877b0f1a 0x2d1c2f987791252 0x22ac264897c82c3 0x1ed42f484a084d3)))))) (q (q (q (w 0x35c26a86370d1a 0x38c0ac88ab04d2 0xdc3c1869f016e 0x17cc3bc89290902) (w 0x18c2134c161168e 0xa46321826d8f3e 0x252c1348479003e 0x12040ac80370ef6)) (q (w 0x2dc2f987791252 0xbec35242ad968e 0x2ac0be81690612 0x82403181e10332) (w 0x5f60ac8639041e 0xae62fe82fb0c2d 0x18e43528309030d 0x3ba0c3c2b902b2))) (q (q (w 0x5f415c81870446 0x106c20e8217055a 0x268c11583ef0826 0x9945d38661000e) (w 0x5841348479003e 0x1a7c05b80e302b2 0x252c3c186570ce6 0x120401b877b0f1a)) (w 0x2d1c2f987791252 0x2c3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(7,1491011),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,66498889919007499012456581),(19,990910679572619397),(21,8117540287063126409373),(32,963883583378350217),(33,113260906021007),(34,1035941177416278159),(35,118758464233607),(36,122060287959175),(37,235),(38,415986241059241028724246356009),(41,6198651001501764984857),(49,178283313818643190094904737796),(51,247610980067397176060280905734),(55,65289853509024612403519621),(60,1540282755446136851),(66,16979574884),(68,66498963782545537540178053),(70,62871669684270893469147278),(71,389300641935207681905832873525591345864708),(72,14093884489946221756467),(74,3407744426338527382975780191903785),(76,8456732772),(77,815243900054609960),(78,932341890560434316),(79,131407076245678),(84,138550545686580),(87,7674534665130284777605),(89,118761148981407),(93,562193327914918579519153949902667639914519),(94,255046176864326375480163336233),(95,869294245160394853),(112,25389877416327517323706372),(115,7181467700),(119,27038962371686654977368224277283319955580394717188),(143,963857191877664901),(144,963870386419859607),(146,1053948427489345695),(147,16712007895),(149,221502997016559089918075834167429225614762821153767428),(156,972888031773270166),(159,1544803397369626653),(160,1135024764445753439),(161,2150128559605231334346751075393563),(168,990910679573143685),(170,14765719757),(171,28317776298909169624835092882556359134184931999748),(172,548888),(173,10330505461644010897425),(176,1405111661455011411056362697741592722128838680),(179,20741505949514908207384476679724207273404467516972327093116951),(181,14295441558),(183,70730351792703873494499478),(191,2531978990967864896421979077711193745366856707578123427877),(198,12953452607),(199,574473094970082798742581878982),(211,6004316231099598000573751083728900),(213,3894638628328163998666301907566633),(214,12953452605),(215,139103791849648),(216,14765719759),(217,69293230659983334979308758093034594345),(225,252559716987521837668862312452),(226,10773348927599370608644),(228,8560081978854747472005),(233,3300910509964962717898521519793856967237222404),(236,93695551328666361425813529),(246,10847144907794660253702),(247,10847144912193109417990),(252,127005875159175),(264,122060086575261),(267,252563344724350999821138575364),(275,8191345244216067022933),(278,311992928795602618697247981598),(281,11437445230550093045801),(283,1697904892972556313),(284,10330316306611169271816),(293,1814678264449886429630551740868213905272207024698354089988),(294,3407744426338527382975780930109481),(295,14610298723676822274079),(298,130305081458861),(306,27038940047804415795905038687561446654941755228166),(310,224308828799040),(312,1396146124410445839),(315,130870278536229392593764366),(319,999899734335545494),(321,1121515618052923526),(325,14905446628855839596585),(326,14610298719827592028177),(328,38085738407663859958595588),(332,127005338443912),(333,1053948428160475281),(336,3456759802610970293228846808983953707041439748),(343,2150190453584401461496005454520324),(346,8194816467083355486296141260275716),(348,14020088505352482938909),(369,76473708675602634486554776),(372,124826092160020613624643610),(374,8560081976655523029127),(376,855787295844065437),(392,1053948428361777309),(394,1139539361270186141),(407,14905541226988472623148),(409,11437373174605322534943),(412,106115154444447),(421,3300651863796856685990537217635618789364121604),(423,1053948428495978655),(426,13208364209916567396422),(442,70125667467947571225632921),(443,105561573007481),(445,92367366332456),(446,108311694327940),(447,109411205955716),(450,107599010100150317097787465),(456,11953940561512800755716),(458,70125667467949770584162437),(462,954875284611965060),(463,1026932878649892996),(464,1026937276964839556),(471,1012738319093439244299231444996),(472,12027736546106405347334),(473,15053002578593220976646),(477,70730204196258027646017668),(478,127007083143303),(481,963883583378350214),(482,1035941177416278150),(483,1035950524204638342),(485,12147736676),(488,7969961814377993781383),(493,138551351042169),(494,2150187984958800258232302042628102),(495,38387195256937462955900969),(500,1040442028130336904),(502,8486502191785355886792),(509,15053020595190753755202),(511,112709740839044),(513,881444743842984925567394422825),(514,113809252466820),(516,1540287703248461831),(517,120406322233476),(518,2150183035919168982243682177048642),(519,224307217989731),(527,98964167204916),(530,139102718107836),(532,1071984268623323333),(533,105565196853300),(540,13208337187768711651407),(542,169918836480278993990017361909290027396099761040294284592851337220),(558,1053962173599522951),(562,8560329690579020873862),(563,1860038328989442073),(568,869291493562482740),(581,122608969900183),(583,999917878961578119),(586,122060219670551),(610,206716306792489),(620,37480722140567033904218156),(624,1139531116677685405),(631,139101979771037),(645,117571947095157761389420610),(648,3456788386828252150479121295447848218536230916),(649,89467521238446478192877576),(650,9150634525732254580777),(657,213861857525859),(672,108202919607636520111628361),(693,38085258972469627871150124),(694,1040457421293019305),(698,110512261243030),(707,136903694819497),(708,89464348038150891925479432),(711,27716837426),(713,130857722839185),(714,11363649245956354228265),(716,69521425955105635424600198),(718,1639370194458083372),(719,1639378441399271468),(726,1135037413527748780),(730,1648386740300070990),(731,1648378493358686254),(732,1648386740299874350),(735,118211393167510),(740,13208422760010325221414),(749,206716307021865),(762,12544348975607361216585),(770,7951437456570546440298380358909958),(793,1751936540138848260),(794,11437553313091718209561),(795,1769950938648330244),(796,1787965337157812228),(797,89767428043307229095829545),(798,1751958533056086060),(799,1823994134176776196),(800,3318039),(801,1842008532686258180),(802,229254349103172),(803,3514711),(804,3547445),(805,130857723297873),(811,3547409),(813,3252501),(815,3318037),(816,163424406791147737239764647940),(818,16979525716),(821,3547417),(824,3350811),(825,3547421),(826,16783410208714565355257269412828520470),(827,3514655),(828,3547423),(830,139098422280216),(833,3219749),(834,3252517),(835,3285285),(837,3350821),(839,3252519),(841,402911604467389742150217262020350516969476),(844,10957658747848140128288),(845,3481897),(846,36573843357957120254713887),(847,3547433),(848,82471828389912),(849,14757656497436332810258),(850,1783483730447679532),(851,14352044320389790793794),(852,1819512527466643500),(853,1842030525603495980),(854,14499618272979467206722),(855,307041169708493860410606764060),(858,14942340130748496445506),(859,124826092304153396034117661),(861,3416373),(864,589428548463732511108972005697780283940902),(865,1035932380182200488),(869,3547447),(870,218259904036963),(873,3350845),(874,1135006070667681844),(876,999920075635326992),(877,3350847),(878,107598235323386772274356229),(879,38386863152501987872251935),(880,3547457),(881,3187015),(883,2150183033198643116711202311913476),(884,3318085),(886,216060880781411),(888,3252551),(889,3285319),(893,3481929),(894,3514697),(895,222108194734179),(896,3318097),(897,14610298737421724516418),(898,31133566489239492302766102),(899,229256362475570),(900,105561438289972),(903,14899937425),(906,3210048751039303434262),(908,3514709),(909,89464347894028006462652423),(911,963870386419851397),(913,89464348029142593159110694),(915,237502699683890),(916,15053110685878018850874),(918,12839492372788234780700),(922,756685010740740136),(924,1026940575633997924),(925,900800198816596040),(926,954843394345042004),(927,864771401797632064),(928,1134987379439861884),(929,80273342496894),(931,3416421),(932,2535603289261842429467073706270749),(933,3481957),(936,990898033041580186),(938,3481959),(939,1878068121399910453),(941,7261835529744121302002566739337252),(945,1040450274668888260),(947,963850593599782998),(949,16711999641),(950,227057339220018),(951,819735405523927094),(952,1035908187637710950),(953,684627416702812184),(954,810728206269186100),(955,981897982155816976),(958,107598382910851808959569961),(959,119688268305299409180672066),(962,126034354072493372836585513),(963,1026930674324283433),(964,1117012568181407864),(965,125907571515525),(966,3416445),(967,887309742174822532),(968,120411020517574),(969,3383679),(970,9150409303414520447096),(972,1031434828875595929),(980,8032784979081307106420179289522240),(981,139101174407337),(982,574474001590606476477851811974),(983,108203325431501441642864647),(987,17613609726801645310645872814238875652),(993,139101979811997),(998,99516003876888),(999,1544768760739938326),(1006,8412706195644597207197),(1011,12617964789823162097671),(1016,76169742915970285777748092),(1017,11437553330685045284895),(1024,139104060186781),(1032,1044961020786090148),(1033,711649014467035166),(1039,12148047933),(1043,13208413752811003355174),(1044,120960709157065),(1045,99135643833552435346219033),(1046,1053962173599252617),(1047,15238848140609112014898),(1048,31133566403654604560826376),(1049,16711868585),(1050,76473266007797407371567261),(1051,13208364209366676987945),(1052,1878070870179274802),(1053,14765695177),(1054,1878069770868924493),(1055,68916889154720540321103900),(1056,1035953266741813289),(1060,14764728401),(1061,8486403092793753395252),(1067,99135754491495030974652433),(1074,122407650373614628820762655),(1081,1134990677504892952),(1086,810740302977540228),(1087,1026930674659663941),(1091,1139536063003131958),(1094,66498447197157976588812420),(1098,144294679154210597108698960016868626284550),(1099,1026930674659958889),(1106,6612798422729536300421297610293289),(1110,981901280825409620),(1111,8412670170691841892436),(1113,16912425025),(1114,1878068121399894053),(1115,122060556402895),(1116,421967749342159461738282148311800177803268),(1117,8412616116501197168692),(1118,1053948428160475305),(1119,9298185943824139755625),(1120,107598235332395619655786537),(1121,6752319063033396625460),(1123,1116972980930379896),(1125,1053948428294742161),(1127,106115154444463),(1133,56494218289625949471860370900558856196),(1141,299612925046751734498288926724),(1147,1540283305202147350),(1153,555397317154975466006884425784626829082628),(1162,110511187476625),(1166,89464532510089730620424200),(1170,1540287703718486089),(1171,28412966809682178847457288),(1172,3383639),(1173,12654934849062871531528),(1174,3383607),(1175,38385424085766964454301704),(1176,28318010464902690997973752619012672195767316824068),(1177,4549814825290597219311190835733957231352758278),(1178,1004414879169675294),(1179,1396149973036736534),(1180,11437373172956055117855),(1181,3394592769463879655455),(1182,131407076188334),(1183,1067452076055625780),(1184,12147720312),(1185,119307280253000),(1186,119305065267224),(1187,2810197),(1188,2941271),(1189,3416405),(1190,10404369007379187195922),(1191,1040450275608436886),(1192,118761685508249),(1193,977386682523910208),(1194,119307280302152),(1195,16711876809),(1196,2576128490155799620174094440783916),(1197,12953551017),(1198,76171108339870595208839340),(1199,14765596825),(1200,136901278269492),(1201,16711122996),(1203,16979230772),(1204,262470492037476332793191841836),(1205,16979525684),(1206,136902620020788),(1207,106115624304809),(1208,91269532467254),(1209,1053948428294725787),(1210,12581165904211053658180),(1211,139102919516314),(1212,4464575992129231691817),(1213,22885113960),(1215,972895730300870806),(1216,3383655),(1217,2941285),(1218,860291444891771038),(1219,136897519493157),(1220,127005875314838),(1221,12953567401),(1222,689133764974985270),(1223,139101174366365),(1224,8121049153),(1225,106115489980583),(1227,8322375732),(1228,886458763938104537795170590758),(1229,1387141674270367780),(1230,9297978755151536250903),(1231,31435797966661148203360264),(1232,1396149973036736550),(1233,247610980104290664207699984388),(1235,107598124629397786098835497),(1236,128655813959837),(1237,8412616123095850721344),(1238,1139532214645030940),(1239,76171108339870595209101516),(1240,1053948427489239197),(1241,1531279404817883209),(1242,98966516178969),(1243,1531279404817883213),(1244,8412616116498780954676),(1245,8634116660276118233255),(1246,1053948428361834670),(1247,9150584980637855940760),(1248,1481701871268839432),(1249,32704555890997843541900107150508521062232009785348),(1250,13208332683068834390054),(1251,11437274089914821238809),(1252,6715326459403781218327),(1253,1396146124611698710),(1254,89464237222577360865640456),(1255,139103925969079),(1256,2941225),(1257,136904768675993),(1258,99137562587683271528226884),(1259,118760746066073),(1260,15200585535083281694788),(1261,16712007833),(1262,120960776314949),(1263,36573843420999817516859428),(1264,2924887),(1265,104465886863513),(1266,130857454641328),(1267,1026918033095172228),(1268,7748766872050519959116362566647870),(1269,819740899793092633),(1270,12953567407),(1271,972895730301067411),(1272,869298644079460476),(1273,136899667066905),(1274,128655814000823),(1275,12953493677),(1276,13356163207),(1277,1044953874296242312),(1278,2040009),(1279,16711999704),(1280,8486475169635688054937),(1281,9297834621267735920670),(1282,1053948427959140509),(1283,128655813959861),(1284,139102718107849),(1285,6004321182859828938078344638955526),(1286,1121524412534521910),(1287,128655814000799),(1288,14899937487),(1289,118761685909663),(1290,14497276111),(1291,118761216123037),(1292,122060489293981),(1293,120411020517533),(1294,118760745934981),(1295,12281241623),(1296,107599010100150316762169380),(1297,106114684674215),(1298,2150190453584585897409895756611588),(1299,103366240837765),(1300,990895284665180317),(1301,1135023662853726292),(1302,1396149423549374502),(1303,127558852092039),(1304,58337607609947170532606110),(1305,130857454608560),(1306,130857253281968),(1307,129756332302511),(1308,127008962560166),(1309,99135754491495030840434705),(1310,100063947726902),(1311,9298185943824139460677),(1312,106115154436246),(1313,886458763716739078921877053478),(1314,1540282755445891091),(1315,262471398990104467994314948614),(1316,977380085454143540),(1317,1139539361538744494),(1318,1135011022027219100),(1319,118759538024601),(1320,1396149973036482579),(1321,164713947622700627054478782081040935804953),(1322,1333122667058085893),(1323,1333122667527872517),(1324,756674014751826021),(1325,24846419962445579612218703010324568835690304946180),(1326,15237560103968791109682),(1327,311992929939422357805041467422),(1328,108202698242201285109932073),(1329,981897982156210240),(1330,4649007398022665568286),(1331,11437229051169969717255),(1332,119860593524862),(1333,1010191111911886874112713859138),(1334,1540287703248609302),(1335,11437260579116744433689),(1336,186923151433795),(1337,255046176679795867854066466838),(1338,37480722203630075017445425),(1339,12544812900797154820181),(1340,8633945524590058242207),(1341,32038895664264827462058000),(1342,13134568226422339739653),(1343,14865844342373469631540286006991325500602639777405200077209604),(1344,1603340298196131876),(1345,138546988916843),(1346,1396146124343336982),(1347,11437229051170506792998),(1348,128655813984433),(1349,11402729789550080222226711582726339132826497685977203781028743831500292102),(1350,13208337187768912715823),(1351,4605276764553005239724090423375845792588120070),(1352,869298644079050780),(1353,12147736700),(1354,20871848040),(1355,18858582120),(1356,4464580457792821968904),(1357,96114251792847536963043358),(1358,13134568226422474448964),(1359,105565263986752),(1360,12147720299),(1361,13134550210374026240036),(1363,7121267453655523967006),(1365,107599010100150315084259364),(1367,1026906483659022361),(1370,106114751381520),(1371,1603340298196131908),(1372,11437229051169768464409),(1373,127558852468911),(1375,869298094457880751),(1376,972895730502393991),(1377,10367538587771379154952),(1378,126035128849273411609174061),(1379,3791296842547965798876687812898302277837701124),(1380,89464348038150891455676424),(1381,106115624304785),(1382,1396163716931960851),(1383,70126220906306276918108296),(1384,9150566960191495544952),(1385,2941239),(1386,15385071003414905503812),(1388,8560262142083443769477),(1389,122060287893649),(1390,767589927709886204974876516390),(1391,7895918079571503816727),(1392,1842018981268332550),(1394,1044941228167471268),(1395,9150566960191495512184),(1396,118761685704857),(1397,1035941177416278153),(1398,8486475169636828758153),(1399,14429708441),(1400,19949194611139032089935876),(1401,1044961021591658672),(1402,999917878961954969),(1403,139102986404013),(1405,1035950523265114246),(1406,16711983320),(1407,1540282755446136863),(1408,14496768135),(1409,103375259109585343207776264),(1410,227055460081686),(1412,37480722203628425615786021),(1413,272378244514564324466885181462),(1414,12654934865557425012774),(1415,227054990180374),(1416,129757942980784),(1418,990910679707410633),(1419,14899937481),(1420,14899929289),(1421,10773348927599706152964),(1422,1540278906014588953),(1423,3088695),(1424,1071984270166843593),(1425,118758598451333),(1427,981897982155882520),(1428,16711876777),(1429,1040451924943102153),(1430,1697904891965882375),(1431,101552757571491347288137769),(1432,23019331688),(1433,136904097628313),(1434,118761685459091),(1435,11437553313092724842521),(1436,12027736547755672788998),(1437,11437553318590417354774),(1438,14899970193),(1439,170980367065110),(1441,1860056473481789490),(1442,3468379733113528819743),(1443,544992735825420310),(1444,118761685901462),(1445,16711360662),(1446,14295441544),(1447,981897982155661433),(1449,139101174309021),(1451,107598235323386772274618404),(1452,11437260579116945760281),(1453,89464348029142593159110664),(1454,15975272215088604815391),(1455,13490266265),(1456,4464580470438883541014),(1457,86869808193566),(1458,26296571794562482897608708),(1459,8560104498502420471974),(1460,70126220897290830721892486),(1461,100616656593031),(1462,14899847325),(1463,16712007893),(1464,118761551691933),(1465,14295834781),(1466,11437553330685045162015),(1467,1540281106178498585),(1469,2576128491667288936085707345477676),(1470,1053962173599064197),(1471,207264116547652),(1472,1540282755445940231),(1473,8412679160296561352741),(1476,262470492037476332790507159556),(1477,1053948427489362077),(1478,113945317250806005604073494),(1479,1139538264443134128),(1480,574473396647973219810510053400),(1481,1044931881915957381),(1482,954873076997595161),(1483,711654505246302225),(1484,954848888547090457),(1485,116558701961241),(1486,120960709165209),(1487,130306893258909),(1488,589330189420618157237992784041),(1489,1540300897388191817),(1490,247617931981227831982626979893),(1491,19949194611139032425480196),(1492,17614096571487847391846150224063021060),(1493,56494339984085082945044353139148865565),(1494,11437373172956055117849),(1495,1540300897387798553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9c32184d504d9 0x120401b80b702b2 0x17cc5a387791252 0x82c0ee897082fb) (w 0x38c0be8019003a 0x17cc3c1869f168e 0x22844a9876282fb 0x1a820c3c7cb1132)) (q (w 0x252c0b0817d1366 0x17cc5a3877b01c6 0x93404a804d00a6 0x5861f7872c812b) (w 0x1164053c0a70529 0x8ae52d820c82fb 0x56451280ef0411 0x8ae0ac822a849b))) (q (q (w 0x9a64d0820307b1 0x1ca426b832b082a 0x6f45d2876d0972 0x9b623b872f0556) (w 0xab610481df0d49 0xafc1b082fd05ea 0x9c413b42c58556 0x55c145833103be)) (q (w 0x1db41c188950c06 0x16d41368ba508f2 0x252c36583a50752 0x163c3c086fd0ef6) (w 0x190c3b4863f0ef2 0xaac2f9878301b2 0x22e2136c1b7037a 0x58446d427183ca)))) (q (q (q (w 0x9c410b82fb87de 0xb140de81b704da 0x1a7c365862f01b2 0x1dec4a587830c92) (w 0x17cc3bc82ab0b1e 0x9b6321872f0c72 0x12e4162c2e50e51 0x14c0ac87a88647)) (q (w 0x17cc3bc82ab0b1e 0x1a92196c3a50f3e 0x1db40ef824105ca 0x1bfc105820f057e) (w 0x11e44d983cd02fe 0x192434f83a9065a 0x163c3bd894b0f06 0x18e42f987790556))) (q (q (w 0x9b4321879f0c7e 0x10f20bfc05302b2 0x18fc3bc82ab0b1e 0x5fc13686430f3e) (w 0x5642f9877b1296 0xa42196c1bd00a6 0x9cc0ab433182b2 0x185c2ea85fd0a86)) (q (w 0x85c0f282330662 0x11e44d183ef0836 0x6f40db82bd065a 0x163c4c0878d0d96) (w 0x5fc13687790556 0x17cc3c1877b1296 0x14c0ac80f701fe 0x1db412686fe865b))))) (q (q (q (q (w 0xa4430582f9060a 0x56431f82ab0b1e 0xbe407782ac849b 0x2ce421f824b0c62) (w 0xafc126875b042e 0x5fc06c81a5065a 0x1bd43cf867f04da 0x14c0ac86430c72)) (q (w 0x1a7c07f80fd01ee 0x26043c186570c92 0x17cc3bc82ab0b1e 0xbd414582ac82ff) (w 0x93615582bf05fa 0x9a2136c2031341 0x135c394841505ce 0x36439784770972))) (q (q (w 0x2684133820c84d3 0xfec301815703be 0x9a423c83cd0706 0x9a61d282ab036e) (w 0x11e412083cd041d 0xafc17283230616 0x9a606c82ab04d2 0x1dfc2fd8a6b08f1)) (q (w 0x163c5d2876d04d2 0x9a61d286d10556 0xa46321872f05f5 0x3ba0bec08302f9) (w 0x29fa120c241145a 0x81405342ad82b2 0x99c35240a7855a 0x5fe06d817e85f7)))) (q (q (q (w 0x1340bf835d0355 0x17cc3bc89290902 0x18c40d5c095168e 0x3fc02686430f3e) (w 0x56404a8b4701ee 0x17ec5d5432380a6 0x69c163858f0eda 0xc8c26a8479079a)) (q (w 0x252c3c1869f0dfe 0x1340bf88eb0ef6 0x56407b863f0d12 0xea45a380ff00a6) (w 0x17cc3bc89290902 0x2adc523432d812a 0xe9419683871366 0x252c07f80f702b2))) (q (q (w 0x14c475877b0e8e 0x1de4494848102fe 0x2540268b470be6 0x11e40b38630865b) (w 0x79410b83ef1346 0x190c3cf81c50412 0x3fc07b863f0d12 0x18c0d181688663)) (q (w 0xfbc1f8812b0292 0x1de40b384791346 0x19cc34f86e101fa 0x17cc3bd894b0f06) (w 0x3fc07b86390cda 0x914123863102b2 0x3dc07f86430f3e 0x12044758331044a)))))) (q (q (q (q (q (w 0x1a7c3bd894b1252 0x17cc3bc87830dc2 0x1db20a4c159168e 0x85c37f83f50e52) (w 0x52410481e5058e 0x1a7c3708331044a 0x12043bd894b0f06 0x23ac2f987791252)) (q (w 0x56407b863f0c86 0x22aa0a4cb4701fe 0x59e14481ab08e2 0x24a4240817f0292) (w 0x14c02685f30ef2 0x5261968095168e 0x88c30b85b90b91 0xa3410481c5048a))) (q (q (w 0x4ac15c81e500c6 0xfbc1f9841b042e 0x52426a84791346 0x1e344a587830d3e) (w 0x5fc47589810ef6 0x17cc3bc89290902 0x190c3b48639009a 0x56407b863f0d12)) (q (w 0x2545a380ff00a6 0x16e441b412b865a 0x5263218769042e 0x17ec29586b70c2d) (w 0x85c0f289c313be 0x68e49484811302 0x14ac0ef82b90d49 0x6ae107820d0372)))) (q (q (q (w 0x4cc3e883e90fb1 0xfdc1d681ab009e 0x1a7c36580e30346 0x12041d1878d0f06) (w 0x3dc31c87791252 0x20f40ac8b4701fe 0x23ac26a84790702 0x68e2f9877b1296)) (q (w 0x52610b8a8d0291 0x20414a894d02d1 0x17f452e40818352 0x20414682b10572) (w 0xeb40c3837305e6 0x2b140a483f507ee 0x11e41c081a30512 0xc8c31784d5107a))) (q (q (w 0x19cc07e832d0256 0x1dec3c6894b0f06 0x5fc47583a31302 0x17cc3bc89290902) (w 0x19fc3368651009a 0x3fc07b86390d66 0x14c0ac8095168e 0x1a7c0b38a568103)) (q (w 0x12040bf80810f06 0x1345a387791252 0x1aaa095c0950be6 0x1db438685fd165e) (w 0x132c36683fb0d5a 0xf6420a812b0efe 0x1bf40298159074a 0x7c23c8a570f02))))) (q (q (q (q (w 0x7940ef877b1296 0x6410582c70b1e 0x20400e87830d3e 0x1de45a389290902) (w 0x14c35080950be6 0x4ae0268b4701c6 0xba422d82930619 0x1d7c25d86d30e02)) (q (w 0x167c26c8a750ec2 0x19c405d41498486 0x17d4499861512d2 0x11e41d283d90292) (w 0x2a8c2ea86a10486 0x163c09586dd14fa 0x77c16481e5058e 0x295c06b820b08f2))) (q (q (w 0x20400c801f003a 0x24a437e848102fe 0x3fc34f894b0e8e 0x1de43c080e301fa) (w 0x17cc5a387830ef6 0x1340298159012a 0x206443889e809b 0x17a443c40958bca)) (q (w 0x201c4d488928177 0x526455812b8096 0x215a0b3ca9310f1 0x146c3dd88df08ae) (w 0x22520b4cb3d12be 0x2b820bfc3830756 0x5fc1fd848501f6 0x2c5a0d1c0c90706)))) (q (q (q (w 0x13dc0d141a9895e 0x13b44af41a389f6 0x916019871a838b 0x6ce3a3894b0365) (w 0x21fa123c02f0415 0x6ce29281b3038a 0x9142428035048d 0x248c0d98806848b)) (q (w 0x14c04c80d90fc6 0x26631685f30ef6 0x6ce1fd8aa3136d 0x2012123c0d90291) (w 0x25445488911352 0x91a04ac04b01b2 0x13e40d942958132 0x914570829509ea))) (q (q (w 0x26404a81bd1502 0x1a7c026805302b2 0x1dec3a3894b0f06 0x2562f987791252) (w 0xf5a04cc02910f9 0x10dc148832b04da 0x1cdc27f87290876 0x103c3b6862d097a)) (q (w 0xccc12681b704e2 0x1dec4a5869f0d96 0x1de42c787810dfa 0x18e431f8ae101b2) (w 0x5641558b2d0192 0x17cc3c1864901b6 0x9b60f282168367 0x13ec0d18485059e))))))) (q (q (q (q (q (q (w 0x68e06482ab01fa 0x8cc2a382730b71 0x1db45d286ff03ca 0xfd41f884bd1206) (w 0x1da4155858f1302 0x9ce09987ca84e3 0x103c3b682e70e51 0xaac4c089a10a8e)) (q (w 0xafc162876c852b 0xa540f28203081e 0x10dc220829107ae 0x1cdc15584ff0876) (w 0x2b8406c82710523 0x163c0d180c90c7e 0xba214ac9290556 0xaf4498833f0c02))) (q (q (w 0x151a162c2ab036e 0xb260f282330c4a 0xc2c11180970495 0xb24207876d05ca) (w 0x104c16282bf0447 0x13e40a283fb0706 0x69414a8a8b09ea 0x163c4c089290346)) (q (w 0x19ec57080d90556 0x1c33786330d9e 0x56406486370ca6 0xb3c134826c852b) (w 0x24a414880fd090a 0x18e457080d90556 0x188c41742698192 0x9b616782cd03ca)))) (q (q (q (w 0x9b423f83cf0445 0x6940a282c5057e 0x58420a826909fa 0xa5423c84b709ae) (w 0x195c34f86cb0366 0x1bf44c0877b1296 0x3643bc858f0f02 0x1b3c33d8ae10e5e)) (q (w 0x194c003866f0c66 0x36c02680c90c6e 0xaac59687830c92 0x14c0ac80950be6) (w 0xab4102817c828b 0x193c22c824b0106 0x25c0ac86330d62 0x18dc32981bd03be))) (q (q (w 0x19ec0d28387071a 0x1c8a04bc1590c66 0x25a0bec1bd0482 0x163c1c3817d0e22) (w 0x20c05340978556 0x25c21b84430496 0x68c0d2817d03be 0x163c4948387071a)) (q (w 0x2b8406c81bd0556 0x18cc358867b0c9e 0x135a04bc1590192 0x11e2053caa3096e) (w 0x3640de80a7012e 0x9340ac8ae10e5e 0xafc064863f0c72 0x163c5968145037a))))) (q (q (q (q (w 0x56404a82ab01b6 0x1b2c3bc804d00a6 0x1e0c32b86490d3e 0x17cc3bd87471296) (w 0x1f2c0d48898812b 0x18a43178148812f 0x12120a2c09501b2 0x10ec27d81018202)) (q (w 0x2b8400383fb0cc6 0x5f606480db02b2 0x6ce1d5805507a9 0x8aa102c1e50a8d) (w 0x55c0ef89a104ce 0x193c15581b70106 0xafa041c1590c66 0x1db42fe80830c22))) (q (q (w 0x18bc0d28205081e 0x110c22084fb079e 0x13443bf843b086e 0x195c34f86cb08ee) (w 0x3643c086fd1302 0x18e457087790b1e 0x2cb406486330cf6 0x192406d81590556)) (q (w 0x9c2041c5f30f06 0x32431f894b0d96 0x2b84314878301b6 0x1dec3bc82ab165a) (w 0x1cdc27f41a58be6 0x2ad4188836e8447 0x98c194804b100e 0x81c101815704ee)))) (q (q (q (w 0x1b2c0ac82bf036e 0x110422182ab0c92 0x26841338208840f 0xaf418286a903be) (w 0x9cc3b685fd040e 0x38c027805d081e 0xe4424283d7040a 0xfbc21d84370882)) (q (w 0x18bc0d181a50446 0x1bac314808308f2 0x5640648ae10c7e 0x1a7c365804d00a6) (w 0x1e0437e89811252 0x1dec4a5809501b2 0x1de42c7878301b6 0x5142f982ab165a))) (q (q (w 0x1c8c13389a08107 0xc1431f86a903be 0x6f415f80c905f2 0x36c2c78b2d0106) (w 0x192404a81450556 0x1e0c3bc86cb0d3e 0x20e02981590be6 0x121453683cd03a5)) (q (w 0x51634482b4812b 0x69c1c886e90d11 0x1214017803507ae 0x68e000843b086e) (w 0x1540d380350909 0x1ad437386890756 0x21b20d2c0010346 0x278a102c5e90bca)))))) (q (q (q (q (q (w 0x208c454820786a6 0x1d02111c7e11122 0x6945c4422b8222 0x252120c4f709f6) (w 0x25605b86890d22 0x90443281a50dce 0x92e27b84fb003e 0x56433082650909)) (q (w 0x17b443c424d803e 0x25412642659212 0x7c1c181a50d6a 0x564373809582b2) (w 0x6a43fa4269803e 0x9c60638a4684db 0x4da139c62d04c9 0x202c04a810d1492))) (q (q (w 0x17a43e3887110be 0x2b42248042812b 0x146c16a819506e2 0x21841a9810d0266) (w 0x17a43e3885f1016 0x9cc04a84790992 0x252c3c1869f09e6 0x1bf43bc89290ef6)) (q (w 0x13d427e85f30f02 0x241a021c26509f2 0x10c43b80958bda 0x10e041804d00a6) (w 0x2942056c6230ed9 0xacc056819581ee 0x8400d820a815b 0x5a200dcacd0c86)))) (q (q (q (w 0x1bf42798a5f0876 0x85a010c9170f02 0xf620b4c01f02fe 0x13f405d42178032) (w 0x9ce23e81770282 0x78c13bc033034d 0x78c13b84848523 0x9de341863701fe)) (q (w 0xec214ac083083d 0xa4400d86e303ca 0x240c1c8868b0dca 0xa52156c3f107f2) (w 0xa5631689230bd2 0xd3a11dc04b0475 0x12c4d842b58096 0xb26025895c858b))) (q (q (w 0x26f2172c04b0629 0x12c18842e78096 0xc3602589ae8617 0x283a188c04b1409) (w 0x12c50343158096 0xcb602589f48647 0x292a092c04b0249 0x12c00643318096)) (q (w 0xcde02588ca801b 0x4214dc04b0535 0x12c00940118096 0xd1e025882c8027) (w 0x273a1a7c04b1511 0x12c4d443618096 0xeee02583ba86c7 0x22f21f4c04b12e5))))) (q (q (q (q (w 0x12c41a43f38096 0x105e025845c87eb 0x5ba21ec04b16f9 0x12c53c416f8096) (w 0x11060258b8a887f 0x26ea221c04b1741 0x8fc53d404b8096 0xac43428a85051a)) (q (w 0x2cb41228291114a 0x9dc377816902fe 0x24a43c1869f0d96 0x85a13bc01f0ef2) (w 0xac43b64217882a 0x1abc10b8af08523 0x85e0ac81b304e2 0x81610080830409))) (q (q (w 0x1db2224c1a910cd 0x295406e44599536 0x11640ca445b959a 0x6c32181df0172) (w 0x1a8a00dc6db003e 0x1db406e859d0572 0x8fc291865f0ec2 0x1a04344868b0d0e)) (q (w 0x121401a81a7041a 0x91400283ab00aa 0x5143b644599252 0xe4437286e90a46) (w 0x914002801f08b2 0x12f413441459252 0x14c0d181450b22 0x8040218083009a)))) (q (q (q (w 0x1dec3c687830d3e 0x1e0437e87791252 0x1a4a0a2c4770be6 0x2e4242876d079a) (w 0x20c029824d016e 0x24a43c1869f0402 0x93600f85f30ef2 0x2e437285230ed9)) (q (w 0x12f41268ac70722 0x564041804d04d2 0x1a7c100804300a6 0x24a43bd894b0f06) (w 0x17cc3c086fd0ef2 0x1982126c145003e 0x23dc134c159016e 0x24a40268145049a))) (q (q (w 0x17cc3bc801f01ce 0x51610080530106 0x121401a802f034d 0x91458d88a5049b) (w 0x9a41d884848723 0x1ccc34186f30722 0xe0c31484ff0e62 0x14c0a283ef07e2)) (q (w 0x8040218083009a 0x1de449487830d3e 0x60a0a2c01f0be6 0xb020afc15f02c6) (w 0x11243e3416385ce 0x18f4131818702c6 0x8fc32f80dd0572 0x69c10686810d12)))))))) (q (q (q (q (q (q (q (w 0x12141d180330072 0x1412280fb036a 0x18c14680aa82c7 0x2e9c1a586390572) (w 0x56405b81790302 0x5a4063814880c7 0x10740b18063090a 0x92c20983830836)) (q (w 0x51427e84fb09ee 0xe0423b801f01ce 0x10c02684f302b2 0x1e343c186570d3e) (w 0x1bf43bc89290ef6 0x14c04185f30f02 0x10ec12640638402 0x196432e86a70d0e))) (q (q (w 0x1400080dd01ce 0x297a000c92902b2 0x10ec1ee840d1686 0x9a457884850172) (w 0x402055c92902b2 0x1a4435686410876 0x6400e8a0b0d1a 0x24a40ac80ab0006)) (q (w 0x1b62001c0e70002 0x12141ee805d0796 0x13244948ba703a6 0x282a055c1591236) (w 0x1a3c0558019003a 0x13ec48d877f0d0a 0x1344000800309fa 0x18c23c84d5096e)))) (q (q (q (w 0x1dec3bc869f1296 0x20c02185f30f06 0x134279805302b2 0xeac15640018402) (w 0x13407f81a5090a 0x80402981590106 0x252c3c1869f0d96 0x1bf43bc89290ef6)) (q (w 0x1c3a001c5f30f02 0x18e09987a1096a 0x1742f8847508fa 0x38c16381a7009e) (w 0x1a7c279808300a6 0x1341e485f30f06 0x92448e40ab8402 0x77c35483090c2e))) (q (q (w 0x2ac2428067034e 0x1a0425e876d0562 0x18fc4d1840f07f6 0x13400186430c66) (w 0x1de4494877b0f1a 0x20c2f987830d3e 0x19e100805302b2 0x2c0c027805d00c5)) (q (w 0x12144d180e30792 0x31c033843b0346 0x20c2f8847d08ea 0x134279805302b2) (w 0x24a43c1869f0402 0x17cc3c086fd0ef2 0x18e00f84770002 0x894170859d0c2d))))) (q (q (q (q (w 0x1b3436d875d0692 0x297c25e876d081e 0x2b340ca81df0c52 0x10ec0018af10172) (w 0x1340318b65090a 0x80402981590106 0x1dec3c687830d96 0x42f987791252)) (q (w 0x2992001c01f08ee 0xc1fb83f91506 0xe1028201009a 0x1c0c32186cd0159) (w 0x13d427c81a507f6 0x20c00189171246 0x804026805302b2 0x1e0c34f86cb040a))) (q (q (w 0x1e0437e87791252 0xe00f80010be6 0x1bb437983910035 0x1cc439987370d06) (w 0x18e00f892909fe 0x2c0409b81050e81 0x1f8446f84af143a 0xe0c03186290282)) (q (w 0x11f400183ef07e2 0x14c0ac8083009a 0x1b2c3bc82050402 0x42f987830d3e) (w 0x201c18c836c8007 0xca4455887900c7 0x9040638067832a 0x1e0c34f86cb02b2)))) (q (q (q (w 0x13f400f87810dfa 0x804029804d0106 0x17cc3bc89290006 0xca4031401f8002) (w 0x56413b80c7032a 0x13ec27e87830d96 0x7c1c1818709ee 0x12141d1804d01ce)) (q (w 0x1de4494800301fa 0x20c1c080010be6 0x13f443c820100a6 0x804041804d0006) (w 0x297c26889228007 0xe4200fc4b702b2 0x31c06b8271042e 0x1c0c357868b0de2))) (q (q (w 0x14c0ac808307f6 0x1de449487830d3e 0x11e425b87810dfa 0x1342f9877b1296) (w 0xa6c21f40638402 0x53401482590116 0x2a443a881750582 0x1044269880510ee)) (q (w 0x18a4454882300c6 0x20c0268053003e 0x11e426482050402 0x17cc3bd894b0006) (w 0x13e402986a0803f 0x1bf421b8003079e 0x10ec24280e30f02 0x24a4100804d003e)))))) (q (q (q (q (q (w 0xa4200fc5f30ef2 0x2cbc1ec40298bfa 0x372031c01914ae 0xa4354806300ce) (w 0x116c0f181df07ba 0x1a9c32d86cd0e16 0x1354268877f10ca 0x13f427d8273090a)) (q (w 0x564041801f01fa 0x1e0c34f86cb00a6 0x1e0437e87791252 0x252c0018479096e) (w 0x13400085f30ef6 0x80404180e70402 0x238450e898c8003 0xe3f186a112aa))) (q (q (w 0x99200fc3190629 0x18e10080830c52 0x12bc0718a6d11bd 0x69c027813d0266) (w 0x295420486330d02 0x1b2c34f8929159a 0x7942f987830ef2 0x403180430fc2)) (q (w 0x80402981590106 0x343ba4001840a 0x19e548836c8087 0x410080630529) (w 0x121413388a48003 0x24c3d780fb02be 0x297c4b486f10c72 0x6a44dc40638e06)))) (q (q (q (w 0x26cc00140938f8e 0x18a42f9877b1296 0xe10080530002 0xc26a86290291) (w 0xb8430b40038c5e 0x1b6c00d83490a4e 0x24cc27b84bd09ea 0x6540ef81e507ba)) (q (w 0x14c0ac8005159a 0x1e0c34f86cb0ef2 0x11e44d9883d0f1a 0xc2ed877b1296) (w 0x804026843b0002 0x6e417d820c8037 0x91401982b105a2 0x2bc432d8b2d03c6))) (q (q (w 0x2d94242801b01ba 0x5640418479071e 0x1a7c365820100a6 0x24a43bd894b0f06) (w 0x400185db0ef2 0x25a419e8a5e8037 0x6e455540ab92b2 0x10ec1ee83870156)) (q (w 0x65424281df03ca 0x56400280f7159a 0x1d1c3c186cb00a6 0x1de4494877b107a) (w 0x12dc00080030bb6 0x9b2055c201009a 0x24c04b89bf0fba 0x13cc2f8847d08ea))))) (q (q (q (q (w 0x20c29284c9009a 0xe1c00d820100a6 0x1d1c51040ad8002 0x176c3bd80ad0036) (w 0x142c32c40ad8002 0x745b280dd090a 0x6c25b80ab015a 0x14c0ac8083009a)) (q (w 0x24a43bd883d0402 0x400185db0ef2 0x1a940ef89de8037 0x166c014801d81de) (w 0x1e0c34f87790a4e 0x2ae0ac86390bb6 0x176c3c1869f0039 0x185a00ec1590c72))) (q (q (w 0x14bc00e85d50612 0x1a7c12280ab0572 0x1dec3c687470f06 0x762ed87791252) (w 0x24a055c1330fc5 0x185c049c2f30582 0x13cc0418703097a 0x1e3429581b50a4a)) (q (w 0x56431c804d107a 0x11e406380d7003a 0x176c3bd894b1366 0x804029801b09aa) (w 0x2aa056c0030002 0xb2c13381ab009e 0x135431486170bae 0x1214071809303be)))) (q (q (q (w 0x18e435280ad0876 0x13427981590106 0x1e0c34f86cb0a4a 0xa40dc81b51252) (w 0x7429587790a52 0x14c4d980c701ae 0x13544a584790402 0x176c3bd878d0036)) (q (w 0x8b2049c0010006 0x834542806309ee 0x175c21d80330c2e 0x2cb40f1848505a2) (w 0xa4314809301fe 0x740dc85290a56 0x26cc23c80c701ae 0x564026801b09aa))) (q (q (w 0x1a7c365820100a6 0x1e344a587830cf2 0x2604494877b107a 0x400185db0ef2) (w 0x135440f86168007 0x2a040da80bf0ffe 0x162c2c888711146 0x1d1c10080830006)) (q (w 0x42ed877b0f1a 0x43450140038c5e 0x17a43f088910282 0x202c2578a4e8037) (w 0x6c3e3885f1372 0x13423e816709fa 0x149410080530106 0x252c23c80030002))))))) (q (q (q (q (q (q (w 0x21e200dc5f30ef6 0xf7427a88ab00ce 0x12140f283290876 0x3dc5668195018e) (w 0x59a002c159000a 0x7610080830006 0xb440dc834316f5 0x2cb40f182450562)) (q (w 0x1c0c31c802981fe 0x1400e84f509f2 0x26cc23c838f071a 0x1b2c34f894b1252) (w 0x176c3c1877b0ef2 0x564041804d0036 0xc000820100a6 0x6e2f48222800b))) (q (q (w 0x2904031c33106d9 0x217c405810d06a6 0x1c2400d87c710ee 0x20c029801d09fa) (w 0x6e0018201009a 0x12bc46f83ab04e1 0x3f427d8519090a 0x20fc26985e90042)) (q (w 0x12dc29284f302b2 0x176c3bc8929009a 0x14c3f180010036 0x80400180050992) (w 0x26e451d86d88043 0x146c257845710ce 0x14c3f180210a32 0x1bf4292804d09e6)))) (q (q (q (w 0x132400085db0f02 0x22ac1008083000a 0x134c01482708043 0x14940ac87dd100a) (w 0x1b2c00284c90006 0x1de449487830d3e 0x13e4000801b0bb6 0x804029804d0042)) (q (w 0x80c55140298bd2 0x85c1388acd0d5e 0x219c4dc81b307b2 0x146428d84af08ae) (w 0x56404180290f8e 0xc29284f300a6 0x1b2c00284b70992 0x1bf43bd87470f06))) (q (q (w 0x400d85db0f02 0x804026802109f2 0xc10080830e12 0x34009876e8003) (w 0x4316801c800b 0x6e00987408003 0x3400980110ee1 0x860d488e0803b)) (q (w 0x20c00189970001 0x14c3e240018402 0xebc1fd40038002 0x11e453880c3071a) (w 0x7c403402981a2 0x1f8c06688251156 0x13618c895a803f 0x24a44d9802914a5))))) (q (q (q (q (w 0x17cc3bd87791296 0xc8c44940299276 0x13dc3f188ab0052 0x1f8a00fc01f09f6) (w 0x19e43c802981a6 0x19a041c2970615 0xaac596401f803e 0x10ec21b83ce8127)) (q (w 0x2b64bd89b28157 0x49205bc09315c1 0x238205cc2a713ee 0x442e8b5f015a) (w 0x31e4a38a6c815b 0x29b416485731221 0x1c4c07e82851252 0x26cc1b8889305ce))) (q (q (w 0xa9c191895b13ee 0x21742928b5f11c2 0x2b400f40d78002 0x1ec2c289fa803f) (w 0x10e008804281bb 0x442e40e78026 0x15f40e5881081df 0x73c57282e68203)) (q (w 0x20945ae8782828b 0x201c0a482c50be6 0xca40a2887901b2 0xa9c2be837106e6) (w 0x22ac077801f1212 0xe740388220803f 0x11d417189b481df 0xad41f983688293)))) (q (q (q (w 0x58e18983f282bf 0x5a600680130e69 0x2ec06c8b53100d 0xdb41a683f28177) (w 0xfcc467417986e6 0x6060bc83130662 0x217c0c1c0d30f91 0x34008801a830f)) (q (w 0x7e459801e8037 0x1fd20d1c3ab0909 0x12bc06e41a596be 0x69e290853081bb) (w 0x7a0d5c97b08f1 0x3643e341d38bd2 0x19a101c9b50f7e 0x3fc0d141d383a6))) (q (q (w 0x13cc4d98020840b 0x1dec0e980851296 0x2c4200fc01f0be6 0x2cc458e40218b0a) (w 0x3443f38642810b 0x74e07e812f0186 0xb4401c80d10c71 0x24a40e9817b032a)) (q (w 0x1e0c3bc86cb0cd6 0x74e07e80850be6 0x85e42d8b5f11bd 0x88e3a8831907d1) (w 0x4d420b80730e69 0x1cd209ac4af0a2e 0x297a112c011001a 0x13443bf83fb03a6)))))) (q (q (q (q (q (w 0x21421d801f096e 0x13fc5708736810b 0x2dc39741d3896e 0x90604981d302c2) (w 0xf641e7803303a5 0xce3c086fd0156 0x5f4055c0fb0345 0x17cc23b803281f7)) (q (w 0xb0c0078a5f086e 0xfea0d1c4d1096e 0x3c25b84fb016e 0x74e26885f30586) (w 0x9261ac83570475 0x2c8c03d898d0275 0x4aa125c95511c2 0x9361bb801f09aa))) (q (q (w 0x4e64aa813911c1 0x10ec24280e30346 0x74c3bc8a5f1252 0x22ac11188790be6) (w 0x442e84b70992 0x7c26a880709a2 0x233412680850fc6 0xc840bc40858c5e)) (q (w 0x58e0b183388347 0x1f8c04280d302cd 0x74e0428a9282cf 0x22aa111c0d310f1) (w 0xd92126c8930302 0x93c0ce82190512 0x70403081b5057a 0x18cc484864d1546)))) (q (q (q (w 0x3240f9856d0c72 0x29b405583d91222 0x1abc12584150832 0x1b8409488cd096e) (w 0x1bf43bd87470f06 0x263403880170f02 0xe8c449810d104a 0x1de449480e3090a)) (q (w 0x9340e988790be6 0x2174042892302ce 0x1462055c01f0002 0x3ee26980fb12aa) (w 0x13cc08688250156 0x4a444984b70992 0x21e42f987791252 0x2ae00f816703a6))) (q (q (w 0x105420c80330495 0x93646684b714ca 0x92c20a841913a9 0x93407d88cd0d5e) (w 0x12dc26484f30156 0x1bf43bc89290252 0x74c43c85f30f02 0x442e808502ce)) (q (w 0x179443f40ab803e 0x233412583c90066 0x17cc05584fb086e 0x248c0b381d310f2) (w 0x7c000885d010a 0x2ae4c489108067 0x22aa07dc7ab1155 0x59e15583330176))))) (q (q (q (q (w 0x1b2c0b380d90481 0x74c43c85f30f06 0x233404289230066 0x7e000801f10ba) (w 0x2d1a019c0db04d1 0xb940b8408581e2 0x4c008801482cf 0x27ac3e441d3801a)) (q (w 0x52e0a5816e8483 0x92e23785850ba1 0x9c2115c22b1121 0x70415f424d874a) (w 0x1c1a12cc2fd049f 0x2282132cba50bf6 0x1dfc23c42679312 0x26820bfc3a502fe))) (q (q (w 0x9a60f686a90656 0x237a0b4c01102d1 0x44002426d8aea 0x9c61a6823a800b) (w 0x2a9a139c36b157e 0x224c5a380e301d6 0x22ac00f87e3010a 0x135406b83ca84ef)) (q (w 0x13405c8807104a 0x3ec491800110ba 0x442e827710f2 0xea405540d79156) (w 0x5fc05682648157 0x233406d86390efe 0x252c07b80930556 0x24a424083a50ef6)))) (q (q (q (w 0x4e412385f30ef2 0x7c06b8b4701c6 0x2b6000885d04ee 0x35e0bc8a410661) (w 0x22ac05680bb1245 0x18bc056c00110ba 0x34c43c80bb9526 0x15d442e40fb8fc6)) (q (w 0x7c5a380e30002 0x28a411d413981f6 0x9a4131817f85ca 0x16a42d0890904b2) (w 0x2444155885d07ea 0xea4317892309da 0x3f4412813911c2 0x1e0c32486cb0002))) (q (q (w 0x1a3431f80d9100e 0x120401b80db0c6e 0x2d1c2f987791252 0x324466801f015a) (w 0x2382056c0bb10f2 0x2b444985750156 0x38c07d800110ba 0x1de44948481168e)) (q (w 0x26a00fc01f0be6 0x4421801f0002 0x2ae0f982d68137 0x5c4056c14d02bd) (w 0x3ee2de84428177 0x22a09cc629003d 0x5b41b4842f054a 0x2b605682b50176))))))))) (q (q (q (q (q (q (q (q (w 0x13cc05682e30281 0x2b42f48804815b 0x2a4416081c7039a 0x2b406687cc815b) (w 0x1f82056ca9f08ea 0x1eac44840bb8f56 0x57e04d81390646 0x17c404d81390159)) (q (w 0x5243e340ad88fa 0x58e0b1817882db 0x11f4056816d10ed 0x2b609c84f30be2) (w 0x4e40af80850175 0x2a7a05dc0ad0136 0x2ee05d815f8272 0x80c31481a310ed))) (q (q (w 0x1f1c042885f10c2 0x26c00f80ad0176 0x1eac05c8140815b 0x2ee04d813908fa) (w 0x506034810b0265 0x57a0a5c1050295 0xa7c15a40bb8176 0x4920b6c36d06e6)) (q (w 0x5b418f831307e6 0x218440586d5038f 0x26c00f84fd0176 0x7361a882708177) (w 0x73c4878705120d 0x86610c8299036a 0x1eec0cc86750129 0x208c4ce821900ee)))) (q (q (q (w 0xdc4092832904fa 0x27c410b83f30646 0xc6c5488317061e 0x405d813912b6) (w 0x1de0af809b015a 0x21b449f857d0b99 0x26cc0b28674812b 0x2bfc38e894b012a)) (q (w 0xcc4194828501fa 0xdcc1b8885f0fd6 0xa9c1b0880b131e 0x219c3148877038e) (w 0x2ec03b886116be 0x1de00f809b015a 0xf5204ac26f03d9 0x2ea204dc3890032))) (q (q (w 0x34432140ad8712 0x52c39d40bb8186 0x121401783d482bf 0x1bf43bc89290756) (w 0x1bf404d402f8f02 0x1424073409b8f02 0x18b403b41658a06 0xd844074077803e)) (q (w 0x20448341999046 0x22840b1890e83db 0x434314862d1312 0x151c01a8032842f) (w 0xf3c37b8981161e 0x85c28d83a908ae 0x18b4314861f0332 0x13f427980770252))))) (q (q (q (q (w 0x26fa019c4c9003e 0x13cc113403588ea 0x21ea10cc4c9042f 0x71c4484227838e) (w 0x2034316862910f6 0x7c27e82190066 0x1c40af40338356 0x69440a810d0266)) (q (w 0x1dc06c8b6b16be 0xcc26484fd09e6 0x1f2a0afc1ab003e 0x85a0d2c7e102c6) (w 0x57e0d584c902be 0x61c44084f30351 0x1dc15b803302be 0x57e230851a8067))) (q (q (w 0xbc0be8411044a 0x5bc0a78135109a 0x36426487e90296 0x1de44a5892908f2) (w 0x20242f9810d0ef6 0xcc0298003108a 0x13f427980770002 0x7a017c01f09ea)) (q (w 0x58c51f40338c5a 0x92416c40539356 0x18b4029810d0202 0x4342ba81390702) (w 0x662017c01f005e 0x13f401781390c5a 0xa9c162402f803e 0x2244316822680a7)))) (q (q (q (w 0x13f4017880d0272 0x18b40d2402f803e 0x34c00f84fd0f82 0x60c09c802f00ee) (w 0x18a017c077005e 0x434423827f06a6 0x4e442d8033108a 0x13f401780031012)) (q (w 0xbe00f800109e6 0x2282019c92b0901 0x18b41ed87ef07ea 0x38c0178b4680c7) (w 0x58e1b18804826b 0xca0bec26701ae 0x35c44c40338752 0x13c0be803304da))) (q (q (w 0x3645af81350266 0x18b409c802f00ee 0x3643f6402f803e 0x21ec153898f01af) (w 0x224403b801f0c5a 0x1f2a017c139005e 0x34c10187e10346 0x7c09ac62d056e)) (q (w 0x61c017813900ee 0xbe03b82b7005e 0xba0bec36102c5 0x2d4c3fa402f88ee) (w 0x22420ccc89911be 0xf6a0d1c87b16a6 0xe1c0f6817d0bca 0x3643168b5f0332)))))) (q (q (q (q (q (w 0x4e400f897b08f2 0x7c09a8077005e 0x35a017c0770272 0x4e4017862d0346) (w 0x216a017c077003e 0x18b4314884706c2 0x7c000802f108a 0x11d41718202805f)) (q (w 0x22640e388de826b 0x2c9a09cc575102a 0x142428181750862 0x5f627688010642) (w 0x1f2c10187e1026a 0x223209ac1390f82 0x13b45048023173e 0xc8425789151002))) (q (q (w 0x190c20a83fa8047 0x1bf4056809b079e 0x257c426409b8f02 0x26c01a81350273) (w 0x42f8847d0992 0xb0c0078093056e 0x13cc314862d0fe6 0x2eb40ca84f909ea)) (q (w 0x1884166847f01c6 0x1e0c36582ab003e 0x26e03b802f0be6 0x25c001802310b5) (w 0x36409a884d0fd2 0x38c04d8479015a 0x18840ca82cd175a 0x11f427984f509f2)))) (q (q (q (w 0xaac15b80010be2 0x252c161800f0126 0x1e0c36587f30ef6 0x18b401780770be6) (w 0x189a011c01f0c52 0x1a9204ac9a1012a 0x70404a8343067e 0x227c29685330baa)) (q (w 0xf6c03185970b42 0xbcc12740638c5a 0xd0c19f836d0d4a 0x1c1c04a840f0652) (w 0xf6420a86af0bfe 0x1a340318133009e 0x2dc23b86390c6e 0x1924155800101b6))) (q (q (w 0x1e0437e87930e8e 0x2e8c26480e30c52 0x12043bd824d0752 0x3dc04987791252) (w 0xb0c0078023168e 0x7c2f987830d96 0xd2031c02f00ee 0x1f2c10187e102fa)) (q (w 0xdba01ac2b70f82 0x5c415a814d069e 0x1fa419088010b52 0x18c404884710b6) (w 0x17c423e824d006a 0xb0c00780930002 0x18b43c186cb0fe6 0x1204042801f0c52))))) (q (q (q (q (w 0x8c2f987791252 0xd6264802f00ee 0x11f4031c2b70269 0x25409c8002812b) (w 0x42f884c9006a 0x18b43c186cb0fe6 0x17cc042801f0c52 0x1dc0118b4701c6)) (q (w 0x7144264035805e 0x18c3f4800310b6 0xd423c80d9151e 0x2142408b4701c6) (w 0x1fcc31686290046 0x1de4365894b1252 0x24c00787830ef6 0xbc16182ab0be6))) (q (q (w 0x17c423e801f00ee 0x18a455040018002 0x448d800110e2 0x5e404183108007) (w 0x17cc2c78778803f 0x264400040238556 0x18a41b08916805f 0x222c01788a31236)) (q (w 0x600080030046 0xe53689491389 0x153a011c9fd10cd 0x1f7a017c57716d2) (w 0x153a01ac803019a 0x161a031c02f13f2 0x3343f14077895a 0x42c4634083900e)))) (q (q (q (w 0x16f42a54085820a 0x25626f87888127 0x147a04bcb0d1639 0x14243c4409b88e6) (w 0x2de284815e815b 0x231a063c0c71365 0x4d60a0813300e2 0x1d0209cc4b11651)) (q (w 0x8720a6c07100d2 0x16bc325417d83ba 0x6661d48541079e 0x68e092825706e5) (w 0x944017800903b5 0x212c4958a6c834b 0x5f20e0c86710de 0xe3828003036a))) (q (q (w 0x5f610e81a5043d 0x69626f84eb0025 0x1e220f6c97508f1 0x24ac58e4217829e) (w 0x876561812e8433 0x27a2112c62b114d 0x1c8432387550f36 0xeb427c85b10902)) (q (w 0x91e3158920844f 0xc8c453424d8002 0x223c4a08001049a 0x229a127c5e30002) (w 0x184c56a4259848e 0x6642cb81ec84cb 0x1c4c4c083870a42 0x6664d987170df6))))))) (q (q (q (q (q (q (w 0x26cc482857d0289 0x3f4241871d1296 0x2e4490882109fa 0x13545af88dd12b6) (w 0x13401a804d1006 0x4127824d114e 0x2520a2c0011282 0xe4c29a409589d6)) (q (w 0x184c29641ed8b46 0x93e132871c849b 0x18a0a2c5e30289 0x13540cc886f03e6) (w 0x7c2ef87eb10da 0x1dc433858308fa 0x24a031c00110ea 0x996185837104fa))) (q (q (w 0x276c3e382a713e6 0x99e00088750b06 0x21bc0e0804f0005 0xe4dc886d10ce) (w 0xa9c001826706e5 0x18c42f80f100ee 0x21d42c189db0f8e 0x18ac43085df0002)) (q (w 0x21dc43c800110ea 0x6940214003828a 0x93c536404389be 0xf5a031c521018e) (w 0x177400141c180b6 0xe000814510ea 0x51626e84e901cd 0x29b438288b50e39)))) (q (q (q (w 0xe8c240424f8a42 0x4d60a5813484cf 0x1d0a017c1f3005d 0x2432082c10b020a) (w 0x42e0ee81f3138a 0x40a5c62b123d 0x31c306852c84d3 0x1d1c2908387049e)) (q (w 0x2482136ca6d0e3a 0x9a600088a704d2 0x146c0a784610f11 0x1e220b7cb6d02de) (w 0x364401426f88d6 0x9c213bc05304e3 0x1184020427f86c6 0x15cc14c84430ba2))) (q (q (w 0xb4c313853d121a 0x191c36587070f36 0xa1424187250e3a 0xd6c15580fd045e) (w 0x208427e827f111e 0x11f449085f904ee 0xdcc17583c90002 0x9de15383710652)) (q (w 0x23743ef894513ad 0x247c001800104ee 0xc06982690002 0x1f2c31587e284d3) (w 0xc59484b101a6 0x18ac3e5427784d2 0xa462568b16851b 0x4e414ac0d30fc1))))) (q (q (q (q (w 0x9de13b800304d2 0x5f2109c21305b5 0x15dc0f9802f145e 0x4e43ec402f8bbe) (w 0x12c4109813a82fb 0x160c0cc421393b6 0x84c00f87bf09aa 0x2ca2109c26d01c6)) (q (w 0xbc0be429b928a 0x11f414d83c90426 0xdca109c2b70002 0xadc101426584ca) (w 0xa6c15382648537 0x1f22132c57713b6 0x9940be429f93b6 0x14c26a87be82fb))) (q (q (w 0x3f43e085830332 0x38c1098b4b0f92 0x9a20bec17d04da 0x40be89451652) (w 0x5f613482770006 0x5f20cccb9303b5 0x1f5a0bec00301a6 0x5f413485df0272)) (q (w 0x1f820bec00301a6 0x34c0be82690272 0xc2c402417d8006 0x1bec01883d68427) (w 0x8141d587210e2a 0x8163e784828063 0x13f4410810d0269 0x4d627684f31242)))) (q (q (q (w 0x59a132c0011241 0x1e240988299029e 0x10440af816f121a 0x18741fd8821049e) (w 0x99427c84fd09ea 0x2514155803115c2 0x146c28c888f08ae 0x36440184ed026a)) (q (w 0x1f7c462817d0006 0x2082018c00109e6 0x4d444780fd02de 0x406c880309da) (w 0x1e22098c0e309e6 0x282428c80b309ba 0xc209ac8dd128a 0x1f7c0be80030262))) (q (q (w 0x43409940318002 0x59e1558b3a8263 0x12ec0a382f506c9 0x6740c48185014a) (w 0x223c09888210676 0x1934337806102ce 0xeac0278633000e 0x1bec4d983cf07b2)) (q (w 0x1b8436586791296 0x120c392871d0e42 0xc446282011242 0x146c22b80db0192) (w 0x13b428c8945070e 0xc06c880302fa 0x2432030c0010fbe 0xce02789890066)))))) (q (q (q (q (q (w 0x122c5c985c30a99 0x26242b983f50f2a 0x2c2c30d824e814b 0x29448685210752) (w 0x223c5af88dd0216 0x1c84365875502ce 0x13b449084830e4a 0xc06c880302fa)) (q (w 0xc43ef80610002 0x251450440618002 0x2d4c401410b91ba 0x59e453813181b2) (w 0x40be800300c2 0xce019813280c3 0x12041fd88390e39 0x243429083a9044e))) (q (q (w 0x1e2420885a707ea 0x2b8405b816f0a06 0x3f419a80ff1042 0x2484019888f0556) (w 0x5f42768031118a 0x23741c380d91006 0x1f7c03080e30aea 0xc0b380010006)) (q (w 0x1e22018c00102fa 0x2412019c0b30a06 0x5f401880618bca 0x42c01940318002) (w 0xce46e8945026a 0xc600180d30061 0x9ca085c24905b9 0x62a099c2a70b52)))) (q (q (q (w 0x12c428e4135828e 0x59e06c8806828f 0x255a0b7c2b506d9 0x26043ad417d8966) (w 0x6260dd8510830b 0x62e2b7857911fd 0x1d3c3a2869f0309 0xaac29081bd0a5e)) (q (w 0x13f41a28204830b 0xb5c4c986c2844f 0x93e2dd854c8493 0xd3a132c5bb0ba1) (w 0x2dc10b426985e2 0x3f411342179042 0x9b61b0888e844f 0xdb40b882ef069d))) (q (q (w 0x200c190898f09da 0x42f4887501b2 0xaac11342738bba 0x20841b0888f04ef) (w 0x24842ee80338066 0x182156c5dd054b 0x177409888590aca 0x231a098c273055a)) (q (w 0x4c44b5406b80d6 0x1f142b1867c8263 0xad413b87c0855b 0xd841b8831f0f92) (w 0x4c415682a706e6 0x1e1a156c7e304e6 0x28ca15cc84d0bca 0x9dc40d42bd8aa6))))) (q (q (q (q (w 0x2112040c16f0102 0x5bc1b0880904ee 0xa8c2f280810ac6 0x206139813106e6) (w 0xcc41a785bd0579 0x9cc15c80810626 0x16840ed40818262 0x16f410d8b930b9a)) (q (w 0xc7c18983310096 0x5be15b82a712b6 0x20215cc3f3043d 0x206139855302de) (w 0x21540b7c5e51081 0x9dc0c08888857b 0x20415e81c7103a 0x2422040c13104e6))) (q (q (w 0xb1e2f282bd94b2 0x12c10f807b11c1 0x256c18f831307e6 0x2044888553058e) (w 0x2060988273055a 0x87e43685631085 0x4c413985e50bd2 0xb1e4ad82ad8102)) (q (w 0x1f1c433807b0571 0xc7c189831b0096 0x9cc2a982ad058e 0x1eac42a42ad8102) (w 0x9cc156886f02de 0x214a040c0810262 0xab64ad816f8bca 0xf0a163c5670ac2)))) (q (q (q (w 0x168422287d705da 0x16f42e885cd0886 0xc7c02582a70662 0xdc2025c47d0626) (w 0xcc42d085cd050a 0xb1c02588ff054e 0xf242b3856102de 0x4c413985530102)) (q (w 0xce019896a8097 0x1b1c34d87550eb5 0x2482040c2ab037a 0xab2019c5dd0066) (w 0xcc000855d0aaa 0xa9443a40338096 0x4c62ee80330636 0x5be03d8a230571))) (q (q (w 0x1f143eb83f31721 0x9ce00085530fa2 0xa0615c82810b99 0xa964268b8f10a5) (w 0x205413b81811101 0xd3c15281c702de 0xc4c19880010aa6 0x1574019831304e6)) (q (w 0x12c09880010aaa 0x21740b788e08303 0x42ae8553069e 0x6043f183130662) (w 0x5be02581310066 0x1ec19883f30501 0x219c3e38843127e 0xc6c189860702de)))))))) (q (q (q (q (q (w 0x15542ae85530066 0xce02581310002 0xc5444782771041 0x13f45a24131865a) (w 0xad40e68821111e 0x4c4490416f8652 0x27b2098c96b0bba 0xcc443a892102de)) (q (w 0x1774098831f0636 0x4c42ad80008263 0x34c019c04b0066 0xc844da404b92d6) (w 0x34c43a41318636 0x87a0b7c5dd0066 0x34c2f482010bca 0x4439d41818002))) (q (q (w 0x81210fc013001a 0x1e6c1b783290122 0x217c07884830c8e 0x2c4412581330b5e) (w 0x34c4218867054e 0x17a40c080010aa6 0x4ce2aa89108123 0x24604885e90445)) (q (w 0x24427981290291 0xcc02585e908fa 0x12e01981310bba 0x406985e51175) (w 0x12c1e4803302de 0x179444f40338bd2 0x275a048c5630097 0x244423889912a6)))) (q (q (q (w 0x177445387cb0002 0xedc12740918066 0xcc06988608263 0x158402540918122) (w 0x177445380010122 0x117c13240338066 0xce2f480328097 0x2372048c5bb14d1)) (q (w 0xf0a0a4c56f0ae2 0x2dc2a6810b0232 0x1aa085c2e503ee 0x16ec590406b80e6) (w 0x5be06987de8233 0x9c42ee896b038a 0x81604082328303 0x177446e818110e9))) (q (q (w 0xc942de810a8303 0x13f4133410b85ca 0x2484410871d0a9a 0x42c3c281f70b7a) (w 0x13b423e82f305ca 0x57c22585488217 0x8ec0a987890b76 0x18640b885a91576)) (q (w 0x42e276810b09de 0x189c24083a50b6d 0x2cf4197860109e6 0x1c8c3dc828f0516) (w 0x1a4450581ef00ba 0x6cc570863f0ed2 0x1a5c37c871d0f2e 0xb943c282631242))))) (q (q (q (w 0x1594462891305e6 0x32406d8387037a 0xcc06c880309da 0xb7c14541ef8586) (w 0x7740fb87230476 0x9141d1863f0aa2 0x13cc34f89290902 0x1df428d874f0e8a)) (q (w 0x165c2d485c50b82 0xf2408581ef0c32 0x6f42b288c51226 0x13b406480db070e) (w 0x14dc01980d91006 0x16dc19a86268217 0x175449080a702c2 0x269c4d9872f0ed2))) (q (q (w 0x6cc3a5871915c2 0x1be43cb86bd0d7e 0xb943c282bf04c6 0x1594462860705e6) (w 0x3644018387037a 0x29e15585370066 0x1d3c3658333042d 0x18640b885970efa)) (w 0x223c15580a709de 0x13b41c385650216 0x29e01980d91006 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,761165517469425716),(2,981897982156128310),(3,1805979735667294212),(6,119860593524869),(7,1491011),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,1135026966690889852),(14,1035947774888738918),(15,106115154387101),(16,129755862401193),(17,136901277843508),(19,990910679572619397),(20,83571340124213),(21,8117540287063126409373),(23,75264155630653003640766633),(24,9150346227178059522133),(25,139094060081216),(26,1116978479696379989),(32,963883583378350217),(33,8154388734265127051316),(34,1035941177416278159),(35,118758464233607),(36,122060287959175),(37,1044962121036144816),(38,106115020169373),(41,106114214781085),(48,139104864895076),(49,2535558723118196651330077731618838),(51,98966248079445),(53,9150490368207477612664),(55,65289853509024612403519621),(59,16711753897),(60,1540282755446136851),(64,11474338740137988890665),(65,85772108546133),(66,9150301217023463555192),(68,66498963782545537540178053),(70,62871669684270893469147278),(71,389300641935207681905832873525591345864708),(72,1076487319165960318),(73,127558852403366),(74,1117014217448464504),(75,257522661627167863981518143513),(76,98967322140813),(77,14765719697),(78,932341890560434316),(79,131407076245678),(82,2821381866108091298745154510520142146277941368),(83,42041865976244239745916325869375627305),(84,138550545686580),(85,127006345191593),(86,9150589483137300160632),(87,7674534665130284777605),(89,118761148981407),(91,14765645983),(92,106115020169375),(93,1842018981268103174),(94,255046176864326375480163336233),(95,869294245160394853),(99,31133566511758590756855830),(107,819740899793092661),(110,110514073313433),(112,25389877416327517323706372),(115,981897982156111924),(119,4706043976286440924873786215661721),(125,70126220825225538492006569),(128,125907236135081),(130,716156463525953662),(140,127558852665545),(143,963857191877664901),(144,963870386419859607),(146,106114684649631),(147,16712007895),(149,106111328239644),(152,1044962121036144806),(153,1035897191648796773),(154,389329884951174371177438964367626783047694),(156,16711491737),(159,1544803397369626653),(160,92919404109959),(161,2150128559605231334346751075393563),(162,1139532215585505332),(163,136904097530009),(164,128108607766600),(165,1135043454063018049),(166,9297920205609078169724),(168,990910679573143685),(170,14765719757),(171,28317776298909169624835092882556359134184931999748),(172,548888),(173,10330505461644010897425),(175,14899970255),(177,1135013221251383324),(178,1004414879170551860),(179,85770363379765),(180,981897982156013608),(181,14295441558),(182,106115489931423),(183,1116976278525354037),(188,106115490046121),(190,16711753881),(191,9335043388884110270621),(192,1139509669824995400),(193,819738700769837109),(194,32644834516288609951588393),(195,819754098429173814),(196,421971238626495623837783361260723659489286),(197,136904834859108),(198,12953452607),(199,574473094970082798742581878982),(202,1396163717401862163),(204,574473093641755076055350427813),(209,106114684592287),(210,121509860581523),(211,13134550211474074664996),(212,14899814553),(213,544992735691186244),(214,12953452605),(215,139103791849648),(216,14765719759),(224,99135754491495030974521361),(225,252559716987521837668862312452),(226,139101711081625),(227,139101174309023),(228,8560081978854747472005),(230,106115691372716),(233,981897982155915292),(236,93695551328666361425813529),(246,1044961021390299300),(252,127005875159175),(257,98966516727893),(258,3800484176835083935785),(259,106115154305177),(264,122060086575261),(265,9298028311793223303196),(268,257517825001475639486164705288),(270,257515709381282286892631638024),(271,981897982156275784),(273,98964502913049),(274,1116998269227999352),(275,572004985123258399),(277,76167972019532010070442038),(278,311992928795602618697247981598),(281,11437445230550093045801),(283,1697904892972556313),(284,10330316306611169271816),(285,12483674284),(288,819740904289640502),(291,136347831435329),(292,8486371573100698853544),(293,130855374028969),(294,107599010100150317097918532),(298,130305081458861),(300,136352327770232),(308,7121298999747059900573),(310,1139547058119573558),(311,1117012568382750840),(312,1116978477548609589),(315,572004985123282975),(319,9150454355901387808821),(321,1121515618052923526),(326,864774699862695960),(328,16711925961),(330,1134990677303271477),(332,127005338443912),(333,85772108210229),(335,1121523862778331160),(336,3456759802610970293228846808983953707041439748),(343,2150190453584401461496005454520324),(346,106115691282591),(350,1026913082473914473),(354,106114684543133),(356,9298230997419579277484),(371,106115557138606),(372,124826092160020613624643610),(374,8560081976655523029127),(389,106115557081245),(390,9298230997419579539660),(394,12953551007),(401,12953510069),(406,12953551031),(408,139101174472878),(411,106115490046097),(419,119860794556553),(423,12953534641),(426,13208364209916567396422),(432,16980123831),(433,12953510045),(442,70125667467947571225632921),(445,92367366332456),(446,108311694327940),(447,109411205955716),(450,107599010100150317097787465),(458,70125667467949770584162437),(463,1026932878649892996),(464,1026937276964839556),(473,15053002578593220976646),(477,8043748802220925706372),(478,127007083143303),(481,963883583378350214),(482,1035941177416278150),(483,1035950524204638342),(488,7969961814377993781383),(493,138551351042169),(495,38387195256937462955900969),(502,8486502191785355886792),(505,106115355779241),(506,9335115477817450897565),(509,15053020595190753755202),(511,112709740839044),(513,881444743842984925567394422825),(514,113809252466820),(517,120406322233476),(523,119860794826887),(527,98964167204916),(530,139102718107836),(532,1071984268623323333),(533,105565196853300),(540,13208337187768711651407),(542,119860794368133),(544,106114684666013),(545,71939646596761015184359593),(562,8560329690579020873862),(563,1860038328989442073),(583,999917878961578119),(586,122060219670551),(610,206716306792489),(624,1139531116677685405),(649,89467521238446478192877576),(650,9150634525732254580777),(693,38085258972469627871150124),(698,110512261243030),(708,89464348038150891925479432),(713,130857722839185),(714,11363649245956354228265),(716,69521425955105635424600198),(726,1135037413527748780),(731,1648378493358686254),(735,118211393167510),(749,206716307021865),(762,12544348975607361216585),(770,7951437456570546440298380358909958),(793,1751936540138848260),(794,11437553313091718209561),(795,1769950938648330244),(796,1787965337157812228),(797,89767428043307229095829545),(799,1823994134176776196),(802,229254349103172),(803,3514711),(804,3547445),(818,16979525716),(821,3547417),(827,3514655),(830,139098422280216),(844,10957658747848140128288),(845,3481897),(846,36573843357957120254713887),(847,3547433),(848,82471828389912),(852,1819512527466643500),(861,3416373),(864,589428548463732511108972005697780283940902),(865,1035932380182200488),(869,3547447),(874,1135006070667681844),(879,38386863152501987872251935),(893,3481929),(894,3514697),(897,14610298737421724516418),(898,31133566489239492302766102),(899,229256362475570),(906,3210048751039303434262),(911,963870386419851397),(913,89464348029142593159110694),(915,237502699683890),(924,1026940575633997924),(926,954843394345042004),(927,864771401797632064),(928,1134987379439861884),(929,80273342496894),(931,3416421),(932,2535603289261842429467073706270749),(933,3481957),(936,990898033041580186),(939,1878068121399910453),(941,7261835529744121302002566739337252),(945,1040450274668888260),(947,963850593599782998),(949,16711999641),(951,819735405523927094),(953,684627416702812184),(954,810728206269186100),(955,981897982155816976),(958,107598382910851808959569961),(959,119688268305299409180672066),(962,126034354072493372836585513),(963,1026930674324283433),(964,1117012568181407864),(965,125907571515525),(966,3416445),(967,887309742174822532),(968,120411020517574),(969,3383679),(970,9150409303414520447096),(972,1031434828875595929),(981,139101174407337),(982,574474001590606476477851811974),(987,17613609726801645310645872814238875652),(993,139101979811997),(1011,12617964789823162097671),(1016,76169742915970285777748092),(1024,139104060186781),(1033,711649014467035166),(1043,13208413752811003355174),(1044,120960709157065),(1045,99135643833552435346219033),(1048,31133566403654604560826376),(1049,16711868585),(1053,14765695177),(1060,14764728401),(1081,1134990677504892952),(1087,1026930674659663941),(1099,1026930674659958889),(1110,981901280825409620),(1111,8412670170691841892436),(1113,16912425025),(1115,122060556402895),(1117,8412616116501197168692),(1119,9298185943824139755625),(1120,107598235332395619655786537),(1121,6752319063033396625460),(1123,1116972980930379896),(1170,1540287703718486089),(1171,28412966809682178847457288),(1172,3383639),(1174,3383607),(1175,38385424085766964454301704),(1178,1004414879169675294),(1179,1396149973036736534),(1180,11437373172956055117855),(1182,131407076188334),(1184,12147720312),(1185,119307280253000),(1186,119305065267224),(1189,3416405),(1191,1040450275608436886),(1192,118761685508249),(1195,16711876809),(1197,12953551017),(1199,14765596825),(1200,136901278269492),(1201,16711122996),(1203,16979230772),(1206,136902620020788),(1207,106115624304809),(1211,139102919516314),(1212,4464575992129231691817),(1215,972895730300870806),(1216,3383655),(1217,2941285),(1218,860291444891771038),(1219,136897519493157),(1220,127005875314838),(1221,12953567401),(1222,689133764974985270),(1223,139101174366365),(1225,106115489980583),(1228,886458763938104537795170590758),(1229,1387141674270367780),(1231,31435797966661148203360264),(1232,1396149973036736550),(1238,1139532214645030940),(1241,1531279404817883209),(1242,98966516178969),(1244,8412616116498780954676),(1247,9150584980637855940760),(1248,1481701871268839432),(1250,13208332683068834390054),(1251,11437274089914821238809),(1252,6715326459403781218327),(1253,1396146124611698710),(1254,89464237222577360865640456),(1256,2941225),(1257,136904768675993),(1260,15200585535083281694788),(1261,16712007833),(1262,120960776314949),(1264,2924887),(1266,130857454641328),(1267,1026918033095172228),(1271,972895730301067411),(1273,136899667066905),(1275,12953493677),(1278,2040009),(1279,16711999704),(1280,8486475169635688054937),(1284,139102718107849),(1286,1121524412534521910),(1288,14899937487),(1289,118761685909663),(1290,14497276111),(1291,118761216123037),(1292,122060489293981),(1293,120411020517533),(1294,118760745934981),(1295,12281241623),(1298,2150190453584585897409895756611588),(1299,103366240837765),(1301,1135023662853726292),(1302,1396149423549374502),(1303,127558852092039),(1304,58337607609947170532606110),(1306,130857253281968),(1307,129756332302511),(1308,127008962560166),(1309,99135754491495030840434705),(1310,100063947726902),(1311,9298185943824139460677),(1313,886458763716739078921877053478),(1314,1540282755445891091),(1318,1135011022027219100),(1319,118759538024601),(1322,1333122667058085893),(1328,108202698242201285109932073),(1329,981897982156210240),(1331,11437229051169969717255),(1332,119860593524862),(1335,11437260579116744433689),(1337,255046176679795867854066466838),(1339,12544812900797154820181),(1341,32038895664264827462058000),(1344,1603340298196131876),(1347,11437229051170506792998),(1352,869298644079050780),(1354,20871848040),(1355,18858582120),(1356,4464580457792821968904),(1358,13134568226422474448964),(1367,1026906483659022361),(1370,106114751381520),(1371,1603340298196131908),(1372,11437229051169768464409),(1376,972895730502393991),(1380,89464348038150891455676424),(1381,106115624304785),(1383,70126220906306276918108296),(1384,9150566960191495544952),(1385,2941239),(1388,8560262142083443769477),(1389,122060287893649),(1390,767589927709886204974876516390),(1391,7895918079571503816727),(1394,1044941228167471268),(1395,9150566960191495512184),(1396,118761685704857),(1397,1035941177416278153),(1398,8486475169636828758153),(1399,14429708441),(1401,1044961021591658672),(1402,999917878961954969),(1403,139102986404013),(1405,1035950523265114246),(1406,16711983320),(1407,1540282755446136863),(1408,14496768135),(1410,227055460081686),(1412,37480722203628425615786021),(1414,12654934865557425012774),(1416,129757942980784),(1418,990910679707410633),(1419,14899937481),(1420,14899929289),(1423,3088695),(1425,118758598451333),(1427,981897982155882520),(1428,16711876777),(1429,1040451924943102153),(1433,136904097628313),(1434,118761685459091),(1435,11437553313092724842521),(1438,14899970193),(1439,170980367065110),(1443,544992735825420310),(1444,118761685901462),(1445,16711360662),(1446,14295441544),(1447,981897982155661433),(1451,107598235323386772274618404),(1452,11437260579116945760281),(1453,89464348029142593159110664),(1455,13490266265),(1456,4464580470438883541014),(1457,86869808193566),(1459,8560104498502420471974),(1462,14899847325),(1463,16712007893),(1464,118761551691933),(1465,14295834781),(1466,11437553330685045162015),(1467,1540281106178498585),(1471,207264116547652),(1472,1540282755445940231),(1473,8412679160296561352741),(1478,113945317250806005604073494),(1481,1044931881915957381),(1482,954873076997595161),(1483,711654505246302225),(1484,954848888547090457),(1485,116558701961241),(1486,120960709165209),(1494,11437373172956055117849),(1495,1540300897387798553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714885 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf42408849079d 0x100c3a2874d1252 0x13b4053890d0752 0x15941c380d91006) (w 0x177443a885900c2 0x6dc15f40a78302 0x58602a820c8217 0x2bd20c0c49b1655)) (q (w 0x15ec0f641b38932 0x4c62b8813083db 0x4620f7c5591181 0x15742c441198ae2) (w 0x8362b2840283ef 0x6120f4c1e91485 0x6f43ad41858ab2 0x2f61c380bc842f))) (q (q (w 0x916470857f1211 0x93e4c0869b042d 0x2c12056c5030159 0x176438a426381c6) (w 0x2dd204bc0f1012e 0x99627e80fd167e 0x99e3fa80d910cd 0x1fea139c16710f1)) (q (w 0xa2e436828181b2 0x146a053c5e9014d 0x1e540528b930b8e 0x13b41fa898903e6) (w 0x24342ab8060814b 0x2d7c46e8553014a 0x5fc11a80fa814b 0x155c48683f50b52)))) (q (q (q (w 0x2dc0a089050786 0x237427685530bca 0x9dc49040fb96be 0x223c07d81419042) (w 0x244c018847d014a 0x1f7c05380d91006 0x177443a85dd01a6 0x1e1c42640a58bd2)) (q (w 0x29c2b08852814f 0x157448840a78f0e 0x7143f140fb90ba 0x225c43c827301a6) (w 0x24220bfc0a50002 0x18b40bf41338266 0x17a42f280a50066 0xa6402084428067))) (q (q (w 0x21b2020c2350b7a 0x22b20bfc8430aca 0x76a11ac4dd09d2 0xa3e10d8b9304b6) (w 0x1eb213dc27b0475 0x13b43fb429983e6 0xc0c35442a589ca 0xaa42e842ad85ee)) (q (w 0xb1e31b86048573 0xaac0de81b702ad 0x27220abc2c3001e 0x196406f41b781e2) (w 0x18e206fc1590c66 0x77c4d042d39702 0x3fc53342dd8686 0xb86235800485bf))))) (q (q (q (q (w 0x18fa171c9dd0f09 0x22b2172c0c501aa 0xb9415642f1829e 0x1f0c1788170855b) (w 0xab415287f7016e 0x165205bc2f311d2 0x16a40e642a58556 0x2d82172c36b0ba6)) (q (w 0xbc6155855d03ca 0x17ca147c1dd051d 0x8c41ad42f5971a 0x3c43e042fb845e) (w 0xd7c2ca42fd81fa 0xaac36586490466 0x27144e889cc8613 0xc4e4e083d68623))) (q (q (w 0x268218bc4510b9d 0x7944e24325952a 0x13f407e8b468657 0x6fc1c58530865f) (w 0x287c4e241bf8aca 0xea44948981090e 0x56e0cf815a8667 0x25a0cfc4fd0dbd)) (q (w 0xcaa04bc1e50752 0x173a184c3090eb2 0xb7c05b4339813e 0x6f416e82ab057e) (w 0xcbc40b80331162 0x19243658033109e 0x220a05bc5f30f06 0x259c05b82bf86c2)))) (q (q (q (w 0x2394468856111e2 0xb7e2f3803311da 0xd0e44d862d11e1 0x179c01988ed05be) (w 0x71e0e3881685bf 0x23c4316889b065e 0xd262b080330bce 0x226a1a5c46b1159)) (q (w 0x220c478862d06c2 0xb7c01985e70692 0x179c47288d111da 0x25a16fc5dd0066) (w 0x179416f40978abe 0x1a7c0f286c085bf 0x158c05b88f08693 0x179c019884f11ca))) (q (q (w 0xcc332803312ce 0x17942f38033057e 0x2de01985e70686 0xb7c05b89fd11d9) (w 0x209a05bc0330bce 0x17cc3bc8981051e 0x15542c282a7056e 0xcbc441428f91ca)) (q (w 0xc6c05c82e5102e 0x23942aa828f10d2 0x16bc2c28b1108de 0x18b444d82a70496) (w 0x179c16f80b711e2 0x11043fb428f8066 0x17a42de88690196 0x2d7c3e9828f11ce)))))) (q (q (q (q (q (w 0x18b444d82a70496 0xb7c01985e711e2 0x1dc476428f816e 0xb7c2f38033051e) (w 0x12a05bc5e5016e 0xde4240428f8ae2 0x120c07a82d285bf 0x24442ad88e081eb)) (q (w 0x3ac0cb812e85a7 0xd0e24b848c85cb 0x15221abc387156d 0x260c54043598b76) (w 0x16342ac81bd06aa 0xd960ef87b686bf 0x1c0c3bf84cf01bd 0x2bfa06fc1590c72))) (q (q (w 0xc3c1a7436b89fa 0xdde4fb8315024a 0xe1c4d985650499 0x9342f68904849b) (w 0x9dc11388750bb2 0x1d1c4a580a5123e 0x21d21c1c36b0e3a 0x24340e785390eae)) (q (w 0x11840208ae50592 0x17342e8835b04be 0xdc41b9855305d6 0xe0c42c82a70062) (w 0x229c3cd86270b5e 0xdac315871d0c8e 0x244c410834509fa 0x223c2fc847d0792)))) (q (q (q (w 0x1462018c0a5123e 0x2dc471436b89ba 0xf5a1c4c5e70707 0x19ac37e812f092a) (w 0x16c2f987830f02 0x115c23789bf11a2 0x1ec40cd84dd0be2 0x2cf426e851b0fa6)) (q (w 0x26fa1c5c4dd102e 0x13742f8838b09c2 0xe362f288ae8717 0xe2c05b88e30936) (w 0x238a1c5c5e706d6 0x32c434438f8bce 0x125c3e987f70bd2 0xe261b5838b0712))) (q (q (w 0xe24254849f0705 0xc7c57b438986d6 0x23e40528664863f 0xe2e1da848c814b) (w 0x2a721c8c3631731 0x126c1c5439d870e 0x141c28d438b8a0a 0x8e602c8238875b)) (q (w 0x741be83bb0ec5 0x126c0088013001a 0xec624d8a08875f 0x214447c856311e5) (w 0xf2e03f813c8787 0x44c1e58a150019 0x1374274849f026e 0x1dd406c80148797))))) (q (q (q (q (w 0x2e721e6c1090226 0x146428081b10696 0x1794145434b893e 0xaac06c87e90b2a) (w 0x1ce2145c2f30642 0x1ddc2d08a3b070e 0x1864212821f02d2 0x1e0432486fd0516)) (q (w 0x115c0d885f30f06 0xa2c2f280a68517 0x6c45ce85dd04de 0xd2c24f85190a02) (w 0x2e740d8836105c2 0x9be24f85190a02 0x9bc145c46b01cd 0x2e7428c81b10a02))) (q (q (w 0x11b4170c49f0796 0x14040d88b9d01ce 0x9ba1e5c49f0a32 0x11d424f83cb0136) (w 0x4c1bf848c84df 0x118c287843d0022 0xf2e26e84e9093e 0x147428280d903a5)) (q (w 0x137427684e9093e 0x11d41e582e083a7 0x14140a243cb84de 0x9bc1e5851d03a6) (w 0x2b6c17041d3893e 0x127c27282350a0a 0x179c1a5423583a6 0x74e2f481d3046a)))) (q (q (q (w 0x1cf211ac46b1739 0x543ba85e701b2 0x127c09b8b010212 0x74c14b898f0f56) (w 0x560e9849f1646 0x256a137c50106d5 0x560e980150662 0x39c04083451341)) (q (w 0x17a439c81e51026 0x1e641d781690a0e 0xdf45348b5f0352 0x4c00880050776) (w 0x54504838b001a 0x561b0849f04de 0x4720e9c5071631 0xd8424684930a0e))) (q (q (w 0x126c13783bb002a 0xfac2bd83a0823b 0x1414272848f07ce 0x47420b8011162a) (w 0xec424d826f0776 0x4ba08ec013001a 0x278449240198032 0xc1408542e1873a)) (q (w 0xcc631687428217 0xd2e44280331105 0x23ba1b5c5030711 0x1a64107437d8bba) (w 0x23ba107c29300ba 0x23c42ee82938c56 0x16c40a182e88743 0xd541c281e1144a))))))) (q (q (q (q (q (q (w 0x1af44c0874b0a8a 0xc1c2fc85950d72 0x2c3424441438a42 0x73411e8143055e) (w 0x148436180c50652 0x213c19688e5149a 0x4e43fb85530af2 0x23a4458836313b6)) (q (w 0x44439e801701c6 0x23441d4889b020e 0x1dac47383a113fa 0x13f42f188690c0e) (w 0x43440b811511c6 0x7f2086c37d11e2 0xb6416d827d008e 0x434023c4b10272))) (q (q (w 0xc2c1b6410d8ed6 0xbe2f1802e8287 0x226a0f0c0b70525 0x178c43481e10722) (w 0x78608687d311e2 0xcaa11ec0b710d5 0x2bec249427d95a6 0x6ce24c81150366)) (q (w 0xa4e21c83a7079d 0xf12157c55d0be5 0x93c35e42db888a 0x11ea127c2ab0d72) (w 0x108c28c42e989ce 0xdf626d851886ab 0x43c4bf43858a02 0x34431f4391893e)))) (q (q (q (w 0x12a417440c38186 0xba6280804881a3 0x1d9a1d0c0b7123d 0x1d9a1d8c1070222) (w 0x382032c06d00ca 0xb0c0078195175a 0x3862f088f080db 0xefc1ac41959242)) (q (w 0xf2e0f289ca877f 0x1c52016c02d08f5 0x4da1e7c1e50752 0x9409e43dd820a) (w 0x95c51843dd87ba 0x266a1f4c22f0462 0x129c59443eb8c92 0xfc62f588f087df))) (q (q (w 0x24421fac05f1591 0x136c00643f78466 0x1242016c02d09c6 0x17bc43c43f98a02) (w 0x102627181548807 0x2854204838514d1 0x22aa207c8f1081b 0x125c20744139166)) (q (w 0x17bc478440f91e2 0x262c2f581d6882b 0x5d20ebc257039a 0x264065880709ce) (w 0x17bc0eb817910f2 0x1294016417991e2 0x82016c2a70096 0xa9c01681db04b6))))) (q (q (q (q (w 0x862a988970266 0x17444f284730115 0x5c4177823b0b7a 0x201c273836f02ea) (w 0xc2a016c2f3060e 0x77406588070126 0x2eb4167832906de 0xb44cd86b9125a)) (q (w 0x3c405b892305a6 0x201a016c5530556 0xb45b9804b8196 0x72c0e881b5054e) (w 0x121a010c8790042 0x1f9c01c8a9902f6 0xbe411682a10386 0x9ac06080cf060a))) (q (q (w 0x24a45d682cf1336 0x1e0c3bc86cb0c92 0x21e415580210be6 0x233448d8201082a) (w 0x23c405b8923036a 0x103c47e80f106ba 0x860ca81791126 0x30406782f906c9)) (q (w 0x1924167899b0216 0xaf2016c2ab0d96 0x1e0c045c5f30bd6 0x233448d8879005a) (w 0x3c405b8923036a 0x8447e85ef10ba 0x103c47881791126 0x23f405b8413032a)))) (q (q (q (w 0x22ca010c195081e 0x65420788fd016e 0x3064c68136805b 0x17bc1f485eb03b5) (w 0xb0c1ee8b4d042a 0x23c42548b230182 0x843f1802d1156 0x5e620188f082e3)) (q (w 0x4144c682c306b5 0x94412b813706d2 0x12a40ea822f0462 0x945a64105856e) (w 0x22ac0b88179020a 0x23c401087e3005a 0x4a44c686a08043 0xb62f58908804b))) (q (q (w 0xf2401282ab0b2a 0x2422012c85d11e2 0xc1c155859507e2 0x41642e80b71246) (w 0x5c627384a90a3d 0x10840bdc5eb073d 0x201c273847b02e2 0x17cc3c18649020a)) (q (w 0x30442e83c90ace 0x92060c8f10952 0xc1c04587830c92 0x3044708b73100e) (w 0x100c47880b71246 0x103447e402591e2 0x9647884a9004a 0x1d8a045c2a70435)))))) (q (q (q (q (q (w 0x93c2ca40c18772 0x177403041058556 0x5c63b5890e80c3 0x6561dd83b50019) (w 0x1304223842301cd 0x118426d80e6836b 0x10240b281470a32 0x11ac49a41658962)) (q (w 0x267a0e1c5190a3e 0x21a457e886d02fe 0x5dc0e184c902ca 0x1e9402e84570962) (w 0x210c237886708e6 0x2f4437417f8272 0x2bf4011876b10da 0x13240bf8a1310d6))) (q (q (w 0x5940e1884310d2 0x5960bb84b10272 0x2220bfc57913b5 0x282044c40109d6) (w 0x18ac43041c3850e 0x2c044804283ab 0x21e431589628113 0x2bc04787a483af)) (q (w 0x28dc36480a10cee 0x10bc21682d10e92 0x39c0f283450fd6 0x2804282885f0112) (w 0x5c004887110c6 0x4dc07189db0aa6 0x21840b2880b0962 0x21bc29081391086)))) (q (q (q (w 0x17e40bf886d0ed6 0x258c26481d710f2 0x22626081b509e6 0x2f4050c5e110d1) (w 0x5fc43680af90d6 0x28540448598836b 0x1dac421886f036a 0x219c26480090272)) (q (w 0x2264ed85810962 0x178443582e110d1 0x39a0dac4f30a02 0x21ac28281db82aa) (w 0x21bc0da84f305c2 0x2240be88670ade 0x5fc43689db0aa6 0x2f2050c0a10962))) (q (q (w 0x219c4b1886d0c26 0x15bc43781391086 0x178443480a113b6 0x76a050c17f02fa) (w 0x21ac0dac5050a02 0x2ccc04484b10142 0x2f443340898112 0x210c2b7858110de)) (q (w 0x2862a988690006 0x7945ba827d0045 0x21b42f080a0842b 0x2864ed84c902fe) (w 0x16041e68aed0275 0x21a404484b10ade 0x39c27585f709c6 0x21ac25884c10a0a))))) (q (q (q (q (w 0x85443740a18142 0x39c280886b0ed6 0x21b428f81b108d6 0x4e4421887902fe) (w 0x12c405081651016 0x11e3b580468143 0x224050885f1186 0x59625885190143)) (q (w 0x124402481090ee9 0x2bc05080890962 0x1dac43781650992 0x210c0bf886d0046) (w 0xa1411d40238272 0x28540a281da8093 0x1184145408984de 0x2be27580e68143))) (q (q (w 0x28545b680430a31 0x5160da85188087 0x10c0a28501015d 0x12740118203142a) (w 0x1faa021c5e110d2 0x2f442f84d506c6 0x210c4fe8867012e 0x21a401187c712c2)) (q (w 0x155c43340af90da 0x178443480770006 0x217a001c5df10da 0xc057407786c6) (w 0x21ac43785e10bbe 0x97c02440038086 0x12617585d30ba2 0x27a057c23d0da9)))) (q (q (q (w 0xd920a2c5cb053a 0x5142e941658562 0xc742de82c8828b 0xa7418541b58616) (w 0x1faa0edc2c5062a 0x8c3e380cd058a 0x85643a85e110d2 0x189c0ee85af0a95)) (q (w 0x1e6c03b83450c6a 0x120c39286470d96 0x202c06680eb0fd6 0x8c3e385f9042a) (w 0x25842b785e110d2 0x85643a88790006 0xc52128c5bb01cd 0x8e440582030616))) (q (q (w 0x3c424187250cd6 0x1e9414e85e110d2 0x210c01187c70552 0x85643a8215054e) (w 0x1f1c10a807713e5 0x21d210ac8750046 0x94418640438086 0x146c1018b6d09be)) (q (w 0x1594279899f08ae 0x9463e3805f10da 0x1dc10c83ab0175 0x135426887eb07f6) (w 0x218c2b2805f04a2 0x1f1c4b0860710e2 0x219c01184f909ea 0x13cc14889b910da)))))))) (q (q (q (q (q (q (q (w 0x21a4021886b042a 0x21e4001856f0bc2 0x14c4da400390ea 0x8c3e380031086) (w 0x21ac10a84fd1016 0x21e42f088690086 0xe43a85df10ea 0x70a011c46915e5)) (q (w 0xf8c0bd404388aa 0x75203bc47b0842 0x16141ba41c38006 0x85620f887483ab) (w 0x86611e849b0111 0x164a128c569077d 0x18a40e142578552 0x1b520e1c21910ee))) (q (q (w 0x141407342198432 0x94c13d40e78a02 0xf84575425385d6 0x1e9212dcb490926) (w 0x159c470426b82b6 0x18a4478427b90ba 0xa1e31588e084fb 0x1f52145c6290e85)) (q (w 0x23e2148c7d30066 0x10ca150c8ed0066 0xe403640998132 0x3c411b82d10032) (w 0x663c1866b0d96 0x1b626d84e30f11 0xec211bc5dd0149 0x15a41ac42c9822a)))) (q (q (q (w 0x8e2bd802285c3 0x122060c49b0181 0x4441e8404984a6 0x85e15582168223) (w 0x1912182c55f07e9 0x8bc020430b870e 0x3d616f80f48083 0x243a16fc5590691)) (q (w 0x241a18ac8df0ab6 0x2d9a18ec90f0aaa 0x2ac1a681cd07e6 0x3bc08040ab83e6) (w 0x34c43b40ef8396 0xf6c20941018fc2 0xcc5af88728397 0xd265af87e283e7))) (q (q (w 0x18a43f141f383e6 0x1b521b4c7e106b3 0x18a444843758066 0x88c0698374873f) (w 0x88a0f9c1f30bda 0xcc1cf43758bda 0x21dc06c8162873f 0x168c04c81ec82c7)) (q (w 0x18a401981628133 0x58e2f6803307b6 0x2cc28f81a50e81 0x12bc3c583bd100a) (w 0x208c237810101b2 0x21dc0b1889104ee 0x28d20b1c6290066 0x189c3dd85af0552))))) (q (q (q (q (w 0x191c333879b0472 0x22a424185d708ce 0x18b427e8227068a 0x58a0f6c0f10066) (w 0x13ac13941638bda 0x46453483930132 0x58c0f9846f0bda 0x4661ba87e28133)) (q (w 0x7ce0d484c112bd 0x2660b180990232 0x58e26f85030a35 0x22ac041804d0445) (w 0xd2401981291166 0x21ca111c00101f6 0x157448742738066 0x9cc5af862910b6))) (q (q (w 0x9ce04c80330002 0xd2604c839f0445 0xf6c42d81cf0115 0x9dc0f681dd10ee) (w 0x154c019862904ca 0x2e4101408b8002 0x4a423783db02c6 0x157442d808b1046)) (q (w 0xcc0008099121e 0x88c13983490c52 0x1e3c2ba408b8132 0x1e2c42d81d5039f) (w 0x243c3f0855d095e 0x73c1ac41d588de 0x26404581d50736 0xd620e7c0010066)))) (q (q (q (w 0x22c0ea81cf01ba 0x37600080330132 0x75406e862901f5 0x401980990116) (w 0x73e314891081bb 0x22cc455801f0105 0xcc000862901f6 0x374094808b0132)) (q (w 0x7b6066880483ab 0x22cc01988a9003e 0x754487855d10b6 0x22c04c80010066) (w 0x1341ed408b81ba 0x42ae885b0202 0x157442d8b5f0066 0x26448780330002))) (q (q (w 0x114428d404d8066 0x8c125801b09e2 0x11bc23a83db054e 0x243c2ae885b0116) (w 0x13401980010132 0x1361fe84f08047 0x8e01980231245 0x22e01186290231)) (q (w 0x43148b5f01f5 0x8e04580230132 0xcc18e86290265 0x216a045c0010046) (w 0xc3204cc9070ac6 0x2d7c15e40dd8852 0x18a45af809881f7 0x4019836901f6)))))) (q (q (q (q (q (w 0xd6c12a40fb8046 0x7e1188163003e 0x2e44b780ab06b5 0x7c40380d910f2) (w 0x2442d6823104be 0x2ae2de82a70ba6 0x36443c830f12b5 0x5cc177836e8173)) (q (w 0x8ec05c8807036a 0x2ac2d58431085a 0xa9c2e9824b0b7a 0x11bc00085530066) (w 0xaf4209808b0046 0x2ae01180010066 0x146c1b782b50a19 0x10b42d58401036a))) (q (q (w 0x154c23e81ed0ba6 0xf6c153828f08de 0x8c04c80fb0116 0xcc05586290002) (w 0x16b400f81ec8173 0xa3c2de80b90036 0x26415385d30496 0xcc055862907b6)) (q (w 0x8c23780010aa6 0x40200fc0fb0116 0x18a41ed82a705da 0x154c2f681f50066) (w 0xbb401440238002 0x154c0198413054e 0x2a40fa80230002 0x216a011c0330bda)))) (q (q (q (w 0x18a4045c8df0ace 0x4019801f0046 0x7c000802304f6 0x22fc31488968047) (w 0x401980230157 0x2ac0004023803e 0xdd2055c01f0066 0x8ea05cc0ab0c52)) (q (w 0x1184235804101de 0xdcc1b8804905d6 0x1f8c2b3885d054e 0x22cc31488ab11c2) (w 0x11d423e80b90aa6 0x2ac00f80330002 0x12423580ee8083 0x1f840b68371024a))) (q (q (w 0x21dc13b882301a6 0x22441ed85ed054e 0x104491808b0532 0x11d423e80230156) (w 0x7c00085530066 0xb4c31483148047 0xcc00f80230083 0xa9c05340018002)) (q (w 0x6041c983ae803f 0x8e29b80c104a2 0x244442e81ef1211 0x11ac2308738814f) (w 0x2e654382088157 0x3be28383551425 0x1f8a07dc505116d 0x447d4025804a))))) (q (q (q (q (w 0x466254849f11de 0x23ba099c50306f9 0x108c28e41638bc2 0x276c080416d8a32) (w 0x178447785f11282 0x1eea080c85b0b06 0x15945ad417380b6 0x6860d088048303)) (q (w 0x243a0dac4e70a31 0x13428641d58ade 0x12c40a3851f0982 0x241c3828170809b) (w 0x40447d85df130e 0x27f446f85e111de 0x7520a3cb4b01c6 0x22444838a3f1062))) (q (q (w 0x51c08a85df130e 0x23bc080804f1696 0x27f425885f70bc2 0x63a080c4b1027a) (w 0xb3a0a3c3e5084e 0x34c4b141718102 0x4060b181010fc2 0x5420c7c47316e1)) (q (w 0x137c26341d589ce 0xd14411414f829e 0x72603a81c883db 0x7d60808001123d) (w 0x1fc20e8c1d10441 0x41c115420980e6 0x8ae08c81368447 0x266a111c2231121)))) (q (q (q (w 0x8c47d4231855a 0x7d42f588ee8497 0x1574487824b0132 0x22e42d80990116) (w 0x26608981090e81 0x23ec09e8b350299 0x127c2f788ef03ea 0x17bc47781f511f6)) (q (w 0x5362f1891e8213 0x44c125c49f026d 0x241c0dc8b568227 0xacc15885ed06ca) (w 0x1d1c16682d10bb2 0x17cc3c1877b0d96 0xd14104801711be 0x4f459a80e30132))) (q (q (w 0xddc24f822b1046 0x23ec464891707b6 0x216c2f788ef03ea 0x22e49181090116) (w 0x224404cc1150495 0x23bc0fa88fb0116 0x23ea045c14d0bde 0x80405f41098bd2)) (q (w 0x3343fc80d310d6 0x18ac47e40bf913a 0x2fc069886b0212 0x42605d83b2817f) (w 0x53613084310b59 0x17c400181d710c1 0x75e03a83948007 0x742104c0030429))))))) (q (q (q (q (q (q (w 0xd84054407580ea 0x824430800310ea 0x8f424f80888153 0x74601f81fe8113) (w 0x7fe001842b10e9 0x16bc12b826b0fd5 0x21dc31385a70f86 0x3a453786290bae)) (q (w 0x141c073880b068a 0x19ac3c9851b09e6 0x17cc3c187790d96 0x21e4054885f03fe) (w 0x21e4057800310ea 0x2ba054c00310ea 0x2be00188750a02 0x21d41c485e51371))) (q (q (w 0x1bf41ec86d50006 0x16c05785f30f02 0x115c23980a10f4a 0xc43a88670152) (w 0xc43a821910f2 0x70c43c40a190f2 0x22ec2f286d48153 0x28443c800310ea)) (q (w 0x13b44da40a18152 0x21e436a88690142 0x1b52054c00310ea 0x21e405080a909ca) (w 0x1b52050c00310ea 0x21e400188750112 0x2a62001c0a10f8e 0x11202dc05b0336)))) (q (q (q (w 0x1a7c05c4045889e 0xa044c1df0d96 0x2c7c15740a185ce 0x3641c740a983b2) (w 0x2e619080af8ff2 0x34c469895f0fa9 0x1df42f388e3070e 0x2bc27688010b2e)) (q (w 0xf0c2ed877b0e8e 0x17c442885e511e6 0xa057c0b912b6 0x23ec05780b98bd2) (w 0x23f43168629113a 0x39e18d8002815f 0x1eea05fc0bf11c5 0x125c1c241c38552))) (q (q (w 0x596159816483b3 0x250a0efc17d11c1 0x178c13341ff8be2 0x8262f0810d06c6) (w 0xf7c14481ad0209 0x27fc46b896d035b 0x15e446a8583109a 0x82444081df0bee)) (q (w 0x23ba0efc17d03fe 0xa0ffc8fb03ea 0x16453d42098bc6 0x5c60f2817080b3) (w 0x90c16e8a2d00b1 0x204082820b0b16 0x15640c283df0c76 0x234202cc1e5037a))))) (q (q (q (q (w 0x22439342158bc2 0x3f42ca822d0c1e 0x8142cd82cf049e 0x14842ac81850102) (w 0x86615581bd03ca 0x17c43e8894512ad 0x8ac06982148457 0x8564fe81df0412)) (q (w 0x82a0b8c2ab02e1 0x1b2c34f8189025a 0x1e0c19f80e501da 0x7942f9832505e2) (w 0x3b6281814e81cb 0x1d40eb81c90b59 0xd8415385851622 0x10b42d6407588de))) (q (q (w 0x15c41dc8ad8825b 0x20a41a184f0829f 0x24f41fe84070a0a 0xd9c12f85cf013e) (w 0x11bc1b081cd06a2 0xdc414e86c28313 0x53c12483630312 0x1d624d807508de)) (q (w 0xd8c03a81890659 0x1d6237849b029e 0x62600189b51731 0x2bc0e4c00104f9) (w 0xd84116c1ff03af 0x20ea121c075047b 0x90e121824989c6 0x129400684db02a1)))) (q (q (q (w 0x92e1db876282a3 0x1472127c6291045 0x92c004846f078e 0x92e252839902a2) (w 0x9563f086290d41 0xb940978b970f45 0x93c412426181d6 0x17cc3c1866b04c2)) (q (w 0x2bc08f8255009e 0x154c03980b306c2 0x92c56c806f07ce 0x12940ea839902a2) (w 0x130428f406f88de 0x4478411f8a3a 0x1bc11e415191fa 0xa037c0750486))) (q (q (w 0x2d3c00d40758196 0x2d8a121c36103ab 0x18a4403424b85ca 0x9561918002849f) (w 0x1e0c335824b049d 0x1d4402424b8be6 0x154c027824b0bde 0x11bc1b083e507ce)) (q (w 0xa03acb73094a 0x216c487890712f2 0x18a4053424b8bde 0x1dec3a3824b04aa) (w 0x154c2c285710be6 0x1d41c0839701ba 0x147405984510896 0x1d6252846f06c2)))))) (q (q (q (q (q (w 0xf601f803d05a9 0xfe11e80750485 0x18a43f08223026d 0x11d41b082c3004a) (w 0x2d7c1b44025894a 0x8f41b0803f004a 0x8f4252846f023e 0x1d02012c06f015e)) (q (w 0xfe40ca403f8516 0x1d624d811713de 0x46c17485bf0021 0x1d401f40a78936) (w 0x1bc01280a706c2 0xfe24d8ac0804b 0xd441a785ab0671 0xb641fe834d039a))) (q (q (w 0x14dc01f83ff022e 0x73c487403f88de 0x1d624d894f06c2 0x1d408d811707fd) (w 0x92411e403f807e 0x960378025007e 0x237c01fc62911c1 0x96012836100df)) (q (w 0x2ba03ac08b0fc1 0x18ac43d40a7816e 0x37608687d28167 0x23c208bc44d0505) (w 0x13b430c411b8c56 0x73e069889a832b 0xc32111c62b0201 0x8f614183fd08c2)))) (q (q (q (w 0x238a0e7c1cf0f95 0x18ac0e741e183c2 0x12740f0820306c6 0xc2f0876b13fe) (w 0x45c11e42438bc6 0x13ac26f800c822f 0x119408b85f6847b 0x242b785df0486)) (q (w 0x40208bc6070402 0x1f1208bc1170bba 0x127401781e101a6 0xc3b589ff13fa) (w 0xbe08b85e10bc6 0x211409c88330245 0x240058117005e 0x23c43b58028805f))) (q (q (w 0x178401785e30006 0x23c44c68028805f 0x178c001802f0bc2 0x2ce08080b3005f) (w 0x178c00181db01ad 0x220c1a581210166 0x1dac2b781270bc2 0x1efc1b1828c8167)) (q (w 0x34c0f040d781b2 0x12740f080d7022f 0x17743b589ff0202 0xbc05985e30006) (w 0x127408b402f8bc2 0x178c00185e113fe 0x12740f0802901ae 0xc2f0804713fe))))) (q (q (q (q (w 0x177401781010bc6 0x220c0948186805f 0xa7c2f185e1005e 0x19a017c56f005e) (w 0x16b2033c76b0bc6 0xa5c10d40b384be 0x19c07040d783e2 0x3fc1d5848680cf)) (q (w 0x3fe315806681c3 0x12744ff41218f96 0x9dc0ed87c08247 0x178c001820300ce) (w 0x27fc25887d5005e 0x17843e941878246 0x4840c3856f13b6 0x59416841218fc2))) (q (q (w 0x596161800f059a 0x298a090c5dd0241 0x1dac090418788d6 0x80e2f780028243) (w 0x69611e81a506fd 0x23ca11ec0f115bd 0x32c10440bf817e 0x66406b42438242)) (q (w 0x35e11781f1052e 0x11020ccc0d30411 0x21442bb80d7054e 0x90c3fc82b7017e) (w 0x48c09085e10412 0x3fc47d40bf8bbe 0x48c05f889d0bba 0x17742f081fe817f)))) (q (q (q (w 0x226a06bc0bf08fa 0x34c0c4862b03b6 0x19c0908209056e 0x152207fc5e101ae) (w 0xe8c3ce86270b5e 0xd1427e819f0d96 0x17842fc8817166e 0x2fc06b806701fe)) (q (w 0x34c01781210412 0xbe2b782090242 0x127446980330445 0x22641f788d11652) (w 0x19e10a89fd11c2 0x67c42381db1011 0xcc080885d0c56 0x2fe01788550752))) (q (q (w 0x1d1c383860d0739 0x31c382871d0576 0x154c29080e3090a 0x177c2fb8853008e) (w 0x40425880bf108a 0xbc42a83a90066 0xc6400140bf8412 0x35e0698002818f)) (q (w 0x3fe2f08199109d 0x13f43f4813f1249 0x215401981f5017e 0x1fa205fc387005e) (w 0x147c275812181b2 0xfb4280816908d6 0x21442f18a150006 0xf2407f87c5017e))))))))) (q (q (q (q (q (q (q (q (w 0x2bf4429802f10ba 0x3fe10a85e1109e 0xddc00181db0241 0x178442780ff1012) (w 0x1f141bb80d681ff 0x178442780ff0962 0x211413b82088243 0x217406687e906c6)) (q (w 0x12c43e285e1109e 0x3fe07f849d10a2 0x3fe07f81211011 0x55202dc0e900b5) (w 0x48650a816909d2 0x177442d862b10b9 0x48207fc0ff108e 0x2174314885b04de))) (q (q (w 0x35a090c0ff10b2 0x127c3e280d78bd2 0x21440908497109e 0x21641bd885b016e) (w 0xc3c00140ff81fe 0x48e16080028243 0xc9a09fc5ed0005 0x25040014169856e)) (q (w 0x66651380028313 0xa0ffc2b71499 0x1d4400142439522 0x9861bb80028497) (w 0xa045c08b0005 0xbc473400380ea 0xc446e407591da 0x1aa2018c8f91242)))) (q (q (q (w 0x198c081833d0682 0x1fe2003c0070c7e 0x82406e836301b2 0x4a405788f90bc2) (w 0x40e24d8ace81bb 0x25450d8ad10a3d 0x18fa133c38b0936 0x22420b0c36502c2)) (q (w 0x18ac487426b947a 0xe2c0ea806c84e7 0x139426d84e30bc2 0x177447641d59076) (w 0xb2c2ec8a6084ef 0x1e0c3bc86cb1302 0x8240d688f084f7 0x239213ec02f11ce))) (q (q (w 0x20cc427827d0bbe 0x7d601981f484fb 0xa0e1d1853f15b9 0x95213dc1e504f5) (w 0x4fc482427f84fe 0x413f888e851b 0x223c04c88f884ff 0x13c40d8409984fe)) (q (w 0x4f213fc3fd080e 0x65447d42978962 0xbcc17f83010ff2 0x83c19d88fc832b) (w 0x20645c18301033a 0x293c104889d11f6 0x1ecc25880dd0bba 0x157c0bf800b00ca))))) (q (q (q (q (w 0x1c4428807311a6 0x2e01788f5052e 0x238c5c183871061 0x2c44285e10412) (w 0x2144027802f11ea 0x23cc03988d300e2 0x412005c29702fe 0x1960c28597032a)) (q (w 0x19444282c9008d 0x2c01788f510a2 0x82447c813911e6 0x6b4428400b91f2) (w 0xbc47a82090272 0x227406e888511e6 0x5fc47e88f90016 0x8f4442400b91f2))) (q (q (w 0x127c57a4047836e 0x1e4417483c480cb 0x18ac0fa4073893a 0xbc203807281bb) (w 0xe2c5048a6880e7 0x2ba0cac49b04de 0xcc005819d8066 0x126c137811c835b)) (q (w 0x47624d838b1412 0x85415041b7814e 0x179c1e4811d036e 0x29e00a80a6823b) (w 0x1f4c14d84ed02bd 0x179c05382910a0a 0x57c2ee87de82bf 0x540d6838282bf)))) (q (q (q (w 0x23b20afc5e702be 0x57c2f381ad81a6 0x179c0e341b78bba 0xa241628b9a838f) (w 0x71c07f805f0302 0x1e0c34f85e7102e 0x57c0db85610be6 0x83e59b88f0838f)) (q (w 0x17cc3c186cb038e 0x179c0db815f0ac2 0x6dc2f288e4836f 0x34c0af41b78bce) (w 0x179c0af8b95036e 0x7c0d7415f823a 0x125c13785eb043e 0x7e2a980b711a6))) (q (q (w 0x7e00f85dd11b9 0x234c00a80d30fa1 0x47400f88d10066 0x34c1c6401f82be) (w 0x158408e80150cfa 0x6741c141b7803e 0x720dbc5e7036e 0x5ba00ec789005e)) (q (w 0x155c03a801d00e6 0x7c0db85e7002a 0xa9c0d7811d02be 0x1842b280ff0aa6) (w 0x6dc11b81b7003e 0x1862808788803f 0x8dc00a81ad0fbd 0x1efa0b7c5dd0bce)))))) (q (q (q (q (q (w 0x6be5cd87d301b2 0x83c40b41b78f86 0x71e45687d306d6 0x83e46c83571201) (w 0xe744c980930fb1 0x54c2cb85c50476 0xa6c40083210a36 0x25dc18f85e50fae)) (q (w 0x1f4459384dd0a02 0x1d1c0af811d01a6 0x5bc00f85f30ef6 0x1b2c0db81c7033a) (w 0x7c0af85f30f06 0x179c0b780a702de 0x29e1c38904803f 0x1f5a00fc01f0171))) (q (q (w 0x1aa208ec9b3155e 0x54e161800f02c2 0x1f7a0afc33d1271 0x1f843f181618c52) (w 0x8220b7c5e106c2 0x5843e983630536 0x1f8c1b087e102de 0x5be2ab839c82c3)) (q (w 0x2c8a0c9c10f0325 0xe41ea419d893e 0x6de057800a8073 0x29da0e3c22101fd) (w 0x1dec4a58629027e 0x93a10fc5670be6 0xa3210fc21f09aa 0xb340b285d90e92)))) (q (q (q (w 0xa3200bc913002e 0x15a405342218aca 0x17341d182db07a6 0x115c1a382850f22) (w 0x165c1a78a3706e2 0x1b1c3c686fb0c2e 0x135411080170d8a 0x200c44785f9068a)) (q (w 0x82410f89211042 0x31c179804f01fe 0x5e0cc80a10242 0x82400b803f11b9) (w 0xfe31488ec802f 0x2544071801711e2 0x2ba409b813d0116 0x67405c849f143a))) (q (q (w 0x5e10181b70412 0x2cd4045828b118d 0x5c1048015093e 0x9ec2f94017836e) (w 0xa9c07f40a78ab6 0x66614e83728243 0x5e0db8113002d 0x11f40e4803111d9)) (q (w 0x22c1048203002e 0x28744f341138172 0x256c089813f095e 0x48c12a826106e6) (w 0x80c13f850c8227 0x31c073801708fa 0x9840f981a9095e 0xfc0bc41238226))))) (q (q (q (q (w 0xc201fc0e70116 0x80c01f80018002 0x48c089801708fa 0x11f400040178412) (w 0x95413080168003 0xc603480fe802f 0x3fa01fc58301fd 0x3fa034c2ab079e)) (q (w 0xccc4ec408b8272 0x115c27e87fb070e 0x81c02687e50bbe 0x1fd43f688070752) (w 0x11f423a802f0ffa 0x2fa026c9db0aa6 0x1d1c5068139041a 0x222427e89250e3a))) (q (q (w 0x76c40640bf805e 0x5c4408893017e 0x181c026836313b6 0x36400b404d82fa) (w 0x3fa026c04d017f 0x244403382450432 0x1a2033c91b005e 0x76c41280fd0272)) (q (w 0x276c03380bf100e 0xbc00b835d1222 0x38c5a54067809a 0x1ff4034c01700d2) (w 0x13409c80d9005e 0x1a440e40bf802e 0x89c01780bf03b6 0x19c00b82ab0272)))) (q (q (q (w 0x812026c1df009a 0x4ac07f89090652 0x2ad459485df06e2 0x128c01780171222) (w 0x28c2f8804d0016 0x20c2033c01701b2 0x1ef444981bd00ba 0x2804488890910fe)) (q (w 0x177c594806701fe 0x2c2518017005e 0x77c1e485f1009a 0x1d144c0821680cf) (w 0x8d2034c20d0c76 0x285400e80a389d6 0x36403487fd00e6 0x19c1e48017005e))) (q (q (w 0x2c2518b2901fe 0x760ef85f1009a 0x36400280a30fd9 0x5c00e8073142a) (w 0x2ca450081df0792 0x13400584a3005e 0x13ac14040058be2 0x285439c80ab0a3e)) (q (w 0xf2400b800500e6 0x2c25185df03be 0xb7a002c5f1009a 0x22443a787451302) (w 0x3fc500890703de 0xf2459485df147e 0x1774487891703be 0x140fa800b0946))))))) (q (q (q (q (q (q (w 0x162f8802f002e 0x7600285dd02c5 0x1a7c0448a7b02a5 0x3dc02b805d05f2) (w 0x29cc18881050eb2 0x7942ab82ab0656 0x1360c2859b037a 0x220c2f8827d0015)) (q (w 0x3fa02bc005021a 0x5c1ae8139009a 0x17c403a88e9003a 0x15c0ef810d1106) (w 0x5fc472401d800a 0x6ca002c005003a 0x1784002401d8222 0x1362d285ce800b))) (q (q (w 0x2d6202bc98b01fd 0x1ce4498067952a 0x1cfa029c05301fd 0x7c3b740758662) (w 0x3fa03ac07506c2 0x1d43a040ab8b0a 0x1d42ee878880eb 0x10141ff87410816)) (q (w 0x2fe1bc810880eb 0x1a073c1bb02ad 0x18a403a400782b2 0x7d42ab806281ef) (w 0x15f407f4063870e 0x4262b980fe820b 0x3fa03dc07b01fd 0x7c407f407180e2)))) (q (q (q (w 0x3fe10d80fe821b 0x7f2088c20103f5 0x80403f41138402 0x1f6100807c80ff) (w 0x29ea091c28b00e9 0x16c4e38ab90562 0x4e62f987830d96 0x14844e2898316ad)) (q (w 0x55e1f5878282a7 0x1439f862b00e9 0x1d63a18123118e 0x1d603a80d30ee5) (w 0x1cf20b1c03f024d 0x231a03ac0750bc2 0x1d63a1807501ee 0x3de14481810241))) (q (q (w 0x17da03ac0750411 0x1d4463417f807e 0x132423c40758246 0xe1c41584570a36) (w 0x1e0437e877b1296 0x5342e741238be6 0x56c0e185d0829b 0x6c40284610b76)) (q (w 0x22a427184db09ce 0x2720c0c4e70342 0x1eec2dd82a9029a 0x6040ad801b0ad2) (w 0x146c40284e309b6 0x3b4402409d8422 0x11cc00d87bb02b6 0x22a404e846108d6))))) (q (q (q (q (w 0x6e515890f1046 0x6a04ec0f11531 0x7d427984fd152e 0x23ec0788101123e) (w 0x3b65a388fa8037 0x2282081c46f0205 0x53601787d9000a 0x1a5c02a80390415)) (q (w 0x141403040398df2 0x48408285d280ab 0x2c2030c46b0b46 0x208a01dc0b50076) (w 0xbcc01540b5875a 0x2d32015c4e70952 0x41c09b407180e2 0x4f401e8074820f))) (q (q (w 0x4f40188074807b 0x23bc00e88908063 0xcd4102415b8fc2 0x44c16b405980b2) (w 0x5c607881708227 0x37a088c2790221 0x260437e80df8526 0x82c0288a7a8303)) (q (w 0x8c406283650e46 0x6f4044830305ee 0x192406a869f054a 0x295400340518556) (w 0xaac0f282330216 0x1e0c324869f0d96 0x1e07980f90be6 0x5bc0d382931611)))) (q (q (q (w 0x55c2f940898a42 0x176c0288782818b 0x43404940518ac6 0x7944cc40f38212) (w 0x1de44c087830d96 0x44009807481f3 0x13a426e800d801a 0x22426684788023)) (q (w 0x252c3a389810dfa 0x4e3bd87790f02 0x127c137815514d1 0x3ec31680b7015e) (w 0x2e406987e3093e 0x1d605b80af0c5a 0x225c03a84c90355 0x17940ca862d10fe))) (q (q (w 0x2dc057862d11e2 0x226c00f82be80eb 0x28540c3851e8113 0x2bc24f801504de) (w 0x1f2a07dc075016e 0x3ec03a808901ae 0xd840c180b881af 0x22407d80d7003e)) (q (w 0x127c50a40d780ea 0x4605b80af0022 0xd1413d828301f1 0x35a07dc7830d96) (w 0x3343e540118022 0x1d404489ad0022 0xd84120401181ae 0x13b4008801f002a)))))) (q (q (q (q (q (w 0x22405b80af01ae 0xf5a008c5e700ea 0x5622b847302e6 0x208a03ac0110395) (w 0x243c3f088910152 0x224403388228113 0x25c44840678fc2 0x3c407640a9921e)) (q (w 0x14843ab877a81af 0x1f643e487d70be6 0x18241c38b7e81db 0x1f4c07687d70be6) (w 0x436254851c81db 0x462020c0110081 0x556008849f03ae 0x243c44880fb1045))) (q (q (w 0x59c47840fb9246 0x17cc00880fb0c52 0x5540c9804101f7 0x5be008822c82af) (w 0x5ce0088a2b11e1 0x55a037c01100dd 0x5b40068a190986 0x55e0aa8a150a32)) (q (w 0x5ba0c1c37100e9 0x1d40c1812102ae 0x55c0a1829a82af 0x5cc03a8183053a) (w 0x15e02b80748287 0x224441183450465 0x1a0abc923121e 0xaac0f283cb1572)))) (q (q (q (w 0x246c4498911104a 0x1e0c36581570c52 0x50c2838057098a 0x5bc23e80410022) (w 0x28640b4400780de 0x2bbc175800d05f6 0x5541b98a1502da 0x1d4090816f0022)) (q (w 0x440ed80668287 0x1c194804100ea 0xa631480288307 0x50c0148183035d) (w 0x6420c1c00702e6 0x3ec1c8810f008a 0x5b40068a190986 0x1040aa8a150a32))) (q (q (w 0x1f82022c18302de 0x245c487889101ca 0x60c02280291246 0x5cc00780410022) (w 0xbac27581688053 0x3b2022c373173a 0x184022806701a6 0x10403a80110242)) (q (w 0xbec194806f02e6 0x3423580070a0e 0x5bc01485050a02 0x18a41fb8892808b) (w 0x13143c186cb02ae 0xca40148507008a 0x1bc008816f000e 0xa60658804800f))))) (q (q (q (q (w 0x1f8a022c0110fc2 0x11602286290096 0x243c3f083a90029 0x1ef41d481c0802b) (w 0x5431489110fc6 0x2cf424b8457015e 0x11427381b50a36 0x442f987810dfa)) (q (w 0x56003804100de 0x32022c01106d1 0x141428080678812 0x136c00640e5892e) (w 0x434204851908c2 0x285400640ed8952 0x3be24b80ef0266 0x3ee5a380e3026d))) (q (q (w 0x52086c01104d5 0x243a00ac00701da 0x2494488410f924a 0x1de4494810f0c52) (w 0x10403780110be6 0x43c07280ae821f 0x1e00a84f3000e 0x56411805b0f75)) (q (w 0xa241b780cd0485 0x1a7c0b9890f03ee 0x17c00885f30f06 0x1bc020810d00ae) (w 0x1d40038017008a 0x31c066880681cb 0x24440fb828906de 0x15c02f80e50c52)))) (q (q (q (w 0x17cc3c1869f02e6 0x5c022804100de 0x3960868075000e 0x31c26481050239) (w 0x11cc1b9851b0092 0x252c0b98261002a 0x1bc00885f30ef6 0x43400b80450082)) (q (w 0x1c03a812101ca 0xdcc0638806802b 0x48400a8629019a 0x1c00b804502e6) (w 0x30c354401580ea 0xdc2d9823f0562 0x3e40fb82cb05a2 0x243c0f28305014e))) (q (q (w 0x1b2c34f8923122e 0xde02f85f30f06 0x7a411f82b10ad5 0x3e40fb82cb074e) (w 0x24440f28305014e 0x17c01b86291236 0x3c0728329002a 0x1e0c34f86cb02e6)) (q (w 0x442f987791302 0x5c022804100de 0x560868075000e 0xde49181ed0111) (w 0x7dc0f4823f0271 0x244441281e5060a 0x17c01b86291236 0x26043c1869f0d96)))))))) (q (q (q (q (q (q (w 0x1bc00885f30ef2 0x1c00b80450082 0x54283810d00ea 0x90c1b9408982de) (w 0x243c4838a3f0026 0x442f98173001e 0x484208804100de 0x1d40448061000e)) (q (w 0x542828501001a 0x7ac05d401382de 0x17d414982d107f6 0x242443f80e90a42) (w 0x4c3148911104a 0x15c0308329041e 0x141c00684110112 0x1bf400a85050a02))) (q (q (w 0x1b2c4a587471302 0x1e0c3bd87790f02 0x1040b781730be6 0x5c022806f001e) (w 0x80c0868075000e 0x5545744007800e 0x2012009c00702de 0x4c14d401581b2)) (q (w 0x5cc003807506c6 0x48400481128027 0x260838371007a 0x12a408380710061) (w 0x1de449489248063 0x2bc018803d898a 0x12a4076815b09e6 0x1c161806f0fc2)))) (q (q (q (w 0x44487801308ea 0xa61b180288083 0x125c50a81d900cd 0x44014804080af) (w 0x2ba020c00700ea 0xc400e84f3007a 0x1bc3f184a901da 0x18a44888013000e)) (q (w 0xd8c02540138082 0x18a40038075003b 0x1a009c0130082 0x1e03a801304aa) (w 0x3428080650285 0xdcc1b8804908d6 0x1c03a81090242 0x364109401382de))) (q (q (w 0x5cc1b68371053a 0x5201ec0750022 0x342358b9d09d6 0xca449b80e307f2) (w 0x1e0c365810d007a 0x5bc50a8013098a 0x1bc0b980450232 0x4640b78ae90022)) (q (w 0x22fa009c0450022 0x46407d80158bd6 0x2bc07684f30022 0x1424006403d80ae) (w 0x13c28940418266 0x1261b88289169a 0x4e022803d0025 0x285450d80a30019))))) (q (q (q (q (w 0x5cc0aa8167007b 0x4c314804502de 0x3fc4c2837080c3 0x42409083730062) (w 0x12a407684090082 0x8c4015880680cb 0x1e41a080e7018a 0x246c34e815f01c2)) (q (w 0x1e0c32486cb0ace 0xae26287791252 0x136c28780910b9d 0x97c2f5890905c6) (w 0xc1c19681cd04a6 0xac449812b0092 0x13143c1877b0d3e 0x10441280650ace))) (q (q (w 0x102401084f3015e 0x11d425480ed00ae 0x114009862900c2 0x1c037807502b2) (w 0x4a414a81728027 0x62010c0110026 0x17cc310801b0196 0x14dc03a835d01ae)) (q (w 0x44491806f000e 0x4c057802108ea 0x840088057002a 0x540148890802b) (w 0x56008801300ea 0x6600980d302e5 0x484365818d1759 0x17cc2f588968043)))) (q (q (q (w 0x15c05780210f06 0x5431480130032 0x1d400e810d00ea 0x6600a86290026) (w 0x16c0398ab50319 0x32c40381db104a 0x18a40098075021a 0x1bc00c8567002a)) (q (w 0x641b180748033 0x4c00a86290096 0xdcc07980a08027 0x1d400380158242) (w 0x6e40b240198026 0x17640b98b57037e 0xd140578a6f00ae 0x43448b832f01d2))) (q (q (w 0x1e0c365890704aa 0x248c2f9877b0e8e 0x11400c85670022 0x1bc03a8013002e) (w 0x2d4264830a803b 0x3bc0b9882b08ae 0x1e0437e877b120e 0x11400c85670be6)) (q (w 0x208c0378013002e 0x119a010c0750022 0x84057809d0036 0x17c003853706ba) (w 0x4449185f30ef2 0x5c02280190ace 0x7403780750026 0x1d40098255021a)))))) (q (q (q (q (q (w 0xd6c177824a8037 0x28e404983c1034a 0x4c09f801a803b 0x15a4128801c8037) (w 0x17640ee824d1212 0x5dc0748a6f05a2 0x48c484401d8652 0x744128507027e)) (q (w 0x434003805702e6 0x1d1c4a587830d96 0x18a412a85f30ef6 0x11400c85670036) (w 0x1bc03a8013002e 0x1c1018150800f 0x18a440380c706de 0x1e03a80130036))) (q (q (w 0x5c00d86290105 0x5e40ae80750026 0x4c00d8629000e 0xa740508268800f) (w 0x2ad402d8825056a 0x642b38017008a 0x4c12a810d00de 0x18a403a80070546)) (q (w 0x3340bc40078036 0x5c0228007100e 0x6c31480750026 0x4e2528b16800f) (w 0x47c28f842d0019 0x3200cc49b0716 0x924009811f08a2 0x2c4400c816f094a)))) (q (q (q (w 0x1d405581210ba2 0x241a00dc00708de 0x760ab890f0102 0x15ec00e862902cd) (w 0x13ac21380c1028a 0x6408f851f001a 0x5cc24d81d30716 0x94086846f02de)) (q (w 0x1d400383c90022 0x14448440218036 0x74314824f1236 0x34228830d0ae2) (w 0x2dcc2f5811f0082 0x8425282490026 0x94007810d0036 0x1d41ae801108de))) (q (q (w 0x1ef2007c0070792 0x6433582570472 0xabc17a87830b5e 0x244407481e50aba) (w 0x11bc01b8629104a 0x94086816f03a6 0x11400383c90022 0x6c03a800f002e)) (q (w 0x26c517807c8023 0x8c1dc8103028e 0x6c0088571029e 0x1c0b7846f0936) (w 0x1e03a800f002e 0x1e003800f0405 0x3e03d84af0279 0x2422008c2ab0215))))) (q (q (q (q (w 0x4e4708911041a 0x88a00cc4a302fd 0x179c0a5401b8bba 0x1f7c02b81ac803b) (w 0x7e00f826c8043 0xf2011c0cb1005 0x10c12b4025893e 0x97412f803b0162)) (q (w 0xcdc1b88353039a 0x76c011402988e6 0x15c13888ec8057 0xee06c88ec806f) (w 0x229a01ec09911d9 0x9401b404383b6 0x9cc48840218042 0xde0b18020804b))) (q (q (w 0x11607f81d1038d 0x239a024c5e10041 0x12e017814d01a6 0x146069805911e1) (w 0x12c02880d311c9 0x220c1b181ae80a3 0x15e42f0805101a6 0x1f241b187be80a3)) (q (w 0x1f5c3e9806901b2 0x178402580510fc6 0x8409382150af2 0x17840e74037806e) (w 0x23c201bc021006e 0x84024801b01a6 0x18ac3f04049806e 0xdc02487e30bba)))) (q (w 0x96c09d40378042 0x1a443d81150bee 0x22ac44d85df113e 0x128c01788991142) (w 0x642f0801b000a 0x93 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150485880551573741653),(1,138546787024920),(2,16711688345),(3,121),(4,69521204490580214041395353),(5,117658012811350),(6,14631420108),(7,13490135080),(8,11363757329598632009769),(9,881482829618434683717688926249),(10,127006545444904),(11,12953264180),(12,136903627317288),(13,16711147585),(14,1117009814100049985),(15,139104865493112),(16,136353871233077),(17,1116978477548347417),(18,138553900974145),(19,990910679572619397),(20,106115154444433),(21,9150454342707248013337),(22,14295220324),(23,2040039),(24,117110270533672),(25,16979255381),(26,1116978479696379989),(27,118207701516341),(28,125732122491488924701327367),(29,1117009263873925149),(30,9150539929794080866358),(31,16712015912),(32,1004421478455279775),(33,1116980129299365952),(34,70126183859674299409661992),(35,963870386418819095),(36,9187446932588672835637),(38,1071982619355644077),(41,106113543675944),(42,1117015317564457080),(49,3800484190580992712726),(53,9150490368207477612664),(54,1117014217918627960),(56,117108257103912),(59,8117540287063729971332),(63,7379346223155702169641),(66,9150301217023463555192),(69,16711360552),(70,62871669684270893469147278),(71,389300641935207681905832873525591345864708),(74,1117014217448464504),(75,3800421132487614603289),(76,9150454339408713392182),(77,14765719697),(79,131407076245678),(82,139104865665144),(84,623991299749632836744430034969),(86,1117015316825890936),(89,1135037413527748797),(91,2072663),(92,2072628),(94,31133566511758590756855849),(95,30830781623002576042795014),(99,106115556941876),(104,117111142981785),(110,69824827531329),(111,2194779064678083270399406005850651511393993872040716713988),(118,14899912857),(122,14648255077280829923332),(123,89467631891887675096342536),(128,16913473660),(131,118759537975443),(136,819752450168766505),(139,9187442435588127891481),(141,116556621840449),(144,12953460776),(146,106114684649631),(147,16712007895),(150,1135037413527888044),(152,127007486189734),(153,120411020501151),(154,389329884951174371177438964367626783047694),(159,1876020),(160,9150296695277598728245),(164,128108607766600),(165,1135043454063018049),(166,136896043286552),(169,257522661737848336671320621092),(172,548888),(176,106115154247704),(180,9298010295745312423989),(181,14295441558),(184,31133566489222998286213145),(189,959378884239335556),(190,16711753881),(191,16711876648),(192,2630071402835252347068176785925259132178731208925130047492),(196,8322482228),(197,136904834859108),(199,118761551274129),(204,12953551023),(207,4685864846376405737503),(209,106114684592287),(212,14899814553),(216,14765719759),(218,122060287942813),(226,139101711081625),(230,106115691372716),(234,14430150857),(240,1121513969188003924),(249,14698487961),(250,8322211925),(252,127005875159175),(255,1135011021691519029),(257,1744948),(260,2039860),(262,107598198429891477224464425),(266,16711688264),(270,257515709381282286892631638024),(274,1116998269227999352),(275,572004985123258399),(277,136899398795288),(284,10330361345906179227665),(291,136347831435329),(294,881516071277998935079553409065),(297,12819341489),(298,12953509940),(299,130857722978449),(300,136352327770232),(304,12953313332),(305,227059285344343),(306,572004985123160095),(307,1117010918578036856),(315,139102448975956),(319,1135025867581939868),(323,109959551975489),(327,127007486189744),(338,11363649245956488470569),(348,1071984268623224977),(355,402911604467305548626650698080924291088388),(367,1072164276793168497290850508841),(368,127008962633926),(381,105015575683230),(382,711652309847171095),(388,255046176679795873351960272937),(393,257515709381291294091886379016),(395,1062972121566273712),(406,12953551031),(431,3948067158065498464297),(433,12953510045),(464,136347764326487),(478,127007083143303),(516,14497259725),(544,106114684666013),(563,1860038328989442073),(650,9150634525732254580777),(731,1648378493358686254),(803,3514711),(827,3514655),(861,3416373),(869,3547447),(893,3481929),(911,963870386419851397),(939,1878068121399910453),(962,126034354072493372836585513),(970,9150409303414520447096),(1171,28412966809682178847457288),(1175,38385424085766964454301704),(1180,11437373172956055117855),(1216,3383655),(1257,136904768675993),(1278,2040009),(1288,14899937487),(1291,118761216123037),(1314,1540282755445891091),(1319,118759538024601),(1381,106115624304785),(1395,9150566960191495512184),(1396,118761685704857),(1435,11437553313092724842521),(1446,14295441544),(1463,16712007893),(1467,1540281106178498585),(1482,954873076997595161),(1485,116558701961241),(1495,1540300897387798553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2714885 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x260416f8ae91125 0x4c484874f0e8a 0x244448d88f10bbe 0xbc00c85e10092) (w 0x16044e940138946 0x4e01080370026 0x6600983a111f1 0x1f7a010c2a90051)) (q (w 0x8a014c8a70056 0x4d2011c88f06c6 0x1d942db822904ea 0x291431380f50cda) (w 0x191c3ce80cf16ee 0xe9436486cb0cee 0x67c0658345166e 0xae27e85f901d6))) (q (q (w 0x4c47c80290281 0x8e3ef88a70046 0x292014c45300d9 0x91c00c40378026) (w 0x4f2011c0230033 0x126255810700d6 0x1c42548085026d 0x2d3403b851e8097)) (q (w 0x14625484e700e2 0x200c17d804b0075 0x7c1b882eb02d2 0x229c011812106e6) (w 0x14c00088ec8097 0x229c007804b00a2 0x3e011801311f2 0x4cc28f81b115cd)))) (q (q (q (w 0x3e00c800e8097 0xb0c01180310079 0xdc48f8259001e 0x134014808c801f) (w 0x16bc15484730136 0x23c31389050f72 0x19dc3ce82a50022 0x1b2436580d50d76)) (q (w 0x3f41a289390d8a 0xc1c27980ad1042 0x102448f80ed0bf2 0x23e448988c5003e) (w 0x8c254800f0026 0x7445340119006 0x8a00ec0110033 0x1c7c0bd402982d6))) (q (q (w 0x139c25484090096 0x4c014801d01a2 0x764908023111e 0x248400080dd0085) (w 0x7447680d91006 0x892000c01311f2 0x416180230132 0x4c47c892103ea)) (q (w 0x8c254801d91da 0x229c31583a08053 0x17342f585148063 0x240e6825304be) (w 0x6c404f809911da 0xcb400780290586 0x2021c0010046 0xc5a004c0230012))))) (q (q (q (q (w 0x23b4076806d0a1e 0x734129825f0132 0xcb40ff80430012 0x2dc48f862b114e) (w 0xb0c011801311f2 0x2649080290002 0x9c3ca81f900fd 0xb0c007803d027a)) (q (w 0x1a52013c0230002 0x173c07b813704c6 0x112c17089050166 0x1b4279850f08a2) (w 0x4c47c80ed0812 0x8c000832d11ba 0x2dc0148027003a 0x1ee402e801311f2))) (q (q (w 0x247c11288dd001e 0x248400988f9016e 0x740108224803b 0x248400480b7123e) (w 0x26000801311f2 0x400483630031 0x7606e88ec8033 0x229c00988f90032)) (q (w 0x2484000800906c6 0x229c008803a8003 0x29448f88030c56 0x223a004c9210026) (w 0x42578009149e 0x4444740098046 0x7cc286827f0092 0xdc48f862b114e)))) (q (q (q (w 0x425780090352 0x2600989210046 0x4601181a90001 0x12bc0088a170159) (w 0x8c000800908de 0x4c4088828e8023 0x189c29d890d077a 0x1d5c323879d0912)) (q (w 0x24e436286c90d96 0x143444780fd068a 0x18ac45381f306c6 0x4441084fd0352) (w 0x240e2891f0bf2 0x2484000800f0046 0x228a000c01311f2 0x227a004c7db000a))) (q (q (w 0x226a007c7d7000a 0x1f52008c7d3000a 0x1444c400b8016 0x178447140058fa2) (w 0x11200cc0010026 0x860d18125045e 0x200cc0d30031 0x14c5cd40238bba)) (q (w 0x239c1d4819f102e 0x410a8019005e 0x129c0f0888311e2 0x9e000801302fe) (w 0xfc0138b6f1135 0x2013c0d30002 0x40408d80298bc2 0x34c00080270046)))))) (q (q (q (q (q (w 0x102402081b4804f 0x239c40e87fd094e 0x2224069802b0196 0xbc00c80230152) (w 0x1472011c0270002 0x220c2798457094e 0x17c06989270626 0xae04b83a90abe)) (q (w 0x4cc0208a110019 0x220a006c4a70812 0x11c006803781a6 0x9c04b80130056) (w 0x1e9a015c0010032 0x65c0cd87ed031e 0xdc253800d101a 0x9c01180970056))) (q (q (w 0x2262006c0010032 0x4006821513fa 0x3400d8000801b 0x40178910801b) (w 0x25c449401b801a 0x3401380190036 0xb40b888928047 0x6c013800d0032)) (q (w 0x344fe8b94801b 0x2006c0010046 0xa4009800d022e 0x40178024801b) (w 0x9dc08d81008033 0x3400080290022 0x6e2ef80008023 0x86161802105f9)))) (q (q (q (w 0x18c01081610f91 0x1f2c090801b0fae 0x1f6401f80110016 0x401780130116) (w 0x3743f14021801a 0x4401080010116 0x86009800d0016 0x1d143a681e70301)) (q (w 0x134406480db02a6 0xe1c0de820d0a42 0x157c00d800f017a 0x7d40008009029a) (w 0x34010800b0022 0x6c48440098026 0x2400581f50c56 0x3e009800d0022))) (q (q (w 0xcc00783090031 0x2c00880090042 0x2200cc013001a 0x2c00881f50c56) (w 0x343f1800d0026 0x4f402782c68037 0x36c3c280390d2e 0x62c1c381bd0192)) (q (w 0x840ac85f70aa6 0x440fa80090602 0x6c25880190016 0x66009800d0002) (w 0x134437c875301bd 0x32406d87850072 0x6f429080bd06be 0xea42af800f070e))))) (q (q (q (q (w 0x8400483010032 0x34005801103ea 0x411580098026 0x5f4002400f801a) (w 0x3c000800d0012 0x140048286800b 0x34005801103ea 0x4007817d0026)) (q (w 0x161048001800e 0x4fa004c0010171 0x1c490400b8002 0x3e0008202801b) (w 0x952008c0010311 0x400140138002 0x6600080c68007 0x5a00dc00104c1))) (q (q (w 0x400a40178002 0x16bc23982b88003 0x1e6c11c86270f72 0x2ebc23386470cce) (w 0x56078834509fa 0x2432010c0050fbd 0x16ec28a4023800a 0xe3158002804b)) (q (w 0x2412013c1e5125d 0xa60058007000a 0xae003862b0021 0x8400b8005114d) (w 0x1102010c02b000e 0xb609080190332 0xd2008c0070021 0x4a40ea88ed04ce)))) (q (q (q (w 0xce01a88ec805f 0xde094802d001e 0x1bec1ea8435017d 0x9c10e81e30cd2) (w 0x3a402f892f025e 0x21c02a4027870e 0x64239851b02ea 0x95c01285d28073)) (q (w 0xbec01c8095025a 0xaa423980191596 0x66c3dc80350016 0x208400788ed004e) (w 0xdc16186070252 0xbc46e802b114e 0x1c01480210022 0x1c01588a70036))) (q (q (w 0x4c453400b800a 0x44003888f0c56 0x2372005c0050016 0x89401682670aca) (w 0x1c00580290022 0x660ea80328027 0x401140258252 0x229c01288dd0aae)) (q (w 0x6446e40018c56 0x4c09480010aca 0xa400880070042 0x2c2a981270016) (w 0x1c00288f88003 0x179c00140018002 0x743ef8017114e 0x1c3ef8017114e))))))) (q (q (w 0x3c47640038002 0x229a005c803019a 0xc003802b006e 0x1c004814a8023) (w 0x243412681488013 0x7942ec87130e8a 0x54132822708ce 0x208427e800f11da)) (q (w 0xc00880010052 0x7c48f85f9111e 0x6c0038009114e 0x260038009114e) (w 0x2401883630015 0x140008003000e 0x5001a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h41 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 Z1891 101),(R u57 Z3118 57)⟩,⟨⟨(R Z270 u5 5),Z4053,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3488⟩,⟨⟨Z533,Z4142,Z533,Z533⟩,Z1513,(R u112 Z2409 112),Z3663⟩,⟨Z742,Z1712,(R u120 Z2690 120),Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R u64 Z3221 64)⟩,⟨⟨(R Z352 u69 69),Z4072,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,Z2257,Z3517⟩,⟨⟨Z561,(R Z4166 u127 127),Z561,Z561⟩,Z1542,(R u57 Z2490 57),Z3721⟩,⟨Z789,Z1763,(R u120 Z2790 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4015 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u37 Z1972 37),Z3326⟩,⟨⟨(R u10 Z462 10),Z4092,(R u10 Z462 10),(R u10 Z462 10)⟩,(R (R (R Z1335 u74 74) u89 89) u92 92),(R u101 Z2304 101),Z3570⟩,⟨Z621,Z1570,(R Z2615 u59 59),Z3773⟩,⟨Z901,Z1811,(R u120 Z2886 120),Z3919⟩⟩,⟨⟨⟨Z162,Z4035,Z162,Z162⟩,(R u85 Z1112 85),(R u120 (R u112 Z2045 112) 120),Z3424⟩,⟨⟨(R u10 Z484 10),(R Z4113 u127 127),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u21 Z1449 21),Z2365,Z3619⟩,⟨(R u10 Z678 10),(R u64 Z1621 64),Z2661,Z3817⟩,⟨Z943,Z1854,(R u122 (R u121 Z2975 121) 122),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1011 u28 28),(R u101 Z1896 101),(R u64 Z3161 64)⟩,⟨⟨Z291,Z4058,Z291,Z291⟩,Z1182,(R (R Z2196 u41 41) u59 59),Z3495⟩,⟨⟨Z542,(R Z4147 u127 127),Z542,Z542⟩,Z1520,(R u112 Z2417 112),Z3670⟩,⟨Z749,Z1727,Z2697,Z3871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u64 Z3265 64)⟩,⟨⟨Z376,Z4077,Z376,Z376⟩,(R u120 Z1228 120),(R u112 Z2262 112),Z3524⟩,⟨Z565,Z1553,Z2551,Z3735⟩,⟨(R Z802 u48 48),Z1773,(R u120 Z2794 120),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R u101 Z1988 101),Z3339⟩,⟨⟨(R u10 Z469 10),Z4099,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1358,Z2329,Z3578⟩,⟨(R Z644 u5 5),Z1577,(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z921,Z1818,(R u120 Z2904 120),Z3924⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u21 Z1133 21),(R u120 Z2049 120),Z3436⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,Z1470,(R u112 Z2369 112),Z3639⟩,⟨Z695,(R (R Z1653 u80 80) u92 92),(R u120 Z2674 120),Z3825⟩,⟨Z954,Z1867,(R u122 (R u121 Z2979 121) 122),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,Z1905,Z3168⟩,⟨⟨Z308,Z4063,Z308,Z308⟩,Z1194,(R (R Z2219 u105 105) u123 123),Z3505⟩,⟨⟨Z546,(R Z4153 u127 127),Z546,Z546⟩,Z1529,(R u112 Z2466 112),Z3696⟩,⟨(R Z772 u80 80),Z1735,(R u37 (R u21 Z2720 21) 37),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3993,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨(R Z403 u80 80),Z4081,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1248 57),(R u112 Z2268 112),Z3545⟩,⟨Z600,Z1558,(R Z2565 u58 58),Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),Z1788,Z2823,Z3907⟩⟩,⟨⟨⟨Z147,Z4024,Z147,Z147⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z3375⟩,⟨⟨(R u10 Z474 10),Z4103,(R u10 Z474 10),(R u10 Z474 10)⟩,(R (R Z1366 u28 28) u59 59),Z2346,Z3601⟩,⟨Z651,Z1584,(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨Z925,(R Z1840 u44 44),(R (R u120 Z2910 120) u128 128),Z3928⟩⟩,⟨⟨⟨Z181,Z4044,Z181,Z181⟩,(R u21 Z1143 21),(R u112 Z2055 112),Z3449⟩,⟨⟨Z522,(R Z4123 u127 127),Z522,Z522⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3645⟩,⟨(R (R Z720 u74 74) u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2679 120),Z3837⟩,⟨Z969,(R u37 Z1875 37),Z3052,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3971,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1036 u92 92),(R u37 Z1910 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z331,Z4067,Z331,Z331⟩,(R u120 Z1215 120),Z2253,Z3510⟩,⟨⟨Z555,Z4159,Z555,Z555⟩,Z1538,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3713⟩,⟨Z779,Z1753,Z2770,Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u37 Z1961 37),Z3321⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4087,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u10 Z1294 10),(R u37 Z2284 37),Z3563⟩,⟨(R (R Z615 u74 74) u92 92),Z1562,Z2595,Z3763⟩,⟨Z896,Z1799,(R Z2830 u56 56),Z3915⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,(R u85 Z1108 85),(R (R Z2032 u48 48) u56 56),Z3412⟩,⟨⟨(R u10 Z478 10),Z4108,(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2354,Z3610⟩,⟨(R Z669 u69 69),Z1596,Z2651,Z3792⟩,⟨(R Z932 u81 81),(R Z1844 u44 44),(R u57 Z2927 57),Z3933⟩⟩,⟨⟨⟨Z185,(R Z4049 u127 127),Z185,Z185⟩,(R u85 Z1156 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3467⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,Z1507,Z2399,Z3653⟩,⟨Z731,(R u37 (R u1 Z1672 1) 37),(R u120 Z2684 120),Z3858⟩,⟨Z982,(R u37 Z1885 37),(R u57 Z3106 57),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,(R u101 Z1892 101),(R u57 Z3124 57)⟩,⟨⟨(R Z272 u5 5),Z4054,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1169 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3489⟩,⟨⟨Z534,Z4143,Z534,Z534⟩,Z1517,(R u112 Z2412 112),Z3665⟩,⟨Z745,Z1723,(R u120 Z2691 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3979,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1044 21),(R u101 Z1933 101),Z3227⟩,⟨⟨Z353,Z4073,Z353,Z353⟩,(R u120 Z1223 120),Z2259,Z3519⟩,⟨⟨Z562,(R Z4167 u127 127),Z562,Z562⟩,Z1545,Z2511,Z3722⟩,⟨Z791,Z1765,(R u120 Z2791 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1080 21),(R u37 Z1973 37),Z3327⟩,⟨⟨(R u10 Z463 10),Z4094,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1341,(R u101 Z2311 101),Z3572⟩,⟨Z622,Z1571,(R Z2616 u59 59),Z3774⟩,⟨Z906,Z1813,(R u120 Z2889 120),Z3920⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,Z1129,(R u112 Z2046 112),Z3427⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R u21 Z1452 21),(R u112 Z2366 112),Z3620⟩,⟨(R u10 Z683 10),(R u64 Z1622 64),Z2662,Z3820⟩,⟨Z944,Z1857,(R u122 (R u121 Z2976 121) 122),(R Z3939 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),(R u101 Z1898 101),(R u64 Z3162 64)⟩,⟨⟨(R Z296 u69 69),Z4059,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,Z2214,Z3496⟩,⟨⟨Z543,Z4149,Z543,Z543⟩,Z1524,Z2421,Z3689⟩,⟨Z750,Z1728,(R u37 (R u21 Z2710 21) 37),Z3872⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1057 21),(R u101 Z1938 101),(R u64 Z3268 64)⟩,⟨⟨Z377,(R Z4078 u127 127),Z377,Z377⟩,(R u57 Z1239 57),Z2264,Z3525⟩,⟨(R u10 Z566 10),Z1554,Z2560,Z3742⟩,⟨(R Z803 u48 48),Z1774,(R u120 Z2795 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1084 21),(R u101 Z1995 101),Z3341⟩,⟨⟨(R u10 Z471 10),Z4100,(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R Z1363 u28 28) u59 59),Z2335,Z3579⟩,⟨Z645,Z1579,(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨Z922,Z1819,(R (R u120 Z2906 120) u128 128),Z3925⟩⟩,⟨⟨⟨Z176,Z4040,Z176,Z176⟩,(R u21 Z1140 21),(R u120 (R u112 Z2051 112) 120),Z3439⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R u85 Z1475 85),(R u112 Z2370 112),Z3641⟩,⟨Z707,(R (R Z1654 u92 92) u128 128),Z2676,Z3830⟩,⟨Z956,Z1869,(R u122 (R u121 Z2980 121) 122),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R u37 Z1906 37),(R u64 Z3172 64)⟩,⟨⟨Z317,(R Z4064 u127 127),Z317,Z317⟩,Z1199,(R (R Z2220 u105 105) u123 123),Z3506⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,Z1530,(R u112 Z2472 112),Z3707⟩,⟨(R Z773 u80 80),Z1750,(R u101 (R u85 Z2736 85) 101),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3995,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),Z1957,Z3317⟩,⟨⟨(R Z404 u80 80),Z4082,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1251 57),Z2269,Z3547⟩,⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z1559,(R Z2567 u58 58),Z3754⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,Z2824,Z3908⟩⟩,⟨⟨⟨Z149,Z4026,Z149,Z149⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z3384⟩,⟨⟨(R u10 Z475 10),Z4104,(R u10 Z475 10),(R u10 Z475 10)⟩,(R Z1367 u59 59),Z2347,Z3604⟩,⟨Z654,Z1585,Z2647,Z3786⟩,⟨Z929,Z1841,(R (R u120 Z2911 120) u128 128),Z3929⟩⟩,⟨⟨⟨Z182,Z4045,Z182,Z182⟩,(R u21 Z1144 21),(R u120 (R u112 Z2057 112) 120),Z3458⟩,⟨⟨Z524,Z4125,Z524,Z524⟩,Z1500,Z2382,Z3647⟩,⟨(R Z721 u80 80),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2680 120),Z3840⟩,⟨Z971,(R u37 Z1876 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u92 92),(R u37 Z1911 37),(R u64 Z3213 64)⟩,⟨⟨Z332,Z4068,Z332,Z332⟩,Z1216,(R u112 Z2254 112),Z3512⟩,⟨⟨Z558,(R Z4160 u127 127),Z558,Z558⟩,Z1539,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3716⟩,⟨Z782,Z1754,Z2771,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1969 37),Z3322⟩,⟨⟨(R u1 Z417 1),Z4088,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u10 Z1296 10),(R u37 Z2285 37),Z3564⟩,⟨(R (R Z616 u80 80) u92 92),Z1563,Z2606,Z3765⟩,⟨Z897,Z1800,(R u120 Z2838 120),Z3916⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,(R u85 Z1109 85),(R (R Z2035 u48 48) u56 56),Z3415⟩,⟨⟨(R u10 Z479 10),Z4109,(R u10 Z479 10),(R u10 Z479 10)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u112 Z2356 112),Z3612⟩,⟨(R Z670 u69 69),(R Z1605 u127 127),Z2655,Z3810⟩,⟨(R Z934 u81 81),Z1846,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3934⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,(R u85 Z1157 85),(R (R Z2165 u74 74) u105 105),Z3469⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,Z1510,Z2400,Z3656⟩,⟨Z734,(R u37 (R u1 Z1678 1) 37),(R u120 Z2685 120),Z3859⟩,⟨(R Z983 u81 81),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,(R u101 Z1894 101),Z3129⟩,⟨⟨Z284,Z4055,Z284,Z284⟩,(R u85 Z1170 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3491⟩,⟨⟨Z539,Z4145,Z539,Z539⟩,Z1518,(R u112 Z2413 112),Z3666⟩,⟨Z747,Z1724,(R u120 Z2692 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3980 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),Z3231⟩,⟨⟨Z359,Z4074,Z359,Z359⟩,Z1225,(R u112 Z2260 112),Z3521⟩,⟨Z563,Z1546,Z2541,Z3724⟩,⟨(R Z800 u48 48),Z1770,(R u120 Z2792 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),(R u101 Z1985 101),Z3328⟩,⟨⟨(R u10 Z465 10),Z4097,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1353,(R u101 Z2317 101),Z3574⟩,⟨(R Z640 u5 5),Z1572,(R Z2618 u59 59),Z3775⟩,⟨Z908,Z1814,(R u120 Z2897 120),Z3922⟩⟩,⟨⟨⟨Z172,Z4037,Z172,Z172⟩,(R u21 Z1130 21),(R u120 Z2047 120),Z3428⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,(R u21 Z1456 21),(R u112 Z2367 112),Z3632⟩,⟨(R u10 Z684 10),(R Z1627 u28 28),Z2663,Z3821⟩,⟨Z945,Z1865,(R u122 (R u121 Z2977 121) 122),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1014 u28 28),(R u101 Z1901 101),Z3166⟩,⟨⟨(R Z298 u69 69),Z4060,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1188,(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,Z1526,(R Z2434 u127 127),Z3690⟩,⟨Z763,Z1729,(R u37 (R u21 Z2716 21) 37),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u64 Z3271 64)⟩,⟨⟨Z398,Z4079,Z398,Z398⟩,(R u57 Z1242 57),(R u112 Z2266 112),Z3534⟩,⟨(R u10 Z567 10),Z1556,(R Z2562 u58 58),Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z2804,Z3905⟩⟩,⟨⟨⟨Z139,Z4022,Z139,Z139⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z3351⟩,⟨⟨(R u10 Z472 10),(R Z4101 u127 127),(R u10 Z472 10),(R u10 Z472 10)⟩,(R (R Z1364 u28 28) u59 59),Z2336,Z3589⟩,⟨Z647,Z1580,(R Z2643 u113 113),Z3782⟩,⟨Z923,Z1822,(R (R u120 Z2907 120) u128 128),Z3926⟩⟩,⟨⟨⟨Z178,Z4042,Z178,Z178⟩,(R u21 Z1141 21),(R u112 Z2052 112),Z3445⟩,⟨⟨Z520,Z4121,Z520,Z520⟩,(R u85 Z1481 85),(R u112 Z2371 112),Z3642⟩,⟨(R (R Z718 u74 74) u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),Z2677,Z3833⟩,⟨Z959,Z1870,(R u122 (R u121 Z2981 121) 122),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3969,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1027,(R u37 Z1907 37),Z3178⟩,⟨⟨(R Z323 u5 5),Z4065,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1206 u56 56),(R (R Z2222 u105 105) u123 123),Z3508⟩,⟨⟨Z548,Z4157,Z548,Z548⟩,Z1536,(R (R u112 Z2482 112) u128 128),Z3708⟩,⟨(R Z775 u80 80),Z1751,(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z3318⟩,⟨⟨(R Z405 u80 80),Z4083,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1256,Z2273,Z3559⟩,⟨(R (R Z613 u74 74) u80 80),Z1560,(R Z2590 u113 113),Z3756⟩,⟨Z883,Z1796,(R Z2827 u56 56),Z3910⟩⟩,⟨⟨⟨Z151,Z4027,Z151,Z151⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z3385⟩,⟨⟨(R u10 Z476 10),Z4106,(R u10 Z476 10),(R u10 Z476 10)⟩,(R (R Z1388 u89 89) u92 92),Z2348,Z3608⟩,⟨(R Z666 u69 69),Z1587,Z2649,Z3789⟩,⟨(R Z930 u81 81),(R Z1842 u44 44),(R u57 Z2923 57),Z3930⟩⟩,⟨⟨⟨Z183,Z4047,Z183,Z183⟩,(R u21 Z1145 21),Z2117,Z3463⟩,⟨⟨Z525,Z4126,Z525,Z525⟩,Z1501,Z2394,Z3651⟩,⟨(R (R Z723 u74 74) u80 80),Z1659,Z2681,Z3841⟩,⟨Z972,(R u37 Z1879 37),(R u122 Z3092 122),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3974,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1039 u92 92),(R u37 Z1912 37),(R u64 Z3214 64)⟩,⟨⟨Z335,Z4069,Z335,Z335⟩,(R u120 Z1217 120),(R u112 Z2255 112),Z3514⟩,⟨⟨Z559,(R Z4161 u127 127),Z559,Z559⟩,Z1540,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3718⟩,⟨Z785,Z1760,(R Z2776 u56 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4011,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u37 Z1970 37),Z3323⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u10 Z1305 10),(R u37 Z2290 37),Z3568⟩,⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z1565,Z2607,Z3767⟩,⟨Z898,Z1801,(R u120 Z2839 120),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z160,(R Z4033 u127 127),Z160,Z160⟩,(R u85 Z1110 85),(R u112 Z2042 112),Z3417⟩,⟨⟨(R u10 Z480 10),Z4111,(R u10 Z480 10),(R u10 Z480 10)⟩,(R (R Z1393 u89 89) u123 123),(R u112 Z2358 112),Z3613⟩,⟨Z671,Z1606,Z2656,Z3813⟩,⟨Z936,Z1849,(R u122 (R u121 Z2973 121) 122),Z3935⟩⟩,⟨⟨⟨Z188,Z4051,Z188,Z188⟩,(R u85 Z1166 85),Z2170,Z3470⟩,⟨⟨Z531,(R Z4132 u127 127),Z531,Z531⟩,Z1511,Z2401,Z3658⟩,⟨Z735,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3861⟩,⟨(R Z985 u81 81),(R u101 Z1889 101),(R u57 Z3112 57),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3960 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u101 Z1895 101),Z3158⟩,⟨⟨Z288,Z4057,Z288,Z288⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3493⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,Z1519,(R u112 Z2415 112),Z3668⟩,⟨Z748,Z1726,Z2693,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1048 21),(R u101 Z1936 101),(R Z3237 u59 59)⟩,⟨⟨Z375,Z4076,Z375,Z375⟩,(R u120 Z1226 120),(R u112 Z2261 112),Z3522⟩,⟨Z564,Z1551,Z2547,Z3733⟩,⟨(R Z801 u48 48),Z1771,(R u120 Z2793 120),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4019,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1082 21),(R u101 Z1986 101),Z3331⟩,⟨⟨(R u10 Z466 10),Z4098,(R u10 Z466 10),(R u10 Z466 10)⟩,Z1355,(R (R Z2325 u105 105) u125 125),Z3577⟩,⟨(R Z643 u5 5),Z1575,(R Z2619 u59 59),Z3776⟩,⟨Z920,Z1817,(R u120 Z2901 120),Z3923⟩⟩,⟨⟨⟨Z174,Z4038,Z174,Z174⟩,(R u21 Z1131 21),(R u112 Z2048 112),Z3432⟩,⟨⟨Z516,Z4117,Z516,Z516⟩,(R u21 Z1462 21),(R u112 Z2368 112),Z3635⟩,⟨(R u10 Z690 10),Z1634,Z2667,Z3823⟩,⟨Z946,Z1866,(R u122 (R u121 Z2978 121) 122),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1015 u28 28),(R u101 (R Z1904 u69 69) 101),Z3167⟩,⟨⟨Z305,Z4062,Z305,Z305⟩,Z1193,(R Z2218 u105 105),Z3501⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,Z1527,(R u112 Z2463 112),Z3694⟩,⟨Z766,Z1732,(R u37 (R u21 Z2719 21) 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R u64 Z3277 64)⟩,⟨⟨(R Z401 u80 80),Z4080,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1245 57),(R u112 Z2267 112),Z3543⟩,⟨(R (R Z590 u28 28) u44 44),Z1557,(R Z2563 u58 58),Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2806,Z3906⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,Z1102,(R u101 Z1997 101),Z3372⟩,⟨⟨(R u10 Z473 10),(R Z4102 u127 127),(R u10 Z473 10),(R u10 Z473 10)⟩,(R (R Z1365 u28 28) u59 59),Z2339,Z3598⟩,⟨Z648,Z1582,(R (R Z2644 u113 113) u123 123),Z3783⟩,⟨Z924,(R Z1839 u44 44),(R (R u120 Z2909 120) u128 128),Z3927⟩⟩,⟨⟨⟨Z180,Z4043,Z180,Z180⟩,(R u21 Z1142 21),(R u120 (R u112 Z2054 112) 120),Z3446⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,(R u85 Z1487 85),Z2375,Z3644⟩,⟨(R (R Z719 u74 74) u80 80),(R (R Z1656 u80 80) u128 128),(R u120 Z2678 120),Z3835⟩,⟨Z962,(R u37 Z1873 37),(R u122 (R u121 Z2982 121) 122),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3970,Z35,Z35⟩,Z1034,(R u37 Z1908 37),(R Z3183 u58 58)⟩,⟨⟨(R Z326 u5 5),Z4066,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1213,(R u112 Z2250 112),Z3509⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1537,(R u112 (R Z2483 u80 80) 112),Z3712⟩,⟨Z778,Z1752,Z2753,Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4001,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1068 85),(R u37 Z1960 37),Z3319⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4084,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1288,(R u37 Z2278 37),Z3560⟩,⟨(R (R (R Z614 u74 74) u80 80) u92 92),Z1561,Z2594,Z3757⟩,⟨Z894,Z1797,(R Z2829 u56 56),Z3913⟩⟩,⟨⟨⟨Z157,Z4029,Z157,Z157⟩,(R u85 Z1107 85),Z2011,Z3399⟩,⟨⟨(R u10 Z477 10),Z4107,(R u10 Z477 10),(R u10 Z477 10)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2353 u48 48),Z3609⟩,⟨(R Z668 u69 69),Z1591,Z2650,Z3791⟩,⟨(R Z931 u81 81),(R Z1843 u44 44),(R u57 Z2925 57),Z3932⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z1154,(R u10 Z2135 10),Z3465⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,Z1506,Z2395,Z3652⟩,⟨Z724,(R u37 (R u1 Z1666 1) 37),Z2682,Z3854⟩,⟨Z980,(R u37 Z1880 37),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3976,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R u64 Z3219 64)⟩,⟨⟨(R Z349 u69 69),Z4071,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1219,(R u112 Z2256 112),Z3515⟩,⟨⟨Z560,Z4165,Z560,Z560⟩,Z1541,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3719⟩,⟨Z788,Z1761,(R Z2777 u56 56),Z3892⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u37 Z1971 37),Z3325⟩,⟨⟨(R u10 Z460 10),Z4090,(R u10 Z460 10),(R u10 Z460 10)⟩,(R (R Z1310 u28 28) u58 58),(R Z2299 u41 41),Z3569⟩,⟨Z619,Z1566,Z2613,Z3769⟩,⟨Z899,Z1808,(R Z2858 u127 127),Z3918⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R u85 Z1111 85),(R u120 Z2043 120),Z3418⟩,⟨⟨(R u10 Z481 10),Z4112,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1447,(R u112 Z2359 112),Z3616⟩,⟨(R u10 Z677 10),(R u64 Z1610 64),Z2657,Z3816⟩,⟨Z941,Z1852,(R u122 (R u121 Z2974 121) 122),Z3937⟩⟩,⟨⟨⟨Z190,Z4052,Z190,Z190⟩,(R u85 Z1167 85),Z2188,Z3471⟩,⟨⟨Z532,Z4141,Z532,Z532⟩,Z1512,(R Z2406 u48 48),Z3661⟩,⟨Z736,(R u101 (R u65 Z1698 65) 101),Z2687,Z3862⟩,⟨(R Z988 u81 81),(R u101 Z1890 101),(R u57 Z3117 57),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
