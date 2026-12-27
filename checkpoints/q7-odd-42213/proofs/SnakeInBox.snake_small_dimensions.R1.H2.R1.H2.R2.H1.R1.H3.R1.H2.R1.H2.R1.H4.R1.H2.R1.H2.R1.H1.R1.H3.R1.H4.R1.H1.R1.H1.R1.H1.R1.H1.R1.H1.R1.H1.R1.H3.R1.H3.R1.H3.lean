import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2751606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136353804124246) (lf 155653) (lf 155653)) (lf 12953460881) (lf 123709085573321) (lf 2007267)) (node (lf 1187857) (lf 16845856923) (lf 119311441666201) (lf 69826438225983)) (node (lf 7969714099905612644488) (lf 35738356260913) (lf 1008928926708973774) (lf 3211591)) (node (lf 126456052433063) (lf 468418346611163204) (lf 8121032805) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 139654889193596) (lf 13221666949) (lf 13221666949)) (lf 4026966066) (lf 6107603027) (lf 16712114389)) (node (lf 10403111059) (lf 68723570810925) (lf 6376087579) (lf 3252619)) (node (lf 35736342732817) (lf 42336097181701) (lf 6913040483) (lf 3211615)) (node (lf 1532077) (lf 745551) (lf 68726792429613) (lf 2031736))) (node (node (lf 13355901063) (lf 12282388631) (lf 5704925252) (lf 16577781975)) (node (lf 117110136283269) (lf 139100905971869) (lf 16980336797) (lf 3326241)) (node (lf 123708011454609) (lf 125907840311429) (lf 9003074085041039229092) (lf 83572547584016)) (node (lf 15906349229) (lf 13758931085) (lf 1648378493358686254) (lf 125356540198966))) (node (node (lf 110510650499205) (lf 105565331554456) (lf 119311441649815) (lf 16980598971)) (node (lf 118207768879239) (lf 11732696719620923932726) (lf 69825498701915) (lf 3309873)) (node (lf 98967590576260) (lf 127007486189767) (lf 127008828350631) (lf 105563317338136)) (node (lf 12819226791) (lf 14027448463) (lf 15906513073) (lf 123158724870216)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 3959857203) (lf 14027448465) (lf 2023651)) (node (lf 6493974569610265067656) (lf 35738222026781) (lf 123709622493337) (lf 69826371108926)) (node (lf 119857237680274) (lf 35738289143856) (lf 53332689952801) (lf 3162443)) (node (lf 7046750245) (lf 114912455614661) (lf 136904835916005) (lf 136349911810076))) (node (node (lf 1543577607) (lf 12685058213) (lf 6107586579) (lf 16980549813)) (node (lf 86321931657363) (lf 95509714830349899919622172) (lf 2056411) (lf 3350935)) (node (lf 53328528744465) (lf 55531042086981) (lf 1876069) (lf 3342691)) (node (lf 3288703013) (lf 1794255) (lf 15906676941) (lf 105565196386356))) (node (node (lf 40133852209159) (lf 105015642742935) (lf 14564368533) (lf 16712114393)) (node (lf 7822230220957885309060) (lf 9298010295745849426076) (lf 16980385997) (lf 3326245)) (node (lf 3557138469) (lf 1026937276964839556) (lf 9003074085041038983332) (lf 109960827043856)) (node (lf 4228259887) (lf 5436465223) (lf 16040911023) (lf 139650191573046))) (node (node (lf 9887797121270329483268) (lf 136352328237208) (lf 9076798002144061571222) (lf 1144052860663316666)) (node (lf 819738705199775878) (lf 106115691405495) (lf 69825364451415) (lf 3195197)) (node (lf 3691372583) (lf 127007083520135) (lf 8781695141208057757862) (lf 123155503644696)) (node (lf 8781505959783715618958) (lf 16040845519) (lf 130857723101360) (lf 138551887888456)))) (node (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 11289668611578937106450) (lf 15101206733) (lf 2056403)) (node (lf 7674638256168252850312) (lf 68723570860061) (lf 136904298930377) (lf 1148555360443547838)) (node (lf 33537319477275) (lf 12953575601) (lf 53332622835744) (lf 3342667)) (node (lf 26390829498376) (lf 119311039013061) (lf 136904835915977) (lf 1490998))) (node (node (lf 4764917767) (lf 34638307680279) (lf 14295916691) (lf 9298276040562678857908)) (node (lf 117110136283283) (lf 139100906021045) (lf 14967070875) (lf 3211543)) (node (lf 10625756967207516209168) (lf 11953940565911115702276) (lf 486445941139456068) (lf 3342701)) (node (lf 7315234853) (lf 7315529805) (lf 15906480301) (lf 125356405981236))) (node (node (lf 1677860873) (lf 16711606453) (lf 52232641470487) (lf 8523849851)) (node (lf 30238247673863) (lf 69823350956091) (lf 14295867549) (lf 3195179)) (node (lf 6778298373) (lf 47833655336967) (lf 61029808365607) (lf 125353990062096)) (node (lf 7449468967) (lf 7449731143) (lf 140203773452495) (lf 123158187999296))) (node (node (lf 112709673787525) (lf 4094124083) (lf 123709622509781) (lf 8389607484)) (node (lf 18143619768329) (lf 140200686117039) (lf 12913288357382577635406) (lf 3211583)) (node (lf 6912663591) (lf 127008023044231) (lf 1908841) (lf 138548666662936)) (node (lf 4362477613) (lf 1712209) (lf 1007699) (lf 125358553464916)))) (node (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 12550856883) (lf 14027399313) (lf 1728691)) (node (lf 3422740499) (lf 35738221912093) (lf 8265118743802991411352) (lf 3162371)) (node (lf 1318945) (lf 869299194305052832) (lf 15101272225) (lf 3342673)) (node (lf 57177826164744) (lf 8560262138234951729288) (lf 16712016073) (lf 1753174))) (node (node (lf 13355786375) (lf 34088551858198) (lf 981902380739747986) (lf 16712130743)) (node (lf 117108257235077) (lf 139101174472877) (lf 16980386011) (lf 3277083)) (node (lf 106113677893777) (lf 125908377215173) (lf 130307497681061) (lf 3342703)) (node (lf 15906250925) (lf 1712333) (lf 1135037413527748780) (lf 109963377180726))) (node (node (lf 84122371432583) (lf 12953493657) (lf 47834259308566) (lf 8523833403)) (node (lf 47832446984199) (lf 69823216705591) (lf 1135030266031079580) (lf 3326251)) (node (lf 99517413499013) (lf 12027664488512367419398) (lf 495453140528414758) (lf 85772107743256)) (node (lf 11879702695) (lf 4058707078566841466894) (lf 16040960233) (lf 138551351017536))) (node (node (lf 113811198713999) (lf 12819341499) (lf 123709622509769) (lf 16980484285)) (node (lf 2147688456) (lf 1144019871287689398) (lf 140202833862871) (lf 3178821)) (node (lf 10847144912193109417990) (lf 1646665) (lf 66527500755017) (lf 100066027552796)) (node (lf 11879702673) (lf 53331750395921) (lf 679987) (lf 139652204838996))))) (node (node (node (node (node (lf 141838207991812) (lf 138552827412566) (lf 141838207991812) (lf 141838207991812)) (lf 864788446912544912) (lf 14027448521) (lf 2007251)) (node (lf 44533509529617) (lf 9224227824150620029082) (lf 136903762043033) (lf 69827176546398)) (node (lf 1269787) (lf 35738356260897) (lf 1144037465621479630) (lf 3227975)) (node (lf 126455515504774) (lf 468414498119122952) (lf 7047258185) (lf 123155772080156))) (node (node (lf 13221798021) (lf 3557179428) (lf 5704933395) (lf 16712114357)) (node (lf 12013723795) (lf 68723570810909) (lf 549490837693284378) (lf 3260675)) (node (lf 53328528777233) (lf 55531042054213) (lf 194620404039779) (lf 3293535)) (node (lf 1532079) (lf 181425459019852) (lf 1639370194458083372) (lf 2064508))) (node (node (lf 13356032135) (lf 12819292327) (lf 696388) (lf 16577781943)) (node (lf 6641530511650192507012) (lf 139100905906333) (lf 15101239501) (lf 3178789)) (node (lf 864779649611399312) (lf 125908377182341) (lf 8707908163813707907236) (lf 85771570872336)) (node (lf 8707709976289488437388) (lf 1941709) (lf 1648386740299874350) (lf 126456051843126))) (node (node (lf 110511187370117) (lf 136352328237236) (lf 122609976533143) (lf 17114816731)) (node (lf 118209782161559) (lf 11732696719620923932718) (lf 53332690001999) (lf 3326257)) (node (lf 125356406571173) (lf 113812943986823) (lf 131407143297191) (lf 109961363914776)) (node (lf 11745419407) (lf 14966972615) (lf 130857723298000) (lf 125357748158536)))) (node (node (node (node (lf 9798992004) (lf 136354475212896) (lf 9798992004) (lf 9798992004)) (lf 3557187603) (lf 123709085556937) (lf 2023635)) (node (lf 7674566190327676371080) (lf 68723839311931) (lf 136903762026697) (lf 140203773386943)) (node (lf 119859250954395) (lf 35738289143840) (lf 6510329936) (lf 3195211)) (node (lf 3288653833) (lf 128106595147973) (lf 128108608659657) (lf 138548935098396))) (node (node (lf 2617319431) (lf 12148056213) (lf 12470404365078758055954) (lf 16443547861)) (node (lf 99516071190675) (lf 95509714816837451367415836) (lf 1794203) (lf 3195149)) (node (lf 53330676293657) (lf 55531042021381) (lf 59930162520133) (lf 3178861)) (node (lf 4094042157) (lf 14631420108) (lf 15906676909) (lf 109963242962996))) (node (node (lf 4899020807) (lf 9076653868811560468630) (lf 14295802005) (lf 16712016089)) (node (lf 1237015) (lf 9298023808193998979228) (lf 15101173917) (lf 3211559)) (node (lf 6778363941) (lf 1630279) (lf 1892455) (lf 116557896908816)) (node (lf 7449485359) (lf 6376005711) (lf 17114718415) (lf 109964048269376))) (node (node (lf 9887797121271134814221) (lf 136352328220824) (lf 9076770979996205891734) (lf 2072701)) (node (lf 963853893275631750) (lf 140200686117051) (lf 69825364418639) (lf 3244349)) (node (lf 3154436103) (lf 127008023109831) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 1450033) (lf 14966972559) (lf 130857454665904) (lf 139651399532616)))) (node (node (node (node (lf 306264566675865605) (lf 138553766936676) (lf 306264566675865605) (lf 306264566675865605)) (lf 12282405043) (lf 123709085556881) (lf 2056371)) (node (lf 7674638256168252833928) (lf 35738221977645) (lf 123709622395033) (lf 1148555359906676926)) (node (lf 17594132414476) (lf 12953575585) (lf 6510215200) (lf 3211601)) (node (lf 57177826181156) (lf 8560262142083443769540) (lf 16712016101) (lf 1572928))) (node (node (lf 4765048839) (lf 30239992635415) (lf 14698602707) (lf 17114800375)) (node (lf 86321931657349) (lf 106115557138605) (lf 14698569883) (lf 3227927)) (node (lf 88521223381137) (lf 117111747322053) (lf 486445941139456036) (lf 3211631)) (node (lf 7315365933) (lf 5436448781) (lf 139104127590605) (lf 136351522422836))) (node (node (lf 40133852274697) (lf 12953510041) (lf 52232641372183) (lf 8389615707)) (node (lf 47830433718279) (lf 35738356211759) (lf 16980287645) (lf 3244331)) (node (lf 55528894341157) (lf 56629748359175) (lf 56631493189671) (lf 126453501706256)) (node (lf 4228243471) (lf 5302181903) (lf 140203773452463) (lf 125357211287616))) (node (node (lf 95118293082253) (lf 8254890043) (lf 119311441764553) (lf 8389492796)) (node (lf 2147688470) (lf 140200551866551) (lf 123710025195735) (lf 3277119)) (node (lf 6912532487) (lf 963883583378350214) (lf 66527500755045) (lf 139648178307096)) (node (lf 4362477585) (lf 53331750412361) (lf 1007667) (lf 126458065109076)))) (node (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 12282388627) (lf 15101206673) (lf 9224480056518695862450)) (node (lf 5570224147) (lf 68723839311917) (lf 9150593986187708924056) (lf 3187075)) (node (lf 18143888220177) (lf 1613893) (lf 15101206689) (lf 3162451)) (node (lf 483375) (lf 8560262142083443769480) (lf 1117020816129425608) (lf 1835104))) (node (node (lf 10134610055) (lf 30239925518358) (lf 1744981) (lf 17114783975)) (node (lf 117110136316053) (lf 139101174472861) (lf 15101288605) (lf 3326235)) (node (lf 123708011454621) (lf 117111478853765) (lf 130307766132933) (lf 3252619)) (node (lf 12684992677) (lf 15906513101) (lf 1957999) (lf 116560447045686))) (node (node (lf 110510650499207) (lf 16711688373) (lf 51682885550102) (lf 8255135803)) (node (lf 10256777027746147745798) (lf 69823216672815) (lf 1135026967093543068) (lf 3178801)) (node (lf 125906229502117) (lf 12027736546106405347334) (lf 468430992672604198) (lf 1245208)) (node (lf 12819243183) (lf 14027448519) (lf 16040960209) (lf 139650862661696))) (node (node (lf 95667176464518) (lf 12819325083) (lf 136904298930391) (lf 1139548161054703804)) (node (lf 10805780631) (lf 1144019871287656622) (lf 140202833862863) (lf 3195205)) (node (lf 127005875364007) (lf 40136939708425) (lf 8121032807) (lf 105563585773596)) (node (lf 106114751766673) (lf 53331750363153) (lf 67076786634802) (lf 123159664394326))))) (node (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 15101206735) (lf 2007219)) (node (lf 2951695242168969052168) (lf 1548349) (lf 123709622493385) (lf 69827176546366)) (node (lf 1270064574820999186) (lf 35738356162593) (lf 1144036915530088654) (lf 3293511)) (node (lf 3288653861) (lf 468418346611163144) (lf 8121032777) (lf 125354795368476))) (node (node (lf 7231862348606289805445) (lf 4026966052) (lf 6107619411) (lf 16980549861)) (node (lf 14161240211) (lf 68723570745373) (lf 1827035) (lf 3293443)) (node (lf 53330676293661) (lf 46734143692805) (lf 15504023779) (lf 3318163)) (node (lf 12483674284) (lf 1695949) (lf 1639378441399271468) (lf 2080894))) (node (node (lf 1122313) (lf 12819292311) (lf 14564368595) (lf 16577650871)) (node (lf 7822122132367603810436) (lf 7084401006900703232156) (lf 16980386005) (lf 3227941)) (node (lf 1008894837687255184) (lf 954875284611965060) (lf 9003056068993060733092) (lf 1179664)) (node (lf 1433647) (lf 1679501) (lf 17114718439) (lf 136351656640566))) (node (node (lf 110511187435657) (lf 1116998272919437464) (lf 9076798002144061571270) (lf 17114816699)) (node (lf 118209782145171) (lf 11732696719620923899950) (lf 69825498701911) (lf 3227955)) (node (lf 125355869642884) (lf 127008023060679) (lf 9076870068535266394310) (lf 116558433779736)) (node (lf 16040452263) (lf 16040714439) (lf 130857723297968) (lf 126457259802696)))) (node (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 3959873587) (lf 14027432137) (lf 2023603)) (node (lf 7674638247921714299016) (lf 33539064504349) (lf 119311307448473) (lf 1148555360443678942)) (node (lf 119859250946194) (lf 35738289045536) (lf 53332622835744) (lf 3244363)) (node (lf 7046832167) (lf 119311039013063) (lf 16712016103) (lf 139648446742556))) (node (node (lf 4764803079) (lf 9002857884217955877012) (lf 14430150867) (lf 16443547829)) (node (lf 117108257235091) (lf 139101174472891) (lf 14967070931) (lf 3326221)) (node (lf 53330676293649) (lf 11953868503918762827780) (lf 59930162520101) (lf 3195245)) (node (lf 7315267629) (lf 1679437) (lf 16980484301) (lf 116560312827956))) (node (node (lf 1677795333) (lf 12953510069) (lf 9002984002601856041108) (lf 1121531563521933528)) (node (lf 30238247673875) (lf 1564735) (lf 16980385949) (lf 3260711)) (node (lf 3557072901) (lf 56630151028807) (lf 61029942616103) (lf 117657408552976)) (node (lf 4228243495) (lf 7449747535) (lf 17114718383) (lf 116561118134336))) (node (node (lf 86321394720901) (lf 1531963) (lf 9076798002144061472918) (lf 8389607532)) (node (lf 963870385950048390) (lf 106115691372719) (lf 12913153249393756520526) (lf 3277117)) (node (lf 6912598055) (lf 118211393151111) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 4362477615) (lf 16040714383) (lf 129757943038128) (lf 117661971955796)))) (node (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 12550840499) (lf 14027432081) (lf 1859795)) (node (lf 1204243) (lf 35738221977629) (lf 136904298930329) (lf 1148553160883421374)) (node (lf 10805813403) (lf 12953559201) (lf 15101321377) (lf 3260753)) (node (lf 57177155076104) (lf 7969930299079227113608) (lf 15638241481) (lf 1638472))) (node (node (lf 10134560903) (lf 34638307581975) (lf 14430134419) (lf 16712130791)) (node (lf 99516339658901) (lf 106115557138589) (lf 16846119067) (lf 3277079)) (node (lf 106113677893785) (lf 125907840344261) (lf 468429893160960036) (lf 3285391)) (node (lf 11879686309) (lf 7315497029) (lf 139104127590573) (lf 139650057355316))) (node (node (lf 4899086345) (lf 16711688375) (lf 51682885648454) (lf 8389615675)) (node (lf 47832447000599) (lf 69823350956087) (lf 16980222109) (lf 3260715)) (node (lf 55528894275589) (lf 56630687948871) (lf 61029808136231) (lf 138548129792016)) (node (lf 7449600047) (lf 7449862223) (lf 131407143362735) (lf 126456722931776))) (node (node (lf 112710479126669) (lf 8254906427) (lf 136903762043093) (lf 16980599021)) (node (lf 1677901832) (lf 140200551833775) (lf 140202833862875) (lf 3326271)) (node (lf 56628540203047) (lf 1035941177416278150) (lf 57731273498697) (lf 1277980)) (node (lf 11215908654132681342992) (lf 53331750412305) (lf 811091) (lf 136353669906516)))) (node (node (node (node (lf 13221601413) (lf 138555109113976) (lf 13221601413) (lf 13221601413)) (lf 1482805) (lf 1728595) (lf 16980582645)) (node (lf 10134659219) (lf 68723839311901) (lf 6376087635) (lf 3195139)) (node (lf 35736342732825) (lf 46734412161093) (lf 1013431976446263456) (lf 3342675)) (node (lf 163831125229612) (lf 8560262142083443753096) (lf 1941613) (lf 1867876))) (node (node (lf 11208351879) (lf 34088551759894) (lf 5704925252) (lf 17114783959)) (node (lf 99516339626117) (lf 103915996946589) (lf 16980336853) (lf 3178785)) (node (lf 123705863905425) (lf 125907571875973) (lf 128108474179749) (lf 3187075)) (node (lf 11611185293) (lf 1679557) (lf 69826438291535) (lf 117659958689846))) (node (node (lf 110511187370119) (lf 16711590041) (lf 119311441748167) (lf 17114833147)) (node (lf 10256777044238822162438) (lf 11732417495893935570990) (lf 1826911) (lf 3211569)) (node (lf 125905692565637) (lf 12027736550504854511622) (lf 495453140528185382) (lf 98966247473176)) (node (lf 11879702671) (lf 14966989007) (lf 16040960177) (lf 116561655005256))) (node (node (lf 113259362508934) (lf 16845889723) (lf 123709622509721) (lf 2089087)) (node (lf 14563877015) (lf 1144019321196298414) (lf 140202699612375) (lf 3293509)) (node (lf 127005875298439) (lf 44535120453641) (lf 7047274569) (lf 109961632350236)) (node (lf 12953460909) (lf 12396576851988690042896) (lf 2023669) (lf 125358687682646))))) (node (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 123709085573265) (lf 2056439)) (node (lf 97317584773257) (lf 35738222026805) (lf 136904298930389) (lf 69827176415294)) (node (lf 1270064576834265106) (lf 35738221944865) (lf 1843297) (lf 3342663)) (node (lf 2617548809) (lf 468418346611146760) (lf 15638257893) (lf 126454307012636))) (node (node (lf 1105927) (lf 12148170917) (lf 5839151123) (lf 16980549845)) (node (lf 7748434236364146507923) (lf 95507501207548606221221916) (lf 1794259) (lf 3326211)) (node (lf 35736342700049) (lf 55530236715013) (lf 15436906723) (lf 3228003)) (node (lf 1417261) (lf 1794253) (lf 16980484325) (lf 100067638165556))) (node (node (lf 1677795335) (lf 12282290327) (lf 14564368581) (lf 2039929)) (node (lf 7822230220957885309074) (lf 9298023808194401697948) (lf 15101239453) (lf 3309861)) (node (lf 1351717) (lf 1026932878649892996) (lf 9003074083391570215076) (lf 100065222246416)) (node (lf 3288719399) (lf 1695823) (lf 16040911055) (lf 138550679928886))) (node (node (lf 684626317392527492) (lf 136351657132184) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 118209782145159) (lf 11732696719070832541742) (lf 69825498701903) (lf 3178813)) (node (lf 1368103) (lf 118210990497927) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 16040583343) (lf 13893165199) (lf 1071986469257216176) (lf 136352864600136)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 3691405331) (lf 114912724066449) (lf 2056419)) (node (lf 7674638256168252850316) (lf 68723570860085) (lf 136903762026649) (lf 1148555360443678910)) (node (lf 1286173) (lf 35738154827808) (lf 6510329888) (lf 3293515)) (node (lf 3288637449) (lf 128106595147913) (lf 15638257865) (lf 1474612))) (node (node (lf 2617434119) (lf 1499191) (lf 14698586323) (lf 16443416757)) (node (lf 117108525670547) (lf 103916399665309) (lf 16846151899) (lf 3162391)) (node (lf 10625612834976674545680) (lf 11953940561512800755716) (lf 59930162274341) (lf 3309933)) (node (lf 4094009381) (lf 5436448837) (lf 16980484269) (lf 117659824472116))) (node (node (lf 40133852209157) (lf 12282405017) (lf 1761367) (lf 2056315)) (node (lf 47830433718291) (lf 35738356244535) (lf 16980287693) (lf 3162411)) (node (lf 6778429477) (lf 56630687899719) (lf 61029808365639) (lf 123154966773776)) (node (lf 3154436111) (lf 6375989319) (lf 16040714415) (lf 117660629778496))) (node (node (lf 95117487743109) (lf 4228358203) (lf 9076798001593970114710) (lf 68727664902204)) (node (lf 1253401) (lf 140200686117047) (lf 12913288357932669026382) (lf 3162431)) (node (lf 3691307015) (lf 127007486173319) (lf 9076870067985174806694) (lf 136349643374616)) (node (lf 3288719377) (lf 8781650092566125265038) (lf 1007715) (lf 123159530176596)))) (node (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (lf 12148170899) (lf 15101206729) (lf 1859763)) (node (lf 1812127763) (lf 68723839311925) (lf 136903761928345) (lf 9408965512754617893054)) (node (lf 6936696433977169445004) (lf 12953460897) (lf 15101272273) (lf 3293521)) (node (lf 57177826181128) (lf 8560226109437932765320) (lf 136904835899593) (lf 1736788))) (node (node (lf 11208302727) (lf 34088551858214) (lf 14698569875) (lf 16712130775)) (node (lf 117108525703317) (lf 139101174472885) (lf 15101288661) (lf 3326231)) (node (lf 123705863938201) (lf 112713432342661) (lf 486445941139210276) (lf 3309935)) (node (lf 12685025453) (lf 14027432133) (lf 130307497500845) (lf 105565330604086))) (node (node (lf 4899151881) (lf 16711606425) (lf 51682885648406) (lf 8523833435)) (node (lf 47832446984211) (lf 69823350956079) (lf 1008926177527169180) (lf 3309867)) (node (lf 10773348927599370608644) (lf 56630687883271) (lf 495453140528414790) (lf 139647641436176)) (node (lf 4058562945784431820814) (lf 7449731087) (lf 1144045712428351662) (lf 136352327729216))) (node (node (lf 113809185431687) (lf 4501284810151336230938) (lf 119311441764505) (lf 16980598973)) (node (lf 17593863946248) (lf 864796144299327662) (lf 123710025162959) (lf 3350935)) (node (lf 56628540137479) (lf 1035945575865442438) (lf 7047274597) (lf 98966515908636)) (node (lf 12953460911) (lf 53331750395977) (lf 811059) (lf 138552693194836)))) (node (node (node (node (lf 11074183301) (lf 139654620758136) (lf 11074183301) (lf 11074183301)) (lf 32988906012708) (lf 5839167571) (lf 16712114405)) (node (lf 12013707411) (lf 33538661785629) (lf 8255168603) (lf 3227907)) (node (lf 53328528777241) (lf 55530505183301) (lf 1859683) (lf 3162463)) (node (lf 1433773) (lf 745549) (lf 68726792429645) (lf 1884262))) (node (node (lf 11208417415) (lf 12282388647) (lf 696402) (lf 17114783927)) (node (lf 117110136348821) (lf 139100905971885) (lf 14698586269) (lf 3293473)) (node (lf 123708011454617) (lf 125908377247941) (lf 9003074085041039229124) (lf 3219847)) (node (lf 15906218149) (lf 15906480325) (lf 69826438291503) (lf 123157516910646))) (node (node (lf 84122371432581) (lf 16711688345) (lf 122610110881991) (lf 16980599003)) (node (lf 118207768879251) (lf 96114251527134608856891438) (lf 53332690034775) (lf 3244337)) (node (lf 125906229436549) (lf 118211393167559) (lf 128108608413863) (lf 100065759117336)) (node (lf 16040468655) (lf 16040730831) (lf 15906709681) (lf 117661166649416))) (node (node (lf 113261375774854) (lf 12550824091) (lf 136903762043081) (lf 69827243532351)) (node (lf 14563877001) (lf 1581121) (lf 140202699579599) (lf 3342661)) (node (lf 100067236438150) (lf 44535120437257) (lf 66527500738633) (lf 116558702215196)) (node (lf 11879686289) (lf 12396644407632502292496) (lf 2056437) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a1a411c34f08a9 0x107c22b48258ca2 0x19b42f8843c904f 0xbac17881a49053) (w 0x20ae2f8868685d7 0x20b602e80630015 0x1192417c2070441 0x8ea418c63d09fe)) (q (w 0xa419c55b0bee 0x152241ac047009a 0x8da2a1c5430c02 0x1b4c0ce82db02d2) (w 0x1526001869f0d42 0x20de30686170acd 0x1a3241cc0d501e5 0x8e241dc60b0c22))) (q (q (w 0x17e422b483d8be6 0x2be057800a907f 0x10fa420c2070471 0x18f42344843883e) (w 0x119c305846c908b 0x11b627b835f08cf 0x304423c33b0899 0x212e14a82209093)) (q (w 0x1fc2366c7350d99 0x2072426c7f70b4e 0x155a40ec6230c52 0x122c3d6484f8a42) (w 0x1f323d9c7b30f56 0x21463eb87cb0916 0x214e24784970fb9 0x214c3f3848d0fe9)))) (q (q (q (w 0x1d8c245876490a7 0x1c2a429c8530ede 0x4fc3cd48558e7e 0x2166310864c90af) (w 0x216e3f0848d0fdd 0x216c24984890fb9 0xbbc2e2868e90b7 0x1e8c3d286430cba)) (q (w 0x14d242ec7910f3e 0x169c29f485f8bea 0xd9423548618672 0x21962f8868290c7) (w 0x197433d486788aa 0x21ae1b3846690d3 0x21aa436c2d50d0d 0x4d43ba486f89f2))) (q (q (w 0x2d605a878e826b 0x8da438c6b101b5 0x88a0e7c1d3039e 0x18dc4024873840e) (w 0x184c33d48758c66 0x189c3fa46058c0a 0x1c9438748778c3a 0x21e60ce83a30dae)) (q (w 0x69243dc09f0015 0x188c3d5487d8b9a 0x2c4005487f8fce 0xf4c1eb88669103) (w 0xf5e1b3800a87a7 0x1b660ce86a90db1 0x692433c5f70a69 0x1cec35948838cc2))))) (q (q (q (q (w 0x12fc26883aa8d67 0xe641db839a910b 0x1ade35486b6910f 0x21aa179c2f30349) (w 0x195c343486b89e6 0x222e2d385e29113 0x1102260c4c10755 0x1b5c0ce44418bf2)) (q (w 0x22361f285d68daf 0xeaa447c3bf0bc5 0x14741f184a5077a 0x224e41584569123) (w 0x225607080df0015 0x12a433448978f32 0x226e15186709133 0x892060c0c11101))) (q (q (w 0xf0c1d54881829e 0x227e254861a913b 0x2e4450c0ad0015 0x229603281009147) (w 0x229e1f880450739 0x1eb2454c6510ce1 0xc32455c76504ba 0xb5411b48ad85aa)) (q (w 0x22c614b88a8915f 0x186a459c3390a89 0x10341ce48b58cce 0x88245cc333116f) (w 0x215439948bb8bf2 0x21b245ec5c10746 0x1394457886d8be6 0x230632e868c917f)))) (q (q (q (w 0x5fc461c1d90bd5 0x231e02a8740918b 0x692464c73b0d3d 0x53c0c948cb857e) (w 0x232e15888ca919b 0xe8c00188c90e19 0x233e103821e9193 0x1152468c5ef0a65)) (q (w 0x81c11b48d389ca 0x235e03a808a91ab 0x14d246cc4d50981 0x1aa435348db829e) (w 0x1aa610b80a68d4f 0x237621e85f50a61 0x186a46fc2190c35 0x16742f248e18cbe))) (q (q (w 0x23962d683aa91c7 0x1264473c38d0bd5 0x23ae473837291d3 0x1e3a476c12b0a1d) (w 0xc8c3e548ef8c46 0x17e411b48f18fa6 0x59c3c888f3887e 0x16a429f48f5859a)) (q (w 0x23e6142831891ef 0x198c326845f0a01 0xf8c47a868f0bfe 0x158c2af85070c6a) (w 0xf6c2d883aa91eb 0x5fa47dc5eb0bca 0x23d434a88fd83c2 0x23d62b180430c6a)))))) (q (q (q (q (q (w 0x12641c685b10bc5 0xeac32681a508be 0xf8c2ff86630cca 0x141c12186950d1e) (w 0x6e42f148ff8876 0x5ec47f49018bd6 0x158c2af863511ea 0x117c2ff864c91eb)) (q (w 0x193222fc6950d1e 0x140247fc62108ea 0x1a5434783e30cc6 0x178c48085b89207) (w 0x241e02188fc920b 0x5fa484c8fb0349 0x2436473890b83b2 0xf8c2ff83730c9a))) (q (q (w 0x10c48386950d1e 0xe344804907889e 0x241c1218902921f 0x157c2838635089e) (w 0x18843cb49038ac6 0x784121817e920f 0x692488c04308be 0x1a340ec89138cca)) (q (w 0xf6c1f185eb1202 0x24443f6848b06e6 0x23d448189070c9a 0x158c2af80430c6a) (w 0x4ac14b830e91eb 0x9443e787af1207 0x17ac0f5817f04aa 0x116a461c3db1186)))) (q (q (q (w 0x17aa488c4e501aa 0x245e1b9891587b6 0x5fc0ec891991ce 0x247602182551237) (w 0xc3a48dc0431235 0xf6c2f5891f83d6 0x239a490c5630abe 0xa5c4908373123e)) (q (w 0x157c02186470f66 0x7ac2f548e78ac6 0xf6c3c78903123f 0x4ac473837906e6) (w 0x10c48d82510f26 0x158c31a864d123a 0x23fc3cb48e78abe 0x241c2af863511ce))) (q (q (w 0x160c0ca48e78eb6 0x241e191843c9207 0x19b248ec6510cd9 0x248e2a089218b3a) (w 0x10fa471c8e30cd9 0xa5c33849258be2 0x1b4e369819c924f 0x24a6001869f0d42)) (q (w 0x24ae350869f0005 0x2054496c61f1245 0x10fa497c147029e 0x187c29f49318bf2) (w 0x24c449782229267 0x23d42b0855f124a 0x24b43fe492f91ce 0x24c41118147029e))))) (q (q (q (q (w 0x210c2b0855f06ca 0x230c1b9492d8ca2 0x210c2b1855f0086 0x239c3ad892f125a) (w 0x24d619184429187 0x692471c1d911c5 0xeec2d583ab0cce 0xeaa49bc5eb0bca)) (q (w 0x199c011893991ee 0x24dc0da81a502c2 0x187c0bf823f0c36 0x1934491845d11c6) (w 0x157c02186350c3e 0x248e1b585610ac6 0x24de3e989350f95 0x24dc471825502fd))) (q (q (w 0x158c2af80431246 0x19443388297043a 0x230c473892f125a 0x238e49882229187) (w 0x248e0f081d90631 0x2c33484b5014d 0x89c115815f0c36 0x5fc3c784b58346)) (q (w 0x16e2496c61f0cd6 0x24be2f285eb0776 0x24ee0bf819f03b2 0x24ea49ec5830705) (w 0x24fe3d8893b84a2 0x24fc19180571279 0x684334493d8cd6 0xd1430d8161074e)))) (q (q (q (w 0x24b4011823f04a2 0x19b42ce85410a7e 0x20a2496c66b0ca2 0x15042a2859d0636) (w 0x9440bf84b5127f 0x10ec335892d0f6a 0x2506128878e896b 0x126422e84610969)) (q (w 0x158428386350c9a 0x230c49e83790876 0x158c3ad88f511ce 0x187c1a580430abe) (w 0x157c021834b127a 0x230c3ad88e70ac6 0x24f61918382896b 0xd943d7841f11a5))) (q (q (w 0x191c311887f0f6a 0xa1433847af8696 0x10c49d878e90ff 0x157c461866b0ac6) (w 0x250e02880f69277 0x1ed43f582511219 0x18d432685630086 0x141c47447b58abe)) (q (w 0x117449648e98876 0x764474836508c2 0x1ed43c7825102fe 0x12d43d7864d1276) (w 0x23d4473843b1186 0x158c2af80430c6a 0xedc1a244b58ac2 0x1ed621988b48f5f))))))) (q (q (q (q (q (q (w 0x1ec245ac02302c1 0x1ce2461c7ab0646 0x32c07948e78db2 0x1f0419187b891d3) (w 0x24361da866c91eb 0x1a12496c057032d 0xefc1a2493b859a 0x251e327866c928b)) (q (w 0x8824a4c3fb0a25 0x249c14b894b8be6 0x25362fb8236924f 0x253e21f85f10cd9) (w 0xe0a4a8c5ef0a61 0x1c341d1495380ae 0xaf415781a48e1b 0x255e2f8867092ab))) (q (q (w 0x198446f4959887a 0x24040ec81a502fe 0x68417b495b8bd6 0x257e2d3854092bb) (w 0x20d24b0c4410445 0x150234fc6a10d3e 0x81445746a18b6a 0x258e1b28794906b)) (q (w 0xeac02183b912b5 0x8fc4b2c61b0cbe 0x158c2af86350c3a 0x19324b3c36b0ac2) (w 0x18d44b3861d08ba 0xc8c3ce49678abe 0x47c3bd49698886 0x169c4b4496b8256)))) (q (q (q (w 0x5fc0ec85630bca 0x157c4b189670086 0x259e2f9868692c7 0x1a6634d86990005) (w 0x1a6e25a89630f45 0x116a4b1c0d508b1 0x1374287496d8196 0x25c606880f692df)) (q (w 0xa0a25ac4b50f45 0x197434749738432 0x256c25383aa92eb 0x158c02185e30b5a) (w 0x12641b0838d0ac2 0x18d425a861d0c9a 0x141c21d869b0abe 0x1f3c12a87bc894f))) (q (q (w 0x25de12a87908d37 0x246e3e684751235 0x25e63f6848b06e5 0x16b41d5883511c1) (w 0x11743fc87bb0bca 0x59c48a897911fe 0x129c2b085630086 0x157c31a861d0c9a)) (q (w 0x20d42278918906b 0x7640bd89751236 0x129c2b1804303c2 0x18742af86350c9a) (w 0x170416888e6906b 0x246e341868703aa 0x113c48cc9190c99 0x158c30e855f0086))))) (q (q (q (q (w 0x13c07c49798c6a 0x1e742c188cc92f7 0x178c2d387950f1e 0x234a4bec1eb02ce) (w 0x25f24adc95b083a 0x10c227837307b6 0xe344ad87f892fb 0x15841a5897d0916)) (q (w 0x25d4128864d094e 0x10c41a817f0486 0x18d42b1861d0abe 0x122c3f6438d92f2) (w 0x11744b2495b86ca 0x157c283849906d6 0x5fc11f85610ac6 0x11d43cc445d8086))) (q (q (w 0x20d41c6895b08ba 0x157c31a864d094e 0x187448c438d8c3a 0x1586103823a88bb) (w 0x1874326847508b9 0x20d60a7890288bb 0x1f7402b85e5109a 0x1eb43fc891112b6)) (q (w 0x7844ba845d0f76 0x96c12a890b02fe 0x18d41a5864d071a 0x158c2af804302ce) (w 0x187433584a70eb6 0x117602280f6871b 0x3da253c3430a89 0x17cc33847ad80ae)))) (q (q (q (w 0x23a48cc2211207 0x15c07c495b83fe 0x25e602b879492cb 0x143a41ac0571069) (w 0xe3425a497d89ca 0x12d639585a4871b 0x1e8a4bfc05f0115 0x95c1c649818c3a)) (q (w 0x18d4241864c9307 0x23124c2c38d0abe 0xf6c4c185630abe 0x2316021898506e6) (w 0x157c31a84970c99 0x23164c0838d118a 0x17024c0c2a30441 0xf340ea898591ce))) (q (q (w 0x26262168468930f 0x9fe140827f0c35 0xa061d188550e41 0x1b44bf485589e2) (w 0x262e0f9830e92ff 0xb2a4c6c2a30ef5 0x5fa163c2c70342 0x187c49742cb8086)) (q (w 0x125c48b492f8c9a 0x10c335892f0906 0x260c165819f03b2 0x18d42af8563071a) (w 0x23ac326438d918a 0x1a3c34a85ff07c6 0x242c0bf81e108be 0x158c2af86350086)))))) (q (q (q (q (q (w 0x19344878372918b 0x1a542ff891307c6 0x5ec121845f0d1e 0x157c0218635118a) (w 0x113222fc7a50ac6 0x474187455f885a 0x17dc29948c5853a 0xeec2f248eb8446)) (q (w 0x17d42ab43bb8bd6 0x17640e1490f88b2 0xbb40d2491783fa 0x174c0d2492f85d2) (w 0x263e27b84649307 0x264621984f308c9 0x1914072843508d5 0x2656072800a9327))) (q (q (w 0x191417784f90d21 0x15c0288748932f 0x1bee39f86fa8e93 0x16fc43c49998e26) (w 0x17d42ad499b8b7a 0x267e20b839c933b 0x19ea4d0c5250acd 0x101428e49a38b3a)) (q (w 0x101427b851c934b 0x26a64ce8458934f 0x26224d5c34b0ab5 0x15ec3f249ad88e2) (w 0xfc0bf49af8b0a 0x19ea124c1e10492 0xd3c22c49b18b4e 0x26d601c856a9367)))) (q (q (q (w 0x1a3a4dbc0bb0899 0x171434649b98c1e 0x18bc21689b69377 0x1a9e3538002937b) (w 0x14942c386410ad5 0x270602a8386937f 0xbca4e1c34f0ab9 0x14842ac42f385ea)) (q (w 0x271e27c8844938b 0x2726003800501d9 0xd3c4e5c5210ab5 0x273e489868e939b) (w 0x274620b858f0735 0x14fa4e9c64f0c35 0x6924eac5a9066a 0x151a4ebc2b9055a))) (q (q (w 0x68c16449d98a4a 0x14942b242c9833e 0x2776328868493b7 0x1de24e8c36913a1) (w 0x244a4efc7c7053a 0x278634a86910b9a 0x278e40c829d0f0d 0x27963f4829d0ef9)) (q (w 0x1a524f3c60f0a8d 0x592349c6930c0e 0x11b20dec01b037a 0x18dc47f446d88f2) (w 0x23fe23b89bc8d2b 0x22ca437c47910dd 0x189435048b38c56 0x25fe099897e8d43))))) (q (q (q (q (w 0x26da253c62b094d 0x15d44e649b78c5e 0xf4e27583d2937b 0xa352c6a50005) (w 0x1a8c001469d8d3a 0x1a8e367819c8007 0x672367c6d10339 0x1b94108419d8daa)) (q (w 0x1b4638483a28423 0xe8a36ac70b0745 0x1c441d146e58e1e 0x1c2638e842a8747) (w 0x148a215c71b0855 0x1ca4291470b8e4e 0x1bbe39e86ee8a47 0x1c7a357c73d0d5d))) (q (q (w 0x1cf4351470f8e7a 0x1b4639e86d08d47 0x1aaa215c73d0855 0x1cfc37446ab8e7e) (w 0x1c4639f872c8dd3 0x1b3a34ec73f0d39 0x1cfc36a46cf8e7e 0x1b1639d86c48dab)) (q (w 0x842381c73b0e05 0x1cec38542118e76 0x1c5639a87148e17 0x672001c7350005) (w 0x1c9435f419d8e6a 0x1bf639286fc8d7f 0x1c5a382c7250e09 0x1c9439147178e4a)))) (q (q (q (w 0x1a9639286a48e37 0x1bd2372c7250dc9 0x1bdc36446f58dee 0x1aee37b86ba8d93) (w 0x1b02356c6f70d59 0x1bdc37146c18dee 0x1bde0a788ea8dc7 0x274238ec4fb0755)) (q (w 0x16043f1471f80ba 0x82449447238b0a 0x8840a687258416 0xce41ce4727844a) (w 0x1cb620b87298b2a 0x165420b833d0739 0x1cee321856a8e6b 0x1cf62d484110bc5))) (q (q (w 0xc3a39fc4f50e39 0xed443c48eb852a 0x14cc29a81ad139b 0x1a440f382f693a3) (w 0x24aa17bc65d1182 0x115c22d842706a2 0x205419187ea86a3 0xa5c14e877693d3)) (q (w 0x27b62dd868493d7 0x27be29985ef0cd9 0x27c621184211191 0x8824f9c4dd08dd) (w 0x5cc49449f58882 0x197434849f782da 0x27ee066892a93f3 0xb640c9814b0dad)))))))) (q (q (q (q (q (q (q (w 0x22224fec2db046a 0x25c082488989c2 0x3d40c5823c820b 0x28060b889c493ff) (w 0x280e07b8235032d 0x11c06686a513f9 0x27f650180f3009a 0x1ad606e80030d69)) (q (w 0xed42214a03805e 0x281e210843e940b 0x282602680470d4d 0x1a9c10680cd0471) (w 0x52c0b781690db2 0x282e0cc819702a2 0x334506c20f0471 0x283c5048a0a941f))) (q (q (w 0x282e08c88e89413 0x143a508c24d0f21 0x18f44fc4a1389c2 0xb840cd82e4942b) (w 0x1e4417787a485c3 0x285e27e83aa85cb 0x1bb250cc5f90471 0x28761558a1b833a)) (q (w 0x14c429981510659 0x28860d98a1c943f 0xe52511c1710ab5 0xd7c4184a2586c6) (w 0x28a625e83aa944f 0xe1a515c5f3046d 0x8ea516c0570646 0xc643c94a2f82de)))) (q (q (q (w 0x28ce08f87749463 0x27ea51aca110f25 0x28de11d89fb81a2 0x54451b823101e9) (w 0x85c30d4231832a 0x206c074865d0a4e 0x1194234836506ce 0x28de216862908e6)) (q (w 0x28e635186e7054d 0x9bc51c4a3b84e6 0x27fe4ff89250ce2 0x6143698231046d) (w 0x17bc32a8533031e 0x67437942318be6 0x9bc171c2e3147b 0x19cc51d866c947f))) (q (q (w 0x19c432988549477 0x19543384a419152 0x1a5a522c2911487 0x18bc4244a478c7a) (w 0x265607389949093 0x29260e481cb0d09 0x1b7436a83290885 0x4ac0d68a4903ea)) (q (w 0x193c33d4a4b8252 0x292a526c2c10c52 0x142c52684e709c2 0x72c3444a4b8b3a) (w 0x1b8c0fa8a4d8392 0xec428485a50e62 0x4a409581ad1496 0x293e43487a49497))))) (q (q (q (q (w 0xb04314859d1496 0x281c3684a4b9466 0xec41e585a50e56 0x1e8a528c5130a1e) (w 0x292e0d68a511496 0x163c3cf817111e5 0x249434285bb0bd6 0x1d1420c8319059a)) (q (w 0x4ac1608119146a 0x16bc43448f38252 0x1e9452ac2eb14a7 0x46431488f31462) (w 0x4ac3c982c10256 0x1a142dd85e891e7 0x23ce4798a329463 0x21a42d782eb1429))) (q (q (w 0x296636a871294af 0xff452dc05101f1 0x84c1344a5d94b2 0x281c52e4a5f845a) (w 0x292c46e832906f2 0x23cc289850f0796 0x29641fe4a0783d6 0x281e50387a29497)) (q (w 0x1b7252eca2d0f29 0xec40fa85a50e22 0xc8c3ca4a61835a 0x29345308a6391ba) (w 0x298628481290256 0x167443489e90885 0x18a452e8a6114c6 0x1e8c0958793056e)))) (q (q (q (w 0x12d636884b493d3 0x2942368c1ad0762 0x281c4f48a63035a 0x281e269879693d3) (w 0x281c3ba4a519466 0x294652887a294bb 0x7240e38a2b1491 0x7d435186da9457)) (q (w 0x29464f48a5094c3 0x1192531c2d9046d 0x1e7c532c64106ca 0x292c1d785310a42) (w 0x1e5c21684730da2 0xde41e584dd09c2 0x299e0d685a48da3 0x1e5c3d2863d146d))) (q (q (w 0x1c445338a1f0a42 0x13741fe87130df6 0x3bc12683790796 0x14dc0c780f8946f) (w 0x28dc534c3af0762 0xd7c1d546d18da2 0x298e1068a62946f 0x144c2878a5b0da1)) (q (w 0x10b423984688da3 0x292a536c79714d7 0x138452d837914d2 0x17144604a4b8796) (w 0x1f0c3e4864114d3 0x1e94534879e94df 0x287c2908a6f0c8a 0x1c4c37d871114ce)))))) (q (q (q (q (q (w 0xde41e584dd07fa 0x19140658a6c94d3 0x14840c78a6f01ee 0xebc1d885310a6e) (w 0x8ea534c4dd14d2 0x3e2536c0f70316 0x34434e8a6f809a 0x287c2fb8a6d019a)) (q (w 0x1c4c37d871114ce 0x1c8427846fb87fa 0x3340688a1f8d3a 0x14dc2fb815114da) (w 0xe7c1d783b10a62 0xde41e58a690df6 0x32c31e8a6a8df7 0x7cc07b87cd0fb6))) (q (q (w 0x1b4452586fb00a2 0x143c26e851313d2 0x295c3e446d194a2 0x27a635387068df7) (w 0x1a72525c9650f29 0x1b445254a67864e 0x17dc2ad46d194a2 0x1b4636887a294a3)) (q (w 0x167c0fa86e30745 0x139c3368a490356 0x1b8e32888a909c2 0x8f2534c12b1469) (w 0x27fe4ff81c9038e 0x65436e81c703e9 0x110c195852f0d3a 0x27fc07880cd01a2)))) (q (q (q (w 0x874534894f035a 0x27fe094812b023e 0x3c406880131255 0x8e4035852b0a5a) (w 0x1b7c13886ab0bf6 0x7d45308a0f0dba 0x652009c1ad147e 0x3c4068800302a2)) (q (w 0xa9c507823d0dda 0x4c0cd81c9038e 0x21545208653093a 0x8da035c1ad0b3e) (w 0x8c40c2852d8392 0x19b44f781ab0be6 0x283c21542318ce6 0x19543388013147e))) (q (q (w 0x6b40fa8a610db6 0x24ac375442b8b3e 0x6543388151054e 0x8dc07880d10be6) (w 0x7240e38a0f047a 0xe8421586db8336 0x29a411881ad00d6 0x4ac09489ff0dc6)) (q (w 0x21e2035c21d023e 0x6ac52486e30516 0x138428983cb1152 0x296c328866d0b3e) (w 0x1b7e0d586728463 0xca446e46e38b42 0xa2c52149ef8b3e 0x29c64b283fc94db))))) (q (q (q (q (w 0x195438b866d0b3e 0x1b8c0fa8a610dc2 0x1eea539c5130796 0xa9a53ac7b914d6) (w 0x1aac37480690226 0x15c02683fd0e26 0x290425080f90d57 0x144c1e5821d10aa)) (q (w 0xebc4a8866c8dd3 0x66c37449518b3e 0x144c4a886e314e6 0x1c5c538419b80d6) (w 0x144c4a883cb0dae 0x26641fe46e994da 0x66c0f686e89333 0x8c452d806b0dc6))) (q (q (w 0x2982035c6d100d6 0x22a44128a4d04de 0xff41d0842a8337 0x7d451d86e10e2e) (w 0x1b8c36d42318dc6 0x5bc53385348857 0x17d42148237030a 0x19c400986d5147e)) (q (w 0x1b7432a820d07e6 0x7d451d8a610462 0x4ac08f86e30856 0x27fc53489510252) (w 0x142c09581290336 0x1b44371806b0a1e 0xc42ad4013843a 0x72c0e389c480d7)))) (q (q (q (w 0x1a4c2e288188337 0x8c6290853283eb 0x10fc221832913e1 0x18a415b8a568853) (w 0xf3c1ea85568857 0xadc15a878a8da3 0x1ae017806a8db7 0xcb236eca5d0f45)) (q (w 0xb3411b46e1875e 0x1ba62e285ea8dc7 0xff24ffc5210a61 0xeaa52bc3a1073e) (w 0x299e25283c309fe 0x18a415b88690df6 0x1bee3e387b70f92 0x29c616886590d0d))) (q (q (w 0x1592539c5c50d25 0x17142c78a7786ca 0x29ee290806a94f3 0xe1253ec22f04d1) (w 0xf343414a7f80ae 0x19ba540c4e70a22 0xc2a541c5a10356 0x29ac3bf4a8585a2)) (q (w 0x11cc3f94a878efa 0x10c0be84670fca 0x2a2e011800a9513 0x23462d088d11505) (w 0x1e72541c04712e1 0x26c21f40138026 0x1b7e0d686de951b 0x11bc05f83650935))))))) (q (q (q (q (q (q (w 0x17fc3088a5f108a 0x171434b4a8f8c7a 0x2a240c18a8f1523 0x29d454382130496) (w 0x2fc52f4a878c7a 0x2a263c687f90c5e 0x2a3e0a8804d0331 0x2a4e216847310c5)) (q (w 0x15b254ac1870475 0x69254bc63d0b8a 0x4ac3c94a9983ee 0x32c26e84669537) (w 0x1f2431e8a74953b 0x1b5434e84e1019a 0x1c4c07980cb09ba 0x11c2144a7587fa))) (q (q (w 0x2a7e1e58a6f01f2 0x23761d783b111b9 0x2a7e2898a9f0a1d 0x282432d8a3f0ce1) (w 0x1c0438386d50d9e 0xe0c1c383f306ba 0x5bc51d852f0b3e 0x4ac08f817102d2)) (q (w 0x15c0cc814b032e 0x196e100874686bb 0x282610e835d1421 0x15542e0826f11cd) (w 0xfcc341868703aa 0x14bc1c183870a12 0x282445486510cda 0x15c0cc814b032e)))) (q (q (q (w 0xfcc01988c891cf 0xe0c210842311ba 0x15c0cb843d145a 0x139c3434a098646) (w 0x9bc11c8a689543 0x24ac0d986eb054e 0x17c4211866d0ce2 0x11c078843f0bf2)) (q (w 0x2a3c095811f043a 0x2a8e297844281e3 0x52c0cb81691476 0x3c45348a3b8332) (w 0x1d5e100875694d3 0x51c54488e9150d 0xb4c0e689c50326 0x1b3c0e281d505ae))) (q (q (w 0x29b4142829b059a 0x141c077830f061a 0x4c3c9850f09ba 0xf2c4a883fd0e26) (w 0xc3a474c5130a1e 0x12843554a87853a 0x2a1c52086d5054a 0x4c10e88e9148a)) (q (w 0x254402883fd0e26 0x15c289850f0796 0xebc4cc46ab81f2 0x73451047138dc2) (w 0x23a613781930a6e 0x295c27882d71439 0x1b9c376870f0e2a 0xf2c474814b0556))))) (q (q (q (q (w 0x1ab438c42ab84de 0x1a61d9806907fa 0x128408380030d71 0x3cc0348113012e) (w 0x14438982ab0532 0xc3413780f9008e 0xf2c547821d061e 0x4c3c985130a1e)) (q (w 0x29d2001c9650d56 0x27f450f40698796 0x61c11d8237019a 0xec429885370bee) (w 0x1c4c0238069073e 0x1e4454783cb00a2 0x19643424069849a 0x143c03480f8812f))) (q (q (w 0x4c00189650a26 0x1a626987748007 0x14d2083ca270755 0xef426c41138a3e) (w 0x172c46042ab889a 0x18a415f8a528767 0xe54f80028943 0x18a42158a6710d1)) (q (w 0x7e40d2442b856e 0x14de54d800289e3 0x10b43ca8473020d 0x1dd425f84d10f4a) (w 0x874508835d0f2e 0x47c10e8a69023e 0x4c29b80030256 0x1e8c21587a4820f)))) (q (q (q (w 0x24ea083c537020e 0x8042f483190b76 0x16743ca87450832 0x46436e86510cda) (w 0xd7621d8129023e 0x10ae14288a90db5 0x1e5c0788a3b1421 0x3c6095811f043a)) (q (w 0x1e543a2820111e5 0x3c409487970f46 0x3c608f842b06ba 0x3c450488e70db9) (w 0x47c29b8107151e 0xe3ce80130006 0x4e1d783b11051 0x3c6372872f0b45))) (q (q (w 0x16bc0e141078366 0x16043ce435d80e6 0x14de1d888788857 0x159a001c42b0005) (w 0x2a12355c58f0b8a 0x7c436b46ad8516 0x5ec2b346b983da 0xc3cc46db8b92)) (q (w 0x23603f808c8007 0xb9a001c0030f41 0x18542b242e78de6 0x163c1b285c508de) (w 0x1b9e14288a88dbb 0x1a5a376c49b08d1 0x1594124870f8c1e 0x19042e28a970dba)))))) (q (q (q (q (q (w 0x39c235471386ca 0x1a4238ac64506ce 0x1c6632e84a105e6 0x21e2473c2990dad) (w 0x108421e48e994e2 0x21b6436823891e7 0x273a49dc2eb13c1 0x25460fe81f705d6)) (q (w 0x14d24ccc3270705 0x5c40ca49cf8a42 0x282639b85c093fb 0x8e2389c58f0e25) (w 0xf442ad4a1d841a 0x5c429085771402 0x163c2e283ba943f 0x28862e289510777))) (q (q (w 0x299251dc41d0879 0x119a520c473085a 0xeaa529c0cb0696 0xd941cd4a578b8e) (w 0x1c1436b4a658b1e 0x29a620683aa94cf 0xef41a34a758806 0x1c0588a85889a)) (q (w 0x2a26330867a950f 0x3a254bc2d51049 0x2a9623484650082 0x159a553c5bb123d) (w 0x16342e2868d0c1e 0x1a3430785649553 0x163455485c5071a 0x2aae14e86709553)))) (q (q (q (w 0x2ab627384e10dc9 0x2abe27384e10e19 0x8da558c3f30a21 0xfdc2894ab3841a) (w 0x2ade2f988ae956b 0x144a55cc3e50d2d 0x7f454c43f987f2 0x2aee25082ea9533)) (q (w 0x32c55ec34b08dd 0x292c12d8a9a957f 0x6f408b4ac18006 0x10b442441bd845a) (w 0x2b161b284669587 0x2b1e44383490731 0x5fa436c2d510d9 0x2b262b5856503ca))) (q (q (w 0x2b2e1cd80190725 0x1132566c3490725 0x5c40c94acf8162 0x268e14289a295a3) (w 0x18dc31185990c99 0xe0018ac108fe 0x2b061b380e708cd 0x1a0a569c4350015)) (q (w 0x172c4824ad58ca2 0xe001879895af 0x193256cc3c70755 0x112c1164adb8c66) (w 0x21fe327887e95bb 0x14c20cdc19b0619 0x144256fc31f0b3e 0xcc1ac46d18da2))))) (q (q (q (q (w 0x2b8e37e872e95c3 0x20a2572c5a3065e 0x8ea414c59f0652 0xf242ab4ae782ee) (w 0x1b463688ae9879a 0x1192575c7330b85 0x18f453c4aed89fa 0x2bbe195844294f3)) (q (w 0x17bc34b85bb0ab1 0x159a578c6710c9e 0x19f42b2845f88be 0xa5c3374af38c66) (w 0x2bde1f2837495eb 0x2be626184b70755 0x2bee351872b0b45 0x4a457ec3fb0a21))) (q (q (w 0x2c06092850e95ff 0x1472581c2d50615 0x68c17d4b058802 0xf8c1bb42f985f2) (w 0x2c1e310844c85f7 0x25d2584c05d0015 0x169c0b24b0b8c7e 0x2542586c67b037e)) (q (w 0xdd2587c63b0b8a 0x10441d54b118072 0x26d601b89b49627 0x11a258ac5a90bd9) (w 0xf8c1ba4b1781c6 0x1be41974b1988d2 0x2674411432f8d32 0x16ac0ad8540933b)))) (q (q (q (w 0x27ce20e89f29637 0x2c762b2838d0acd 0x24ca58fc5250a81 0x11aa590c5890a4a) (w 0x149458e4b23885a 0x1a9a592c6350b12 0xd44593c0cf01a6 0xf621a8c70d0746)) (q (w 0xc8c29a43d387a6 0x2ca60ec818287b3 0x143a595c4170bd9 0x1b7c1874b2d89be) (w 0x105c28e4b2f8536 0x10fa599c4791663 0x149430d4b35893a 0x2ce608f80f8966f))) (q (q (w 0x3ca59dc11f01e5 0x18c39a4b3d8256 0x2a4631d8a90967f 0x26ea5a0c3610ac9) (w 0x190453b49bb8c76 0x2d1627d86929687 0x18944d84b478b96 0x2d26320846a9363)) (q (w 0x218a5a5c1bf02c1 0xce422648638c82 0xd9420b8aca969b 0x2b365658acc969f) (w 0x189432e82b90cf5 0x101c28e4b518b6a 0x11a41f1846a96a7 0x18dc23a846896ab))))))))) (q (q (q (q (q (q (q (q (w 0x2d662cc8ada96af 0x2d6e23583e30a05 0x11325aec6350c99 0x13fc5ab4b5f877a) (w 0x2d8e2e5869296c3 0x155a5b2c1f30619 0x16343264b678b76 0x16245ae4b698c6a)) (q (w 0x2db62c9864c96d7 0x2dbe232804108d1 0x2dba5b8c36d08cd 0x2dce31b842d08ea) (w 0x2dd630e86370c99 0x119c1ee84330755 0x11fc1cd888708d6 0x2dde01b803f0c6e))) (q (q (w 0x2de631b847b0c99 0x2aa25bdc03f08d5 0x26d45634aa98c6a 0x193430086210c3e) (w 0x18d4002859106d2 0x2b1e2e28af2936b 0x2df633d82290a81 0x2a5a45fc171117d)) (q (w 0x18ac5a64b7f89ca 0x221e1b38886969b 0x2e06303861116dd 0x26025c1c11d0615) (w 0xcd41ca4b85840e 0x13e45994b878816 0x11b443583aa9713 0x2a262d38a8890d7)))) (q (q (q (w 0x2dc25c5c1db0bd1 0x2e1c4354b7181c2 0x21ae02e80e106ce 0x4025c3c4311699) (w 0x1a4a5c6c0cb008a 0x15b25c7c3dd07be 0x8e25c8c64106ca 0x10cc5b74b9385aa)) (q (w 0x2e5e21a8862972b 0x18dc5648b770ad5 0x26c25bbc59106ca 0xe4a5ccc65d0582) (w 0x100c2ca8b9b8672 0xd841cd4b9d86be 0x2e86092830a973f 0x119c02e83dd0729))) (q (q (w 0xdd42324ba381c2 0x2e3e5c785e8974b 0x14fa5d3c43308d1 0x180c30a85451696) (w 0x2b60568b869753 0x170a5c3c6450495 0xe9c2814bab83a2 0x26263228988975b)) (q (w 0xeca5d7c3b70bcd 0x16ac2a043b389f6 0xe942028ad69763 0x2ece41f823a95af) (w 0x119c234837115a5 0xe41bb4ad38c82 0x2ed61c9839d07ca 0x2ede010844b0691))))) (q (q (q (q (w 0x2a4a5dcc63b0ac9 0x190c46f4a938c82 0x171431d856c91bf 0xb6416d88789777) (w 0x21662438858977b 0x1d6a5dfc12d0e89 0x102c1d54bc18256 0xbcc5854bc38802)) (q (w 0x35441f82389617 0x1c963928220978b 0x2bb631e843315d9 0x151a5e3c6511135) (w 0x3645174bc98b6e 0x2f2e36b86a5145f 0x87c5e6c1b10ce5 0x13944494bcf8542))) (q (q (w 0x11cc561489385aa 0x26860bd89a09587 0x115a5e8c365137d 0x149453c486590ca) (w 0x2f56028819497a7 0x1a825ebc5ad10d1 0x11cc5a646a182b6 0x18ec4ba4bd9885a)) (q (w 0x29da5eec5c517b7 0xed41c04a778a4a 0x2f86308846e97bf 0x13943414be38d2e) (w 0x32c2374be58ca2 0x2fa608d80f897cf 0x2b6a5f5c3e506e5 0xc625f6c6210916)))) (q (q (q (w 0x124432641398272 0x111e2238b2097df 0x23b25f8c5cd13ad 0x190c4d04bf389ca) (w 0x2fd61f885109343 0x2e5a563c58d158d 0x8c1a24b9781be 0x2fe62e28b0a97ef)) (q (w 0x14725fdc48110c5 0x1a425fec13d0836 0xef45db4bff8c9e 0x2d5e2168b56976f) (w 0x2e5a056c48d0159 0x12143964b978902 0x1c7e249871e8e5b 0x27124e5c5731395))) (q (q (w 0x15cc53d4c018ae6 0x2c7631a8b1c94f7 0x2a225b0c42d16c1 0x124c59f4a898c4a) (w 0x2e762398b9c967f 0x8c236ec63d0db9 0x18bc5434c038ae6 0x21ae240886a950f)) (q (w 0x1c62516c5831459 0x18ec51047198c7e 0x30162028b129443 0x273a603c12716c9) (w 0x6a44684c098aee 0x31c00380c891a3 0x15a4304856c818f 0x15a62bb8a008193)))))) (q (q (q (q (q (w 0x20422b6c431150d 0x21ca500c57b0b02 0x148446d4a87829e 0x1d24463876291b7) (w 0x231e16d8afa8e93 0x652605c1550445 0x8ea606c173008e 0x3544134c0f82e2)) (q (w 0x107e20f89069823 0x3d2609c4cf1451 0x305e06a8c1580ae 0x15045fbc3bd17ed) (w 0x109c06784589833 0x8da60ec34f1837 0x156260fc26f04e2 0x72c0e4894d929a))) (q (q (w 0x8c29e83469843 0xd3c2ab434796be 0x35407a453d8a42 0x309631f861a9847) (w 0x13241d54c278cba 0xece1d98c298972 0x30ae27c847d17f9 0x13ba616c0cf08ad)) (q (w 0x11ba277c6d50e42 0x8ea390c63d0866 0x10f2617c0d7041e 0x6a40ab4c31921a) (w 0x1b0e36181569867 0x1e9261ac0d51765 0x1dd261bc79909ca 0x15ba61cc7450246)))) (q (q (q (w 0x11ba4c1c63b1306 0x19c261dc63d09f2 0xbc06d4c3d8536 0x119a61fc239046e) (w 0x264201ac0350072 0x1a12620c64106ca 0x13ac43c4c43907a 0x15fc1c04c4589d2)) (q (w 0x31261048220988f 0x312e3b784771001 0x312c23a848f0ecd 0x313625285029897) (w 0x156a53bc58b14ed 0x53c3fe4c4f86a6 0x6fc0da85e698a3 0x315631988c098a7))) (q (q (w 0x315e31986351035 0x31662d6840d0bc5 0x1be43b486e10a19 0x1a6421484dd0a2a) (w 0x26f42dd83570d26 0x30bc2b48a1f0ab6 0x14842bb863d0ece 0xeaa286c1710232)) (q (w 0x25d425286e187d2 0x18a443483c31276 0x1be62508abb056e 0x17843b284490725) (w 0x1d8c18c84290bbe 0x26f4286834b06ae 0x2edc2988a1f0ab6 0x300c0a38151045a))))) (q (q (q (q (w 0x1dbc3af876702e2 0x1834319863f0c7a 0x1db42bb85210df2 0x21a42ce8abb17ba) (w 0x26c43b582b70c52 0x1562286c2b70cba 0x11a2298c23b0bee 0x177e21a864501ca)) (q (w 0x135a2f0c5a70bd9 0x88a37cc67b0cbe 0x2a1c3af4c5b829e 0x31763b7876104aa) (w 0x4025f8cbf112e9 0x262262fc0e1006a 0x6e418c498981c6 0x67417341b98382))) (q (q (w 0xb9e24088a4833b 0x1a5a630c1cb0b81 0xc744644c6385e6 0x81c06a823898cb) (w 0x31a60a788e298cf 0x1592635c5870acd 0xd6a636c5670086 0x8da381c70d0e06)) (q (w 0x5c446a470d8aa2 0x31c60b88c3498df 0x8f2639c171032d 0x18ec3474c758d02) (w 0x31e61a580c898ef 0x25b6125834b12d9 0xd1263dc6430ade 0x17e44b14c7d8042)))) (q (q (q (w 0x22d429f4c7f8476 0x109c2fd48b58a82 0x320e06b84569903 0x21b627280d510d9) (w 0x8da464c3cb1191 0x28644b14c8592ce 0x12441b94c8781aa 0x114c11e4c8988f6)) (q (w 0x14ca646c9cb1917 0x1b62647c1af0366 0x208a648c2870526 0x5c44664c939056) (w 0x1941cd4c958aee 0x82410589f6992f 0x326e095830c9933 0x32760b88a51115d))) (q (q (w 0x21e24f4c9e906b1 0x120464b4c9f8536 0x328619188da992f 0x83c438c69d10e1) (w 0x26761a7899c9947 0x26a61ab80d91351 0x8da652c6530cd9 0x3212528c17114a2)) (q (w 0x5c411e4ca789ba 0x32ae02b81989953 0xb5464e8c8b1909 0x10c5bd4c8b82e2) (w 0x32b6328866e96f7 0x87a657c1470449 0x107421f4cb1829e 0x32d61668c669967))))))) (q (q (q (q (q (q (w 0x1c2265bc9fb0da5 0x82410f47098d4e 0x298e5318a609973 0x32ee27385bd0d05) (w 0x115265ec32311e5 0x32fe1a7842509d2 0x14d21ffca5907fd 0x272a52cc1510656)) (q (w 0x3122660c17306ae 0x15c1c34cc3851e 0x1b4c0b7892a998b 0x33261668692998f) (w 0x332e16b82d10dad 0x8f2666c6411359 0x7cc4754ccf82ce 0x33462f7855891d7))) (q (q (w 0xe8a4cec1711339 0x3644954cd389be 0xc240c288d499ab 0x26a60bb89a899af) (w 0x33660e681d50ab1 0x110a627c173189d 0xfc41ca4cdb864a 0x217e191885e99bb)) (q (w 0x212a5b2c12d16c9 0x440cc484b9262 0x1a9c1ab84589263 0xca421e4357964e) (w 0x272c1e885c28653 0x33861e88ad499bf 0x19ba671c6530ce1 0x71c0bc4ce58b42)))) (q (q (q (w 0xeaa673c1950332 0x33ae25d8ce98996 0x1f22676c04701e9 0x33be3e087791732) (w 0xe8a678c2d50d09 0x30cc0cb4cf389d2 0xdec1974c33832a 0xa54112432f801e)) (q (w 0xaa267bc14f19eb 0x1c1450442a99436 0xa6c672470586b6 0x163c20b83929413) (w 0x33962c783929437 0x1d6c67cc2590f1d 0x169c2ca85ec99f7 0x96412987a699fb))) (q (q (w 0x33fe13985fa8f4f 0x1c0a498c00f1261 0x14343b9470387a2 0x33e4286c75d0ee2) (w 0x340e0be856a9a03 0x1d12682c58f1775 0x1b2c673413d827a 0x52414982248d97)) (q (w 0x5240d5822499cf 0x341e32b83a28357 0x1522684c1ad0331 0x1a1a685c2070292) (w 0x2ee2686c65904de 0x343e2c385c50a4a 0x1e12688c63f0495 0x34564038d13899a))))) (q (q (q (q (w 0x345e2d385950a85 0x1d6a65cc28f1971 0x34663c987a78f4e 0x19ca68dc14d10e5) (w 0x9d42fd4d1d876a 0x17cc3364275846e 0x348667c87929a3f 0x2784460827910f9)) (q (w 0x345c29f81bb0c12 0x26c42d386250b2a 0x124c59841bb8cba 0x18fc17789f88927) (w 0x34964fb85589a47 0x349e0a4829f0449 0x168a694c5c518ed 0x34b63398d2b876a))) (q (q (w 0x18ec29285c518d5 0x18fc177869098d7 0x34c60b8855c9a5f 0x14fa363c6fd0d8d) (w 0x35c5064d338b0e 0x17dc3718692941b 0x5c4698855b0b76 0x34de25c83aa9a6b)) (q (w 0x17ea699c5251a65 0x83413a4d39841a 0x34ee1068cfe84eb 0x34e269ec91d0f45) (w 0x215c3ad4d398caa 0x28d651a878e90af 0x1b5a508ca110f1d 0x7344ee4d3f85a6)))) (q (q (q (w 0x93c3c74d4183a2 0x16ec6648c8c9a87 0x2782646c56902e2 0xbda664c63f05e6) (w 0x19ca6a2c60d042a 0x1b40124d478b42 0x352e14b86729a93 0x1b5a6a6c5f3043d)) (q (w 0x19c26a7c2870526 0x2eac4e54d519a9a 0x16ec3494bab909e 0x1dd409987449aa7) (w 0x355e145830a9aab 0x356609f81370ef5 0x3372286c50d0ec1 0x337607c8511008a))) (q (q (w 0x27e44ba83e90a01 0x17b40ef88ca9ab7 0x16b42068c590cf6 0x24041794c598c52) (w 0x194e32984a29abb 0x1d6a192c32518c9 0x7542e04c6581aa 0x357e20185d68b83)) (q (w 0xe526b0ca990631 0x28e2205c40b066e 0x35960ea8d638366 0x159a6b3c4e5104d) (w 0x4b44a44d698b92 0x35ae2e785e89293 0x359a6b6c3b10701 0xb544f64d6781aa)))))) (q (q (q (q (q (w 0x1504010894493db 0x139441249458a8a 0x35c60e886849adf 0x35ce2d483350a85) (w 0xf0c6bac4a509ad 0x35e602480f49aef 0x21026bdc5bb0191 0x444fa4d7d85aa)) (q (w 0x17f4304854493eb 0x360609683fc9aff 0x8ec6c1c1cd147d 0x17b2633cc671b0b) (w 0x12445984d87881a 0x1141a583969663 0x362e3008ac69b13 0x35ea6c6c1771251))) (q (q (w 0xb3c69f4d7b8696 0x363e1798d5a9a7f 0x8926b4cd690349 0xb3447c4d91801a) (w 0x364e0d782a891f3 0x12443ca4d9584de 0x342e0a68d0a9b2f 0x1d6a6ccc3f7070d)) (q (w 0x17541d54d9b84be 0x6c08b45d5834a 0x36766cd87928037 0x1eda4e0c3fb1381) (w 0x14ca6cfc76104ae 0x368e2908da1829e 0xbaa6d2c2eb1ab5 0xfa44fc4b5196a2)))) (q (q (q (w 0x2b226d3c65d0d1e 0x4a452d4beb97d6 0x36ae20c85ec9b53 0x2fba6d6ca87100d) (w 0xa141124daf8b22 0x36ce12d878e9b63 0xeaa6daca871029 0x349c3934db7894a)) (q (w 0xade15b878e9b73 0x1f226ddcda70755 0x3542b04dbd84aa 0x2fbe2cb8bee9b7f) (w 0x1ee26e0c5c70191 0x21ca6e1c7bf0922 0x29545ee41898312 0x37162e385ea94ab))) (q (q (w 0x169c2c38c190a7d 0x15126e3c5250c4a 0x17b26e4c33d02be 0x2a6419a83ab0806) (w 0x275a6e5c53f0cbe 0x18944af4dcd8b92 0x2a243078dca92bf 0x372e2d386251362)) (q (w 0x21a25edc5d317b5 0xd840644d779aee 0xae41758bda9b9f 0x5c46df4bdb93ae) (w 0x372e2ca8dca9b7f 0x1e6a67ec41719f9 0x372c3ce4dd19656 0x375606a87909ba7))))) (q (q (q (q (w 0x2a626e6cdcd0bc9 0xd846e04dd79512 0x37162018dc49b83 0x17926ecc5c90349) (w 0x2d026edc5af036e 0x7642f24b418b8e 0x368e2bb8da29bbb 0x31ba118c5770461)) (q (w 0x7946ee4ddf85aa 0x378612b875a9bbb 0xbcc2e58db70d21 0x21a42d785ad1616) (w 0x17b26dbc63f0cba 0x15041c88de3836a 0x14945908391916a 0x2c845ae8c190b26))) (q (q (w 0x24ca5aec5930a4a 0x1e0a1c8c5930722 0x6d42a04de5823a 0x59c6bd41b5916a) (w 0x379e36d81a49af7 0x24ca6f4c60f0cc2 0x18744d8860f1832 0x1ae260cc5930b4e)) (q (w 0x2c7a136c1a504da 0x18d46d74b1f8b0e 0xfd61fa85109b5f 0x332a6f5c6a51a9d) (w 0x4ac41c4ded8dca 0x37c602380f69bdf 0x21e26f9c12b12c9 0x9e41624df58412)))) (q (q (q (w 0x37de2e989a0858b 0xa0c05284b30871 0x65a052c21911be 0x16400544398096) (w 0x12ce23c8c4080b3 0x29da390c4fd0e41 0x11dc4c448df8c82 0x29de2ca8d729313)) (q (w 0x2daa620c58f1b81 0x15dc46d4b6b8c3e 0x2fbe30f8bee91b7 0x1b6a6b9c62d1b91) (w 0x163c5a046db8c86 0x31ce2bd8c729683 0x3282631c63f18c5 0x84c6a24ca18b06))) (q (q (w 0x30860ba8c209a8b 0x14f21c8c61f0721 0xb4197453d8aea 0x15d61518918865f) (w 0x1d6a6e0c61d1b5d 0x169c5be4dc984ba 0x37e619a83aa96fb 0xe6a6fdc11d01f1)) (q (w 0x5341114dfd80ba 0x49409587589bff 0x117622e83969c03 0x3da581c1251605) (w 0xbda701c051024e 0x129434942f78c66 0x31642f284d703b6 0x17345cc85a70b2a)))))))) (q (q (q (q (q (q (q (w 0x2e6632e89b11196 0x2bca62cc05f0201 0x2bce29285890ba2 0x2fe2702c57b0ed9) (w 0xc0c4a54bf98942 0x1a224a5c6830d12 0x13944698c851af6 0x381e5a083aa990b)) (q (w 0x178a1c4c3890f5d 0x26c420b88cb0b9a 0x1ebe2d3865d1732 0x16ec12582cd0d11) (w 0x32c2b580c90c2e 0x190c46984570696 0xa1c1104b9989ca 0x382e245864c9c13))) (q (q (w 0x36da3c4c7890efe 0x2f742e282f31bb6 0x281e4218a069b6f 0x122c14a88810fe1) (w 0x1e841bc864d0f66 0x190c43b8a070f12 0x1faa3c4c8430b1e 0x33d43be47b392ca)) (q (w 0x53c42187dd09a6 0x281e6f987ab0fc6 0x1e5c3cd88590f41 0x281e50388430c86) (w 0x1e24503858d0f41 0x134c67a87588f13 0x1dac0a788430eca 0xbfc13087890eba)))) (q (q (q (w 0x1e2610582228ebb 0x281e3fa8dc10fdd 0xe420bcc02b02f1 0xe462928b690b4e) (w 0x2da42d384470931 0x113c28383911bb7 0x21dc7058a069c1b 0x2d72503c5890c6a)) (q (w 0x18d42d38ddb10b2 0x38345038b5d8b12 0x1d744218877089e 0x21dc2c58860940f) (w 0x218642187f50a4a 0x4ac43089650fcd 0x2184262880a90c3 0x1d7450388430fea))) (q (q (w 0x16247058b5c90c3 0x21843b787650c6a 0x210c43b844f0eba 0x1eec12a87cc8ebb) (w 0x16444218e0b10c3 0x1d7442188770c6a 0x281e4b287ca90ef 0x9545aec9650f71)) (q (w 0x134c3bc4a07940e 0x281c08f879304aa 0x1d7443b884310c2 0x1efc12a87d090ef) (w 0x163431a886110b2 0x21863ae884310ee 0x21843af82550ec1 0x1e5a3aec7a10eba))))) (q (q (q (q (w 0xbfc13548619086 0x21723aec75d0c8e 0x152c335850f09ca 0x29723aec75d0f26) (w 0x1d763ae811f1086 0x217632e896f1375 0x1bda3aec75d0eb5 0x162c45946f78b02)) (q (w 0x1d743cd458b8a4a 0x3e402887448ebb 0x2184262875c90ef 0x76e0ed81a48ebb) (w 0x16ec064883712d9 0x17c44158683059a 0x32632184e51732 0x128a144c28911cd))) (q (q (w 0x128e27484250cae 0xa7e146829f0dad 0x554605832710cd 0x86610c824a864f) (w 0x310c2dd8c79190d 0x20de06a8ccf01aa 0x24445d98d7b10c9 0x81c54a887290cf)) (q (w 0x1d74611878f01aa 0x8940d4830e8ebb 0x35443348e78526 0x2f6c52a486789ca) (w 0x18d42c88e0a92db 0x1d763ae875a940f 0x2956272882b1909 0x1b2a19fc33f0755)))) (q (q (q (w 0x34c6f846cb8d3a 0x2a560a48bca94bb 0xc3c18582d10d71 0x2a561038a949733) (w 0x13a45e5c42508ad 0x310e2138c8297b7 0x31e616d816911a9 0x320e43084c50f35)) (q (w 0x2da2642c625163d 0x32c2667c61d092a 0x9743d44d7b840e 0x81c6074ddb84be) (w 0x3836543879c9be3 0x197441782851362 0x18fc25e8d5a9c1f 0x141c22782e50f22))) (q (q (w 0x2e3c2804d5b8cfa 0x140634984bd0cf2 0x2e3e3c98e0f1ab5 0x36e222ac5f508a9) (w 0x71408f80f301a6 0xa1415d89d70f1a 0xbac2e6850081a7 0xae41568a99034a)) (q (w 0x964638850c8a03 0x25b43cf866b0f1e 0x16ec2b44c718c4e 0x1e7455d86931ab7) (w 0x31c426e878f0f3e 0x14044d8862712da 0x2aee32e844f0a0e 0x2aec6d2863f0f21)))))) (q (q (q (q (q (w 0x140443484bd0b5e 0x14062838627089e 0x2fc22a3cadd0a8d 0x1e7255dc2b905d6) (w 0x31bc3cf4add9b46 0x16bc0db85e897e3 0x1edc14a877898e3 0x383e1ee8c709b4b)) (q (w 0x3da4aec19f12b9 0x16647054e11823e 0x384e0e38a609c17 0x189c5b485a7088d) (w 0x8ec2fc89b2888f 0x1eb270ac0d502e2 0xfa42f44e1792d6 0x275c54c8d6a9c33))) (q (q (w 0x383c4604e1b855a 0x383e2e5863f1616 0x26f270ec4f51375 0x133c1d54e1f82e2) (w 0x243c1668d529c43 0x30a487c0d5190e 0x175c2f44d53813a 0x389626e845a9c47)) (q (w 0x300c18f8c8f0969 0x15fc0a788db1962 0x3894487431f8a42 0x2e3c40444b581aa) (w 0x243e313896d05fe 0x14cc2ce8db110d1 0x201a601c521029e 0xbfc4878c03171e)))) (q (q (q (w 0x243e313896d135e 0xbfc48785010f35 0x25b63c9890f8cfa 0x1e742a589af1805) (w 0x134c3c34db18c4e 0x1a2712ccb1052a 0x81c3ce8cb1052a 0xeac70788689c4f)) (q (w 0x309c299842f0b3a 0x1f0c0a782050bee 0x189c29389af1c4a 0x2c2c6d24c27899e) (w 0xa1443485af09a6 0x309c2e288810c4e 0x25b46d88e27121e 0x134c0928784921f))) (q (q (w 0x243c403881110ba 0x1e5242ec96d1b62 0x2c043ba490f9c3e 0x1e7c4dd84d309ba) (w 0x1e744878c278cba 0x14f42dd8b0a921f 0x1e443c787950942 0x25b442e879b121e)) (q (w 0x2c2e4b6879b184e 0x128417984bd1b75 0x2c2c3e087b10c7e 0x21743cd896d121e) (w 0x16f418f47b1899e 0x208c29e85f9084a 0x30dc3d2866b0f2a 0x94c3c8431f889e))))) (q (q (q (q (w 0x8743cf875d10bb 0x2a1c641831f0f26 0x1a218fc79d0f62 0x1e7418f890f99ee) (w 0x15c06a8e10863f 0x134c3ba82590eb6 0x25b618f878f0f26 0x1df43b1811f0a1d)) (q (w 0x1eac3e584d304b2 0xc7c3d284e512da 0x1e6c18f8a350f62 0xc7e0f6830c84b3) (w 0x25f43d5c1250ee9 0x96426987a512db 0xc6212cc79b0f62 0x34c09482e50eae))) (q (q (w 0x143c08c82530ee6 0x34e5c787db0f92 0x26ec3c98d230f85 0x30dc2c0865d1806) (w 0x113c54380d309ba 0x14043d440d38c4e 0x1e4a069c0d30f4a 0x14063d2821d0a02)) (q (w 0x28cc3ad40d381a6 0x139428784d310ba 0x28ca3abca870f26 0x1e4c4be8cfb09a6) (w 0x1e6c3ce80d30eae 0x1e7a3abc90f01a7 0x143c26e89bb191a 0x134c32e8775024a)))) (q (q (q (w 0x12346fe47a98f4a 0x18fc2508d8e8f63 0x113c25e87910f1e 0x34c3ab87a90f4a) (w 0x7441e887048eaf 0x259c11b88d30aaa 0xb5406c882b0d12 0x1d6206cc4e51126)) (q (w 0x134c3bb8779049e 0x243c4be812b024a 0x9641bc875701b2 0x34e3cd879d01a6) (w 0xc7a06cc58f1b89 0x2e3c3d2424f85ae 0x304a12cc5010f1e 0x375c2f4431f9c36))) (q (q (w 0x26c432786830b76 0xfc43c985a7063e 0x34c12c84e50a16 0xc7e5fa85e884b3) (w 0x17a41d585cb0f49 0xc3c28981eb07e2 0x169c0348125050a 0x189c52784cf097a)) (q (w 0x964269896d0b4e 0x1d02069c79b01a6 0x14c212cc7590246 0x12345a6450182e2) (w 0x1d060268b268e0b 0xa6614c81f1061d 0x11722e0c5c10d05 0x1e52229c34b08a6))))))) (q (q (q (q (q (q (w 0x35c66a445d8b0a 0x1b540e88aea8eaf 0xcc23bbc53d137a 0x1ea61c28381001e) (w 0x2f1238cc7190f1d 0x3e242ec2cd09ba 0x131406948939b22 0x234e70a879e81a7)) (q (w 0xd3c4a9490f8f2a 0xe7401c839292a7 0x25f650c89b292db 0x30b24ccc04f1331) (w 0x82470449b3884e 0x28661748972937b 0x29f241bc2d5106d 0x191c1344a338c8e))) (q (q (w 0x1a92575c2ff149f 0x97c3e5497b92f6 0x2e3e06987a09617 0x20425e2c2d51925) (w 0x4ac07b4bf5950e 0xb643434c0380ae 0x38c5fd4c278cb2 0x13e423c846497f7)) (q (w 0x1b6c4848564985b 0x31dc30786630cca 0x242617785c5161e 0x320e6c5858d15b5) (w 0xf660a7858307b1 0x1ad22c1caed14e9 0x11c42324c8d8136 0x171c4ed4c93885a)))) (q (q (q (w 0x3356301846493b7 0x10fa67bcacb0015 0x175c62948bb9176 0x348e0cf83a5081a) (w 0x331a6c5c00d0325 0xf2c22a4cc782d2 0x4b4288445595d2 0x27160ba89c495d3)) (q (w 0xb2e2b382cb0ac9 0x363e3e680d30f9d 0x364607b8abf0709 0x23aa6d2c0d30f2d) (w 0x1445f448eb8242 0x36ee09387449b63 0x36926e2c0430495 0x13d46974dfd9086))) (q (q (w 0x383e12a87a09c13 0x1e5a708c35f08c9 0x33443424e25898a 0x38a61f285e89c4f) (w 0x3894715c8430f31 0x13dc23c8e109c5b 0x38be52481969c23 0x177c67b4e3182d6)) (q (w 0x11e4200835f1582 0x31a44614e3389ee 0x3894126879d0886 0x38d626a83aa9187) (w 0x1e3a71bc74901f1 0x280c0cb4e39849a 0x280e0f5822f01ea 0xc6450182010e91))))) (q (q (q (q (w 0x17e42118221050a 0x280e471814d087e 0x1e7a4bcc97901e9 0x24bc03585b513b2) (w 0x17d4312822f0d6a 0x110c21f8a8d0636 0x25e44718147029a 0x389442188c31406)) (q (w 0x371c4d745b59c72 0x15646e3876c92f3 0xa7c0b581970396 0x27c411086e50096) (w 0xc742fc85f50842 0x238c0a68443087e 0x1d8c1d58759078e 0x38da4ecc43b12f2))) (q (q (w 0x27642da81190282 0x13242668e3912f2 0x383c21d84b91186 0x32cc70845b59c4a) (w 0x191425c84c90756 0x16d671285b51c5a 0x230e23c84f71609 0x1bda4bcc4c90756)) (q (w 0x16d237bc67b0b3a 0x18542b745b584a6 0x11924ecc64108ca 0x18f44604a038c2a) (w 0x383e1ed83aa960b 0x4fc71dc9a71851 0x13dc1d54e3d88fa 0x2d4e27b8b529c7f)))) (q (q (q (w 0x30b22fec5fd19a9 0x16541a44c2d8c7a 0xd41ca8cd58736 0x2f0c1d584f7098a) (w 0x11e425c8a370016 0x282c2364bc38992 0x140744a0b9186 0xa741528a3e9c83)) (q (w 0x11ac25685029c87 0xdac5dc44ad88ce 0x13e44fc4bb98ba2 0x50404849f98c7a) (w 0x14942c485649c8b 0x1943a24e478c6a 0x343c0218c6a9c93 0xa400789f09c97))) (q (q (w 0x3cc07c8443087e 0xac016855a9c9b 0x327a015ca7b01ee 0x29a53dc95914da) (w 0x327e21a821b01ca 0x393e306861908c9 0x1ef4728c8430f75 0x395642187ce9ca7)) (q (w 0x395e42180d30fdd 0x241a72cc297043d 0x33da72dc3d90bea 0x19045cb848116f6) (w 0x2d2c4994b7b86ca 0x2d2e2c9861f0a8a 0x1b3a533ca6706b1 0xd644f8870104ea)))))) (q (q (q (q (q (w 0x8c40d6819284eb 0x834367414b8296 0x170c03587330476 0x27a213ac84304ea) (w 0x8f411b802d0132 0x5c46108cd918e6 0x20ec616402d84ea 0x169c64249e989f2)) (q (w 0x321623e851c93e3 0x26c2140c28109d9 0xf3c43c4cf78cba 0x397e2118c3e9cbb) (w 0x11ba730c423087d 0xf6c1ba4e6386ea 0x255e4ab843e9ccb 0x25a642c4f91909))) (q (q (w 0x2b842ab4e6785b2 0x13e44d645578ab2 0x2b862ce891c935b 0x3092734c475160d) (w 0x13cc5b74c258426 0x39b605c844c9cd7 0x66e2908cd90335 0x39be2c883611599)) (q (w 0x262a738c9031961 0x217c21e498b825a 0x39ce1b589da90bf 0x1f221a3c3470899) (w 0x18847054e759c2a 0x39e619c8ba89cef 0x22604983e10111 0x2d321f0c59311ed)))) (q (q (q (w 0x29d41ce48f79cf2 0x39a62168e689cf3 0x47c66e8a9d01e5 0x12941f1833e953b) (w 0x19042168ad308d6 0xf941f4846699bb 0x27f602b89fc9cf7 0x263e320836b131d)) (q (w 0x2b3a73ec46d0755 0x269c57c4acf8c5e 0x6cc0d6830e9cff 0x25c602489709d03) (w 0x3a0e04e80a1022d 0x432742c2a30449 0x334c2874e878956 0x2b3e2188ace99a7))) (q (q (w 0x32aa744c28f198d 0xf2c1fe4e8b8b0a 0x8e21fec5130a1e 0xebc1984d859b0a) (w 0xa74090830e9d1b 0x2e9e2798ba68243 0x39b250dc3651435 0x16645ba4e6d8676)) (q (w 0x117c7234e8f88fe 0x21ea22fc52518ae 0x4c289487b803e 0x361e2d88d868027) (w 0x1362723c0df08d5 0x2e6a748c3a50752 0x39942334b9b8b2e 0x3a4e1f3897e9ccb))))) (q (q (q (q (w 0x30a74ac0571671 0x354c54240c3800a 0x178c0fb85d69d2f 0x18cc4dc8b1c9d33) (w 0x2c761068cc69373 0x281a74dc47f16b1 0xb6c51c4a078c42 0x3a642f64e9d85b2)) (q (w 0x2db630f8b6c9d33 0x15942b380431215 0x2c562068b149217 0x86632282e90431) (w 0x375e0fb89d71bad 0x27c23484af0c35 0x28c30d409f813a 0x27c22684a919ba))) (q (q (w 0x1494320862b085a 0x28e3208e72813f 0x27a257c5a91a65 0x2e541ba409f800e) (w 0x1244954aed95da 0x11dc2324049809e 0x191458b404f885a 0x343c7258372962f)) (q (w 0x337631f893a972b 0x3a72418c83b1061 0xf6c4184e7385aa 0x1ac57343df87be) (w 0x3a764eb8dca95cf 0x2d4631e8b511b4d 0x2eb241ec83d19e1 0x80409c4bad874a)))) (q (q (q (w 0x172c27f8b049b4f 0x28e2c380a29d3f 0xc3a2e0c5c10d0d 0xfcc2854ea18256) (w 0x359456a4ea389ce 0x2094454826f0cda 0x18f449d4d658ca2 0x2d261b88b489d4b)) (q (w 0xeaa753c64108d1 0x240614ea98986 0x21f643e8c628187 0xd12755c2d516c9) (w 0x11521e0c01d0782 0x6dc0ed44558792 0xe3c58841b784f2 0x21ca0edcb5508d6))) (q (q (w 0x3a3213cc0f9001a 0x6c42978d2b15c6 0x3c1964ae38022 0xdcc1f18ab89623) (w 0x190c1b48d029573 0x227e21b889e86d3 0x92a354c2470d51 0x190c0bd89a103ce)) (q (w 0xeac4ea83729343 0x149439d83e513ab 0x10dc21a80090c5a 0xefc70383449d5b) (w 0x29411485450a82 0x1c31685250c86 0x10dc21a84310c22 0x90c7568566814b)))))))))) (q (q (q (q (q (q (w 0x2962928643014a 0x92c1f280e513a9 0x199c004873b0ace 0x84c052861b04fa) (w 0x90e31686430a4a 0x15142a083bf1c0d 0x1aa4058822b128a 0x186c13f86670486)) (q (w 0x84c2928643014a 0x2c6c0d240a58c5a 0x294316852502f6 0x6941158bb08487) (w 0x18b4109809d1342 0x8b221bc525014a 0x18b40ad85410382 0x90c21b8d690d53))) (q (q (w 0x84c2928643014a 0x90e4308798814b 0x844a283690015 0x14940ad86a90a8a) (w 0x10de052862d0426 0x24e2354c62d1635 0x9f430d842f067e 0x158c1b980410496)) (q (w 0x1aa40d2862d0426 0x190c12185250db6 0x57c005427d8b8e 0x158c253800a8ac7) (w 0x15ac0bec17d094f 0x90c29280a504fa 0x5f42b3427d8c86 0x190c12180a50a4a)))) (q (q (q (w 0xda46b9800a82fb 0x294292817d04fa 0x149405284a682fb 0x15c2c2838284fb) (w 0x190c1b88d0286d3 0x2c1a08a56894f 0x24e42b185449273 0x5ec21b81a50f6a)) (q (w 0x84c321856b0aca 0x129c13e80a50c5a 0x379a2b1c52502fa 0x15141a083ab0f6a) (w 0x190c21b800b02be 0x9f4052862d0426 0x158c1b58525094e 0x10cc47040a582fa))) (q (q (w 0x2962c380a482fb 0x18b40ad82bf0459 0x18b40ad8bc884fb 0x1d944218766857f) (w 0x158e3988d2a886f 0x1df2470c33f0a7d 0x238249cc7e91302 0x108432948e18c56)) (q (w 0x4860f981208ca7 0xc2c33981c90a6d 0x14de5978a6d061e 0x2d4a4a2c26f1ac5) (w 0x2fdc4f849a18282 0x117a4eac5a71a66 0x18ac59b445f8b12 0x26b631e89ac94af))))) (q (q (q (q (w 0x193c2f78b670d2d 0x24741908d6c9637 0x16fc4cd86d70d4a 0xc240d6866e8643) (w 0x1c3469c4b378536 0x13a41908451041a 0xd3c4128a0d12fa 0x109419044519352)) (q (w 0xb643408c431046 0xc861a789a908a2 0x114648e83b117bd 0x2094274c1d515a9) (w 0x1c3630e8b688d03 0x321222fc54b08bd 0x198c704497d827e 0x276e2c389da9353))) (q (q (w 0xf82506c4331cd5 0x165458a43e18c3e 0x2d4e2458b9a962b 0x286a5b3c4351c8d) (w 0x18747054a1b88f2 0xf7e27f83de9737 0x242249ec57f1279 0x15f44a949098c7e)) (q (w 0x20c627f883092a7 0x1eba5d8c6071bd1 0x18741c847af8b2a 0x52e2bb814a8723) (w 0x27f25e4c3a51cdd 0xc8c42f49fd8afa 0x2df63128b7c90bf 0x38da2a3c62d0a8d)))) (q (q (q (w 0x15cc0154bdf81de 0x22c0ee807e8057 0x105c374407f8126 0x24e09f84928117) (w 0x179a249c335095d 0x198c70e4bf79216 0x340e2bd879e990b 0x1ba2447c88f1209)) (q (w 0x7642b34d63961e 0x35a631d860f1226 0x17026b6c40507dd 0x1706683873919e6) (w 0xa8465681b1119d 0x28c2598df899e7 0x210c3f844b39436 0x12407c4a1b8ffa))) (q (q (w 0x3947314049955e 0x1f32557c6450012 0x14b40c94d079caa 0x142c4cd89868a5b) (w 0x8e24c3c82515aa 0x26c2138c27104de 0x379e31285a713ce 0xf841d5836f13b5)) (q (w 0x2dba1b7c6350a4a 0x2fda1f0c63d09f2 0x19042b2815f0712 0x161c6998b1f0a4a) (w 0x164c5bc43898c5a 0x210c06987f297ef 0x33861e78ce09bd3 0x37e61e683cb15a9)))))) (q (q (q (q (q (w 0x1e2a704c0e7170d 0x1572705c77f01a6 0xe0a2aec1cd03aa 0x2de21c1c3851d1a) (w 0xee428e4e1d8b32 0x2bce5798b949c6f 0x391e1c983bd1599 0x15ec419c1711065)) (q (w 0x1b86370888e9cc7 0x2b22562c4811589 0x17144dc437386e6 0x325e1b28c969373) (w 0x10fc21084230649 0x10d44e34e6b8886 0x27fa737c47d01be 0x1adc61f49ff8ae6))) (q (q (w 0x108421183a3177a 0x1d0407c4c3f8bf2 0x18845ac474181e6 0x16846478cac9d5b) (w 0x22a40888d649d5f 0x44627284a30a1e 0x3c2251c4e50d01 0x1a0637287371756)) (q (w 0x2c42758c37f032d 0x3ace07c87410dfe 0x2fda278c1ff09e1 0x5c4594bf78c3e) (w 0x2b6a75ac6151752 0x158a75bc61f0b26 0x168c65245638db2 0x2aa275cc7310746)))) (q (q (q (w 0x25143384ebb89ba 0x2c7a75ec651123a 0x161453f4b1f8c56 0x3afe039895a94ff) (w 0x1714642873d0755 0x31660598c588e7b 0x144a760c4550745 0x3a7c60945378a6e)) (q (w 0x142c1d8866c9d87 0x23e03a808e9d8b 0x17d411d8abf0ab5 0x1a8a55fc5f9083a) (w 0x17e472f4ec785a6 0x3b262d485e69cbf 0x15ec64e8a530479 0x2d0a529c2d502e2))) (q (q (w 0x3446bc4a039406 0x31d461a4d799cd6 0x199c1414c7581aa 0x14b60b4852c8507) (w 0x19ea333c4fb1349 0x161c16549a59c36 0xb2e31d85c50a4a 0x358a70dcbdd0ffd)) (q (w 0x1a126b1c4170b1e 0x2ade16a8171156e 0x3aca765c0d30f45 0x14ce29a8533076a) (w 0x1aa229ac9430ea9 0xc624a1c5250b0e 0x9da0fdc2b303f6 0x9de32c820d05b2))))) (q (q (q (q (w 0x19041b284791405 0x233e66b88ce9407 0x2c725a4c0e11691 0x15544884b1d841e) (w 0x180412a8ac899af 0x16444da8daf06ca 0x19322c8c6370922 0x29822cbc61f0b2e)) (q (w 0xc6c46d49b580a2 0x3ace69584429593 0x2d34459801f1695 0x2d2e24585990672) (w 0x39dc304860b0f3a 0x20fc62d4ecd843a 0x196c6d5483f89ca 0x14cc2ce81290e8e))) (q (q (w 0x53c29085770462 0x1664766843b1b7e 0x1e7c6d982550486 0x35ea299c243140e) (w 0x325446a81eb11f2 0x1ff434d87ff02e2 0x18243058b4b0a66 0xbfc1218a071cee)) (q (w 0x26d2299cdb3043a 0x6540d68c79183e 0x15dc6d18c951af6 0x1e740d6c171029e) (w 0x79c6af48f985fe 0x26d618885e50bda 0xc6432dcda90cb5 0xa14336859d136a)))) (q (q (q (w 0x23e43e386511232 0x36d43e448f98cfa 0x7ac64a865a936b 0x29a42f6465b8f3a) (w 0x2db434884fd0cb6 0x19343018a270bfe 0x196e23f86370b32 0x31bc534cda90e8d)) (q (w 0xb3418885ed0832 0x32562cc82550cb6 0x26d464a859d15b9 0x2ddc5b68e8f11f2) (w 0x166423f864d0c02 0x1f0a47cc2550c6e 0x2ddc5b688f917ea 0x166423f864d0c02))) (w 0x36cc29982550c6e 0x5338f2a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051161),(9,563003285440143392),(13,56825601668094157741260933),(21,36573806527539157284364295),(22,6328060360181115262208229397959861173962033502867156390690820),(26,999917878961578119),(36,314466089934835932292681244690),(39,9076798001594171441305),(44,689131017068421252),(52,16980287516),(53,468430992672219143),(63,62871743399174749788635270),(68,7637744768020833730696),(69,9408884439714115428528),(70,515045322516465967765447049350),(71,62871706577752443885592718),(73,1013431975439507609),(75,69826370846779),(79,69823915677937673894011027),(81,127008962699471),(82,127008962437301),(86,1031441426146336915),(87,959353042293014660),(90,86321931657268),(96,117110136283270),(97,810733705035423879),(99,954862087519273109),(100,70126220757660545743331415),(105,139102516093015),(108,127007486189744),(120,4021840617514677665836),(130,1270064574820999191),(131,4021840617514677665853),(136,38388006895682101157822516),(137,1022374296796299300),(144,68723839049745),(154,106113677860892),(156,7121298999746992775313),(158,123705863905296),(165,56631627194406),(188,10847144912193109417993),(190,76473634987712128990503090),(196,57728051879975),(205,3837386693622905561120),(206,4648863265240792809516),(213,3557171245),(214,38387195256942410892484633),(218,73753182904656193364852913),(219,12819341489),(220,1067459227310989472),(221,9408979014206577254596),(222,4949472500775113761819442522833044),(231,30239925592079),(237,609136927743874817037295599753),(250,9408974506756511072358),(253,7121298995898500776081),(264,14646976032994075500562),(268,7932969249239809179798),(280,59380540940324),(289,1753300),(292,12819161239),(295,69823350824992),(300,5756068777312087449624),(310,1819549918512554033),(312,33539064520726),(314,772460822158370038920660011595139405365856999921949130756),(315,571990141984759834),(316,247727118711201797),(318,9335083925129450070164),(319,9076897086833086128283),(320,3542202753600629358668),(321,8080529691580627828890),(324,1819489987679600669),(332,35737148063773),(335,1819487788119474205),(340,37479061866046405432672284),(341,5111771402567281864138860839272596),(347,139101174472756),(351,8449626711987857039533),(354,7084410015749225414812),(355,1135012671898681500),(356,1135011022027219100),(357,1148544913941905582),(368,1432213955031851062),(369,4648867771589467684908),(370,106115690905654),(371,64987179116064012466552977),(373,140200686117036),(377,140200551833772),(379,77078356174452272812998838),(380,139650863194294),(381,1035950524204638342),(399,8781713125361339580448),(400,2576175538225112369901912153579564),(402,27203967239142594794635270),(403,468429891483115525),(404,55531042127949),(407,3689691127350883926025),(415,1031444175731146949),(419,604185167070210948325499510932),(424,232759931426677612220204130308),(427,123616465476733266517180420),(430,76471494859125663271723153),(436,544975691784421401),(439,9187519006129992007815),(441,4990047236500344315688311944822918),(449,802216581217963555740656402436),(452,589330793846625478553500041397),(454,1121523314164293729),(456,9335174024613210955956),(465,224306412503116),(473,140204713099489),(477,1148544912331448496),(480,116561655931021),(489,38387453479846891496267846),(491,968384434159108228),(492,454917444139032629),(495,1148536666665394383),(496,9408852906269715611783),(506,436900846203306001),(508,53331481591825),(510,12396648908482947579920),(511,3542180230654153293840),(517,68010047270111171421732997),(527,55531176370249),(532,454910296843141124),(533,15301812329),(539,117661972496408),(540,468414496642482183),(544,5704810547),(547,1139547610426417365),(552,4686036001855420047430),(553,4706034071859284243751928628248601),(554,468430991934496847),(558,13422764137),(559,1121527164602982526),(563,999917878962077846),(566,1013428127551529110),(585,1099005318041018569),(592,140204712566957),(593,572025878663061551),(595,8560329705974398378119),(598,628947897159993720095716720790),(599,1099005318041018564),(601,1040457423105220809),(602,77072858387118536547295257),(608,139102047010973),(628,572025878461538351),(631,4649011904371877331020),(632,12483698833),(640,495453140528062486),(646,5608377720134768689176),(657,224307217989731),(662,468404601172123684),(664,4058752127205888016406),(665,9187347831402879582233),(666,9297807599667823976470),(667,37782510936674313141977120),(670,495452590638293065),(673,1062977070777794724),(675,584376917884760118676226982052),(676,314454301432238054227293814788),(683,807170154911494033511581073480),(686,468430990793498671),(687,9002984003701568995476),(688,30240126844950),(689,4021840605968463151148),(692,60480052568119),(694,8412688192242479177875),(698,8389042205),(705,9408812373322910736582),(709,1040457422299799716),(712,9187519003930767466689),(715,1121531562515169481),(730,139103321989303),(736,15053115177380602298444),(746,8818584118607547416748),(751,999917878961954963),(752,1139538264443191472),(766,1103503968993730758),(770,139104060145843),(809,563001636575420442),(813,2843683973266694796685450434776861210745151513),(819,1148541614534811808),(832,20937795375076831286313785140057784364),(841,140203706269886),(842,136904768676053),(844,213856219611140),(845,1121513960731312182),(846,216055242866692),(847,218254735982601),(848,9335097462319832539309),(849,213858904293420),(850,222652312633348),(851,224851335888900),(852,1044961022799421613),(853,9408947490108965724326),(854,572025876515348512),(855,3186967),(857,3252503),(858,3173083187703512612868),(859,3350807),(860,222105711362097),(861,3350811),(863,3318049),(864,3350817),(865,14315123789751604518916),(866,3252517),(867,2662693),(868,3350821),(869,257522357772169769666331328516),(870,3285287),(871,216057927548972),(872,3837386691975785865248),(873,217707194990636),(874,216060075294796),(875,222105241501740),(876,224854020571180),(877,1044962122311065775),(878,9408879931166014644374),(879,8389009453),(880,623991905910089027230478467269),(881,105007051849766),(882,222657145061452),(883,12684615805),(884,1148545463832150192),(886,41211057896759131286836115244764561558),(887,3187007),(890,3350847),(891,76473782561643821368385589),(892,626471413061271037147977580700),(893,64986478234349958525878326),(894,3318085),(897,33551455035462749084246022),(898,8449568167941815607444),(900,27204004159657834113449988),(901,218259904036963),(902,139104932913368),(903,9408947493957323702462),(904,3219821),(905,1148544913472413897),(906,7969961829224622252167),(907,3318097),(908,1148557008100057140),(909,3318111),(910,1148541615004664012),(911,1040455222470844551),(912,1148538315932745878),(913,125357748330601),(914,2213848004917117108228),(915,270245117787734022),(916,8449581680390435315848),(918,1031448024021803144),(922,8449622214435878797445),(925,8560329705973257527462),(926,9408884439714384060622),(927,140202833862860),(928,224855966613529),(932,109961364504585),(939,1787976884513071108),(942,1139537711398584407),(955,311992023466418580665611681865),(964,3557064723),(979,106106496385048),(980,802216581217963559589350285382),(981,85768417058849),(982,40134322102294),(983,9408979014205906165941),(984,70125556787483129102409863),(985,1144024264970862617),(986,74357940935341591244529842),(1038,134702322122872),(1041,463922444504809545),(1042,69827377741886),(1043,51682885672982),(1044,68726255427661),(1045,69825297276990),(1046,110511187443849),(1047,4026982453),(1048,9408911453064871403718),(1049,468430990793433110),(1050,454903698095915033),(1051,70126220505415531740192793),(1052,47832447057945),(1053,140203706269907),(1054,4685968426419525967894),(1055,4685927911616743383062),(1056,34088551882774),(1057,712789),(1058,9408839395470833500310),(1059,73752444949314405024301189),(1060,7969952822025367494789),(1061,46733606690845),(1062,1067469668241670228),(1063,495453140528439366),(1064,8006751685094735937600),(1065,977347095474798616),(1066,4649007398023202455628),(1067,106113677393944),(1068,1121531562716569813),(1069,977365238222061640),(1070,1004407726102994969),(1071,468429892288585764),(1072,1736791),(1073,8523368657784919367830),(1074,572017632124526614),(1075,70126220505421030774726681),(1076,1148557009576886460),(1077,8449622213886123122823),(1078,4685909891719199383577),(1079,9408852905719019782279),(1080,3172948079714691497988),(1081,3691421732),(1082,136905774579798),(1083,9663938585),(1084,3320765255823988736044),(1085,98417364869254),(1086,9408965499556988379308),(1087,16845873277),(1088,6778486837),(1089,139105066664108),(1090,14295875741),(1091,70125667499474967975755911),(1092,69825498669118),(1093,1139541563179573456),(1094,1144045712428294318),(1095,9298230997419579539653),(1096,8302007725051375820960),(1097,270245116848054277),(1098,118207768879236),(1099,84122774044758),(1100,139654890217658),(1101,68727664451613),(1102,15906586830),(1103,9076897086833690034323),(1104,959350843269759108),(1105,117108257235078),(1106,65289410570967669760229521),(1107,8560262138234816569353),(1108,8523849788),(1109,1121512861085368344),(1110,571992890495336480),(1111,571992890495352870),(1112,69827377504309),(1113,8560320698775009566884),(1114,73753182904656193364852908),(1115,8560262140434176311432),(1116,8560262144832491298952),(1117,5704745013),(1118,4095636601008770613294),(1119,4685936918815998222391),(1120,1148557009711120606),(1121,1013428127551529120),(1122,562985690770677785),(1123,314469716896762211421487816748),(1124,28715308994614063085436932),(1125,139100905971886),(1126,468429890140897318),(1127,292768064666525749),(1128,563007134804353069),(1129,1035875747950419993),(1130,34088551882790),(1131,62871706505693199774892168),(1132,16980230301),(1133,56631627382837),(1134,468429892288651341),(1135,1071983720276877513),(1136,71335183677961896652873934),(1137,5704687652),(1138,139104127500494),(1139,35737685041184),(1140,314465183056012789434441646124),(1141,35737684910097),(1142,53332622712857),(1143,16712114228),(1144,8412616123095850721344),(1145,6107603012),(1146,8412616117598292582454),(1147,574473397201542202149601181828),(1149,8781695134059420057773),(1150,105015575634054),(1151,968391031027835033),(1152,130857454665901),(1153,8389099571),(1154,9298230997419579539660),(1155,55531042127945),(1156,1148545463832027319),(1157,74357719601440902302056625),(1158,68727664648261),(1159,1035937871296913433),(1160,4685909891719534927897),(1161,140204578291884),(1162,1071984268556165296),(1163,72241914774010535626440844),(1164,8389099573),(1165,38387896237737305700835372),(1166,8523849836),(1167,130857454665777),(1168,15905824890),(1169,869298093920936096),(1170,1007701),(1171,8389140533),(1172,2140029502323630850052),(1173,218254266122244),(1174,468414496642482201),(1175,106115691372716),(1176,57179235549189),(1177,9187541525778134745284),(1178,6778691657),(1179,1026930679088848960),(1180,9298059818841827352626),(1181,1148553159809441964),(1182,4464566976134219612168),(1183,73753035317191151377686613),(1184,16711606324),(1185,127008962420909),(1186,32945590051500394952376348),(1187,16845348972),(1188,53331213426705),(1189,4685968442362645880865),(1190,4058752127206357917734),(1191,8389492821),(1192,1148553160883183793),(1193,463918595274473497),(1194,103915996954781),(1195,8389304380),(1196,68725181546556),(1197,7674624745369370738828),(1198,105565935550637),(1199,1139538264443338916),(1200,46733808017444),(1201,391858252256043033),(1202,4899209241),(1203,69825297104947),(1204,15301517385),(1205,864776896871931929),(1206,8560262142083443753095),(1207,14966071328),(1208,328793011515498503),(1209,9224227824150620070042),(1210,1148557009711120574),(1211,16711688246),(1212,9335065931074388959392),(1213,14942191480071398768646),(1214,9408852905719489896601),(1215,7674552683927042113669),(1216,68723033915421),(1217,77077544414117043620905126),(1218,4095636594410358423596),(1219,314474552489441285133836959788),(1220,999917329071923353),(1221,53330676514833),(1222,7084252354570109820981),(1223,8523409190731657134287),(1224,9076811514592278274246),(1225,972895730301067411),(1226,118209782145156),(1227,9408965501208202059959),(1228,3837377671030823395333),(1229,38387490413869084560539692),(1230,3837386689776091471927),(1231,8560302678878136598664),(1232,8302007728900203356305),(1233,1139548161053663293),(1234,76473782561670215486791873),(1235,1013428677844263072),(1236,1148541614736023735),(1237,896273507364388902),(1238,1148541614467752086),(1239,126457259958377),(1240,139105000005820),(1241,51682885181459),(1242,1144039661892517941),(1243,7969952822025031950489),(1244,9408961001457939103841),(1245,140204511650014),(1246,4362559541),(1247,1040457422433992870),(1248,468427692459982865),(1249,4058752127208035786790),(1250,4058752127208975163439),(1251,9408852906269715611798),(1252,117659959222405),(1253,544992186539229222),(1254,32946549349750620708782124),(1255,468430992873914404),(1256,2109620692289712716710386317246500),(1257,9076897086833086054523),(1258,9335151506615074193608),(1259,139101174472878),(1260,71939609662750368669941926),(1261,1108012517295775942),(1262,69827377872958),(1263,9297978754048064987190),(1264,1148553159809417388),(1265,9298194926832661831741),(1266,9298059818841827450941),(1267,9261364533069014925476),(1268,9408911458012673679558),(1269,810733703222796349),(1270,1076430138117726263),(1271,563007134804648013),(1272,139103724937380),(1273,9076766467046702309459),(1274,382838957232398341),(1275,3800290512154428325892),(1276,1148557008301646014),(1277,1787959290313760772),(1278,463910897484857369),(1279,544994935452770372),(1280,126459139006569),(1281,71939646596775861007605961),(1282,7315562573),(1283,136904701550793),(1284,563017030409134125),(1285,1013428127551528985),(1286,9076811514592278274183),(1287,34088551653395),(1288,12952453172),(1289,69825498669088),(1290,1148557008100319422),(1291,1148540514956067020),(1292,9224241334949502181530),(1293,125358688600164),(1294,34088820334614),(1295,56631627472951),(1296,1148544912331448513),(1297,468430992672604215),(1298,65289669037080275546341511),(1299,9408812373322977894601),(1300,139102516789452),(1301,69822679752751),(1302,454910296977907737),(1303,47832447205383),(1304,8707800048278948495422),(1305,105563317805111),(1306,4295409716),(1307,981902929958609095),(1308,19345063877848428137775132),(1309,14160666692),(1310,175375997321260),(1311,4648867771589669011500),(1312,1040453574143418569),(1313,8389099579),(1314,8389091357),(1315,9408965508355497582782),(1316,69827176046639),(1317,13422034969),(1318,69825296998447),(1319,105565331325049),(1320,468430990793490487),(1321,549710667369640007405794762807),(1322,70126220505421030774784055),(1323,75566940564456010818404530),(1324,468429893161099269),(1325,2147688465),(1326,47830903496711),(1327,614092011044941609280845578388),(1328,2361444477154332344336),(1329,314456114820962973672685223952),(1330,8523368657784785150088),(1331,212949263467218826628199448582),(1332,819734303528632345),(1333,9076798001594171465878),(1334,8389140539),(1335,2147688453),(1336,69825297129531),(1337,140203236507838),(1338,14631444681),(1339,125907840344228),(1340,1148544913740849353),(1341,309512213788584212968776409134),(1342,136352327991351),(1343,544979540276461593),(1344,572024229395554336),(1345,30238717452295),(1346,604183655912936430039030988932),(1347,6778445877),(1348,139103590383803),(1349,108312969494662),(1350,5704441875),(1351,468429889805164549),(1352,1148555359436914878),(1353,1040449725718405270),(1354,215419098289421144135032782852),(1355,572025878461554743),(1356,12953534641),(1357,105559626096665),(1358,534855084150571503190670549017),(1359,454916894382882841),(1360,572024229395554366),(1361,59930162405413),(1362,609133602681357536392912240786),(1363,127557308375089),(1364,1148554809681100897),(1365,68727664549917),(1366,1824027674583752780),(1367,569519521387309359252769267859),(1368,436900846203641888),(1369,34088820334630),(1370,53331481927712),(1371,572017632728326199),(1372,631424986976031819071848169606),(1373,1148557009710751933),(1374,9076798001593969721415),(1375,609133602643964089856338354214),(1376,8191327264457543311495),(1377,968391031363379333),(1378,8523395679382079217814),(1379,140204444541154),(1380,108308808376373),(1381,8560262142083443769477),(1382,574473094970082798742581878982),(1383,972894630655205523),(1384,468430989786742820),(1385,8523395679932774531204),(1386,69827377872990),(1387,9408974512256620175567),(1388,14631403599),(1389,1148554810553598168),(1391,4612154448320548937801),(1392,15905841277),(1393,490938544308133925),(1394,32946918275626545650696196),(1395,3837386691972967055367),(1396,436900846270685201),(1397,100065759666241),(1398,5172623584951930333818784113606856),(1399,6778691589),(1400,5172623582532897679568863211520038),(1401,9408961000908049268936),(1402,563017030878896181),(1403,1076486768202145926),(1404,15101239502),(1405,4021840609816753848364),(1406,436900845800652817),(1407,436900845800595473),(1408,53332622712861),(1409,4685909879624235933725),(1410,1148557009174118615),(1411,9187451443338951557268),(1412,905307647540011140),(1413,1121506268646277184),(1414,9335178535356912148612),(1415,140203236270257),(1416,11953868503918762827785),(1417,123709689569486),(1418,125907840344240),(1419,8191327264458147291289),(1420,4990042280206309504225034221305990),(1421,631423777164660360175984369734),(1422,247726020004995076),(1423,1062976521022120100),(1424,1121526065091354820),(1425,9076770979996407218326),(1426,1121527164602982497),(1427,1842020078028251140),(1428,126455716831366),(1429,1062977070509400240),(1430,53332421566496),(1431,68723839180832),(1432,1121520017173192864),(1433,1013431976379097248),(1434,6376087637),(1435,563017027993190445),(1436,53328260309000),(1437,53328260309014),(1438,53330676228118),(1439,1031448023216103557),(1440,1108012517094449353),(1441,8781695141208057897161),(1442,1148548761964372158),(1443,140202833731774),(1444,8523368657784918974599),(1445,75264081897727052968698036),(1446,8449581680390569533588),(1447,70126220946839223790018693),(1448,9408979014206107541697),(1449,9187509990133973196998),(1450,9076770979996205965462),(1451,1121518367436087446),(1452,1148554810553467081),(1453,5152341173534926822957440892027030),(1454,900819984656367641),(1455,9002984002601856114836),(1456,9408960992110882447510),(1457,140202632405182),(1458,53330676531217),(1459,9076770979995400216723),(1460,136905574113496),(1461,136904701681880),(1462,136905708314840),(1463,9076798002144061571207),(1464,8191327264457945718919),(1465,1121518367436087431),(1466,1139547610493419735),(1467,9187519004480523280566),(1468,1121530463204942039),(1469,574474001627545014367587459225),(1470,9335178528762594345141),(1471,4686035998007800373303),(1472,1130525566757953671),(1473,292768064666312729),(1474,68723168157725),(1475,7932955736241568268438),(1476,1148541614467653792),(1477,1071986467646464175),(1478,7969714099905477402633),(1479,139104865656919),(1480,8781695141207319584934),(1481,571992890495352854),(1482,9408879935014238273736),(1483,1040449724912705683),(1484,1819524072808611872),(1485,1139547611432919241),(1486,1031442526463713481),(1487,70126220906302428560302216),(1488,436884902144081949),(1489,534855084371945943980223701127),(1490,4990042282019735149658621567631494),(1491,9076811514592278274198),(1492,8560320690527531335812),(1493,906210194384796718875747663942),(1494,139653010940109),(1495,8781713156154913759408),(1496,9335183032362355581100),(1497,423386197419933718),(1498,591805464962424588981524570308),(1499,15302434965),(1500,9408884439714182652111),(1501,1148545463832068262),(1502,38386715538020300621275180),(1503,79171347292193),(1504,83569393803297),(1505,9335065929424181543044),(1506,38387195225429859092668471),(1507,69827377405981),(1508,616563963442890313427863593161),(1509,51683154124822),(1510,68723503636517),(1511,68723033915437),(1512,1040457422434017446),(1513,1148544913942175945),(1514,468395254383583249),(1515,1148557009576632508),(1516,1031442526463664276),(1517,69825095983126),(1518,140204712976574),(1519,109960826716185),(1520,9261373532570748764310),(1521,631423777755100336306609701014),(1522,572025879535558743),(1523,9076798001593970114583),(1524,15944596463624),(1525,4990064567963310287404148496711814),(1526,1148554809748136137),(1527,1121531562515243209),(1528,126447998394421),(1529,572010484829003801),(1531,136904567431383),(1532,1148557008704037045),(1533,8523364151435908800665),(1534,1013431976445812881),(1535,1148553159809417339),(1536,544996034964398118),(1537,436889300391632918),(1538,15101280465),(1539,35738288857105),(1540,56631627382820),(1541,55528894382085),(1542,468430988511485959),(1543,56628540227606),(1544,423386199433338905),(1545,16980287694),(1546,4899151894),(1547,47833655205913),(1548,9335174023512558469308),(1549,47833453633555),(1550,463918595274121235),(1551,33539064520742),(1552,468430989786751023),(1553,47832447000584),(1554,77078245471472032650027189),(1555,69825297080375),(1556,16980385998),(1557,1148541614467260561),(1558,9408852905719624179910),(1559,47832447107091),(1560,563017029335531597),(1561,88255422205023813929861124),(1562,423386197419933721),(1563,139652338819167),(1564,85771571437601),(1565,9408852905719624155286),(1566,68727664549933),(1567,2576078971043255406898245378867224),(1568,127007486189734),(1569,51682885427219),(1570,38386900045993434027507756),(1571,4464566973385440542788),(1572,4027015221),(1573,977398225181523992),(1574,139653010940110),(1575,468430992672628743),(1576,1026938368556441637),(1577,1071984268623061157),(1578,1148557009912447198),(1579,136905774579814),(1580,65287897924442826694860933),(1581,6778429490),(1582,5608350685892620754968),(1583,67103352950413652806238343),(1584,1648378493358686257),(1585,9408965508355497320620),(1586,83568722632727),(1587,20937105661722705870220209271324483606),(1588,6778691637),(1589,140203236565158),(1590,9076870068535266394247),(1591,56629010030645),(1592,1139541561568633005),(1593,544992183452041224),(1594,4685972942113311342617),(1595,1148555359906750654),(1596,69822679785519),(1597,4827785482278566801817606686490711),(1598,954875284611965077),(1599,3210048751038498021398),(1600,549493036447842323),(1601,140204444541144),(1602,140203236532443),(1603,391851654649405465),(1604,9187491977934352736390),(1605,4685941425714160476215),(1606,3173213809135472132100),(1607,468429893160902701),(1608,1842007985816510510),(1609,9076811516241478590662),(1611,70126220901798828529885329),(1612,3800267998004917886980),(1613,436884902143983641),(1614,4685941425713019625527),(1615,968374535534575763),(1616,463926292661215285),(1617,25993934493259411985842180),(1618,8389492827),(1619,1004372540053184550),(1620,56629010030614),(1621,468414496642465817),(1622,69827377856572),(1623,11073454133),(1624,55529364168754),(1625,1728597),(1626,860235361274994713),(1627,17531453733450004876681220),(1628,68723436593188),(1629,572024229798355023),(1630,55531444805705),(1631,572013783632502857),(1632,544992186539368455),(1633,8389091381),(1634,468418346611146777),(1635,2140070034721686568964),(1636,140202632208556),(1637,1819524072808636460),(1638,8523409194030192042134),(1639,1139547610426384537),(1640,554003234286264358),(1641,15052980061144839979040),(1642,4381525423837087609684344062410884),(1643,314470321470447071964445335577),(1644,468430992672546863),(1645,5704851461),(1646,1148539963723669676),(1647,906210194384828244073138995238),(1648,69827377619015),(1649,8389353532),(1650,8523368653936024666308),(1651,4362510381),(1652,123709689544861),(1653,15101182109),(1654,1677901831),(1655,76471273520688934074892316),(1656,572024230267854903),(1657,572025875844210733),(1658,35737684967453),(1659,140204712960188),(1660,12953264180),(1661,12952436760),(1662,1139536614907257008),(1663,441397847553171506),(1664,869264005636980760),(1665,15436030057),(1666,1148544912062988454),(1667,117661972824128),(1668,490949537008222216),(1669,38385534842804145651597318),(1670,69825297096763),(1671,140203236565190),(1672,9408695262138332397718),(1673,1139536065150615580),(1674,1139536056761974812),(1675,1139536613296603300),(1676,35187996393496),(1677,3691421701),(1678,68724644683836),(1679,8389492787),(1680,10268180532),(1681,76775349870719781553152165),(1682,272378244514564304672789774340),(1683,3557138461),(1684,140204511649982),(1685,1639370194458026028),(1686,13429792690594187280428),(1687,1148555358832697527),(1688,495453140528185399),(1689,1099008066954502340),(1690,9408839333890665005111),(1691,139103322095820),(1692,563003834994483255),(1693,441397847553171511),(1694,16912474220),(1695,1819489987813892140),(1696,69827377356839),(1697,12282175540),(1698,9408979010356273127603),(1699,68726255222829),(1700,59243416400319521383055493),(1701,68726725025845),(1702,67623992074276),(1703,1819489987679658030),(1704,68723503702052),(1705,6641530511650326749316),(1706,88520953921552),(1707,562985691710447648),(1708,1013398437112578076),(1709,131398552559671),(1710,9408911461860494532791),(1712,869299194305134752),(1713,1148544913673625793),(1714,4686035996356989321244),(1715,4685909891720541560857),(1716,77078282337941882249027756),(1717,1062963875161702575),(1718,8781663611061588770958),(1719,572025878663061566),(1720,572024227046481959),(1721,8560320698774204096645),(1722,1008928926306238620),(1723,631425893596654602390420816028),(1724,382848854179373081),(1725,55529364185141),(1726,571992890495377430),(1727,1112516666678870180),(1728,831925025839625061987854589985),(1729,4648867771589668995111),(1730,38083524775852071021019158),(1731,1044947826982125741),(1732,8560226109437797523465),(1733,468400752075808773),(1734,255033179546521786635035754500),(1735,9335016377178527531072),(1736,40878264097695863098152565067800059912),(1737,37479061866046405432614940),(1738,37479061875055253954797596),(1739,136904298930248),(1740,3837359658831538847752),(1741,16711688216),(1742,16710631448),(1743,1121501864626929688),(1744,486445941139456053),(1745,59380540940341),(1746,139096341798996),(1747,869299194304897169),(1748,6509764625),(1750,1026943866785685557),(1751,1121530463137833161),(1752,1946361873),(1753,16711688244),(1755,9408979022453585797303),(1756,270245117787611142),(1757,79169199546393),(1758,1144051207502807094),(1759,463918594066391065),(1760,1139547610426384585),(1761,9187455929888497270838),(1762,74356280566225577106915463),(1763,1139537714687410376),(1764,16711589912),(1765,1139536613296578748),(1766,76473265998790206305050800),(1767,8781695141206782714022),(1768,1062977068898582624),(1769,1139521219596877924),(1770,100061396803607),(1771,139103590424753),(1772,131407143190700),(1773,136899465838644),(1774,129757942767783),(1775,572013781887410229),(1776,16711606296),(1777,1062977069368320165),(1778,8264843959344669401113),(1779,1139536612960993444),(1780,1139537157682937943),(1781,19647295310230786880356356),(1782,38386715538020300755558444),(1783,436896996973273113),(1784,56628540252182),(1785,53331213426713),(1786,27203708975707367282163756),(1787,9408884439714383716527),(1788,69827377635407),(1789,35736074264584),(1790,16979533911),(1791,3557179397),(1792,702645111263600673),(1793,35735805804561),(1794,1035911485299957784),(1795,9076838540038467322057),(1796,7932955736241568268423),(1797,5755942663877466685468),(1798,15301271605),(1799,119860794851527),(1800,9076811512392852299977),(1801,2361444477154198085648),(1802,463918595274367001),(1803,7084252339177550716950),(1804,1062972121566273712),(1805,9408979005958091751510),(1806,1121530462735098057),(1807,463926292795433015),(1808,139102852391118),(1809,76775497444674020832575662),(1810,16980385876),(1811,4685968447862754230310),(1812,1062963875161890992),(1813,1753173),(1814,16980386006),(1815,4686022491054524383240),(1816,4686022491054524137479),(1817,8560302678328783478967),(1818,139102852333725),(1819,1013431976446238880),(1820,12953509940),(1821,1139534415280136352),(1822,1139534415212847257),(1823,1013432526336352460),(1824,819738705199775877),(1825,4649142491166938611741),(1826,68009752068149049088393352),(1827,70126110225840185393356998),(1828,110511187370000),(1829,140203236565127),(1830,382848854380511257),(1831,999917878962077875),(1832,116560447070262),(1833,117661972742198),(1834,117660629770304),(1835,1139533859148005463),(1836,562985691106394148),(1837,55531042054197),(1838,28715308972093318854197292),(1839,84023517686049007905202200),(1840,696339),(1841,544992184458731542),(1842,569519521424225367047592394886),(1843,69826370822199),(1844,1121514519011033236),(1845,46734479269894),(1846,73752444949314405024342149),(1847,1148541614467260563),(1848,68726255222837),(1849,38385719337267581029810204),(1850,76773504727881966607212569),(1851,136905708183753),(1852,8560271153680745005192),(1853,1076479072627450006),(1854,8302016736099256836246),(1855,1013428677844312224),(1856,59927746158624),(1857,6936696433976968110220),(1858,68723033800733),(1859,12483518610),(1860,309503447969474754899869843460),(1861,544975690307764249),(1862,11953940565911451246596),(1863,139104932782281),(1864,138553499181212),(1865,62871780468309880617443461),(1866,53331213131801),(1867,332153477494243710764112797055557597061252),(1868,76775497453693314849685697),(1869,1148554810553458889),(1870,1139536613296578734),(1871,140204712845519),(1872,436884902009765913),(1873,69825498570825),(1874,1148539965200146604),(1875,8523395679932775022742),(1876,123709689602254),(1877,572010483352526865),(1878,1148554808674394313),(1879,4686036001857030864941),(1880,3837287599038209064998),(1881,1639370194458157100),(1882,574473397090852730509163135113),(1883,140204444524760),(1884,15053106169081231933484),(1885,1148554809680076895),(1886,38388006747047917942849564),(1887,7674624745370176069774),(1888,123314270987379752888311884),(1889,140204712845525),(1890,563017030140936269),(1891,14351859657960319279148),(1892,8781695140107338227888),(1893,117106310848599),(1894,1121513418693312565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751606,get4 s2751606 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751606 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa22fc5c508bd 0x14cc3ad48f98cc6 0xe44cf453384be 0x224620b889105f6) (w 0x2fbc62b8dbf10e9 0x1fe4608880490eb 0x2cc426e88911906 0x166420b88751c8e)) (q (w 0x267c27c89b4933f 0x21d61178b3110ea 0x203c3198b6d1b59 0x12443cd487590ea) (w 0x21d63ad879510ea 0x1e542cc8bed0f49 0x97c6d9853310ea 0x16645f68dbc90eb))) (q (q (w 0x2b7612a87b8933f 0x2244723499f933e 0x2cc46b18bef09f2 0x9543df8dc3082e) (w 0x2b746de85990c66 0x21d62998875133e 0x22441c98b530dc1 0x12942cc8a07098a)) (q (w 0x1b865988491082e 0x2cc426e88270f2d 0x1dfa370c6e101aa 0x132c3d188271302) (w 0x35437084c90986 0x1e6459884dd040e 0x3a641e18a368dc3 0x2fdc2c886951c8e)))) (q (q (q (w 0x2cc425286e11186 0x166433e8491082e 0x6b45bb88088b23 0x2db432688070c02) (w 0x1b862cc82ff0c6e 0x20245b58c5b100d 0x81c37087fb1b7e 0x25dc2c8879a8dc3)) (q (w 0x97c6d985330eb6 0x38aa299c79510ea 0x303c3f945919d1e 0x1fb4103875d01aa) (w 0x1f0a413c21d1ca6 0x9540a78a870462 0x19ec2ce8a071d9a 0x209c73b83150c0e))) (q (q (w 0x95430e8e8f0b22 0x1e6473b88608b23 0x187c2cc864d08fe 0x218431b8798904f) (w 0x209c304860b1696 0x1de2413c795043a 0x21d60a7813b1d0a 0x16742f6841914d1)) (q (w 0x1f0c43a87bf1b46 0xc5c2cc87c10f8e 0x167432d89b49123 0x1e7417f8da3035a) (w 0x18045bb879f0626 0x11fc2cc86370c9a 0x368c2ce8dd08cb7 0x196c3cf879d0b32))))) (q (q (q (q (w 0x19343008b77062e 0x224423f85990c6e 0x11fc326860116ee 0x16442cc82430c6e) (w 0x209c12f85330f2a 0x1b843df465b84aa 0x20640d687c68dc3 0x6b43cf48919026)) (q (w 0x2fb43d28ecd05fe 0x20fa0d6c599140e 0x1a6c43a86e11baa 0x122c17f81ad0f82) (w 0x95434a8bed0f4a 0x9543d288910b32 0x209c32d8a0717da 0x14cc12f82ff0b22))) (q (q (w 0x1dfa0d6c7950b32 0x1d6a299c7991086 0x6b66d9825f035a 0x3340688d0b10e5) (w 0x5c446a8df105b2 0x196e13c89fa8b23 0x16fc0ba8a2b03ad 0x364a0bac2db039e)) (q (w 0x8ec11c8271039a 0x75e1da8ae4839f 0x14bc57242718a5e 0x21cc4a784430022) (w 0x8ec0e68d8c8dc3 0xe4a413c2071082 0x344464436386c6 0x108c210800f075e)))) (q (q (q (w 0x143c079851301f2 0x20fe08f843f0886 0xe5243ac20b1901 0x3322021c043006e) (w 0xf0c2dc489189f2 0x163c1b28aca9193 0x38cc2eb85ea9303 0x324c26d499f882e)) (q (w 0xe941d489b589ee 0xfba503c5d7111a 0x17a2534c35f09ee 0x2e9c2eb83ab0786) (w 0x914176831108da 0x105c23c89810c8a 0x904318861a8623 0xeac2198ba7096e))) (q (q (w 0x22640a0807b14d2 0x23241e181a10372 0x11e432280050b6a 0xa8c65641b9849a) (w 0xc442ec81b89133 0x11e44c085950a4e 0x4ec4d341b9882e 0x6e42f48a070bae)) (q (w 0x260432285b5133e 0x33a20dcc41708f2 0x232625d85d9934e 0x15d43ac499f8276) (w 0x32c07b8a078ee2 0x94022838f08ce 0xf140b180c71656 0x2c5419b84c30786)))))) (q (q (q (q (q (w 0x1dca012c4790f1e 0x31e07982a31152 0x1e3c06380f30eb1 0x58e2ce894e818f) (w 0x32c2da80c70f45 0x145401283ab174e 0x11e44cf85b50c8a 0xc640cf82530232)) (q (w 0x6e423c899f0592 0x96188824d0b6a 0xe941d4835f1369 0x6e607a8770818f) (w 0x1dd2164c0f50ee5 0x6e416488a90546 0x118c1d5840b008a 0x147410c84f30196))) (q (q (w 0x9418b8a991652 0x1e3c1298981000a 0x11e44cf80c7049a 0x962da8645082e) (w 0x1d620dcc0510e95 0x8663c780f31d0a 0x51c10c85350ee1 0xf144e389170196)) (q (w 0x4640a083151b0e 0x2ccc1d5861103fa 0x26a44cb86931122 0x31c01282ef09f2) (w 0x19141268253133e 0x1dfa012c5b508f2 0x361a10cc8e31d0a 0x51c10c42c983fa)))) (q (q (q (w 0x1fc415188808433 0x1e02188c8430efe 0x86453b43378aea 0x1e8c26583370622) (w 0x130c71c85b5004a 0x26a45a383aa8433 0xa8c71c431185de 0x1dd43d287a31152)) (q (w 0xc4618884c70b6a 0x238a19bc4a50a39 0x1fe21c7c7ed18a2 0x13ce402840b9086) (w 0x864188c3110485 0x2caa012c1ad004a 0x67c2dc42198b2a 0x26065d383aa8a6b))) (q (q (w 0x3944c98ba7146d 0x39f24cfc64508f2 0x191423c80e7141a 0x26d44cf800a936b) (w 0x10a188c0250622 0x39c20b8b87077a 0x10e23c87150c32 0xbb454c85b11c45)) (q (w 0x10c38ac2e9125e 0xe9420b80e710de 0x1c561d287148087 0x149c30d84c30c61) (w 0x2ca40d18b150cd2 0x2e1c1d385b50306 0x11e44e38715049a 0x86c0728417086a))))) (q (q (q (q (w 0x19142a580430016 0x39145ea87528347 0x59c0c18b2903c6 0x271c0ed8715170e) (w 0x53c005821b086a 0x163c40880430eda 0x11e420b85710b2a 0x9343c782530c8a)) (q (w 0x105c1e18e988087 0x10c1648891074a 0x2c01b8b8683b7 0x218c53289930c32) (w 0xb2449781db06ca 0x265423c84170086 0x210c3f940438346 0x130c12141a38ffe))) (q (q (w 0x6b401283110086 0x11c473f40258f2a 0x243421080f08087 0x6cc0a7843f0886) (w 0x19444a7867111c6 0x86e743811683b7 0x892126c6f105b9 0xc461508cad0362)) (q (w 0xa440888ec5130d 0x44632888a9054a 0x17a42dd868505c9 0x19ec327865f14ea) (w 0xba454c82cd045e 0xe3a148c92f0b5e 0x53c3ce42a590c2 0x3a743cb82e991c6)))) (q (q (q (w 0x189c71c879505da 0xbb44eb87950522 0x28dc54e87748523 0x11cc18d84bd09a6) (w 0x1e743cb88db099e 0x5400542ed85d2 0x38e4176875a8787 0x17a2176c7951b96)) (q (w 0xfa433086751532 0xd7c12084650c36 0x11cc609840316aa 0x9063228627085a) (w 0x53c12088e30fdd 0xbb43cf4241900e 0x38e46e585270482 0x1ffa120c0250f2a))) (q (q (w 0x34c3cc42ed9bd2 0x1fea152c2a50c33 0x904152461b9cae 0x9063ca8dcb1c72) (w 0x2c4400080dd01e9 0x1cbc35786fd065a 0x220464785a50e56 0x236c6068231076a)) (q (w 0x1d42000c521029e 0x90206ecda918d2 0x3743f6424184a6 0x17745a1861b086e) (w 0x8743ae858f0402 0x1fc42c08da081bb 0xc6406e851f05d2 0x94c6e584d7022a))))))) (q (q (q (q (q (q (w 0x3762d6859d0956 0x2a4c26980a10211 0x2fa43bf41098956 0x11ba08ac7650e96) (w 0x2d042b582470a06 0x37433d86010c06 0x190c2c783650212 0x189c37b40dd8956)) (q (w 0x286406e87fd071e 0x874129875d1b96 0x1064260814481bb 0x3642d782c90bda) (w 0x37454c8d61034a 0xeaa06ec58f04a6 0x197c5d88b410592 0x163c32180dd0c1e))) (q (q (w 0xa4471c80250482 0x106403e40dd8f2a 0x7a42f5824b0076 0x17240bd80d90c2e) (w 0x1f62c786430db6 0xba43ce80010f3d 0x8bc6fe875b1402 0x1f41298e390cd6)) (q (w 0x374148879503ee 0x36e2000c7951b96 0x47c07980f90052 0xa1444088070f0a) (w 0x1f64eb81c50576 0x1f412988810ed5 0x38e40008285004a 0x4540dc843680fb)))) (q (q (q (w 0x1e0206cc0d31086 0x3643b3874d1b62 0xcf46578d1681b3 0x36470480e50016) (w 0x185c20c824b04a6 0x22d46ee85ed0c12 0x1f42ca86250b4e 0xa4471c821d0f2a)) (q (w 0x7dc15d82b9050a 0x932000c00113ae 0x366412807d8d9e 0x17b206ec90b0bd5) (w 0x6d40118345076e 0x2752084c61f1266 0x111c1c881158c3e 0x93c6a78b98828b))) (q (q (w 0x6e6493878e836b 0x2940a287a3014a 0x1e4412a87930f22 0x7a6123846a828b) (w 0x7de3e582970449 0x1fea100c3e51911 0x121c3cd42419086 0x17441b58830849b)) (q (w 0xa9614d86d88523 0x1f2a15cce5b0fbd 0xb263e987cd1cb6 0x2412196c0030f1d) (w 0xe3e64483a5080a 0xe3a15cc2b90ff9 0xae43c742018402 0x31da15cc7970eba))))) (q (q (q (q (w 0xe3e56385c50c1e 0x2462100c0410401 0x1e3c675879313d6 0x1e8c2e3825504a2) (w 0x18d4300861d0ace 0x1e521c8c2470b1a 0x1cec28f879d07b2 0x9443c7866b0402)) (q (w 0x36bc3cb8b69048e 0x18d42c688590722 0x36bc15c87a3028a 0x51412b839116f2) (w 0x1634128863510b2 0x1e52100c79b0f22 0x5143ce42479cb6 0x396c0a781f68723))) (q (q (w 0x1e5c15c87a30722 0x18d442c8257028a 0x16343cd82510f1e 0xa5c44041f784aa) (w 0x1dea1c8c78f0573 0x220415183b799d6 0x105c5e4878f0722 0x51431a858d10b2)) (q (w 0x1e742488dc10f46 0x1e6c12881f7028a 0x91c3ce41f784aa 0x11ec30188630f2e) (w 0x8040a281f716f2 0x9443c7863510b2 0x7de3c8858d0f36 0x179a100cb010ef1)))) (q (q (q (w 0x249c72a43918a6a 0x1e3c3d1879704aa 0x1874310879104a2 0x18d41c681e887b3) (w 0xb220f4c79103ee 0x7a42b58365124e 0x51431a82550c92 0x180c3c882510f1e)) (q (w 0xf642c686010c42 0xd940f4873a871b 0x18043c8858d08fe 0x1fa20f4c3d90c06) (w 0x204c3fb81e91cb6 0x514310861d071a 0x7a63c882510f1e 0x7dc1c6cdf30eb5))) (q (q (w 0x9545b484750592 0x9443c781e904ae 0xf663ca81450f22 0x944235c75d0f31) (w 0xf643d1879104ae 0x1a6c0958a9e87b3 0x1d7421b87fd0fda 0xf6473b847f0f46)) (q (w 0x9440fb81450c6a 0x1e440f4825716d2 0x7a66f08790828b 0x1e4a0fbc6e50369) (w 0x9440dc43d99be6 0x1e4412a8793028a 0x6e64ca8862828b 0x2c610b80b10459)))))) (q (q (q (q (q (w 0x1660808c5900b1 0x2da2128c4df1795 0xb3c6ab44c188ea 0x18d428b80dc8a6b) (w 0x16242928145045e 0x9043f740dd96d6 0x8e458e823c8483 0x1e9416a87928b4b)) (q (w 0x17445a245af828a 0x16bc166838e8bbb 0xa5c46745af9b36 0x16bc66787a30c07) (w 0x185e3ad879b028a 0x189e3c7862316d1 0x1d6c3cd84950c2e 0x18c654381448c2f))) (q (q (w 0x12543188b6b0fa5 0x366c3ad879b0c2e 0x125630b875b1bb6 0x1e4a30bc2a11d11) (w 0x3aec3d2463184be 0x19a616a86028c93 0x1e92301c6030f1d 0x9743c7469b9372)) (q (w 0x16bc6e486028d5f 0x1dc22d7c1451b3a 0x162429285af16fa 0xbfc0a2822f04c2) (w 0x19842ea46039b3a 0x125459286030cbe 0x51411782610d42 0x16bc3b88d9d05fe)))) (q (q (q (w 0x2c822eac5250b12 0x17542d9c5b3077a 0x17563b585af0ee2 0x1c34241848f1435) (w 0x171c59288130c07 0x12562ea84950b5e 0x16bc40986030ba9 0x1e8c2d983aa8c07)) (q (w 0x125630184950b5e 0x125c2d9c70d0f45 0x16ca24bc5d50b5e 0x169c59045b38b5e) (w 0x16cc24787a3068a 0x18d424b8373000a 0x17540a285af045e 0x149424a83a70752))) (q (q (w 0x2daa1b9c6030b12 0x175430183730906 0x974543878e86e7 0x9763ad814506e6) (w 0x301a1b9c0d50f31 0xcfc1b743a785aa 0x33c43e7436f8b8e 0x12434444958ca2)) (q (w 0x4ac16a87ad019a 0x125e1ea82808093 0x512024c0490f25 0x210c3e645af99e2) (w 0x16ec24a85af0b67 0x2b1c3d28651028a 0x4543d180dd0a4a 0x189c12e80ef0932))))) (q (q (q (q (w 0x374248824081bb 0x11ec3cd40dd8c4e 0x37606e85af8c4e 0x24a22eacbe70479) (w 0x93c5078a8314de 0x902301c2d50d5a 0x365c31342418b5e 0x1a860b38bba8cc3)) (q (w 0x1e743cc841f0cc1 0x3762d780dd0482 0xb3416a838f0f49 0x3743cb4241828a) (w 0x1e3c12d8627049a 0x93643387a481bb 0x9740a2864b1372 0x1a6a12dc0dd0c4e))) (q (q (w 0x9fc141441f8b1a 0x25540d2842f042a 0x2c945f585c906de 0x11d400185251286) (w 0x9740a2822f0c6a 0x374313878f0c46 0xeb4024427f8b1a 0x28c0a28db30756)) (q (w 0x188c10a87b50b76 0x3bc12d827f0932 0xde4283862704ba 0x17243c78943034a) (w 0x18d429280dd164a 0x97406e878f0006 0x12606e841f04b6 0x2a6c12dc0d50f59)))) (q (q (q (w 0x1e3c33e845f0006 0x5146d9825d01ba 0x51411782f884ff 0x1266d9804904fe) (w 0x35406e8db31c2e 0x200a13fc14504ba 0x2bcc22387a5092a 0x9fc0018b250b76)) (q (w 0x97407781450932 0x37428386270f1e 0x33c213fcdb306f2 0x2ce43c542838ca2) (w 0x1e9217cc0570506 0x1240a282f908be 0x37459285bb04ba 0x189c23a8379022a))) (q (q (w 0x97413f844f0006 0x1dea13fc0dd0f1e 0x12402b827f1672 0x12606e825d1b66) (w 0x326a13fc2830f49 0x9742e285eb03d6 0x1064126858d01ba 0x3541208e030e96)) (q (w 0x5143ee847f0fda 0x21442c6825d01ba 0x189c3238049035a 0x26e442e8aa88483) (w 0x1f7c126c8670f4a 0x514120848b08ea 0x1242c6825d01ba 0xc12e42418c4e)))))))) (q (q (q (q (q (q (q (w 0x220a141c0dd0f1e 0x2c944a18b7d0b92 0x210c2c682830a4a 0xa0e12080dd0f1e) (w 0x2c9456385bb04fd 0xa0c3d181450a4a 0x3743c7800301ba 0x1924476400384ba)) (q (w 0x90412e81451ace 0x1f3a001c00301ba 0x1f2c2c6847f049a 0x9740a281ad0006) (w 0xe02480dd0c4e 0x1d743cc847f0f29 0x9740778003043a 0x37610e846a8093))) (q (q (w 0x906001825d01de 0x11d402483790229 0x11d43cb41158482 0x4543ce42418482) (w 0x9040248379048e 0x1e4a024c70d0006 0x1243d14115835a 0x51411782608093)) (q (w 0xc10e825d01de 0x91e1bc81ad0483 0x1302126c1ad0f95 0x396c3cb427f8c42) (w 0x6b44b487968507 0x4242a042f984fe 0x187c1238003043a 0x1e9457085890a4a)))) (q (q (q (w 0x149413f8049158e 0x1263cc824105f2 0x2182084c2a30cdd 0x906024863510b2) (w 0x12412e88670f35 0x163412087a5028a 0xc65a838e8483 0x9740248241028a)) (q (w 0x67c2dc8b2a8007 0x2b34482888d03be 0x4dc26d4049882e 0x5161d483a50a3a) (w 0x3b1a120c8b10f45 0x18dc4c84247859e 0x9fe15a878e84bb 0x384215ac0071c81))) (q (q (w 0x166a17cc637085a 0x23ec1b7c5e90b56 0x24821c7c3db06d6 0x107e34685e90c9e) (w 0x111e2ff86110899 0x117e28e84fb15f1 0x2e8a235c58f1721 0x41c48e449586be)) (q (w 0x138432884510ce2 0x163c045410789ce 0x126616a883c8117 0x34ca05fc0bf0f1d) (w 0x130631585a7067e 0x136e2e68b8b0d1d 0x19743478c710589 0x139e2718ab0858b))))) (q (q (q (q (w 0x15061d484fd15d9 0x3ab210bc2170f1d 0x37d411045898916 0xc2c18781c911ce) (w 0x16be204897e8b1b 0x239a30fc5ff13cd 0x6a46a64623823a 0xa4c740830f15ea)) (q (w 0xf7e1ef897c8c4f 0x1e3a31ac0e11525 0x5643c742bd857a 0xace159878e82b3) (w 0x1e3a05dc0bb0f1d 0x2f43c7422d845a 0x2ae055878e817b 0x1e3a115c22b0f1d))) (q (q (w 0x18bc3c746298c52 0x18b6316878e8c5f 0x1e3a109c2130f1d 0x8543c74227844e) (w 0xabe157878e842b 0x1e3a158c2b10f1d 0x57c3c7415b82b6 0x9ae10e826a82bf)) (q (w 0x982133c21d04cd 0x8741324261843a 0x98e10e826284cb 0xb1a0b0c21d02c1) (w 0x8a43c742c7843a 0xb06160878e8453 0x1e3a324c81d0f1d 0x26dc3c7464b92aa)))) (q (q (q (w 0x1a6e47f878e8cc3 0x1e3a36dc8cb0f1d 0x12843c746f78df6 0x1bee52f878e8943) (w 0x1e3a2b6c56d0f1d 0x3043c7470d9092 0x6f60de878e8183 0x1e3a38ac21d1751)) (q (w 0x33bc3c7473b9586 0x20766a2878e8e97 0x1e3a418cd730f1d 0x8743ae483d97f2) (w 0x1ebe3d7878e8ebb 0x354a2a3c5470f1d 0x30943c74849843a 0x2166567878e90a3))) (q (q (w 0x1e3a42ec21d1d2d 0xafc3c740a5814a 0x1aa6354878e857f 0x30a13ec27d0f1d) (w 0xe243c740c3843a 0x218e10e8eb48713 0x1e3a0fdc1fb0f1d 0x87447b40b18162)) (q (w 0x1e3e4a1878e90cf 0x2e0a10ec21d0589 0xb544568a2b0512 0x110460542c5823a) (w 0xc3f9432b8656 0x11f42a044418fea 0x220e0688cec90df 0x194434284971049)))))) (q (q (q (q (q (w 0x37e46708384892f 0x22d64fd80f4911b 0xa02465c9f50449 0x2cc6a448ed966a) (w 0x23ee0a4822491ef 0x32da47fc05317d1 0xb64103823b18f2 0x242e0a6814911aa)) (q (w 0x1104497c8430ffd 0x854157822c9287 0xa9614582a4855f 0x25562168473144d) (w 0x1b945d082991995 0x263c3cf4299824a 0x209a4bfc42d08f2 0x54c0aa882f051e))) (q (q (w 0x1e743d182070446 0x1de42ba87c682a7 0x1e720a9c153104f 0xc5405881471812) (w 0xc6c0a982690a3a 0x32c06f85fd089a 0xbe420084f7085a 0x131c04a899f146e)) (q (w 0x11b404e8bd908f2 0x131426184b70756 0xeac23c898f0f3e 0x25621684c3096e) (w 0x112c1ca80350785 0x1e442b4879c806b 0x10b47088645173a 0x211c005415392fe)))) (q (q (q (w 0xd7c2fe842d006a 0x35b401d80e8806b 0x11b404a81530b76 0x3844322835f09ee) (w 0x2dc401a403b885a 0x25423c84f70076 0x168a01acaf9082e 0x329439586a51332)) (q (w 0x11444cd86a30dae 0x8e42aa8177041a 0x283c4ee85bf047a 0xa74454403b8af2) (w 0x3a663a8530812b 0x27720a9c8ef1c39 0x13f43464177977a 0x8b217cc63d0cc6))) (q (q (w 0x379c1de861318fa 0x18b415b89b11b96 0x13c46758142862b 0x16c420885e90a3a) (w 0x15bc230836b0756 0x1a4c12481a10c1e 0x171464288911376 0x294196424989f2)) (q (w 0x253c50286e08787 0x48e09183f88897 0x108c11d8ae710e1 0x52468444238bf2) (w 0x11861dc897c889b 0xcd42d485950a7d 0x110c1da8c3e8a63 0x6fc0b043b5887e))))) (q (q (q (q (w 0x24cc583801f0dc3 0x182e304860b1afe 0x39e2423c0470331 0xb5471348ef8b2a) (w 0x10c62188a849267 0x6de4ba81b70bc9 0x36a2f2c5f50845 0x22bc11e8031041e)) (q (w 0x1acc0b8857b14a2 0x1ace16a86d3130a 0x1ca2382c0b70e09 0x1ca6056882d091a) (w 0x1ca24bac3b909b1 0xe72394c42f14ea 0x30e4289497d9612 0xfc4382879b12ff))) (q (q (w 0x39b44be8419082e 0x165439480ad0c56 0x200a056c339091a 0x144a382c7810aea) (w 0x1ca63ac87430252 0x1d563aa8be90ee1 0x1e0c3a78be90ed1 0x96612c851292fb)) (q (w 0x11405685750ea9 0xeac25e897d0e52 0xee420b84190806 0xe641c9804507e2) (w 0x1ca62ca80ad0672 0x209a3aac5750ef1 0x21ec52b864310e6 0x136421784a9169a)))) (q (q (q (w 0xddc2c58493028e 0x18ac22780d31d22 0x3e2217c5070e52 0x304a413c513114e) (w 0x47c413487b973a 0x15d443d8771104f 0x165405683390eea 0x1e044138766914f)) (q (w 0x2b419c842f114e 0x131430d442f8b2a 0x229e0a38e84904f 0x1e0c74883770b16) (w 0x10bc4138729101a 0x14fc00b86e08b17 0xce431586091afe 0x381a370c72d0b2a))) (q (q (w 0x21c2f548278a4a 0xbec05680670a3a 0xce42ca8417176a 0x12dc26186e1104e) (w 0x21e394858b0e5a 0xce400a88631699 0x162c396808705f7 0x167408440878b2a)) (q (w 0x1824407853f0ca2 0xce43158a6b108a 0x29da084c035085a 0x42425284d9114e) (w 0x2f642ca82fb1092 0x2b43c1887b101a 0x13662178087006a 0x4265ec809d0211))))))) (q (q (q (q (q (q (w 0x176c17c8899101d 0x2c00f85430b3a 0xe744ba84a50212 0x21ec406878309b2) (w 0x10bc0438bd9006a 0xdda043c5950672 0x1e82084c3a50926 0x182c73b4087810e)) (q (w 0x21e04385950672 0x21c00280c310cd 0x1c52043c595015a 0xd8a061c5950672) (w 0x2d321b1c3ab0806 0x12fc1b180c3015e 0xce42ca808709a2 0x2bc17d88ee815f))) (q (q (w 0x165419c8087097e 0xd8c418800a810f 0x13445a684bf0c2a 0x21c42c8595017e) (w 0x216400540af8672 0x25b2061c339010e 0x1c3217dc363081a 0x30a1b1c8310c2a)) (q (w 0x21c1b1833905f6 0x9643b440c38b2a 0x1e0c6d8874e84b3 0x2b41f8825912fe) (w 0x25b420c84b7015e 0x21642ca83630016 0x21e0618339010e 0x2be6ea83730f79)))) (q (q (q (w 0x2b43ad81290e89 0x21dc3ad40c38832 0x30e05684190186 0x1e6a12cc8390ef1) (w 0x30e04384850186 0xbee04384850f35 0x183c33185310755 0xdce0208dc486c7)) (q (w 0xe762d5815b0a85 0x169c206c59d1a79 0x150c0a38872885f 0x124e2ca8339085e) (w 0x5c40ca8d890ab5 0x162e3ff857b09b3 0x3542bd817101d1 0x21940b7870281d3))) (q (q (w 0x2ecc762891104a2 0x139407488190ca2 0x3a6069837901aa 0x1dc45bf81111ac9) (w 0x162c06984e501d2 0x150c28f81470926 0x18ac217853f1a66 0x11cc2ca80ad0672)) (q (w 0x3a617d80c3010e 0x165419c84d90f3d 0x2062217cd030186 0x258c11d85530cda) (w 0x17d42f785f701aa 0x124c33687708927 0x17bc28f853f0b3a 0x165419c862b085e))))) (q (q (q (q (w 0x65a217c0d3015a 0x16ec1cb8045123e 0x5c451185590696 0x8ea249c76d1c0a) (w 0x1e7a26cc0d51a3e 0x1e8c2ce84d902e2 0x22cc2a1851f0926 0x2b419c842f028e)) (q (w 0x10be06980c30b2a 0xb2c63581d90dd1 0x30c2ca842f0f4a 0x28a2074c22f01d2) (w 0x133c0dd85e307d2 0x6ee2ca83390b4e 0x1e62165c6090e1d 0x3a6043847301d2))) (q (q (w 0x337443e82c712e5 0x198c25f84a50956 0x19b43d142c785e6 0x172c347442f8c9e) (w 0x183c17982c70756 0x1e443d1891d0f4a 0x22cc2a1859d0b56 0xce46bf8a771a2e)) (q (w 0x178a249c0e90b2a 0x5c1cb83e5081a 0x30c2ca833902c2 0x295a1f2c4930f4a) (w 0x1c140648643047e 0xeac44283770952 0x111417d87a507ca 0xce400b83970212)))) (q (q (q (w 0x21c23980c30b2a 0x18ac2498161000a 0xf8c66e826a8193 0x42406482c70756) (w 0x5840028017072e 0x11cc2ca83390c56 0x21c24580ad0186 0x16ac6f140178926)) (q (w 0x124c0618595002e 0x363c67a8780802f 0x34c0dd84d30002 0x11cc21d8379002e) (w 0x124c0a380c3010e 0x2b5200bc0e90f22 0x16742f185bb186e 0x18643d287a3123a))) (q (q (w 0x21c17d80c308e6 0x10bc42840c98b2a 0x5c04384450c56 0x167406180c90376) (w 0xa1433987a28213 0x38e408485390df6 0x30c0dd84490916 0x2b404380170192)) (q (w 0x2c6a084c59d0c56 0x143c2bd84dd08a6 0x8fe3ac896b13c6 0x172c28784dd0595) (w 0x134425f83ab1782 0x19b43c9829d047e 0x114c340423f8ce6 0x2cbc36883b109be)))))) (q (q (q (q (q (w 0x2f042bd85130a1e 0x147c33e875b0f3e 0x14fc3d1823f0f26 0xbcc31587990212) (w 0x18fc19c8595073a 0x38e40568473014a 0x3240dd82fb002e 0x3a43c880870186)) (q (w 0x21c24587a1002f 0x30e2728864810f 0xb72064c4e50221 0x109437a845701aa) (w 0x8b2074c8bd0b82 0x2ba2084c2bd02b2 0x13a4444411187f6 0x1cbc07886a3155a))) (q (q (w 0x5662d18ea30e56 0x5620ddc6391ced 0x2474762826f0366 0x56632888250ce2) (w 0x3ae211fc5870e79 0x2941c442c78796 0xbee23e8b1685bb 0xb1608e897b0589)) (q (w 0x11ec12e8a0d06e9 0x3acc48e425d8c6e 0x29240e38cd08673 0xc1d4825c872f) (w 0xe762df89dc84bb 0x191421a80e508dd 0x235401788408763 0x20fc5de8e5e87cb)))) (q (q (q (w 0x103621086d50d62 0x10be22183af1c99 0x1c0439985c30aad 0xe1c1e4893c888b) (w 0xf262c28438870f 0x369221cc4b912f1 0x1192224c7991c56 0x19ec30386110a2a)) (q (w 0x38b442b843888a7 0xab408544398a0e 0x19c1ca40a7814e 0x26845e183490012) (w 0x11e469b840106be 0x14ec1cd410b806a 0x42c0048067072a 0x11b44d082b51786))) (q (q (w 0x16b469b835f0802 0x11e421c80ef045e 0x114c33b89a48013 0x100427b88c30bfa) (w 0x30a4004847906be 0x1e82033c2430013 0x19c00486191b66 0x1d746f888168217)) (q (w 0x6b43cc80af01a6 0x10e40778379045e 0x2608580670012 0x1d6c2628e3d0485) (w 0x8bc5fb826680cf 0x1e74716806701de 0x42e001879e80cf 0xa0c3ca42ad8f42))))) (q (q (q (q (w 0x19e262800900ce 0x1a14344849f09d9 0x10060338cf886bf 0x10e626484b91c7d) (w 0x181c33a8e2908c9 0xadc1168317161a 0x114e10b84350c52 0x2f7c3b189350ed5)) (q (w 0x27423486071362 0x19c15b843508a6 0x4644d084051c4a 0x132421c83ab134e) (w 0x114e00484010972 0xdb47278b0d0459 0x114c062800b1702 0x10ec0338629056e))) (q (q (w 0x10e41d584cd1c4a 0x31620084b90992 0x17ac2f485a70b35 0x119c73d836b062e) (w 0x10144d380c5056a 0x2411784390756 0x12e40338db30802 0xc8c3b540c58992)) (q (w 0x1e603c81a4862f 0x1d8c57788830851 0x35e418b436d8fc6 0x24200836d0886) (w 0x375c004c3c71c4a 0x17a40f382fc862f 0xc5c18c85a71512 0x31428b8519045e)))) (q (q (q (w 0x19c15b800916a2 0x90c26484b90756 0xb12004ce250876 0x34d2062c971141e) (w 0x3f423741e7869e 0x35c446a40fd88ca 0x1a940da42c585b6 0x13ac1e941b594de)) (q (w 0x386217ecdf90b7a 0x542af431787ba 0xdb62c78a02802b 0xce615287310671) (w 0xf4e2c7841918a5 0x3062200c43313a5 0xea426b44398452 0x16d43de43a9874a))) (q (q (w 0x335424a44538012 0x1c8c4df89ae8917 0x2c5cb879e8927 0x12a65cb800a893f) (w 0x31ba255c2570f21 0x2b43dc44d7859a 0xa8c33944d98f82 0x2e54587891489d3)) (q (w 0x145e2c38d0f0b8a 0x13fc5dc860f1375 0xd2c0b38c7e8a33 0x147e06a85650ace) (w 0x321c11e834b0d41 0x35428f82cb059a 0x25a165c63b0b8a 0x7c436c409784de))))))))) (q (q (q (q (q (q (q (q (w 0x3244185830f05a2 0x7f40e14539849e 0xf7e23e83de8387 0x33c429dc3d51309) (w 0x154e2f989670a7f 0xc2c31181c90e49 0x3e4079830f0052 0x22a43d14557852a)) (q (w 0x23a2c5c7a50acb 0x235c1d5408f8826 0x86a209cb470836 0x68415e80731d06) (w 0xaf66a1875a8437 0x170615e811d0ee9 0x13d427d808f0755 0xbd40f181e50d26))) (q (q (w 0x33a2047c1831652 0x30ea0c1c4f509f6 0xfb41f381e59076 0x101c42187991d7e) (w 0x132c26383ab0f2e 0x344417981830976 0x17046dd8119011e 0x256a047c2bd0426)) (q (w 0x132c1d5840700ee 0x1de17980730976 0x210c3cc87210825 0xdc01e84c70f2e) (w 0x23c03b824b06e6 0x18fc08c82131b76 0x4ac3cd85c1057a 0x131c430403d857a)))) (q (q (q (w 0x2d1c67540778f32 0x2c05e821b05e6 0x36ec03b80e501ce 0xaf4095803d0f36) (w 0xaf408e87750232 0x183c0c1868c807b 0x3ac01f80410ade 0xf431f85c51a86)) (q (w 0x174427d8696811f 0x3ae0de85ff19d6 0x192c2e981830d25 0x274050824501d6) (w 0x18fc08c8213011e 0x1d6a047c03d014a 0x170204ec775023a 0x199434b408f811e))) (q (q (w 0x45c6758e870ba2 0x174c349406d80da 0x86c179806d0c96 0x1d6c0058dbb017a) (w 0x13e407280e7013a 0x18fc08c808f01c6 0x2f043cd406d807a 0x1b66a1806d011f)) (q (w 0x2867008de50ed1 0x7fc61d838f0755 0x2244389883b0996 0x32142e2800309f2) (w 0x3ae263879681cb 0x1b46dd80e500ed 0x23c04e875b007a 0x1de5df879a80db))))) (q (q (q (q (w 0x27fa036cd4300d9 0x23ca072c59f121a 0x23b441241838636 0x22a41d58303078e) (w 0x210c41484bb0996 0x162c2df8338837b 0x194433589dd166e 0xc0c454424b8f4a)) (q (w 0x1e74052879f0496 0x1e9404e8bc1037a 0x3ac6a1808f00da 0x1b66a1809d011e) (w 0x27403684cd0f45 0x1e5a036cd43011e 0x21c3ca40eb806a 0x26c21f8796837b))) (q (q (w 0x1343ca86b5002e 0x3e40798965008e 0x1ad200bcdfd065a 0x3e4023804d151a) (w 0x13146fe879701e6 0x1b411780170f36 0x5e3d189410f42 0x11e20b85951115)) (q (w 0x285443484fd11c9 0x18a42508e9f05e6 0x1ef40698e528497 0xbd61f28e6a857b) (w 0xce65408a1311d1 0x250a058c62f0161 0x210c705438f85da 0x101e240849487db)))) (q (q (q (w 0x23da209c63d0a81 0x21c3d7405f80be 0x150621a8aae892b 0x21ba161c2c306b9) (w 0xcf4477435d8c7a 0x167e2df89c48b17 0xe5a2e0c57d1339 0x250417b43978396)) (q (w 0x174e2b98baa85ef 0xbf21c3c57f070d 0x53454a42fd86aa 0xc862bc832086ab) (w 0x1aca015c5210055 0x113465645db841a 0x2b43e6444d8542 0x384a2fec7d30f96))) (q (q (w 0x182e0cc819511a2 0x186614b8a5d0e4d 0x8f410681d10aa5 0x338c29b42398472) (w 0x1ce229bc5130796 0x1ddc2e9842506ae 0x3a21abcc1d069e 0x24447628c2707a2)) (q (w 0x2dfc6b784a317ca 0x8e2074c65109ca 0x194416a8cf11412 0x154e317822c8473) (w 0x47414a88930aad 0x183c0bf856e8aaf 0x4222e9c9bb0b8a 0x2f630985ff017a)))))) (q (q (q (q (q (w 0x1f52084ce610d49 0x188e001876d04be 0x269c599825d0755 0xe3a321c47b1c6e) (w 0x19d6227875d01a6 0x1b2a33bc5b50ebd 0x3d41058c99005e 0x15c0a78c5b064e)) (q (w 0x185453c4327906a 0xa5448c468197f6 0x17dc3718a468d13 0x5c46988a230b76) (w 0x1a3e58c8b228d1b 0x304a34bc3430abd 0xc5c28146a196e2 0xc5e2d38dd70d42))) (q (q (w 0x22da0b0cd2302c1 0x1a6a19ac3350b2a 0x329c52943438686 0x39c5ad8b728d43) (w 0x1b2e25e842d0c6e 0x52347c42d0d1d 0x160446640158032 0x20bc14783548033)) (q (w 0xf3c22b435590e6 0x244c631445788b2 0x1ae469f8ab288b3 0xa6c66346d183e2) (w 0xb5c1ce46e18516 0x2b5466c8e5c873b 0x14844cd8685109e 0x12f447046e38ca2)))) (q (q (q (w 0x372c6e385870146 0x1bd615b85a70a4a 0x136a37dc63d1575 0x16b45eb86db0772) (w 0xbe226dc6290cba 0x136c36d83ab0b9a 0x1f32380ce9f0c7a 0xa1425e87039176)) (q (w 0x1c1667b87010df6 0x1c141d584cf0e05 0x1c0437d8e9f050a 0x31a43e6470399ee) (w 0x18f426d84cf0fa6 0x1c3617c83aa8e0b 0x169c6e68dcb1b8d 0x1c4e0a7885e8e1f))) (q (q (w 0x1c3e6eb85870e1d 0x51c37c83bd1bcd 0x189445d88e3050a 0x10ec63488150b4e) (w 0x183c30985468df3 0x18a415b867a8e2b 0x1c860b8894c8cf7 0x1ca602a81f318e5)) (q (w 0x2dc44ec81e300f5 0xdac6b6847d17fa 0x17d4035407b89ee 0x242da87b883c7) (w 0x242da87ba8e5b 0x78c735472f8f9a 0x15e402b80f5087e 0xb762d382dc83c7))))) (q (q (q (q (w 0x1cf627b85c706d9 0x2e920a2c4050289 0x1d3e31e84f907c2 0x1dec67583c703c5) (w 0x2a3aec8bb0546 0x27a23bbcb3f10d6 0x12ec1d58a370b96 0x11541ab47818996)) (q (w 0x15c56f8999070a 0xd5e2908579069e 0xa420eec1dd0405 0x24046b4420388e2) (w 0x1ba62e286e90523 0x187a0fdc14103f5 0x5762db815d0682 0xd061ef835d0755))) (q (q (w 0x13e45a388f90d21 0x2e143c343df8c7a 0xdbc2f545b79032 0x7921b7c4050b96) (w 0x8f41a585bb0196 0x13e40b88d350e42 0x15bc01f8c3a83cb 0x171441d863b0ba6)) (q (w 0x174e27c89bb0c1e 0x10442f5c5b10bd1 0x174c1b583ab0f5f 0x39c1b98c3a8ba7) (w 0x166c0ae80e78016 0x184c44885b10bda 0x13e44cb85410c22 0x2d1c1d584110c7e)))) (q (q (q (w 0xd420aec9a905de 0x208c2fc84251bfe 0xdce09f88c886a3 0x105c25b871d0a39) (w 0x227231fc4850986 0x1c7623c88c3066e 0x208e3af8a5b0e8d 0x245c33183c50755)) (q (w 0x3aa21e2c6930d22 0x13d65a3869309ea 0xcdc48283e90a09 0x119219bc4c30a3a) (w 0x1a4c3088b8115ee 0x1df2282c63d0d22 0xc6c221482789aa 0xb7e51e82de9083))) (q (q (w 0x33a2422ce9f1851 0x13e423e835d028a 0x212642287a286bb 0xece31e83b30f8d) (w 0x107a427c9df12ad 0x1dd2428c3ab0b96 0x1c0c3ce48578aea 0x19dc3b848598f46)) (q (w 0x19c41758bfe8cef 0x291a431c2850566 0x184423248658b76 0x21a674f88d890cf) (w 0x112a435cb670015 0x992225c207179e 0x3ca132c647045e 0x1a243bc465b8cb6))))))) (q (q (q (q (q (q (w 0x330c57d8d4a8d13 0x21ee14e895690df 0x150a0bec81d02f9 0xeca40ec59d1082) (w 0x2cb21d9c7b7109e 0x196c369484f824a 0x3a7c382870c8cb7 0x2dea382c5c50fb2)) (q (w 0x2ee458945838b06 0x13e44dd860f0dd2 0x14641d5487d990a 0x24fa28cc5c505f2) (w 0x136c386488b8c5a 0x224e3d1870d9d3e 0x147c3df48998b8a 0xf2228fc525014a))) (q (q (w 0x2f84348489d82e6 0x34d416680cb0696 0x229e31e8c6f1be2 0x119c308834b0d19) (w 0x32c346c63d08d2 0x1b4a45bcdf11167 0x22f6730892b1986 0x8f428082cd10c9)) (q (w 0x1b43c8486582e2 0x198c4c783aa9187 0x184461648c98c22 0x13e473188650696) (w 0x1a3627c868d0196 0x219210ac2150f69 0x219a3dac57b1166 0x18f469a87b50696)))) (q (q (q (w 0xf440f147b58af6 0x2594182872114a2 0x78e2bd8171125a 0xf462bd84790d19) (w 0x1a364968cdb0dc1 0x8f411d820d05c5 0x21966c581968dc3 0x258211ac2350eae)) (q (w 0x1e8a3abc14d1262 0x2f743f448679c36 0x204a459c585135e 0x23462c08a0117ba) (w 0xaf638c8a150579 0x1e643d188690ee9 0x1e6c092830e91af 0x236642188d7052a))) (q (q (w 0xaf418782851aed 0x1e8c092810f0c52 0x2364421879b11ae 0x350c28642bd859a) (w 0x1c0c3d1450d8cfa 0x1e6428688d9865a 0x1c04125450d9086 0x1e6437b850d101a)) (q (w 0xba2125c67d1086 0x92e12587a30e06 0x210c15e850d8f32 0x1bde5e987c0857b) (w 0x46403b82e70f29 0x1c0e49382bc8e03 0x1bde3dc86f70f85 0x23862bd8d430ed9))))) (q (q (q (q (w 0x29439186810ed5 0x351a340c58111c2 0xdfc13848e18536 0x65c4798ca5001a) (w 0xf2c0e688550326 0x2cbc009850f033a 0x29b43c8806d0a26 0xaf4381844f0cfa)) (q (w 0x1a041e1879e84e3 0x15ec2c285810dee 0x38ac381844f04e2 0x336416f42718f36) (w 0x19c46a885ef0292 0x34a443f83188787 0x17d421f4681961e 0xa8416f8cd90e07))) (q (q (w 0x1f2a1e1ccc30786 0x215648487d317a6 0x21fe3db8cf90ebd 0x23340cc81cd02f1) (w 0xa847594179829e 0xf0c0bc8919129e 0x1bcc36686f10e22 0xaf433e827105c2)) (q (w 0xaf642a879e82f3 0x15c42bd85850b02 0x28d4138879102f2 0x21c20bcce2b04e2) (w 0x31cc6f880291cc2 0x2f743d142719a36 0xb34138879f0787 0x196a138c44f02f2)))) (q (q (q (w 0xb3c138812b19ce 0x285a138c17905a6 0x18f450a8e9f09b6 0x9c4366c7a30cb7) (w 0x2f3c2b14271859a 0x81c15c8d4b12b2 0x91c36146f1852e 0x1b0c14d8bcc8d87)) (q (w 0x31cc0b88193001a 0x1bce69689588d87 0x4c28782c70a25 0x1b6439586f30606) (w 0x91e16982cf048e 0x59c3cf8c6b0f39 0xa6c33981b10326 0x9c437886c3048e))) (q (q (w 0x6c60bc82cf05a6 0x272c0a58a5904e9 0x5c42b48a1f0a42 0xf2c59a887884eb) (w 0x255c181850f0a26 0x23844f782d3059e 0x6c60bc82710362 0x1604123829b12ad)) (q (w 0x38ac0bc82710362 0x210c42c87988363 0x5e40d88247950e 0xb3442187990d9a) (w 0x21c402b844a84e3 0xb1e7308d1b0052 0xb1c0cb85850895 0x39845e78cc70ac2)))))) (q (q (q (q (q (w 0xb1e68d82071986 0x1cc41e5ceb3129d 0x360c0c981570d92 0x24c4221444b92ae) (w 0x14bc29682e28d87 0x256433985f30caa 0x2a8c4a7452f8ce2 0x112c2978d830326)) (q (w 0x144a163c6c3058e 0x112e1bf8055025e 0x14be4ab81b3129d 0x75c22142c7858e) (w 0xb1c2c28581129e 0x1a8c39583ca8cab 0x4400781908797 0x19541e581690886))) (q (q (w 0xb1c2c0895704de 0x5e433e844f0a5e 0x1e6c71582710362 0xb344fc87a2801f) (w 0x5e64218799001e 0x1b2439885a30cd9 0x64c0cb800d02ae 0xa5c145819d039a)) (q (w 0x193c0bc867d0ce2 0x1a4433183ab075a 0xb345a384f90c7a 0x30043cf4191801e) (w 0x19c4145819d039a 0x193c2dd85c50322 0x18f427c86910d26 0x5e4166800f0cfa)))) (q (q (q (w 0x163c14841799c56 0x105c2e28d290116 0x5761bc815c8323 0x1f1c3ec802503fa) (w 0x1bbc170419d8c8e 0xeb433785a30e56 0x9c61e081c28363 0x1f043db85310c3e)) (q (w 0xa462d8860f0bfe 0x1d843d384cb140d 0x1f4c29887ca858f 0xbec1638057004a) (w 0x64c0cb81470522 0xa1413782df039a 0x183c2ff867d0362 0x198c1d5864f0c22))) (q (q (w 0x17140ce8b470d22 0x18f427c89e10d26 0x210c3cc82cd13f2 0x1f520d8c00f02f2) (w 0x6460087c31c72 0x19c413782df039a 0x193c2dd867d0362 0x1a4c2e2819d0d22)) (q (w 0x27e431e84f913c2 0x5e44218799059a 0x11f41344179801e 0xeb457d866c8363) (w 0x7342b4879e839b 0x193c33183ab0f46 0x1a4c34885bb0b8a 0x2d1c31e89f909f2))))) (q (q (q (q (w 0xb3416782d30f32 0x1f4c3bb8504839b 0x17142308e6f08fa 0x1a4433183ab0d26) (w 0x9be5a384f90c7a 0x166c15f815b04e1 0x14c440842718b62 0x17b4133827107a2)) (q (w 0xa141378a7d03fa 0x17fc11786470ce2 0x1a4c2e2864f0c1e 0x198c1d585b10822) (w 0x18f44f08b470d22 0x9be421879909f2 0xc640fd811910ed 0x7f4142876d0b6e))) (q (q (w 0x1f5433884610996 0x193c4f089f90ad2 0xeac34985c50b76 0x13e431e86910cc6) (w 0x9bc5a388430f32 0x1e644fc87a304df 0x3c4218179039a 0x17fc1b14179859a)) (q (w 0x21f43488a01135e 0x15c45a3863d09f2 0x68c0c887de839b 0x6462bd8585039a) (w 0x73631e84f913c1 0x6440bc81a70f32 0x3e166800f1086 0x1e6c186812511ad)))) (q (q (q (w 0xa4614b88c282f3 0x3c186830902f2 0xcbc2ad41799086 0x110c2f885f5121a) (w 0x27dc00c8197087e 0xafe73087571986 0x1e7a16fc1790f25 0xb7c5088a73057e)) (q (w 0x75a15fc1790496 0x253c4fb814f1d62 0x1d5c66188e30886 0x13742858e610f3e) (w 0x137428781190d02 0xafc16f879b1422 0x196a15fc1790496 0xb7e3d18bdd17e2))) (q (q (w 0x2afc21f42e1801e 0x24d43ca432f82e2 0x16741c483638f3a 0x2a4436e864f0cda) (w 0x32c197879f0b8a 0x8bc31e86c30b4a 0x3c18482e1052e 0x32c5f143c1857e)) (q (w 0x294411e85bb0696 0x14be31e81710e42 0x24d41f980f1129d 0x32c08187010ca6) (w 0x2d403a85a5022e 0x4643d586c30a16 0x1dc1848297050a 0x1d61d6830d011e)))))))) (q (q (q (q (q (q (q (w 0x13fc27e83ab0f36 0x3c17083c109ba 0x14bc0fa4077857e 0x39846634103942a) (w 0x1aa20fac8d51986 0xcb41d5853104e2 0x172c2ff860f0cc6 0x33e434986910eda)) (q (w 0x191c3ea8ea510c6 0x7d453982718c7a 0x210c297879b0d86 0x3c15f807705be) (w 0xf0668d81f485c3 0xf342a7837d0059 0x31cc0b8872114a2 0x1a043c9402d9086))) (q (q (w 0x142c08c802d0f3e 0x3c33e86c30a1e 0x13fc1d583ad09ba 0xb7c170879b09fa) (w 0xb600782bf00ee 0x1e6c3d188690f55 0x1f6203bc00f061a 0x1e4a15fc7c705de)) (q (w 0x1dc170c67d05ca 0xa441844077805a 0x12c1924291861a 0x1dc14882e086fb) (w 0x1e7a03bc02d001e 0x2c144dd85bb0e42 0x38d43d542918cba 0xa4674f829109fa)))) (q (q (q (w 0xf366358e4b11f9 0xcbc3cf86dd06c6 0x14be065822f0c7a 0x13fc27e80750755) (w 0x1b0c2d2852f09ba 0xc3401682910f46 0x1d63cd8077001e 0x2fc42e288c10f45)) (q (w 0x16ec390452f8c7a 0x34043d187d5160a 0x14bc44c88d90cfa 0x17a2297c63d1086) (w 0xbac4a885b10772 0x31bc3cf83cd0e0a 0xeac449822f0c7a 0x14bc27f84fd0d16))) (q (q (w 0x20ec376452f8c7a 0x1b7449b863d19f2 0xcbc3cf85c5079a 0x32c117863d0c8e) (w 0x25441f885ea865f 0x1e4c28583ab05d6 0x137427f84fd0d16 0xf0436185a5065e)) (q (w 0xb431e800f0a5e 0x1e643cd807500ee 0xa443c8402d9086 0x1e6c03687a30f32) (w 0xc34184829b0526 0x1d60168843001e 0x354203bc8430a19 0x28d40a480770542))))) (q (q (q (q (w 0x1e4a148c02d00ea 0x14bc16f432f85d6 0x2f3a16fc8430f32 0x6cc33643c1840e) (w 0x2a44138450d8ce2 0x34a43cf42718f32 0x193c11b8171065e 0x3c16f850d0be6)) (q (w 0xa4403a802d034e 0x1d6424802d8f36 0x1e62148c06d0619 0xc22197c84300ea) (w 0x6c44d3452f852e 0x277c26584bb0756 0xc34184811900da 0x14bc33582ff0c8e))) (q (q (w 0x14c6007802d065e 0x14bc29882911ca5 0x1a32148c00f065e 0xd743f2876d141e) (w 0xa744228b890f0e 0x13e471b88c8865f 0x13e44dd81b106bb 0x191c0f28075065e)) (q (w 0xc3408c822f05fe 0x3c01682910612 0x17140ce40759c56 0x13e450a81cd0d26) (w 0xeda0cec845057e 0x1d743e541b188c2 0x1f54148c77b0f02 0xafe27c86930b8a)))) (q (q (q (w 0x132c3bc815d0049 0x6c416382bf03fa 0x67442286470aea 0x17141ef81cd168e) (w 0x21fa0aec4f90d26 0x39a15fc0ef1a86 0x2d1c3c080bd0a82 0x184434985c5039a)) (q (w 0x18f427c86910c26 0x39842fa8d24817b 0x1dec21f8a450d86 0x6743db87d5017a) (w 0x5742dd81cd034e 0x1e6427c86930b8a 0x2f601680751086 0x7ec18c81191045))) (q (q (w 0x2f471c81fd0566 0x1e640e6815d057e 0x2f6016884300ea 0x35641db8b890681) (w 0x13e423e81450362 0x1f54148876081cf 0x7361778266834f 0x211432380e7034e)) (q (w 0x6c446440e7833a 0x13e44dd847d028a 0x5140e682c8828b 0x171443e836d0b0e) (w 0x13e4323857501ce 0x1e4a073c19d108a 0x19f4172814580ea 0x9bc08140bd817a)))))) (q (q (q (q (q (w 0x40e421879909f2 0x11f423480fb06b9 0x171441d89bb0c7a 0xbc42e9419d89f2) (w 0x32140a282eb161e 0x794081879f0b8a 0x1d43cc80bd045e 0xb60078843005a)) (q (w 0x1d64598bd311a1 0x1fa205ecd030059 0x36da081cbd31b8e 0x1c8c4098a790c02) (w 0x16042c285710206 0x1e8c41e87bc828b 0xaf437b41a79086 0x16042c2857b0ae2))) (q (q (w 0xf343e041b19c56 0x7ee4848792839b 0x5e601681790361 0x7f668f8c3115f5) (w 0x8dc0e285f30bf2 0x31ac725816702fe 0x1e8c60f829b045e 0x10ac6358cf702ce)) (q (w 0x3c18482851a06 0xa460bc802d0b02 0xb4007818911a9 0x16a428c400f82f2) (w 0x1daa0c4c5c50712 0x1f4c19682bd99f2 0x16042b8844f0312 0x3c15fce2b0313)))) (q (q (q (w 0x8bc3cd8291017a 0x1cd2007c02d02f2 0x1ddc005814300c2 0x2e240128ac10bbe) (w 0x1f0c27c878108f2 0x15ec0d18a01135e 0x5e6007802d0b0a 0x7343ef84171ab9)) (q (w 0x15c40bc85c510fa 0x210c0c885810b0a 0x1ff20bcc00f005a 0x2f443e81a3879a) (w 0x210c0c88179045e 0xb42b88581001e 0xb64b78a14801f 0x2f6425884311ad))) (q (q (w 0x19c439285ef189d 0xa5c46581f103da 0x64649380bc82f3 0xa145d041cd8d9a) (w 0x19f43e38cf70e96 0x12843d142918a52 0x734166829105e6 0x3ae20c8c1910f36)) (q (w 0x4c28983fd07e6 0x1c5c39586f3060e 0x29b436b86a30db2 0x7b40f8879b0027) (w 0x64400781f30a52 0x3c36f83ca8323 0x1c0c2ac41cd9986 0x1f520e3c1cb038e))))) (q (q (q (q (w 0x71c3a987870272 0x7340f78919050a 0xb842ba800f03d6 0x92c2948a350273) (w 0x1a2c0be41918322 0x18a426d870d0756 0x5f63d18e9f0cb6 0x644293863d017a)) (q (w 0x230c1fe41c785fe 0x20a449a86b90e2e 0x7cc0098a6d0572 0x1e6c0e6c1f103da) (w 0x4e20e3c00f038e 0xcb468c413998d2 0x1e6c42181390523 0x4e60c881c70496))) (q (q (w 0x212c58084dd0e31 0x210c09c87988323 0x178400988188273 0x7b40f887530832) (w 0x26bc0d8880903e6 0x15c42bd85811402 0x4e600781eb0272 0xb34182802d0f45)) (q (w 0xb63cf800f18de 0x33dc38685cd0db5 0x33459e41c78c7a 0x71c3d1424b8d4a) (w 0x38340be402d805a 0xbfc31e802d0a4e 0xb609c879b1c56 0xb3436682470271)))) (q (q (q (w 0xb43cc813905be 0xb8a016c79b1086 0x330c0fa81c90de2 0x1e7a0bec6df1a36) (w 0x4c414893504ea 0x3c36f81f303da 0x8340fe41f58cfa 0x290a0fec5f30bf2)) (q (w 0x7f411b82e3147e 0x7f636f81711842 0x9d452c8423120d 0x14a44148521065a) (w 0x1e7c0b88c2103fa 0x3c33e817d03ea 0x4e4016879b1086 0x7cc0f68012805b))) (q (q (w 0x340c01640138dbe 0x1f1c05e80a4805b 0x2f60168bd31b8e 0x1e8c09cc6251b6d) (w 0xb42c380bd1ca6 0x10543898750817b 0x16b41dd85e9104e 0x7ac74f82f90756)) (q (w 0x212c3d185c5001e 0x3c05e802d03e6 0xb42e2863b1126 0xb0c1e987de83eb) (w 0xbcc0c885330e26 0x1e8c0d3874d0ffa 0x2f40fa8e5310ce 0x152c00781eb03e6))))))) (w 0x1e6c421802d0b8a 0x7780ee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9372085506265330950216),(1,2040039),(4,139103321989175),(7,1148534461332889648),(9,4612136431722143686705),(10,9002984003701568512133),(11,824226905892225049),(12,544991083806195750),(13,56825601668094157741260933),(18,123708011634760),(21,4464575992126815543303),(22,9408875428665696919637),(26,123709488275657),(29,21104030033898617981571921893212233750),(30,9408875406115842981921),(33,123709488275616),(35,1139541562978214089),(36,42208100607864899061415723891162710217),(39,9076798001594171441305),(44,534838459797035636284502196369),(47,7231862353554964619397),(51,1139534413735321653),(52,16980287516),(53,468430992672219143),(54,100609676443681),(58,77077544364573045512151145),(59,631417127703420359566414225462),(60,932347388990988431),(61,8781690634309157380249),(62,2361467000100808409132),(63,62871743399174749788635270),(67,15369674953),(68,7637744768020833730696),(69,1148544913673625776),(70,515045322516465967765447049350),(71,123155503390753),(73,1013431975439507609),(74,69827377504285),(75,69826370838587),(78,85772108046369),(79,69823915677937673894011027),(80,1008892088639037473),(81,127008962699471),(82,127008962437172),(83,42041257451984714689062426465314963603),(85,84122639949876),(86,125908377215129),(87,117659958190103),(88,959370085729984564),(90,86321931657268),(93,117108257234996),(95,117108525670452),(96,117107988676660),(97,572017632325853206),(98,314458835273050539804672106521),(99,76171403447234030657413276),(100,38388006895679900590964765),(105,139102516093015),(108,314474552378625695109095997484),(110,1139537713680285749),(114,4612235524109293625421),(115,42373706440183312083008550176358318133),(116,38388006918203397829484569),(117,123709488177236),(120,4021840617514677665836),(126,9076798001593970114713),(129,77077544427637190096289864),(130,1270064574820999191),(131,314474552747722727613100793926),(132,222656808927236),(133,2039910),(136,436900845800923153),(137,1022374296796299300),(138,16710697024),(144,68723839049745),(145,53331481567249),(154,106113677860892),(156,9408979015856448905399),(158,123705863905296),(162,631419243434681500463138807913),(165,56631627194406),(169,1121520016703430708),(172,4686035999657739141193),(173,125905692565556),(174,5172571586935627491246869905326133),(175,125905155432500),(176,628943666140936450482885394485),(177,15905824853),(186,572013781216280623),(187,314474552969038610054706028588),(188,309516445693067174372354465841),(190,4649142503261163921457),(193,13221191765),(196,42373828134640933660989711530425057332),(205,3837386693622905561120),(206,1148544913673740441),(209,77077544360069999532736598),(213,3557171245),(214,16711688264),(216,9408384470876848390198),(218,38385793088202432653180934),(219,77078356160950272977076413),(220,69823436044574059461533828),(221,136903493492919),(222,15369674824),(225,8707732500884695056524),(227,1148557008570081332),(230,4612122914324849541169),(231,307028474806638644704122732566),(235,4021840607618468773892),(237,572025877857681461),(238,864788446778097807),(241,36573806455467821565927449),(242,77077323003596880587767863),(243,77077211823232328862867511),(244,16710549528),(251,38386715538020300755476512),(253,1148545463831945280),(256,6715317457704769298486),(257,9408879932815282184399),(264,14646976032994075500562),(265,12282388532),(266,74357940935341591244529716),(267,12013690932),(268,1062975421241958576),(269,52291945363584463420923956),(270,5172640920948773853858716319973429),(275,12013838388),(276,12684927028),(277,11074183220),(278,9002857882567748780084),(280,59380540940324),(282,119989724911367083065212951),(284,38388006918205595376345110),(287,1148544913942257870),(288,138546988458037),(289,1753300),(292,5172623585254272451159288867651735),(293,122407318197095717618630660),(294,136902620020800),(295,69823350824992),(296,53332421566486),(300,6715317452203050106905),(301,391853303446896665),(302,1121520016971981000),(304,105565331324981),(305,136352328237109),(306,864774699459469365),(307,136351656902709),(309,136352327991349),(310,1819549918512554033),(311,5172571586028933144570089152446519),(312,2843685332069952613331655406459568555442044980),(315,571990141984759834),(316,247727118711201797),(318,9335083923479846879284),(319,106115556941876),(320,3542202753600629358668),(321,116555011137589),(324,1819489987679600669),(328,8412152194058705879092),(332,314466089750377500406322790429),(335,1819487788119474205),(338,1842040971433844782),(340,37479061866046405432672284),(341,5111771402567281864138860839272596),(342,983142),(343,9002853371271070253108),(344,139100906020916),(345,106115557072948),(346,100065759912069),(347,139101174472756),(348,68726255263797),(350,1026926824623865880),(351,42373828127204224231055481176764973108),(352,139100905775156),(354,572024226576769071),(357,77077581330136376671658009),(366,76473339781261803480842292),(367,631386900573311656931950575671),(370,106115690905654),(371,64987179116064012466552977),(372,15301517365),(374,1139537163924217958),(378,3136297813437894287413),(379,77078356174452272812998708),(380,140203706245335),(381,8302034750498168823961),(382,572025879065714767),(392,69827377405997),(394,9335083942172886859828),(395,345768926272266639111528692324196594950279),(399,8781713125361339580448),(400,2576175541247685173355517024067628),(402,27203967239142594794635270),(403,31435797881075711040913433),(404,55531042127949),(405,55531041890309),(406,1026874047126208537),(410,1031443075682607240),(411,42208100607864294487784918638227226784),(412,2576168106353267232478300077391904),(415,1031444175731146949),(417,8449577176787116400692),(419,604185167070210948325499510932),(424,255044061059634071797563301913),(426,4612077861835096047634),(427,311998673296354778566795796505),(431,105785695184723516353790014),(433,15302459477),(436,544975691784421401),(439,631424381922875744842813931693),(441,8302007728899263537305),(446,27203967239142594794635273),(449,802216581217963555740656402436),(451,36573732668494825799581704),(452,589330793846625478553500041268),(454,83569393868865),(455,1139537163924963430),(456,623993719446414914264226988207),(459,572014334193311791),(462,572025879065534511),(465,224306412503116),(467,571992890495148049),(468,123159531085980),(472,999917328065290387),(473,5172638438720986107830878903902262),(474,314469716380293918000402497560),(480,68723168157741),(481,140203236245628),(482,42374132415353853050636818655080718500),(484,544975690307780615),(486,1148544913941979318),(488,77077323003650208110010423),(491,968384434159108228),(492,105559626424345),(496,9408852906269715611783),(498,34088551882759),(502,702629719711604764),(506,436900846203306001),(508,53331481591825),(510,12396648908482947579920),(511,3542180230654153293840),(512,74357940935341591244456059),(515,7933032307332046069895),(517,139652204838999),(518,21103462039768473187642116909790756893),(521,9408875425917187055816),(527,77078097870495646051860605),(532,454910296843141124),(533,15301812329),(535,382850503782170649),(536,604183655912936424537983180932),(539,117661972496408),(540,76473745600614878980382772),(544,116556286443604),(546,7951016556957226502676187510800430),(547,1130522268021588116),(548,16980295801),(549,713082781773040111421516611593),(550,4686036001853809205256),(552,4686036001855420047430),(553,1139534415145738326),(554,468430991934496847),(555,47834259382294),(556,9408911456361258533036),(558,13422764137),(559,9408852906269581377696),(563,999917878962077846),(565,1071983719337238694),(566,1013428127551529110),(581,2408773159505620448431105152438176864378347652),(585,7933000780483373506665),(586,1148557008569966644),(587,38388006891177951707627582),(588,572017630178107414),(591,7933005259341841858662),(593,572025878663061551),(595,8560329705974398378119),(596,8523364146484884848772),(597,16711360566),(598,628947897159993720095716720790),(599,1099005318041018564),(601,1040457423105220809),(602,77072858387118536547295257),(608,9335092958719668560078),(619,105010273116213),(620,7859132714651801419830),(627,436896997912944672),(628,68726724927517),(631,4649011904371877331020),(632,12483698833),(633,139652339761278),(634,1148548761964421310),(640,495453140528062486),(642,77077507502624395243356350),(646,8389607469),(651,9408879935014238224577),(652,1148545463832207564),(655,40878588658345834333469803795362250777),(657,224307217989731),(662,468404601172123684),(665,117661972529180),(666,562985691509088288),(667,4612122919822407729184),(668,1842042070945407008),(669,4095636603756207259692),(670,495452590638293065),(671,2576168107864461350941290377101356),(673,1062977070777794724),(675,584376917884760118676025540660),(676,314454301432238054227293814788),(681,7859159749997756579892),(683,35737684910105),(686,468430990793498671),(687,9002984003701568995476),(688,30240126844950),(689,4021840605968463151148),(690,16912474172),(692,60480052568119),(694,8412688192242478899252),(698,8389042205),(705,42373848456665828713497900918626377881),(708,140204444393673),(709,8449590689238487203973),(710,27203708975713964955967520),(712,572013781216305177),(715,1121531562515169481),(719,4685941425715099918383),(722,279253416419704836),(727,7637659195779623010437),(729,116561118158912),(730,139103321989303),(731,9298194926832661749813),(736,463922444504735799),(745,42373970151126170817317549511334543533),(746,609133602644441523642232660006),(748,8302016736649750511773),(749,172883549220833401560516280063423821479960),(750,1148544913673674942),(751,999917878961954963),(754,2109625640422907954463209425141764),(766,7084238830028674629696),(769,38388006751547118986723353),(770,139104060145843),(773,309516445619185614237057810440),(779,37781182613461273455771652),(780,309511306356237132563543752729),(781,1139533865389334624),(785,136896043286552),(787,562985691106353184),(790,16443547700),(791,16443416628),(792,16711360576),(794,8523364153085175996551),(799,1148541614333436064),(801,1121520017173307552),(804,134698496884788),(805,103915527053364),(816,7969952822025031721012),(819,1148541614534811808),(820,572025876515315765),(826,9334737114967692730421),(827,8301904111468586385432),(829,1139548160517480500),(836,6715317473095985840181),(839,609136020532996767301737037958),(841,140203706269886),(842,136904768676053),(843,73752924578173869939130501),(844,213856219611140),(845,968391031027605556),(846,216055242866692),(847,218254735982601),(848,4381532826993512873827626817871910),(850,222652312633348),(851,224851335888900),(853,9408947490108965724326),(854,572025876515348512),(855,16711360564),(857,172883549220833401560516293576421726847000),(858,3173083187703512612868),(859,3350807),(860,222105711362097),(861,3350811),(863,3318049),(864,3350817),(866,3252517),(867,2662693),(869,5152358512251300075353120095789191),(871,216057927548972),(872,1819489987276972070),(873,217707194990636),(874,216060075294796),(875,222105241501740),(876,224854020571180),(877,139100905914420),(879,8389009453),(880,38083524748825525051768854),(881,2576175536109455283082613892792364),(882,222657145061452),(883,12684615805),(884,1148555909259911376),(890,9335092958719467069492),(891,77076953920095518980636726),(892,76776124606922336521330741),(893,1148557007630377149),(894,3318085),(900,27204004159657834113449988),(901,218259904036963),(902,9408979023553499947060),(903,1139537714687410369),(905,468429892288585781),(906,75868803075462196895186996),(907,3318097),(909,3318111),(910,8744770119065946103968),(911,1040455222470844551),(913,125357748330601),(915,270245117787734022),(916,4464575976735867592721),(918,1139534414206214216),(919,1139534415010627648),(925,968391031362986036),(926,1040455223410811081),(927,140202833862860),(928,224855966613529),(932,109961364504585),(935,631418941572179510276503748808),(938,819740902477447221),(955,8449622213886123122834),(960,1148541614467653789),(964,3557064723),(967,127008962355252),(980,802216581217963559589350285382),(981,85768417058849),(982,40134322102294),(983,1071980420131061933),(984,70125556787483129102409863),(985,1144024264970862617),(986,77077212327697062061465655),(1038,1044961018638082133),(1042,69827377741886),(1044,68726255427661),(1045,69825297276990),(1046,110511187443849),(1047,4026982453),(1048,8560320698774203703348),(1049,468430990793433110),(1050,454903698095915033),(1051,70126220505415531740192793),(1052,47832447057945),(1053,140203706269907),(1055,436895896790343705),(1056,1613909),(1057,712789),(1058,140204712927447),(1059,468400751941722119),(1061,46733606690845),(1062,1067469668241670228),(1063,436899197473005597),(1064,631423777164786507701506408573),(1065,977347095474798616),(1067,10470006837),(1069,977365238222061640),(1070,332153477494243710764112688966967449649205),(1071,468429892288585764),(1072,1736791),(1074,57177826181125),(1075,9408803352374055583830),(1077,74356907868122318575288452),(1078,4685909891719199383577),(1079,37782621554081212985098284),(1081,3691421732),(1082,549493036447866899),(1084,3320765255823988736044),(1085,68725181521949),(1086,1148545463832289495),(1087,819690320177823768),(1088,6778486837),(1089,3691192327),(1090,14295875741),(1091,70125667499474967975755911),(1092,69825498669118),(1093,70126147164337935236112436),(1094,4686036001855554265096),(1095,9298230997419579539653),(1096,1148541614467506348),(1098,118207768879236),(1099,84122774044758),(1101,68727664451613),(1102,544992184660000775),(1103,9076897086833690034323),(1104,959350843269759108),(1105,117108257235078),(1106,65289410570967669760229521),(1107,77077212323132438330400821),(1108,8523849788),(1109,1121512861085368344),(1110,571992890495336480),(1111,571992890495352870),(1112,69827377504309),(1114,1787959290313637892),(1115,631416523388494323061677809717),(1116,8560262144832491298952),(1117,5704745013),(1118,37782068048165764304257028),(1119,4685936918815998222391),(1122,562985690770677785),(1123,314469716896762211421487816748),(1127,292768064666525749),(1129,1035875747950419993),(1130,34088551882790),(1133,56631627382837),(1134,468429892288651341),(1135,1071983720276877513),(1137,5704687652),(1139,35737685041184),(1140,314465183056012789434441646124),(1141,35737684910097),(1142,3542202751401538994252),(1144,8412616123095850721344),(1145,6107603012),(1146,8412616117598292582454),(1149,4026966061),(1151,40134120775697),(1153,8389099571),(1154,9298230997419579539660),(1155,55531042127945),(1157,4685720721841340063769),(1158,68727664648261),(1159,1035937871296913433),(1161,140204578291884),(1164,8389099573),(1165,38387896237737305700835372),(1166,8523849836),(1168,15905824890),(1169,869298093920936096),(1170,1007701),(1171,8389140533),(1172,2140029502323630850052),(1173,218254266122244),(1174,468414496642482201),(1175,126458199326805),(1176,57179235549189),(1177,38387453524891682856165414),(1178,6778691657),(1179,1026930679088848960),(1180,9298059818841827352626),(1181,1148553159809441964),(1184,16711606324),(1186,32945590051500394952376348),(1187,16845348972),(1188,53331213426705),(1189,4685968442362645880865),(1193,463918595274473497),(1194,1148536116775346377),(1195,8389304380),(1196,68725181546556),(1198,105565935550637),(1199,1139538264443338916),(1202,4899209241),(1204,15301517385),(1205,864776896871931929),(1206,8560262142083443753095),(1207,14966071328),(1211,16711688246),(1216,74357239914028594380767382),(1217,77077544414117043620905126),(1218,4095636594410358423596),(1220,999917329071923353),(1221,53330676514833),(1222,7084252354570109820981),(1223,8523409190731657134287),(1225,972895730301067411),(1226,118209782145156),(1229,38387490413869084560539692),(1233,1139548161053663293),(1237,896273507364388902),(1238,1148541614467752086),(1239,126457259958377),(1240,139105000005820),(1241,51682885181459),(1245,140204511650014),(1246,4362559541),(1247,1040457422433992870),(1248,468427692459982865),(1249,4058752127208035786790),(1252,117659959222405),(1254,32946549349750620708782124),(1255,468430992873914404),(1256,2109620692289712716710386317246500),(1261,1108012517295775942),(1262,69827377872958),(1263,9297978754048064987190),(1265,9298194926832661831741),(1266,9298059818841827450941),(1270,1076430138117726263),(1271,563007134804648013),(1272,139103724937380),(1273,9076766467046702309459),(1277,1787959290313760772),(1278,463910897484857369),(1280,126459139006569),(1282,7315562573),(1283,1134992878205313048),(1284,563017030409134125),(1285,1013428127551528985),(1287,34088551653395),(1289,69825498669088),(1294,34088820334614),(1296,1148544912331448513),(1297,468430992672604215),(1298,65289669037080275546341511),(1300,139102516789452),(1302,454910296977907737),(1303,47832447205383),(1304,8707800048278948495422),(1305,105563317805111),(1306,4295409716),(1307,981902929958609095),(1308,19345063877848428137775132),(1309,14160666692),(1311,4648867771589669011500),(1312,1040453574143418569),(1314,8389091357),(1316,69827176046639),(1317,13422034969),(1318,69825296998447),(1319,105565331325049),(1320,468430990793490487),(1321,549710667369640007405794762807),(1322,70126220505421030774784055),(1326,47830903496711),(1328,2361444477154332344336),(1329,314456114820962973672685223952),(1331,212949263467218826628199448582),(1333,9076798001594171465878),(1334,8389140539),(1335,2147688453),(1336,69825297129531),(1337,140203236507838),(1338,14631444681),(1339,125907840344228),(1340,1148544913740849353),(1341,309512213788584212968776409134),(1343,544979540276461593),(1344,572024229395554336),(1345,30238717452295),(1346,604183655912936430039030988932),(1347,6778445877),(1348,139103590383803),(1349,108312969494662),(1351,468429889805164549),(1352,1148555359436914878),(1353,1040449725718405270),(1355,572025878461554743),(1360,572024229395554366),(1362,609133602681357536392912240786),(1363,127557308375089),(1365,68727664549917),(1366,1824027674583752780),(1368,436900846203641888),(1370,53331481927712),(1371,572017632728326199),(1372,631424986976031819071848169606),(1374,9076798001593969721415),(1376,8191327264457543311495),(1378,8523395679382079217814),(1380,108308808376373),(1382,574473094970082798742581878982),(1384,468430989786742820),(1385,8523395679932774531204),(1386,69827377872990),(1387,9408974512256620175567),(1388,14631403599),(1389,1148554810553598168),(1392,15905841277),(1393,490938544308133925),(1395,3837386691972967055367),(1397,100065759666241),(1399,6778691589),(1400,5172623582532897679568863211520038),(1404,15101239502),(1405,4021840609816753848364),(1406,436900845800652817),(1407,436900845800595473),(1408,53332622712861),(1409,4685909879624235933725),(1410,1148557009174118615),(1413,1121506268646277184),(1416,11953868503918762827785),(1419,8191327264458147291289),(1423,1062976521022120100),(1427,1842020078028251140),(1429,1062977070509400240),(1431,68723839180832),(1434,6376087637),(1435,563017027993190445),(1437,53328260309014),(1443,140202833731774),(1444,8523368657784918974599),(1447,70126220946839223790018693),(1450,9076770979996205965462),(1451,1121518367436087446),(1452,1148554810553467081),(1454,900819984656367641),(1455,9002984002601856114836),(1456,9408960992110882447510),(1457,140202632405182),(1458,53330676531217),(1459,9076770979995400216723),(1462,136905708314840),(1463,9076798002144061571207),(1466,1139547610493419735),(1471,4686035998007800373303),(1473,292768064666312729),(1474,68723168157725),(1478,7969714099905477402633),(1479,139104865656919),(1481,571992890495352854),(1482,9408879935014238273736),(1483,1040449724912705683),(1485,1139547611432919241),(1487,70126220906302428560302216),(1494,139653010940109),(1495,8781713156154913759408),(1497,423386197419933718),(1499,15302434965),(1502,38386715538020300621275180),(1506,38387195225429859092668471),(1507,69827377405981),(1512,1040457422434017446),(1515,1148557009576632508),(1517,69825095983126),(1518,140204712976574),(1524,15944596463624),(1529,572010484829003801),(1531,136904567431383),(1534,1013431976445812881),(1536,544996034964398118),(1537,436889300391632918),(1538,15101280465),(1542,468430988511485959),(1543,56628540227606),(1545,16980287694),(1546,4899151894),(1547,47833655205913),(1548,9335174023512558469308),(1549,47833453633555),(1551,33539064520742),(1552,468430989786751023),(1553,47832447000584),(1555,69825297080375),(1556,16980385998),(1557,1148541614467260561),(1559,47832447107091),(1560,563017029335531597),(1561,88255422205023813929861124),(1562,423386197419933721),(1564,85771571437601),(1566,68727664549933),(1568,127007486189734),(1569,51682885427219),(1570,38386900045993434027507756),(1571,4464566973385440542788),(1572,4027015221),(1573,977398225181523992),(1574,139653010940110),(1577,1071984268623061157),(1578,1148557009912447198),(1581,6778429490),(1582,5608350685892620754968),(1583,67103352950413652806238343),(1584,1648378493358686257),(1586,83568722632727),(1587,20937105661722705870220209271324483606),(1588,6778691637),(1589,140203236565158),(1590,9076870068535266394247),(1593,544992183452041224),(1594,4685972942113311342617),(1596,69822679785519),(1597,4827785482278566801817606686490711),(1602,140203236532443),(1603,391851654649405465),(1605,4685941425714160476215),(1606,3173213809135472132100),(1609,9076811516241478590662),(1611,70126220901798828529885329),(1613,436884902143983641),(1614,4685941425713019625527),(1615,968374535534575763),(1616,463926292661215285),(1617,25993934493259411985842180),(1618,8389492827),(1620,56629010030614),(1621,468414496642465817),(1622,69827377856572),(1624,55529364168754),(1625,1728597),(1628,68723436593188),(1629,572024229798355023),(1630,55531444805705),(1631,572013783632502857),(1632,544992186539368455),(1633,8389091381),(1634,468418346611146777),(1636,140202632208556),(1637,1819524072808636460),(1638,8523409194030192042134),(1641,15052980061144839979040),(1643,314470321470447071964445335577),(1644,468430992672546863),(1647,906210194384828244073138995238),(1648,69827377619015),(1649,8389353532),(1650,8523368653936024666308),(1652,123709689544861),(1653,15101182109),(1656,572024230267854903),(1657,572025875844210733),(1659,140204712960188),(1660,12953264180),(1661,12952436760),(1662,1139536614907257008),(1663,441397847553171506),(1665,15436030057),(1666,1148544912062988454),(1667,117661972824128),(1670,69825297096763),(1671,140203236565190),(1672,9408695262138332397718),(1673,1139536065150615580),(1674,1139536056761974812),(1677,3691421701),(1678,68724644683836),(1680,10268180532),(1683,3557138461),(1684,140204511649982),(1685,1639370194458026028),(1687,1148555358832697527),(1689,1099008066954502340),(1690,9408839333890665005111),(1692,563003834994483255),(1693,441397847553171511),(1695,1819489987813892140),(1696,69827377356839),(1697,12282175540),(1703,1819489987679658030),(1706,88520953921552),(1707,562985691710447648),(1709,131398552559671),(1710,9408911461860494532791),(1716,77078282337941882249027756),(1717,1062963875161702575),(1719,572025878663061566),(1722,1008928926306238620),(1724,382848854179373081),(1725,55529364185141),(1726,571992890495377430),(1728,831925025839625061987854589985),(1730,38083524775852071021019158),(1736,40878264097695863098152565067800059912),(1737,37479061866046405432614940),(1738,37479061875055253954797596),(1740,3837359658831538847752),(1742,16710631448),(1743,1121501864626929688),(1745,59380540940341),(1746,139096341798996),(1747,869299194304897169),(1748,6509764625),(1753,16711688244),(1763,1139537714687410376),(1765,1139536613296578748),(1767,8781695141206782714022),(1769,1139521219596877924),(1770,100061396803607),(1771,139103590424753),(1772,131407143190700),(1775,572013781887410229),(1779,1139536612960993444),(1780,1139537157682937943),(1781,19647295310230786880356356),(1782,38386715538020300755558444),(1783,436896996973273113),(1784,56628540252182),(1785,53331213426713),(1787,9408884439714383716527),(1788,69827377635407),(1789,35736074264584),(1790,16979533911),(1791,3557179397),(1798,15301271605),(1799,119860794851527),(1802,463918595274367001),(1806,1121530462735098057),(1807,463926292795433015),(1808,139102852391118),(1813,1753173),(1815,4686022491054524383240),(1816,4686022491054524137479),(1820,12953509940),(1821,1139534415280136352),(1822,1139534415212847257),(1825,4649142491166938611741),(1828,110511187370000),(1829,140203236565127),(1832,116560447070262),(1833,117661972742198),(1835,1139533859148005463),(1836,562985691106394148),(1837,55531042054197),(1840,696339),(1841,544992184458731542),(1842,569519521424225367047592394886),(1843,69826370822199),(1844,1121514519011033236),(1845,46734479269894),(1847,1148541614467260563),(1848,68726255222837),(1849,38385719337267581029810204),(1850,76773504727881966607212569),(1851,136905708183753),(1858,68723033800733),(1859,12483518610),(1861,544975690307764249),(1862,11953940565911451246596),(1863,139104932782281),(1865,62871780468309880617443461),(1866,53331213131801),(1868,76775497453693314849685697),(1869,1148554810553458889),(1871,140204712845519),(1872,436884902009765913),(1873,69825498570825),(1874,1148539965200146604),(1875,8523395679932775022742),(1877,572010483352526865),(1879,4686036001857030864941),(1883,140204444524760),(1886,38388006747047917942849564),(1887,7674624745370176069774),(1888,123314270987379752888311884),(1889,140204712845525),(1890,563017030140936269),(1892,8781695140107338227888),(1893,117106310848599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751606 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c2d68307063d 0xbe416684dd0756 0x3a7c5ee870d160a 0x2f62e2863b03d6) (w 0x1dc016800f0f46 0xf0a0c8c8430f32 0xb40c882df059a 0xeaa03bc79b00ee)) (q (w 0x6462ff8663095e 0x142c1d583f11d91 0x2eba0d3c4dd09fa 0x244c0c883ab0b56) (w 0x1e446fb8a910cc6 0x17142c380a3034e 0x64600781eb005a 0x1e640c881fb0799))) (q (q (w 0x210c0078077039a 0xba40c8c02d0b0e 0x3c0e681910522 0x255a0c8c0771086) (w 0x1c5c49a83fd060e 0x4c53686d71052 0x73636f81f303da 0x69c2ce894704e1)) (q (w 0x161c05183cd0712 0xb42e2854b03d6 0x5f40e68799045e 0x3c03b81910cfa) (w 0xaf43e941a79086 0x8dc0e48a6083eb 0x27040c285f9183e 0xc8c42f890712b2)))) (q (q (q (w 0x120430a8582830b 0x163c2358a7906ca 0x7ee2e287610f96 0x1d8c510858f0a31) (w 0x7d40c281fb19f2 0x7343cc81a7065a 0x19f40c8817d0dbe 0x1dc421802d001e)) (q (w 0x63c1c340778f36 0xc8c42f8cbd14f6 0x1b4a0bec82903da 0x51437b4185916a) (w 0x5162c085850a96 0x1ef43d181390ff9 0x4e62c08571028a 0x2f608180bd1025))) (q (q (w 0x40e2a581a310cd 0x2f416688d50311 0x4e4117810300ea 0x16042c2802d1086) (w 0x1d60078077031a 0x4a05ec419192d 0x1d400780770b02 0x28fa081c0770362)) (q (w 0x255c15f88d50392 0x40c11786df0026 0x1604016867d00ea 0x1e6c0078077031a) (w 0x1e643d18845005b 0x32142e940759086 0x1ee203bc19f0b8a 0x1f0c34481790f02))))) (q (q (q (q (w 0x40e0168075001e 0x191c1b78ceb0ef9 0x4e6016800f03d6 0x4e40bc8ceb0f0d) (w 0x3c0f5864706de 0x51603a8575005a 0x1e140bcc5ab0431 0x40c44881450f02)) (q (w 0x1d400781eb0aea 0x132c4284103805a 0x1d1c20d83b30976 0x51627c863d0cd6) (w 0x1d6a0c4c87b0e85 0x51401e8d4312ca 0x1d417f81f30206 0xf6016800f03d6))) (q (q (w 0x40e03a887b0271 0x22442d58219007a 0x1d417f81f3028a 0x1e7400781eb005a) (w 0x1d1c615875e807b 0x1d40be800e8273 0x1bc030808c82fb 0x31c0c485df0016)) (q (w 0x1e0420b84791582 0x22440cf817d0206 0x1d433581eb028a 0x18f400781f305fe) (w 0xf601e802d09f2 0x22c3ce817d0f29 0x21f42c3800f03d6 0x224201ec03d005a)))) (q (q (q (w 0x1f0c3f2881102f2 0x15ec2c2858110fa 0x3c0f5803d0ae2 0x1ed43a9403d805a) (w 0x1be27c8c2b08fa 0x794166830115e1 0x13e431e876d02e2 0x2340f1879e811b)) (q (w 0x7cc01e806f00ea 0x1be3ca802d001e 0x1bc3c083d10f0d 0xb401e807510f6) (w 0xeac208841e80df 0x244c0f0856f06d6 0x26ec03b86930c1e 0x7ac03785c5190a))) (q (q (w 0x13e431e800f00ea 0xf601e822f005a 0x21f43f281631655 0xf42b8857b0b0a) (w 0x3c03a802d03d6 0x39c0ae403d9c56 0xf44218799146a 0xb34137406f805a)) (q (w 0xf43cc807503ca 0x1bc3cf802d1086 0xbbc03b8ea480df 0x1d627c85c50d26) (w 0x9243ad8abd06d1 0x171441d863d05f6 0x1d447887cb09f2 0x161c00781eb0116)))))) (q (q (q (q (q (w 0xb4421879910fa 0xd2c1b4408d807a 0x7840ce856f0ec2 0x23c404680771226) (w 0x161c30780750f96 0x21f404589bb0d26 0x18f400781eb0b8a 0x210c01e879909f2)) (q (w 0x5e47524075805a 0x15ec50089af0faa 0x1e6427c807500de 0x7ac0168843007a) (w 0x1862007c797001e 0x138c1fa402d83da 0x1b4c11a82510dca 0xfe414582d31a7e))) (q (q (w 0x2cbc0f9898b16ca 0x189c016403d825a 0x2c02016c12b1d42 0x3a037c29d0a6e) (w 0x1dc203ac7a31d86 0x1d6a03bc78b1676 0x31e007808d9312 0x28da037c12500dd)) (q (w 0xaaa073c4bf09a2 0x3040738217113e 0x2dbc232852707ae 0x2032081c0870e76) (w 0xad442e407780ee 0x57645b85b6828b 0x1e7a0b1c62b0d2d 0x5e62c28791114e)))) (q (q (q (w 0xf340bece0d0f21 0x1e540bcc17914e6 0x1f1c45b88188313 0x6340ae8754831b) (w 0x2804073800f1d86 0x11cc520808708ca 0x3c216863d0312 0x26241ec875a82bb)) (q (w 0x6263ca800f02ba 0x15d40c6c4d10ee9 0x172c0c8c3ab001e 0xbbc69786930cc6) (w 0x6260ae80750312 0x15d43c282b90ef5 0xf141428918833b 0x5451b801f1172))) (q (q (w 0x34bc2ff8663088e 0x1dc0ce893b05de 0x32c00580e70676 0x29ac5b784650bbe) (w 0x6242398955010e 0x10b431e815d1312 0x563cd800f1d86 0x1d1c44283f11d25)) (q (w 0x1de406f800b0702 0x2dbc1a5831b1292 0x13c34d806f08d2 0x10b43af887f08ee) (w 0xdac4428774803f 0x398c3c9879f00de 0x13c234834b0196 0x3c216863d08ee))))) (q (q (q (q (w 0x18f400f875b00ea 0x161403a8015001e 0x1d1200fc01519f6 0x47c094877500e6) (w 0x56c2d581c312ca 0xcb41ec893b0566 0x5431e844f003e 0x2904081401f8f2a)) (q (w 0x18bc216863d08e6 0x1dc046801e80ef 0x1d400780150cd6 0x39e0368964811b) (w 0x234081ce390f26 0x1d43358077003e 0x1dc3ca8015001e 0x5400780750cd6))) (q (q (w 0xfc428e40158f36 0x15c07b8a7f0232 0x21fc0908138803f 0x2b5a03bc4c70ef2) (w 0x39bc00583430b36 0x263c26280350c8e 0x18bc25b8b5f0756 0x5423883e10182)) (q (w 0x191c134800f085a 0x34d43b6408d82f2 0x1e8c03b808d19f2 0xeac18d898f06d2) (w 0x2d7c262855f096e 0x16140bc862f0182 0xd2c238842d07c2 0x3c31e80151926)))) (q (q (q (w 0x3c00a80350f2a 0x32c238801f018e 0x18f4649834b135a 0xd43ca8015001e) (w 0x2d7a00ac00f002a 0x18bc21684770176 0x1de4b78014803f 0x5427f84fd0321)) (q (w 0x7c3ad407580ea 0x13f41d5800f00ea 0x63200fc01509fe 0x259403ac3ab023e) (w 0x13f427f800f003e 0x5427c879b002a 0x23614b898c803f 0x1e72063c36519c9))) (q (q (w 0x1eac3c941399102 0x7e00f879482bb 0x1fc08080711141 0x103c1ca836708c6) (w 0xccc2688c3900ca 0xeac0078477003e 0x46400a84ff09fa 0x1d200fc0770eb6)) (q (w 0x7c03b84ff09fa 0x13e43cd8015001e 0x7e3d28015802a 0xc32032c2d505e9) (w 0x1b944748ccb149a 0x284c28883f311ce 0x364c4174071956a 0x3434624407590e6))))))) (q (q (q (q (q (q (w 0x1fe18e840c80ef 0x1d6a04bc0970551 0x21e20bcc0cb182a 0xe1459a83cf03a6) (w 0x2ad404282870526 0x2d9402a83fb0222 0x21609681f31316 0x13841fb850903ed)) (q (w 0xe041be83848223 0x3f41928a3a825b 0x444096834b06a6 0x3a8c73084dd09c2) (w 0x62644e8e6a81fb 0x6220c6c6e50d72 0xfdc0c68889060a 0x3f40388a710a16))) (q (q (w 0x2143a240fd9d46 0x6540a3805e810b 0xdec01380330016 0x107421e831b064a) (w 0x4b41a5846f0762 0x191426e84e10222 0x524474402781c6 0xf24025816b0332)) (q (w 0x29c437286b91cd6 0xdfc0a481988067 0x2224479891b060a 0x142c1fb80330cae) (w 0x3984751802700e2 0x191400f80fd010a 0x5cc0ca40278f22 0x94c3c940338096)))) (q (q (q (w 0x9e013879100bf 0x13740bc8cb308d1 0x38bc6c940718c8a 0x22ec735802f0be2) (w 0x30544718077087e 0x1c40ac875b00ae 0x126c7518713071a 0x191c00f8791004e)) (q (w 0x9e3ca810f0a0e 0x1e342ba86f91041 0x212c3ba402f8a0e 0x379a03bc02700e3) (w 0x21618d8147050a 0x110c47188bb0f8e 0x3f63bc87c10aea 0x21e2088c2530ef5))) (q (q (w 0xc74146804b1c62 0x110c45d8e6b0be2 0x13840888d27087e 0x1a0c0ea807c8097) (w 0x22ec2f8882b051a 0x94c3bd8d27087e 0x1c4c07e8ea30096 0x3f66f387848097)) (q (w 0x3f474a8de70ed5 0x1e2c74a8a0681fb 0xc6c0a3828501fa 0x110c47188bb03b6) (w 0x1c4c75180770096 0x12e00a8027005e 0x22ec3f180850fd1 0x31a42ba844311c6))))) (q (q (q (q (w 0x9e013804b0efa 0x12e00f8ea300c9 0x1d4735816f183d 0xc42b04065905e) (w 0x56408388bd0c2e 0x192018c8a919e6 0x43c00f8c791d46 0x1c4c7308d1b0062)) (q (w 0x9c025801f18f2 0x233c1f28dea8063 0x1e52025cc7905aa 0x1fc22140318062) (w 0x1dd47518d27087e 0x9c00a844f005e 0x2143f1402f8062 0x31a441788730886))) (q (q (w 0x81c018802f1272 0xbe3cb8027804e 0xc61108d950445 0x1e52032c1cb1309) (w 0x4cc17340779be6 0x2162c98b7480ff 0x1e4207ec5930d29 0x2fdc3ce41079bbe)) (q (w 0x1e8c14b88810f36 0x18dc23f85968223 0x56615088fa825b 0x1f120b5c0110661) (w 0xdca0b7c0090b6a 0xa84369417388fa 0x25544424179851e 0x108418e80f08313)))) (q (q (q (w 0x63621f84430cda 0x19b42fc8dff03ad 0x646492843f0886 0x26020ccc4ff16c5) (w 0x58a0cec47908da 0x171c03d40b98172 0x29dc031816080f7 0x2b320b0c595066a)) (q (w 0x163c1d289db0806 0x5b41cb819682c7 0x68e0b88834833f 0x22ea0d3c2830f39) (w 0x1e920d8cc19050a 0x25dc3ad810b0b22 0x5145ab41c38f42 0x10b4021813b0a2a))) (q (q (w 0x1fba0a2c62108ea 0x1f020e5c8071cb6 0x1e4a0e6c7971cb6 0x3a7c71041c38386) (w 0x1e440d1879c83a7 0x1daa0d1c0030f3e 0x2db412a81a318ba 0x1e840d6863708ea)) (q (w 0x75637d8c188347 0x4a43a284d71b4d 0xa14151877512ca 0x1e440d687971176) (w 0x9540ea879f0f46 0x1d6c0d681a70006 0x68e3d081c30346 0x1e6a0d3cbf70f35)))))) (q (q (q (q (q (w 0x5160d38255028a 0x13e432183130a09 0x72a0eac00308f6 0x68c0d381d5028a) (w 0x5160e187a1035a 0x6660cc824516c1 0x1e8a0a2c1450f25 0x11d45ba81a3924e)) (q (w 0x6c43f741a78b26 0x69c03b81a317ee 0x300c3ca41a78eb6 0x984365868f0196) (w 0x141c17f86370006 0x9040a287a108ea 0x51409587b3028a 0x70e6f981448363))) (q (q (w 0x70c3f18c690fb9 0x5140d887a1034e 0x1fe472d88148363 0x134c3c141c38fd6) (w 0x9046fd84c503ab 0x6c40a2879500ae 0x131408887a083af 0x6c40a281d7101e)) (q (w 0x1fc44258d148223 0x68c3ca81a70506 0x5143d081b10222 0xae43f441118eb6) (w 0x1d3c04789650fc6 0x104c13081d30332 0xc21684751d6e 0xd8c3cb419985fe)))) (q (q (q (w 0x6c645d8796834f 0x68c0cc8c19050a 0x75c0cc81a683af 0x1d6c3d081450222) (w 0xde408a87a08223 0xde408a41458222 0x66674787a2822b 0x5120d3c0350f35)) (q (w 0x1e840888e8f0346 0x51633488188223 0x95c3d281070f3d 0x1f4a083c6310006) (w 0x32843e041a39942 0x2dc5648e6883af 0x97c3e980030faa 0x76c046821e83b7))) (q (q (w 0x1edc3ec814f040e 0x76e12b825f0fa6 0x1e8c3ce814f1cb1 0x76c0f0c791040e) (w 0x104c75b825703a6 0x74e0018483020e 0x1f2c3ea81a30f99 0x1fc20d1c25f0006)) (q (w 0x8742dd85691176 0xee426a8bd7050a 0x18dc30e8e9f0756 0x76e00184131d6e) (w 0x76c3ce82b90f45 0x3adc0e981a304be 0x68e0858483020e 0x41c75b81d70f71))))) (q (q (q (q (w 0x68c3cb810b0906 0x1e4a0d1c25703a6 0x41c75b825703c2 0x120c12f81a31d1e) (w 0x2c9a083c7a10222 0x4c47428c15029a 0x81c63341118e82 0x17446e741a381aa)) (q (w 0x130c39f8bfc83a7 0x97c3ec41d78912 0x2b440941db8ee2 0x2c2c3b141e18ee2) (w 0x79626c875e83c7 0x31920f9c1070f31 0x7d61038c0f0c62 0x13940618cd71765))) (q (q (w 0x7de73b87948187 0x133c62a85cb1451 0x1e7c70a879083f7 0x7f63d0800303e6) (w 0x8663f580871029 0x1e840fe81ad04c1 0x1e8412a81fd81de 0x87e6f9821d8f26)) (q (w 0x1e5c3cd84c70ee9 0x87c02b821d1bf6 0x2d1c2e58d5c843b 0x7cc421821c843f) (w 0x1e840fe863903ee 0x7ce0f988430f2e 0x41c3cc84e51789 0x1e840f98d9c83ef)))) (q (q (q (w 0x95c0fb879083fb 0x1e943d081f30eb6 0x7de0fe87a10216 0x1e8210ec1f30eb5) (w 0x7d431142238956 0x7cc08387990f42 0x8d6218800a83eb 0x8742478eb70f39)) (q (w 0x1e420fbc1f70f42 0x87412b81f71c3e 0xab43d081070f32 0x7843f441f78f2e) (w 0x2e6c31c826083c3 0x6b40f987630ee2 0x268c6bd42418f42 0x1934122cda30c0e))) (q (q (w 0x188c0ed85fd0b32 0x214c3d081ad03c6 0x22fc10c41db83e6 0x78e083879903ee) (w 0x377c3f582451735 0x18840ed82ad03c6 0x1e8c0fb82410f42 0x76c111824083b7)) (q (w 0x377c3b941db83ee 0x1e84001876d0ec2 0x2a1c2fe41e383e6 0x78e3d081ad03c6) (w 0x1e8400181451035 0x377c6bd8218828b 0x19ac0f18297028a 0x88e0d68d9e83c7)))))))) (q (q (q (q (q (q (q (w 0x874440825703c9 0x76c0f18223052e 0x76e0f981f70f42 0x76c0f1cb590f29) (w 0x7dc42987a10c42 0x8720edc79703e6 0x13143d141e58956 0x377c3d241f78f36)) (q (w 0x79433581f5028a 0x7d60ed87a103ee 0x1e641568e1f0f39 0x7d475b81e5020e) (w 0x1e840ed879b090e 0x81c457821883cb 0x35ec335814502e2 0x76c0fb81fd052e))) (q (q (w 0x121c31081e303ca 0x1e840f281db0f36 0x1d8c0dd875e828b 0x7cc0f281450956) (w 0x1e6442187970f42 0x36042854107820e 0x25b41bb41458a1e 0x13746c841bb8726)) (q (w 0xbb440c41db95fe 0x79622987ce83c7 0x12e6be80cd0095 0x37fc0c2ccc30309) (w 0x1cbc3fb41f3840e 0x7960f2880283eb 0x7de00485b50f91 0x1f4412853b13b9)))) (q (q (q (w 0x21e42ae89dc83fb 0x32fc22883111336 0x330c1a7857905fa 0x243b84219820e) (w 0xfec0ed421d8cee 0x4a407c41db8252 0x24dc0fa422380a6 0x91600f81068483)) (q (w 0x9c40242478f32 0x41c00787f9101e 0x92600f8798804f 0x9463de80150f91) (w 0x95640d80150ffd 0x95e41080151005 0x26fa12fc6750f45 0x6541b481670696))) (q (q (w 0x27c469981470636 0x15c2c286250b4e 0x41c323826684c3 0x1a674a806884cf) (w 0x41c2c28379005e 0x1614693832684df 0x72c40381d5020e 0x984133822f04de)) (q (w 0x72e3cc879f020e 0x19c6ff804b0481 0xa0c6894067840e 0x7342da82410aae) (w 0xde4262826100ce 0x1e7c0e58799020e 0x1a440740678f46 0x19c0138257002a))))) (q (q (q (q (w 0x1e641bc81070b0a 0x98426281c2804f 0x1e640838379002a 0x19c12a8257004e) (w 0x9e083825f020e 0x184c41a816718f5 0x32b2033c4dd0c1e 0x65a034c2a10b42)) (q (w 0x70e3288a491a82 0x11340f98cc303f9 0x41c2c280270386 0x70e01388b100ae) (w 0x72e3ed80150f9d 0x91a029c05303b5 0x5440741cd8386 0x19c69441d58ff6))) (q (q (w 0x145c1728a730f3a 0x1e942e287910f26 0x70c1bc8c170f3e 0x9c49381cd089e) (w 0x22243848d3a804f 0x395c4064067941e 0xe5c0d582a88387 0x37fc65582250412)) (q (w 0x4ac74a8579029a 0x33fa0e6c10712ca 0x76e04b82a90a9e 0x1e2404d82210292) (w 0x3d40e686b50416 0x15e402b819f0b22 0x41c4b2812b1d2a 0x15544ee41cd86a6)))) (q (q (q (w 0x564530807d032e 0x67c2c881cd1986 0x4ac111857900ae 0x8820e6c10712ca) (w 0x1ac53085f71a1a 0x7ce0838579113a 0x7cc3938d0d0551 0x5240d58caa83e7)) (q (w 0x7cc66180d88293 0x4ac0e68a7f0a12 0x3d44b28e950446 0x15c0cf85910292) (w 0x13b206cc1070af2 0x15541af41ab8cae 0x298403e871b032e 0x36447f828d053e))) (q (q (w 0x5241a98727069a 0x15e42c88057033e 0x32340ed41cd820e 0x73415482091bfe) (w 0x5241a9872701ea 0x15e42c88057033e 0x6ac34241cd820e 0x1c6c49685551296)) (q (w 0x7346a78303060e 0x25941a9834d0e4e 0x15e402b819f0292 0x1aa0d5c0d9020e) (w 0x73639382210bee 0x2274498810902d5 0xa7c53086fd1d16 0x5240e688ff051a)))))) (q (q (q (q (q (w 0xebc2bc805701ea 0x5ae083836914fe 0x15440988083032d 0x127437f85fb0d82) (w 0x37fc47682811d1a 0x16f410482731a1a 0x25940b580970552 0x67c0e680d9064e)) (q (w 0x15c07a81490b22 0xda453f83af0af2 0xe0a098c1070356 0x2274498892b1cc2) (w 0x353c18386d30dfa 0x6ac1b48131137a 0x67c0e6832712ca 0x15c07a81490b22))) (q (q (w 0x3292098c1070af2 0x16f4276839f15f6 0x1f434386850e36 0xa5c14786510dae) (w 0xc9c06c81cd0262 0x15c07a8591033e 0x92408385790292 0xfb206cc027020e)) (q (w 0x2fa409381f5098e 0x8641ff87410386 0x15c65f84e50746 0x254c1d783511086) (w 0xd3c2bc8a7f08aa 0x3b2c0fa40f5820e 0x7bc08841278386 0x32ac6618afb0d82)))) (q (q (q (w 0x32946958ae30e62 0xebc0838843024e 0x131c3fb41118292 0x249c3cd83ed1b4a) (w 0xc9c27781110aae 0x38544b281490a12 0x254c1d783511086 0xd3c2bc8a7f08aa)) (q (w 0x9c06c810701ea 0x2ab455886e4804f 0x1d6a06ccab51426 0x6bc4394027804e) (w 0x49406c40f5905e 0x446253800a81b3 0x114417e832102ed 0x41c2bc8cbf069e))) (q (q (w 0xfdc68e8380824f 0x52605184c08263 0x41c5248d410031 0x87c1e640198ca2) (w 0x2e542c384050bba 0x1ea46528ec082d7 0x1bfc1a7884315f6 0xa8c22541778db2)) (q (w 0xfdc0988381070a 0x161436b86bf02ee 0xc220bbc34f020e 0x8820d5c1ed0aba) (w 0x1fea0d7c209051a 0x7d43f741c383ca 0x540fb880e839b 0x1e4a0edc2570386))))) (q (q (q (q (w 0x19f40f2c7910002 0x21e455683f483df 0x99408341f39a9e 0x59c5e8879c83ef) (w 0x9c3ca42098ac2 0x37606e81e28433 0x8843ea82851b95 0x21cc408814d0096)) (q (w 0x113c3f28255150e 0x27c20f1c107040e 0x37fc025421f828e 0xaa4658404b840e) (w 0x137459d8209184e 0x2a4c52081a70196 0x15220d3cc79040e 0x37fc0d78b3b019a))) (q (q (w 0x10fa104c883040e 0xaa40658c2713e6 0x82410f87f1039e 0x190454388730442) (w 0x69c1038c7906ca 0x1f4c0048806834f 0x69c4398a87043e 0x12c10c802703c6)) (q (w 0x792025c0f5048a 0x20d3c107002a 0x1e4c0838015004e 0x19fc28741cf8f22) (w 0x63c2918c9b0bf6 0x82c3c4809b18b6 0x3cc07c8029036a 0x12c0e7812b0a72)))) (q (q (q (w 0x1e0c39e8c288137 0x63c266879a831f 0x8640e7809b0aae 0x1f6a04dc04b0f3e) (w 0x113c12880150002 0xbfc1354001820e 0x191c04d8001031f 0x1e8c0258107004e)) (q (w 0x63d1810701ba 0x34406682791251 0x2cec08f81af01ea 0x1d401880668097) (w 0x5540258207105e 0x15cc2908ae710e6 0x19e083820702ea 0x41c124843b0f3a))) (q (q (w 0x40d38795010e 0xcac214409b804e 0xf945508dcb0f0a 0x1d401882850cb2) (w 0x12c3bf82210ef6 0x336000820702ea 0x10a2068c2bb1ba5 0x1d401886591542)) (q (w 0x14840338ae70656 0x26c06681f701a2 0x5d402580270f2a 0x2352033c001040e) (w 0x3d401880970a9a 0x5d40258067105e 0x41c1248001040e 0x41c6fe8799039e))))))) (q (q (q (q (q (q (w 0x1f7c42187dc8063 0x19e323818e8097 0x1f82018c1070062 0x7d203ac7cb0e5a) (w 0x186c0e1884301a6 0x41c2c881ee812f 0x26c0ed81ca8137 0x19c0838097089e)) (q (w 0x9c08380010062 0x543f540018f46 0x3c3fc40318fbe 0x26e043879c80cf) (w 0x3363e580250f71 0x1eea068c0250f21 0x1f3206ec7bd006a 0x37401287cf006a))) (q (q (w 0x94263877881bb 0x55601a879881eb 0x1e4a0bac00f0f49 0x9c3c88025804a) (w 0x242a0c7c001124e 0x6164398185030e 0x5640c78d1b058a 0x6120c3c0010ca2)) (q (w 0x6160ac8d1b18f2 0x1e24305869f02f1 0x53c2c080191102 0x21c3cd8da90f3a) (w 0x5e60838cc31162 0x236c11888891399 0x32e40fe807d1976 0x19440a7801900d2)))) (q (q (q (w 0x1e5c0ac81908033 0x5e43cd88b10032 0x6140c38001004e 0x6601387950002) (w 0x922034c15910dd 0x1e4a03ec1070032 0x210c03381a301ea 0x220474282a1020e)) (q (w 0x19c04d814f0572 0x1f43ca81071086 0x26e01380010032 0x21c14b802d100d) (w 0x26c03e80010572 0x1d1207ac793005b 0xb946d3879b1b52 0xa840d1877501ea))) (q (q (w 0x53c7428881050a 0x26c03e80190002 0x6043879d005a 0xb6083800f0815) (w 0xb401380010f29 0x63ad801900fa 0x26ea00cc1df0bad 0x4fc02140278dd2)) (q (w 0x33846fc8c46805b 0x101427d802680fb 0x17e02f8000804f 0x3a9a013c027047d) (w 0x1e8a04dc477085a 0x191c13140f59bfa 0xf746264179820e 0xd94520833b072a))))) (q (q (q (q (w 0x11dc240802e830b 0x546268988830f 0x38c2168b55020e 0x1d120c7c6450002) (w 0x63c0bc41919316 0x68e1ee848a831f 0x2b041b38bad095a 0x41c00a800500ba)) (q (w 0x69e00080e30c8a 0x35520d7c29303e5 0x20604087971096 0x18c08081190a1d) (w 0x140c2588c9f0016 0x5458b8b5509ba 0x41c00080e30c8a 0x6d60bc818f034e))) (q (q (w 0x162c0d783290f39 0x284c5b2898b05a2 0x20412787970e8a 0x20b400581010232) (w 0x6d420e8433086a 0x5e400080e3034e 0x2eb40d14081831e 0x2c23384ad00ba)) (q (w 0x405480b307ae 0x1e5a054c107002a 0x191404080a900e2 0x63c0bc800101c6) (w 0x41c0c7802f0f26 0x40c382450f36 0x1e8a038c79b020e 0x1c42b284cd052e)))) (q (q (q (w 0x2061228071099a 0x2043ba85750f45 0xa5426281b08153 0x20403880a90eea) (w 0xdc24940718f26 0x4083803900ba 0x12b4320879e806f 0xd9c233839b07ba)) (q (w 0x41c2bd8571002a 0xe601b800101c2 0x19041b880a30959 0x5401c89af0e46) (w 0xe600080e1020e 0x1761cc833d0f39 0x15ec0008063093d 0x18c2544081820e))) (q (q (w 0x2a65a784a880c7 0x12b2059cd03020d 0xd94562839b07ba 0x401c80810166) (w 0xe62b88107002a 0xde2b88037110d 0xdc05481611401 0x41c2b88015033a)) (q (w 0xe400080e30c8a 0x117400080e30c8a 0xde0bc8071020e 0x401b84810f29) (w 0xde08380710b0a 0x1e5c68d85e5087d 0x1e4400080ef02e2 0x5f42278001015a)))))) (q (q (q (q (q (w 0x237c1a440398f3e 0x12b45d683e9080e 0x14070863515a6 0x1c61b286410902) (w 0x1e742b5814f0225 0xcf4065856102ce 0x58c1cc84ad0636 0x6141b286410b1e)) (q (w 0x1c40318b970016 0x408380150902 0x1dd201cc0390f22 0xdc01c81731136) (w 0x38f43d186510002 0x92401b80010072 0xda01cc107089e 0xe4000808184a6))) (q (q (w 0x2ce0838d030073 0x1c4005806300b9 0x540598b9706ca 0x16042b880010902) (w 0x2a202ec1070072 0x13dc38e8e990e3e 0x120409f8093082e 0x401c857100ba)) (q (w 0xe601b8107002a 0x181c30680a71361 0x2e4451868f0016 0x37c470680cb062e) (w 0x134c71e8107002a 0xdc25e8001085a 0x41a02ec79f0072 0x172017c039005e)))) (q (q (q (w 0x38f43cd802f08ee 0x17601b80010f46 0x11418d8d9915f5 0x18ac080855f123a) (w 0x37c45438e0d0196 0x1e543cf80b71986 0x45e381350eea 0x31e41e08039006e)) (q (w 0x114016879a808b 0xb602e80370002 0x1e6c022c17310ad 0x17401b8001005e) (w 0x17423b802c80bb 0x41c22782490002 0x313404d402d8f22 0x2e4706405d96aa))) (q (q (w 0x423b80df0016 0x41c00a805c80c7 0x11dc016842d0c82 0x10b45a480630002) (w 0x141c0008477005a 0x1e6c4c78af880bb 0x423b802d085a 0xbe017805d80ba)) (q (w 0x1c4c71e870f100d 0xdc17f800100ea 0xbc02e802d0072 0x17401781cd0f46) (w 0xda016c03705fe 0xbc016879b008a 0x404087910002 0x161401c8794805b))))) (q (q (q (q (w 0x1e62016c107005a 0xb4083802f9d96 0xe65bf8792806f 0xd52022c02d0f31) (w 0x17663c84e51886 0x4031c0ad0f29 0x1aaa040c79d00eb 0x1e943ca879f0c76)) (q (w 0x20654380808127 0x81c6c280d706a9 0x17602e882f0782 0x4bc55a84e719a5) (w 0x72435e819700aa 0x23540a686a70d32 0x1740b4852d185e 0x81c517800101de))) (q (q (w 0xbfc0228081170a 0x1e54056879c80ab 0x1c2c43a835480bb 0x194463c8cc30da6) (w 0x20454383c1024e 0x199c57c4081808a 0x4244813f0f4a 0x5e404080550f36)) (q (w 0x11202ac791006e 0x64202ac05510c2 0x2063cd8037052e 0xd3c0d5813100d1) (w 0x1162034c045052e 0x5ec1f183e71d7e 0x2e546358d0f0812 0xb43d2879f0b8a)))) (q (q (q (w 0x1a400080ad0266 0xdc458852900ea 0x4e404080550f36 0x131c3ba8037052e) (w 0x17c02a402d8eea 0x782016c02d00bf 0x3bc14a806f1102 0x11401680d30002)) (q (w 0x94c2fe4069820e 0x401b82a31102 0x114016884300aa 0x1632034c79b00d2) (w 0xa540928ab509ce 0x1143cd802d109e 0x5b42ad407580d2 0x2c7c3ea834f02ee))) (q (q (w 0x330c0ac806901de 0x226c2f784e90b3a 0x39c43e98e85028e 0x43c04680010f36) (w 0x11406987d9005a 0x152034c075020e 0x156000806904a6 0xb401b8bc70f49)) (q (w 0xb44758744806f 0x402a803703ae 0x32fc4cd402d80be 0xb43cb40378a7a) (w 0x172016c0451086 0x42c080558b0a 0x210c3cb802d020e 0x13745294001808a))))))))) (q (q (q (q (q (q (q (q (w 0xb540b886a0805b 0x17e3bc8787008b 0x284c06c82890531 0x17428983f7049e) (w 0x134c23b805f024a 0x1e943d18c13078e 0x14a40a48793002a 0x43d184bd19f2)) (q (w 0x203c022880880bb 0x52402e87d10f7e 0x5425e84c508ee 0x1760008cf90f46) (w 0x19045a4836b10d5 0x46a1805c80bf 0x1a600086ae80bb 0x17602e80758f42))) (q (q (w 0x1ac40f888650d39 0x83404c80db0d66 0x16fc457823d06a6 0x2adc2de8171193a) (w 0xba040c2d50b0a 0x85202ec07500ba 0x474062408d8002 0x1743ad409985aa)) (q (w 0x2a61178aea814f 0x51c4fe8e950f0d 0x26c4302860f0a8e 0x169c51982b709a6) (w 0x5c13440b38002 0x174053864705fe 0x10243a340b78002 0x6942e78e390bd2)))) (q (q (q (w 0x304c029854702b6 0x26c430286070c1e 0x10b46eb82b71512 0x1e4a029c0010b4e) (w 0x9840598053016e 0x6f42c280a700ba 0x1c544d840538f46 0x51c05487d1056e)) (q (w 0x2a600085a713fa 0x1f42059c00101cd 0x2a43df80b31c72 0x17426282611012) (w 0x1e8c0de80a700a6 0xbe3d0802f0002 0x1e8c01784750109 0x6dc1f48c1280a7))) (q (q (w 0x169c2c98cf703f6 0x21b43dc40858c66 0xac454440a98fc2 0x13c42f640b38002) (w 0x2bf4288874707e2 0x96c3e140b79c2a 0x1efa05bc4e5016e 0x2cc05b88091c2a)) (q (w 0x36cc3c980a10152 0x21c2c984d31282 0x426280030b4e 0x14c3cc80a700ba) (w 0x206a02ec7a3005e 0x2143f589411cea 0x1740008003010e 0xbc3cc87a3014e))))) (q (q (q (q (w 0x467d402f80a6 0x317c058800a80a7 0x2d9426e82851aaa 0x11dc05d88251152) (w 0x17600086511556 0x22542f1809b1cc9 0x16746aa834718be 0x2d9402e84dd0b76)) (q (w 0x2aac41289dd123a 0x2b405d86510c5a 0xbc21684770686 0x1e4c3cc82d50002) (w 0x202426389e280bb 0x209445484dd14a6 0xcfa042c2d50cd6 0x2d24005809f00be))) (q (q (w 0xd0c34d8477085a 0x2143d0409f8002 0x1e640178477013e 0xba02ec79300ba) (w 0xb6c75e408596fe 0xbc04280c91ade 0x51c2a940858002 0x5a44578193040a)) (q (w 0xa141458065130a 0x277464588a9166e 0x27e00082d50ca2 0xeac1e3852900aa) (w 0xbc05d84c3096e 0x1e84042879b0002 0x14c3ad805d0f26 0x1b54152813080ab)))) (q (q (q (w 0xb4c2e187330e72 0x270c27184df14a2 0x16140b885c1069e 0x35a449085e680bb) (w 0x17141ed8ab90c9e 0x343c72583cd0c76 0x2162c3878f172a 0x1743cf87a50002)) (q (w 0x92422780ad045e 0x390c4a240a1805e 0x1ccc36a81310cda 0x288c2ae85ef0b86) (w 0x270c27184df14a2 0x16140b885c1069e 0x2143ea40a78002 0x8bc05087db014e))) (q (q (w 0x92422780ad19f2 0x1540318001005e 0x4f422f87a4810b 0x28620284890e52) (w 0x2843d2816b0f3d 0x130c1d5844f015a 0x79c3ea40a1896e 0x2843ed84fb02d6)) (q (w 0xeac22780ad19f2 0x42c284b70986 0x924042879b00c6 0x5ac40b405580aa) (w 0x1d6c02a87a080c7 0x35406180e880ab 0x2864f28b82810b 0x29e3d280270f3d)))))) (q (q (q (q (q (w 0x93c3568ce114cd 0x26bc01887e5193a 0x2b65418b2f12ca 0x93c356853f152d) (w 0x259401840b18ca2 0x2b42a58b2f0162 0x8da018c02f010e 0x31cc18283071206)) (q (w 0x1e1a056c05702e2 0x2b440480b1898e 0x2b608e812b0f2a 0xc1c4c281691259) (w 0x33c44468b370516 0x92432882d51152 0x152c3ca858500ae 0xc40178087015a))) (q (q (w 0x1df426387e08063 0xc60188054815b 0x203c31d85c50a3d 0x20dc05380010b0e) (w 0x20e409588d30b0e 0x15401881bd1c2a 0x67c0d48a628063 0x16140b889fd18e6)) (q (w 0x4a43cf80a780ae 0xcc205bc1bd12ca 0x444868c330d8e 0x31cc0538083198a) (w 0x15c2c2817113fa 0x2c4008c0010ca2 0x6f44b280b70f36 0x924294843b005e)))) (q (q (q (w 0x1ffc02188088107 0x1e6402181d48163 0x47c08d80b1014e 0x6f44b281190106) (w 0x29e4b281bc8107 0x1e643ba80a31109 0x1e64021879a8163 0x29c08c80b1023e)) (q (w 0x444b240838106 0xc404180548023 0xc460b81bc8063 0x350a018c7a100aa) (w 0x20e3ad80558002 0x2c601880a78f22 0x6f2018c0310f21 0x2c401880010206))) (q (q (w 0x2c60008e388063 0x3adc3d240b78f26 0x1e6407e80308173 0x4357875a8187) (w 0x21c26380a8818b 0xc4062800311a6 0x35465440a98186 0xf540f880648193)) (q (w 0x33c418788250a6a 0x3243c389e3023a 0x30c33580c50152 0xb5401786510006) (w 0x2e4018402f8062 0x2a61a7883280cb 0x2a2017c02f00c9 0x10ec429857d18ca))))) (q (q (q (q (w 0x123c001876d0c8e 0xbe0618031005e 0xbc0438e150f29 0xc4001879f0186) (w 0x36cc3b0402f8f22 0x19600080310d5e 0x19470a8db30fa9 0xc40018087049a)) (q (w 0x1e4401780c30002 0xbe00080311282 0x2472018c0011281 0xb44124065903a) (w 0x1c4005402d85aa 0x16542928b971062 0xb43f9400b8002 0x922038c7f90f76))) (q (q (w 0x2b42043c59500ca 0x1fc3a940a98af6 0x2a412a87871d56 0x51c0af822b112e) (w 0x4c3c88001010e 0xbc294806f00e2 0x1e84283800b0902 0x1f7404087f28027)) (q (w 0x32ec35940718ff2 0x194455b839d187a 0x1fe3d1824914da 0x2474751829b0769) (w 0x1fc12a87e51152 0x1c601787a300e2 0x33c42dd8ae10711 0x1fe000802f0ca2)))) (q (q (q (w 0xeac11384010cd9 0x34cc25785450b3a 0x161c03f87f91082 0x1c429286410146) (w 0x401787a30c5a 0x194414d818c80e3 0x9443dc88a91d46 0xbc29480710f76)) (q (w 0x1e8c00987a10f46 0x1204022879e8027 0x1e44283800b0492 0x36c35b870680e3) (w 0x153c107806b06b2 0x3274457823d0b7a 0xb540b88ab70102 0x371c4d7879f00d7))) (q (q (w 0x1c43c88249005e 0x1e82009c0130f42 0x4c0178071801e 0x1f32009c75b0f32) (w 0x1dca032c02f00ca 0x21e00081cb19f2 0x28e4530812315f5 0x51c0c98c1f1842)) (q (w 0x5c448e80650366 0x2c3ea86710af6 0x3c283852919f2 0x4328802f0b2a) (w 0x3c04387a30eb6 0x4690400b805e 0x1d8415b8dca80cb 0x2e000800b00ca))))))) (q (q (q (q (q (q (w 0x2a6751850d0319 0x194429487cd0f96 0x1d8a05cc02f0f46 0x2e467c87650152) (w 0xbc29487a30ca2 0xcc73540a98002 0x51c3b68ea30b0a 0x1d8c3b083150dea)) (q (w 0x2c05480650eca 0x21fc017800f010e 0x33e43e7400b8002 0x4c00580010ece) (w 0x1dbc67c87d68017 0x2e00080130016 0x322c009ca551bd1 0x15ec009403385aa))) (q (q (w 0x1e8c16a85950066 0x161c019401396fe 0x12c45f85851bd2 0xbc5bf87a30026) (w 0x102c0178e51089e 0x1e84005802f001e 0xbc67c85b28027 0x210c3b240338002)) (q (w 0x4c0058033005e 0x4e01787968017 0x210c007886d0ff1 0xcc5f987c88067) (w 0x2a046304033801e 0x1b441398e6702e2 0xb54456830b0d72 0x92c12487370256)))) (q (q (q (w 0xcc0958a8314de 0xce3c8800b005e 0x22245508a0501e1 0x19c4286891d1ce6) (w 0x14a441f87a30ca2 0x12e000800b0026 0x10ba019c0330f25 0x1192043c5131502)) (q (w 0x1d1426e84151c1e 0xb343438a310486 0xadc08c81290632 0x197c32786110c0e) (w 0x193c04380010cf6 0x375c6e5867b0936 0x12c2d38033056e 0x2c00980ef0a0e))) (q (q (w 0x5d2005c001005e 0x1e440058033805e 0x22a414d86028017 0x1e82043c12b0097) (w 0x4445400b8016 0x2e600088aa8153 0x1d6c00086af0015 0x1e6443684f28187)) (q (w 0x1f343fb812d092a 0x41bc81ad005e 0x210c0cc8798818b 0x3a3c72940c5818a) (w 0x2c01780c50f8e 0xb542ea40c58186 0xbdc00287f906ea 0xef46ba87ed068a))))) (q (q (q (q (w 0x385430486150752 0x257c2a187cd02e2 0x2cc21c82b70582 0x21343ee87f71832) (w 0xc28385290882 0x401785930c8e 0x1fac581877c800b 0x30640e382850582)) (q (w 0x210c3cc802f0fd2 0x4ac00289650002 0x160008db30f26 0xb0415b896b12c9) (w 0x143dc87c71832 0x2c061802f018a 0x21c3d240058002 0x21c74d8798810f))) (q (q (w 0x1e4c6f780010c5a 0x143c88379035a 0x36ca002c0c30016 0x2c3c980878002) (w 0x16061800500ee 0x6942e482dd0891 0x1e3c01787a30166 0x4116400b8002)) (q (w 0x2fe00080be80ef 0x85a055c0010155 0x415340c38002 0x35e000862e818b) (w 0x84a06cc0010c59 0x411340db8002 0x386000815681bf 0x8a2071c00102bd)))) (q (q (q (w 0x432440e78002 0x3c6000864a81d3 0x1a6a07ec0010cc1 0x436d41038002) (w 0x44e0008210820f 0xcb208dc0010ad9 0x4739411f8002 0x496000827c8247)) (q (w 0x292060c0010181 0x41c440a58002 0x4a6000878e824f 0x2ea05ac0010169) (w 0x413f40bb8002 0x4be00082ae825b 0x33e2098c00102a5 0x400b41358002))) (q (q (w 0x4e6000821a802f 0x71a036c00100d9 0x11440540018002 0x2ac09281a4827f) (w 0x1ddc05981df0186 0x120409f8cfd008e 0x2043f0404780d2 0x1143d040ab9016)) (q (w 0x11c055847d0187 0x4c421879900d2 0x4d43c987a3000a 0x11e40408762808f) (w 0x2fdc3b0876f008a 0x11c3b48437043a 0x4c4218005005e 0x4124881e808f)))))) (q (q (q (q (q (w 0x6421879900d2 0x1da421b88450ee5 0x1e8c002802f0002 0x1e6a000c0470026) (w 0x11400f4047800a 0x1a43d0806508fa 0x16605a8058803f 0x16f44578b370bb5)) (q (w 0x194416a8ab70b7e 0x3c42184f31a0e 0xbc09a807502e2 0x4c0008047003e) (w 0x2c3cf40018eb6 0x4a46ec81268017 0x2c40b401f805e 0x1e640598bf7003e))) (q (q (w 0x2e3d188430b4e 0x2774145829b0a75 0x1e7a00fc8a9104a 0x2e3411e40818966) (w 0x5a409b80b5032e 0x22a400f89e303da 0x2ae16a866b135e 0x31b400f81c502fd)) (q (w 0x19044ee85bb0ace 0x20405585250b0e 0x11c005847d05aa 0x210c12480130002) (w 0x1e6409a87930026 0x20603a80131086 0x5fa055cae1024d 0x2ce2b38c6d1246)))) (q (q (q (w 0x17240d2808d19d1 0x190409d812d0166 0xeb446389dc8167 0x34cc09383450b76) (w 0x2a4286859d01c6 0x2cc3ac8a45123a 0x12cc051807f0ec2 0x210c3b987670ca2)) (q (w 0x14940948587004e 0x14a400580810eda 0x4009802f01b2 0x2643c54001808e) (w 0xbfc5fb82688017 0x9e000804701de 0x1fe2fc8c3111d9 0x3bc5274081915e))) (q (q (w 0x1fb204cc00105fe 0x2a616a84410192 0x1e62059c0990f41 0xc49782d50192) (w 0x26401780a90166 0x1e92054c001004e 0x16543d0849115b6 0x385403140b381b2)) (q (w 0x18e40087e7103e 0x18c001890f0f31 0x9c04c80a90166 0x1e4a013c0470002) (w 0x1e8a031c7a30012 0x2fdc07782690012 0x16745058e988133 0x158a054c417123a))))) (q (q (q (q (w 0x1e4a059c4430a1a 0x12cc017800f0152 0x11c04c82490b2a 0x3e000844f004e) (w 0x2660138063008d 0xbc29480110fb9 0x8dc2de807e8023 0x5c432889dd104a)) (q (w 0xb6c059891c80ff 0x14a4008807f05b2 0x3c2278027000a 0x4604c86510002) (w 0xa02013c02f0155 0xeac1d684af0306 0x172456a81a5011a 0x35e2013c0270b76))) (q (q (w 0x26bc3f28057111a 0x236007879480ff 0x113c00280d9004d 0x190405181290a4a) (w 0x1fc0468057111a 0x3c04c80110026 0x924007845d0002 0x11c5fb87a1089e)) (q (w 0x401782428003 0x4145c940018f22 0x83414582770d76 0x7d2002c8790746) (w 0x19c3fa400f9266 0x9e0e587d68023 0xbe3ad80550001 0x7a023c001002e)))) (q (q (q (w 0x42460688470602 0x1b4c36280e10dae 0x1944294867114de 0xbc12786ad165e) (w 0x340c000806d0026 0x11c0198001014a 0x4e00080310f42 0x4c3c980b10001)) (q (w 0x4e06187908003 0x1e4c3c8802d0f41 0x1b9c08b402f8f3e 0x7407d812f021a) (w 0xdac5aa8b671516 0xbc3208b4900be 0x134c25f88850f46 0x40c05d842d01ae))) (q (q (w 0x4c3c9401d88ee 0x25bc027401388ee 0x5743cf864106d6 0x1e42009c0131826) (w 0x1e4c000879d0472 0x12942a5809b0196 0x4c3d182ab005e 0x35c05d8477003a)) (q (w 0x1e6c3cc875b085a 0x762c780bc8027 0x47a009c0130f2d 0x1e6c009802f8002) (w 0xce08f80828027 0x4e3cd80130002 0x11e3ca800112d1 0x1ac3a2879f003a)))))))) (q (q (q (q (q (q (w 0x1d6c3c882d516ca 0x421540138026 0x20a424b40138026 0x4c3cd401d997a) (w 0x4c017879a8027 0x1e72009c7930f42 0xcc009402f8002 0x4e3cc879b0002)) (q (w 0x4e009811f00a5 0x4a019c11f0eb5 0x1e42009c79b0002 0x34e4062404f8162) (w 0x23cc4fd852b0dd6 0x209424b85a5093a 0x2bbc336850d0246 0x17e41486511152))) (q (q (w 0x4c00080690065 0xce03487628027 0x5c423480cb0479 0x4e009879a80cf) (w 0x1c5c0a240398072 0x3abc7628ccb006e 0x209456a82d10b7a 0x194427285730a42)) (q (w 0x4c5c787a2806f 0x4c421879700d7 0x134456c891a80ff 0x1f0401b8a09097e) (w 0x45bf865109ca 0x128c5978338806f 0x23627286511d8a 0x23403680370401)))) (q (q (q (w 0x1e8400984e516fe 0xe601c807e806f 0x1d8401c80550f6d 0x4a01bc07f006e) (w 0x1e4c0958039811a 0x394a01bc07f006e 0x113c5bf803900da 0x1fc01b8d070026)) (q (w 0x7a201bc013089e 0x4c034876d117e 0x4c5f980370006 0x21402980378f26) (w 0xdc027806b0026 0x210c07a87f48073 0x13a01cc0390026 0x4c01c8053010a))) (q (q (w 0x4e01b8087006e 0x1e6a00dc01b02c9 0x10944e840138026 0x44c0a88a8f0bf6) (w 0x15c1ad40378d4a 0x109c60d80f708ae 0x20201cca5d019e 0xf54009850703a2)) (q (w 0x13e3288cf1152e 0x1143cf807b1851 0x1e8c3ad801308fa 0x1543c8406b8f32) (w 0x1ae03580a680f7 0x22bc00680291945 0x7b40b481970326 0xb54016801f0472))))) (q (q (q (q (w 0x1ec017858100d6 0x1d6c3cc801308fa 0x19e42028d6a801b 0x41c0fc81071852) (w 0xa603a875a803f 0x2a92006c065001a 0xb6000842d0236 0x2b32006c00d0eb5)) (q (w 0xd42c783650992 0x4009841708f2 0x11e402287a30f3e 0x2c3f440458026) (w 0x2e00984c7098a 0xe1c46e88f307fd 0x1e5402b8a2d0646 0x1140058797074e))) (q (q (w 0x3400985070b02 0x20a4476400b805e 0x20941ea80130a0e 0x11616a802f13ba) (w 0x17ec23382331355 0x1401d849d0196 0x2541ce80e5015a 0xf5426e85070a42)) (q (w 0x194459b89dd104a 0xd4238802f05aa 0x4c00680450f2e 0x278c0658ccc800b) (w 0x131c00288a90472 0x209426e80450f2e 0x19ac16a802f0026 0x338c1458984800b)))) (q (q (q (w 0x13c59b84970742 0x4c28389dd1052 0xee32882d5005e 0xd426380a10159) (w 0x15cc2bf803b0f2e 0xb54005866b000a 0x3401780130a0e 0x1400b8790800b)) (q (w 0x3ac009400b801a 0x32f403e8dec8077 0x141c3dc88f5003a 0x20a43288a090026) (w 0x1f443c40458002 0x741918cbd05ae 0x282400985070f2a 0x1b435688290ca2))) (q (q (w 0xac084401d808a 0x264c30a81108057 0x163c5a783650372 0xac3cf404588f2) (w 0x93c53786d7008a 0xec3c8806d0d5a 0xae3288a090026 0x1eec26389df1151)) (q (w 0x292a022c66b0026 0x74006804500da 0x14017800d0056 0x4c03180058016) (w 0x1b8c063879e8017 0x291422184210636 0x141c02f850d087e 0x1944009841708f2)))))) (q (q (q (w 0x34005803b13de 0x2592005c02f000a 0x763cb80430232 0x3400580130f2a) (w 0xbc2c0800b008e 0xae1bc80dc8017 0x4c015801d0199 0x760058005001a)) (q (w 0x1e4a015c9350199 0xde4068403b800a 0x7401d802b0026 0x2c002802f0026) (w 0x38743d040058f32 0x274525400b81d2 0x34266800b01de 0x1e4c00980050f46))) (q (w 0x2600987a30012 0x1da005c46d1851 0x28dc1ca80230042 0x11e425c84170992) (w 0x2c4ca8061003e 0x11e471d84cd0286 0x1f1406d87a301d2 0x5c0e91c3a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,2040039),(2,8523817046),(4,968343747195224119),(5,557138004857681302353647435830),(6,8523530264),(7,37388837566760983817196220924285083686),(8,136353669955668),(9,1835135),(10,17114521721),(11,100613635973145),(12,1144045712428351665),(13,564557483774078436191281299604),(18,123707339636800),(19,1116998269160570944),(20,983064),(22,609133602681357538043387887768),(23,100),(24,2039991),(25,136902620020760),(26,123709488275657),(27,303093244386799333505872476227303586512817341029564422),(28,12027736551051522940947),(30,37782769222621490269577233),(36,42208100607864899061415723891162710217),(37,4686035980413466574873),(41,1581080),(42,1499289),(44,65287897924442826694869137),(46,2555893131643738328004792655814711),(50,1253440),(51,609133602681357536387609903159),(52,2039961),(54,12281454625),(55,68725986828317),(56,17114792148),(59,1098981675118133396),(60,932347388990988431),(65,1499160),(67,2040001),(68,7637744768020833730696),(69,1148544913673625776),(71,123155503390753),(73,1017904783707390024),(75,9335016339795132284992),(78,85772108046369),(79,4320519714217441200067233586880567),(87,117659958190103),(88,1581239),(91,1499200),(92,136903425425432),(93,14295441557),(95,14295474325),(96,14295408774),(100,463918594536169497),(105,139102516093015),(107,2007253),(109,1499315),(111,1466533),(114,4612235524109293625421),(115,1548453),(120,12685000861),(122,8322490455),(126,972894631594852505),(133,2039910),(138,16711753792),(141,1026939476592099475),(143,125350835830809),(144,68723839049745),(151,1098981124422738068),(152,136904298913993),(154,1581209),(156,6383294111765681569937),(158,123705863905296),(165,56631627194406),(170,123709353959510),(183,1139547060267655288),(196,1148536116775297181),(205,3837386693622905561120),(221,574473699433001613256558190788),(233,9408884439712907468966),(235,1148541614333042833),(238,864788446778097807),(244,16710549528),(257,9408879932815282184399),(282,604183655912936424537983074436),(284,38388006918205595376345110),(292,8456708182),(294,136902620020800),(295,69823350824992),(298,1035897191648772182),(300,6715317452203050106905),(302,1121520016971981000),(310,1819549918512554033),(346,100065759912069),(357,77077581330136376671658009),(382,572025879065714767),(411,42208100607864294487784918638227226784),(427,311998673296354778566795796505),(455,1139537163924963430),(456,623993719446414914264226988207),(496,9408852906269715611783),(546,7951016556957226502676187510800430),(559,9408852906269581377696),(588,572017630178107414),(602,77072858387118536547295257),(632,12483698833),(634,1148548761964421310),(640,495453140528062486),(665,117661972529180),(692,60480052568119),(708,140204444393673),(719,4685941425715099918383),(727,7637659195779623010437),(748,8302016736649750511773),(799,1148541614333436064),(841,140203706269886),(850,222652312633348),(854,572025876515348512),(871,216057927548972),(873,217707194990636),(875,222105241501740),(876,224854020571180),(880,38083524748825525051768854),(913,125357748330601),(927,140202833862860),(928,224855966613529),(932,109961364504585),(982,40134322102294),(983,1071980420131061933),(984,70125556787483129102409863),(1052,47832447057945),(1053,140203706269907),(1057,712789),(1058,140204712927447),(1065,977347095474798616),(1069,977365238222061640),(1084,3320765255823988736044),(1090,14295875741),(1095,9298230997419579539653),(1106,65289410570967669760229521),(1122,562985690770677785),(1129,1035875747950419993),(1146,8412616117598292582454),(1154,9298230997419579539660),(1159,1035937871296913433),(1173,218254266122244),(1193,463918595274473497),(1198,105565935550637),(1202,4899209241),(1217,77077544414117043620905126),(1238,1148541614467752086),(1241,51682885181459),(1252,117659959222405),(1255,468430992873914404),(1270,1076430138117726263),(1280,126459139006569),(1284,563017030409134125),(1294,34088820334614),(1298,65289669037080275546341511),(1326,47830903496711),(1335,2147688453),(1338,14631444681),(1346,604183655912936430039030988932),(1352,1148555359436914878),(1355,572025878461554743),(1363,127557308375089),(1387,9408974512256620175567),(1404,15101239502),(1416,11953868503918762827785),(1429,1062977070509400240),(1431,68723839180832),(1443,140202833731774),(1452,1148554810553467081),(1454,900819984656367641),(1458,53330676531217),(1479,139104865656919),(1485,1139547611432919241),(1487,70126220906302428560302216),(1499,15302434965),(1502,38386715538020300621275180),(1517,69825095983126),(1536,544996034964398118),(1538,15101280465),(1547,47833655205913),(1553,47832447000584),(1559,47832447107091),(1562,423386197419933721),(1568,127007486189734),(1570,38386900045993434027507756),(1573,977398225181523992),(1577,1071984268623061157),(1594,4685972942113311342617),(1597,4827785482278566801817606686490711),(1602,140203236532443),(1603,391851654649405465),(1613,436884902143983641),(1632,544992186539368455),(1636,140202632208556),(1644,468430992672546863),(1647,906210194384828244073138995238),(1656,572024230267854903),(1666,1148544912062988454),(1672,9408695262138332397718),(1684,140204511649982),(1706,88520953921552),(1707,562985691710447648),(1709,131398552559671),(1742,16710631448),(1748,6509764625),(1770,100061396803607),(1783,436896996973273113),(1807,463926292795433015),(1813,1753173),(1828,110511187370000),(1833,117661972742198),(1859,12483518610),(1879,4686036001857030864941),(1889,140204712845525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751606 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2743d0803116b9 0xbfc00587a3099a 0x5ba005c01301de 0x240058793010e) (w 0x4c00287a3001a 0x143d040098f32 0x340258792800b 0x4642ec400b810e)) (q (w 0x97423d80090016 0x7600980050262 0x26002800b0011 0x74004809d0f25) (w 0x14043800d01de 0x1401887908013 0x1d6a002c7990012 0x1554643400980ca))) (q (q (w 0x126416a8c750472 0x375401787910017 0x143c980f5000a 0x1406a800a801b) (w 0x25c3d1400b805e 0x287200ec44f0a0e 0xbc2cf8879177a 0x39417e8eaf0f22)) (q (w 0xbc5ed86510a42 0x3d4002401f800a 0x2a5c275809e8043 0x1e44002802f0b02) (w 0x20c17f82690176 0x1442187970042 0x31144d980368047 0x160429080e505fa)))) (q (q (q (w 0x1b4c0028651005e 0x29bc495402b8dae 0x1c1c01580378072 0x1452e86d90da6) (w 0x1b4c38380368057 0xaa01bca5d0db2 0x2824036824f0d5a 0x34005802f0ca2)) (q (w 0x2e010802305fe 0x2c002801d0025 0x65458889ce803b 0x1b5c37f86a502a2) (w 0x2c00440218db2 0x12142c783368047 0x1d143ca841b0282 0x1e7c611805100ae))) (q (q (w 0x4c335844f0cfa 0x375400f87910002 0x140178581001a 0x740118797016e) (w 0x1e8400288430016 0x400d80768017 0x241432889ec801b 0x7a426184c50f46)) (q (w 0x4c00584170b32 0x387c3af401b8002 0x6c3ca80690eda 0x2c0018005005e) (w 0x1442180b88037 0x2a00dc01b0016 0x1e4200dc01b1b3a 0x241432885bb19e2))))) (q (q (q (q (w 0x166426184c50f46 0x4009800b082e 0x1e44001890e803b 0x6c0058005003a) (w 0x474553830c803b 0x15dc0b8800f05aa 0xe3c72984cd0a66 0x113c01787a31c56)) (q (w 0x7400d8003000a 0x2c0098599082e 0x223c00c8b2a801f 0x1241d281bb077e) (w 0x105c2cc800f0cd6 0x14227867d0922 0x74009800b0006 0x3243f2400f8002))) (q (q (w 0xb54002800b0006 0x14007801b182e 0x1f0c47a89528027 0x3c00987bb0f72) (w 0x2c0018005003a 0x454007c0010036 0xc46940138016 0x4c12680198f22)) (q (w 0x3c00d800b000a 0x14018800a800b 0x1466f8c00800b 0x1e64761881e8017) (w 0x2e3c0028249000a 0x14124400f8f46 0x1b3c00284448027 0x7600287a48037)))) (q (q (q (w 0x221200fc8430491 0x543cc40239882 0x59c1a58d048057 0xb2c26e8c3508b6) (w 0x289457c403981aa 0xca01dc4850a36 0x3c3d186331736 0x2e4008400f803a)) (q (w 0x6243f34011800a 0xb3c00d4043802a 0x4cc452401b85a6 0x8f45b280cb0e9a) (w 0x14840b8814b0036 0xe4200dc5810fbe 0xd843d8817f03b2 0x9542c78c41008b))) (q (q (w 0xf1c20185cb0036 0x123425f84d10756 0x19ac01388010fbe 0x140008043017e) (w 0x8f466c86e08037 0x402013c00502e2 0x355424680bf1c92 0x3940104043821e)) (q (w 0x8ec16982cf0be6 0xf402180cb047a 0x5c4617814b0f26 0x1e843ca85771982) (w 0x86008802f0036 0x2e7a021c03d0f25 0x100c3cf8e490b1e 0x123426884bf0756)))))) (q (q (q (q (q (w 0x10e2c080430f2a 0x29d41d5804503a5 0x12fc26885c50b1e 0x8402187e7102e) (w 0x44017866b0036 0x1dd200dc75b0002 0x6c3cd879300de 0x1e6c00e8011001e)) (q (w 0xca007c79100a6 0x3c323885316b2 0x15400e801101ae 0x7741f7400f8eb6) (w 0x3f42dc838b0bd2 0x172c56b883b12ba 0x105c09a81d7168e 0x12dc26183ab09f6))) (q (q (w 0x1e5402a84c50002 0x74007850710b6 0x47a007c0110eb6 0x9a00dc0011bde) (w 0x14042a7879d0296 0x863cf8171096a 0x47c06a85710b1e 0x280401040278002)) (q (w 0x35400d80270072 0x743c88001023e 0x1e8200dc79b001e 0x6c010c01d0b12) (w 0x326c0c580f88037 0x36c0b38d11059a 0x1ce2013c0cb0256 0x66c013800b0e82)))) (q (q (q (w 0x47c3ce85810256 0x8c3cf400b8002 0x1a9413681928047 0x1dc026814718a6) (w 0x59c0bd80f101f2 0x1e7c2e2858f0046 0x36a43a284190016 0x36c06b879d0b02)) (q (w 0x7405f812b14ba 0x4007811f019e 0x2e007812b01e6 0x8e00d8017001d) (w 0x8c037800b0ee9 0x6c05887930036 0x2e3ca80210f36 0x24a00dc8390f8d))) (q (q (w 0x143c8879d0ad2 0x16ec2e681810002 0xb3404584f50a4e 0xa74462830b03d6) (w 0x554069801b04b2 0x4263863f0232 0x7400785890f42 0x5043a2401b8016)) (q (w 0x2bc07b80510f26 0x6c01a863f0232 0x6e005801d001e 0x17a40df81c100ed) (w 0x332457c81ff0b96 0x36c06b84c30e7e 0x45db4021882e 0x84060805b0076))))) (q (q (q (q (w 0x3bc31f84c70286 0x2c00e801b001e 0x2c00d802505fe 0x260a005c7970f2a) (w 0xfc020812f0c2a 0x3b409c8165150a 0x35c08d80591392 0x1e2007c0010176)) (q (w 0x1024044809100e6 0x3fc00dc4f1110a 0x8605d80d7025e 0x2a4444283eb0b5d) (w 0x6c0d0866502ca 0x1c743401b8002 0x2574006816504f6 0x35c00d80df01ce))) (q (q (w 0x8407f80010176 0xf46aa8745001e 0x1743ad87750f3e 0xde4391801505fe) (w 0xac06987a300de 0x1e4400280010f36 0x20c014801d0016 0x2bc04787ac800f)) (q (w 0x47a006c01501de 0xc3c8800111a6 0x1e6c00580038f42 0x1c005801d001a) (w 0x1b44b2800a801b 0x1e82003c007001a 0x1c004400d8062 0x6e60b8790801f)))) (q (q (q (w 0x1e8200ac0150f32 0x5400140198032 0x74005800f0f36 0xe3cb8007016e) (w 0x2b5c15a80690b35 0x30411a83ab0406 0x21141f084c3096e 0x1e64625842d135a)) (q (w 0x1e00080d70026 0x4dc3ba81210279 0x12dc2448c0508be 0x1c06987a30eb6) (w 0x74008802906f2 0x65a003c0030016 0x1ebc0f584f10e92 0x31ec0b3817b034a))) (q (q (w 0xeac307866509ba 0x17146428d290d26 0x1a007cb4701b6 0x4a003c0090106) (w 0x18f401640098036 0x3bc3cc847109f2 0x1e5c004801906f2 0xc00e80070016)) (q (w 0x1e7c1ab879c8013 0x460008005002e 0x355c18681ed006d 0x3c00b82cd165e) (w 0x1c8c00980110a96 0x2c00380ef06f2 0xc004801d00da 0xe004800d0002))))))) (q (q (w 0xe00180b70011 0x1400f40078876 0x1c4002881f0006 0x47c3cd4005800e) (w 0x422780690eb6 0xb340334001800a 0x13e46ad86931076 0x18dc017810b0f22)) (q (w 0x74000847b0062 0x18e2b000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h20 h28 h44 h58 h59 h64 h79 h92 h110 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2751606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4130,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1228 120),Z2042,(R u121 Z2932 121)⟩,⟨Z353,(R u85 Z1493 85),Z2258,Z3231⟩,⟨Z613,Z1608,(R Z2430 u79 79),Z3644⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z1839 u44 44) u164 164),(R u20 Z2662 20),Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4167,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u121 Z2975 121)⟩,⟨(R u65 Z443 65),Z1518,(R u37 Z2291 37),Z3322⟩,⟨Z791,Z1725,(R u57 Z2490 57),Z3752⟩,⟨(R u85 Z1062 85),(R u37 Z1879 37),Z2771,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1370 92),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z505,Z1545,(R u110 Z2365 110),Z3475⟩,⟨Z823,Z1757,Z2589,Z3895⟩,⟨(R u85 Z1111 85),(R u101 Z1938 101),(R (R Z2829 u53 53) u56 56),Z4057⟩⟩,⟨⟨Z180,(R u92 (R Z1441 u84 84) 92),Z2205,(R u121 Z3138 121)⟩,⟨Z547,(R Z1576 u15 15),Z2385,Z3550⟩,⟨(R (R Z930 u81 81) u84 84),Z1797,Z2636,Z3925⟩,⟨(R u85 Z1166 85),(R u101 Z1988 101),(R u120 Z2901 120),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1242 57),(R u120 Z2047 120),(R u121 Z2936 121)⟩,⟨Z400,Z1503,Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2444,Z3661⟩,⟨(R u20 Z993 20),Z1845,Z2675,Z3958⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1325 92),(R u57 Z2083 57),(R u121 Z2979 121)⟩,⟨Z486,Z1524,(R u110 (R u101 Z2310 101) 110),Z3328⟩,⟨Z795,Z1729,Z2541,Z3774⟩,⟨(R u21 Z1077 21),(R u101 Z1895 101),(R u120 Z2791 120),Z4035⟩⟩,⟨⟨Z150,Z1384,(R u110 Z2156 110),(R u92 Z3094 92)⟩,⟨Z511,Z1551,(R u110 Z2369 110),Z3496⟩,⟨(R u20 Z894 20),(R Z1763 u97 97),Z2593,Z3906⟩,⟨(R u21 Z1131 21),(R u37 Z1959 37),(R u120 Z2839 120),Z4064⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R Z1445 u84 84) 92),Z2219,(R Z3155 u117 117)⟩,⟨(R Z559 u79 79),Z1580,Z2394,Z3599⟩,⟨(R u20 Z941 20),Z1801,Z2643,Z3931⟩,⟨Z1180,(R u101 Z1998 101),(R (R u120 Z2909 120) u128 128),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1256 u17 17),(R u120 Z2051 120),(R u121 Z2940 121)⟩,⟨Z404,Z1510,Z2266,(R Z3260 u128 128)⟩,⟨Z674,(R u92 Z1637 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),Z1855,Z2681,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),Z1353,(R u121 Z2100 121),Z2998⟩,⟨Z495,Z1533,(R u101 Z2317 101),Z3424⟩,⟨(R Z801 u15 15),(R Z1737 u33 33),(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨(R u21 Z1083 21),(R u37 Z1908 37),(R u120 Z2795 120),Z4042⟩⟩,⟨⟨(R u20 Z158 20),(R u92 Z1424 92),Z2183,(R u57 Z3106 57)⟩,⟨Z520,Z1557,(R u110 Z2373 110),Z3519⟩,⟨(R u20 Z899 20),Z1774,Z2607,Z3910⟩,⟨(R u21 Z1142 21),(R u37 Z1970 37),Z2849,Z4070⟩⟩,⟨⟨Z286,(R u21 Z1452 21),Z2250,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z570,Z1588,(R Z2408 u15 15),Z3608⟩,⟨(R u20 Z945 20),Z1811,Z2647,Z3938⟩,⟨(R u20 Z1193 20),Z2011,(R u57 Z2924 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1274 121),(R u120 Z2056 120),(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),Z1514,Z2271,Z3317⟩,⟨Z777,(R Z1656 u128 128),(R u110 Z2474 110),Z3696⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),Z1868,(R u120 Z2690 120),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2112 u97 97),(R u121 Z3029 121)⟩,⟨Z500,Z1541,(R u110 Z2358 110),Z3446⟩,⟨Z817,Z1752,Z2574,Z3825⟩,⟨(R u85 Z1106 85),(R u110 (R u101 Z1933 101) 110),(R Z2804 u117 117),Z4053⟩⟩,⟨⟨Z172,(R u92 Z1432 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z532,Z1566,(R u110 Z2379 110),Z3525⟩,⟨Z926,(R Z1787 u33 33),(R (R Z2616 u59 59) u179 179),Z3918⟩,⟨(R u85 Z1156 85),(R Z1983 u167 167),(R u120 Z2886 120),Z4077⟩⟩,⟨⟨Z336,(R u85 Z1475 85),Z2254,(R u110 Z3204 110)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1602 u79 79),Z2414,Z3632⟩,⟨(R Z962 u17 17),Z1818,Z2655,Z3945⟩,⟨(R u120 Z1218 120),Z2026,(R u57 Z2928 57),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4131,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1229 u84 84),(R u120 Z2043 120),(R u121 Z2933 121)⟩,⟨Z373,Z1496,Z2259,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z618,Z1609,(R Z2432 u79 79),Z3645⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z1842 u44 44) u164 164),(R u20 Z2663 20),Z3952⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2074 57),(R u121 Z2976 121)⟩,⟨(R u65 Z446 65),Z1519,(R (R Z2299 u46 46) u173 173),Z3323⟩,⟨Z792,Z1726,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3755⟩,⟨(R u85 Z1066 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2776 u53 53) u56 56),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1372 92),(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨Z506,Z1546,(R u110 Z2366 110),Z3488⟩,⟨(R Z824 u79 79),Z1758,Z2590,Z3896⟩,⟨Z1128,(R u110 (R u101 Z1939 101) 110),(R (R Z2830 u53 53) u56 56),Z4058⟩⟩,⟨⟨Z182,(R u92 (R Z1442 u84 84) 92),Z2214,(R u121 Z3143 121)⟩,⟨Z548,(R Z1577 u15 15),Z2387,Z3551⟩,⟨(R (R Z931 u81 81) u84 84),Z1798,Z2639,Z3928⟩,⟨(R u85 Z1167 85),(R u101 Z1995 101),(R (R u120 Z2906 120) u128 128),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4138,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u57 Z1245 57),Z2048,(R u121 Z2937 121)⟩,⟨Z401,Z1504,Z2263,Z3257⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3663⟩,⟨(R u20 Z995 20),Z1847,Z2676,Z3959⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1328 92),(R Z2086 u33 33),(R u121 Z2980 121)⟩,⟨Z488,Z1525,(R u110 (R u101 Z2311 101) 110),Z3373⟩,⟨Z796,Z1732,Z2547,Z3810⟩,⟨(R u21 Z1078 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2792 120),Z4038⟩⟩,⟨⟨(R u20 Z151 20),Z1393,(R u110 Z2161 110),(R u92 Z3098 92)⟩,⟨Z512,Z1552,(R u110 Z2370 110),Z3500⟩,⟨(R u20 Z896 20),Z1765,Z2594,Z3907⟩,⟨(R u21 Z1133 21),(R u37 Z1960 37),(R u120 Z2840 120),Z4067⟩⟩,⟨⟨(R Z271 u5 5),(R u92 (R Z1446 u84 84) 92),Z2220,Z3158⟩,⟨(R Z560 u79 79),Z1583,Z2399,Z3601⟩,⟨(R u20 Z942 20),Z1808,Z2644,Z3932⟩,⟨Z1182,(R u101 Z1999 101),(R (R u120 Z2910 120) u128 128),Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4146,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u121 Z1265 121),Z2052,(R u121 Z2941 121)⟩,⟨Z405,Z1511,Z2267,(R Z3261 u128 128)⟩,⟨(R (R (R Z693 u10 10) u46 46) u142 142),(R u92 Z1638 92),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3690⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z1865,(R u120 Z2684 120),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),Z1355,(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨Z496,Z1537,(R u101 Z2320 101),Z3425⟩,⟨Z814,Z1749,(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨(R u21 Z1085 21),(R u37 Z1909 37),Z2796,Z4047⟩⟩,⟨⟨Z159,(R u92 Z1426 92),Z2188,(R u57 Z3111 57)⟩,⟨Z521,Z1558,(R u110 Z2374 110),Z3521⟩,⟨Z901,Z1775,Z2610,Z3911⟩,⟨(R u21 Z1143 21),(R u37 Z1971 37),Z2850,Z4071⟩⟩,⟨⟨Z287,(R u21 Z1456 21),Z2251,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1592,Z2409,Z3610⟩,⟨(R u20 Z946 20),(R Z1813 u97 97),Z2649,Z3939⟩,⟨(R u20 Z1199 20),Z2016,(R u57 Z2925 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1277 121),(R u120 Z2057 120),(R u121 Z2945 121)⟩,⟨(R u1 Z421 1),Z1515,Z2275,Z3318⟩,⟨Z788,Z1712,(R u110 Z2476 110),Z3697⟩,⟨(R u21 Z1050 21),Z1869,(R Z2697 u84 84),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2117,(R u121 Z3036 121)⟩,⟨Z501,Z1542,(R u110 Z2359 110),Z3449⟩,⟨Z819,Z1753,Z2579,Z3854⟩,⟨(R u85 Z1107 85),(R u101 Z1934 101),Z2806,Z4054⟩⟩,⟨⟨Z174,(R u92 Z1433 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R Z534 u15 15),Z1571,(R u110 Z2380 110),Z3545⟩,⟨Z927,(R Z1788 u33 33),(R (R Z2618 u59 59) u179 179),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1157 85),(R u101 Z1985 101),(R u120 Z2888 120),Z4078⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u85 Z1487 85),Z2255,(R Z3206 u128 128)⟩,⟨(R u92 Z597 92),(R Z1604 u79 79),Z2416,Z3633⟩,⟨Z980,Z1822,(R u20 Z2656 20),Z3946⟩,⟨Z1222,Z2029,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,(R u120 Z2045 120),(R u121 Z2934 121)⟩,⟨(R Z378 u136 136),Z1500,Z2260,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z640 u5 5) u15 15),Z1614,(R Z2434 u79 79),Z3649⟩,⟨(R u20 Z990 20),(R (R Z1843 u44 44) u164 164),(R u20 Z2667 20),Z3953⟩⟩,⟨⟨Z87,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z2977 121)⟩,⟨(R u65 Z450 65),Z1520,(R u110 (R u101 Z2304 101) 110),Z3325⟩,⟨Z793,Z1727,(R u121 Z2516 121),Z3756⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1889 101),(R (R Z2777 u53 53) u56 56),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z141,(R u92 Z1373 92),(R u110 Z2144 110),(R u121 Z3041 121)⟩,⟨Z507,Z1547,(R u110 Z2367 110),Z3491⟩,⟨(R Z825 u79 79),(R Z1760 u97 97),Z2591,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1129,(R u110 (R u101 Z1940 101) 110),(R u120 Z2837 120),Z4062⟩⟩,⟨⟨Z185,(R u92 Z1443 92),Z2217,(R u121 Z3144 121)⟩,⟨Z554,(R Z1578 u15 15),Z2388,Z3557⟩,⟨(R (R Z932 u81 81) u84 84),Z1799,Z2641,Z3929⟩,⟨(R u85 Z1168 85),(R u101 Z1996 101),(R (R u120 Z2907 120) u128 128),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1248 57),(R u120 Z2049 120),(R u121 Z2938 121)⟩,⟨Z402,Z1506,Z2264,(R Z3258 u128 128)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3665⟩,⟨(R u20 Z996 20),Z1849,(R u120 Z2678 120),Z3960⟩⟩,⟨⟨(R u1 Z92 1),Z1339,(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨Z489,Z1530,(R u101 Z2313 101),Z3380⟩,⟨Z797,(R Z1734 u33 33),Z2548,Z3811⟩,⟨(R u21 Z1080 21),Z1905,(R u120 Z2793 120),Z4039⟩⟩,⟨⟨(R u20 Z155 20),(R u92 Z1421 92),Z2167,(R Z3099 u128 128)⟩,⟨Z515,Z1553,(R u110 Z2371 110),Z3503⟩,⟨(R u20 Z897 20),Z1771,Z2601,Z3908⟩,⟨(R u21 Z1140 21),(R u37 Z1961 37),(R u120 Z2841 120),Z4068⟩⟩,⟨⟨Z284,Z1447,Z2221,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z564 u79 79),Z1584,(R Z2404 u15 15),Z3602⟩,⟨(R u20 Z943 20),Z1809,Z2645,Z3933⟩,⟨(R u20 Z1187 20),(R u101 Z2000 101),(R (R u120 Z2911 120) u128 128),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1268 121),(R u120 Z2053 120),(R u121 Z2942 121)⟩,⟨Z406,Z1512,Z2268,(R Z3262 u128 128)⟩,⟨(R u110 Z701 110),(R u92 Z1644 92),(R u110 Z2465 110),Z3692⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),Z1866,(R u120 Z2685 120),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z116 65),Z1358,(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨Z497,Z1538,(R u101 Z2322 101),Z3427⟩,⟨Z815,Z1750,(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨(R u85 Z1103 85),(R u37 Z1911 37),Z2797,Z4049⟩⟩,⟨⟨(R u20 Z160 20),(R u92 Z1427 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z522,Z1560,(R u110 Z2375 110),Z3522⟩,⟨Z903,Z1782,Z2613,Z3916⟩,⟨(R u21 Z1144 21),(R u37 Z1972 37),Z2851,Z4072⟩⟩,⟨⟨Z288,(R u21 Z1462 21),Z2252,(R u110 Z3192 110)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1597,Z2411,Z3612⟩,⟨Z954,(R Z1814 u97 97),Z2650,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z1206 u56 56),Z2020,(R u57 Z2926 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4165,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1288,Z2064,(R u121 Z2973 121)⟩,⟨(R u65 Z434 65),Z1516,(R u37 Z2287 37),Z3319⟩,⟨Z789,Z1723,(R Z2486 u128 128),Z3706⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1870,Z2753,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z502,Z1543,(R u110 Z2361 110),Z3469⟩,⟨Z821,Z1754,Z2583,Z3866⟩,⟨(R u85 Z1108 85),(R u110 (R u101 Z1936 101) 110),Z2823,Z4055⟩⟩,⟨⟨Z176,(R u92 Z1436 92),Z2198,(R u121 Z3132 121)⟩,⟨(R Z538 u15 15),(R Z1574 u15 15),Z2382,Z3546⟩,⟨Z928,(R Z1791 u33 33),(R (R Z2619 u59 59) u179 179),Z3923⟩,⟨(R u85 Z1158 85),(R u101 Z1986 101),(R u120 Z2889 120),Z4103⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u85 Z1488 85),Z2256,Z3211⟩,⟨(R u92 Z601 92),(R Z1605 u79 79),Z2420,Z3639⟩,⟨Z982,Z1825,(R u20 Z2657 20),Z3949⟩,⟨(R u120 Z1223 120),(R Z2034 u56 56),(R u121 Z2930 121),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4133,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1239 57),Z2046,(R u121 Z2935 121)⟩,⟨Z396,Z1501,Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z644 u5 5) u15 15),Z1620,Z2435,Z3651⟩,⟨(R u20 Z992 20),(R (R Z1844 u44 44) u164 164),(R u120 Z2674 120),Z3954⟩⟩,⟨⟨Z88,(R u92 Z1316 92),(R u57 Z2080 57),(R u121 Z2978 121)⟩,⟨Z455,Z1521,(R u110 (R u101 Z2307 101) 110),Z3327⟩,⟨Z794,Z1728,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3769⟩,⟨Z1076,(R u101 Z1891 101),(R u120 Z2790 120),Z4034⟩⟩,⟨⟨(R u20 Z149 20),(R u92 Z1375 92),(R u110 Z2154 110),Z3052⟩,⟨Z508,Z1549,(R u110 Z2368 110),Z3495⟩,⟨Z883,(R Z1761 u97 97),Z2592,Z3902⟩,⟨(R u21 Z1130 21),Z1958,(R u120 Z2838 120),Z4063⟩⟩,⟨⟨(R Z188 u84 84),(R u92 (R Z1444 u84 84) 92),Z2218,(R u121 Z3150 121)⟩,⟨Z558,(R Z1579 u15 15),Z2390,Z3598⟩,⟨Z936,Z1800,Z2642,Z3930⟩,⟨(R u85 Z1170 85),(R u101 Z1997 101),(R u120 Z2908 120),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1251 57),Z2050,(R u121 Z2939 121)⟩,⟨Z403,Z1507,Z2265,(R Z3259 u128 128)⟩,⟨Z671,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3668⟩,⟨(R u20 Z1001 20),Z1854,(R u120 Z2679 120),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),Z1341,(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨Z492,Z1532,(R u101 Z2316 101),Z3422⟩,⟨(R Z798 u15 15),(R Z1735 u33 33),Z2560,Z3816⟩,⟨(R u21 Z1081 21),(R u37 Z1906 37),(R u120 Z2794 120),Z4040⟩⟩,⟨⟨Z156,(R u92 Z1423 92),Z2170,Z3105⟩,⟨Z516,Z1554,(R u110 Z2372 110),Z3517⟩,⟨(R u20 Z898 20),Z1773,Z2606,Z3909⟩,⟨(R u21 Z1141 21),(R u37 Z1969 37),(R u120 Z2842 120),Z4069⟩⟩,⟨⟨Z285,(R u21 Z1449 21),Z2222,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z565,Z1586,(R Z2406 u15 15),Z3606⟩,⟨(R u20 Z944 20),Z1810,Z2646,Z3937⟩,⟨(R u20 Z1188 20),Z2009,(R u57 Z2923 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4151,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1271 121),(R u120 Z2054 120),(R u121 Z2943 121)⟩,⟨(R u1 Z417 1),Z1513,Z2269,Z3263⟩,⟨Z718,(R u92 Z1649 92),(R u110 Z2472 110),Z3694⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),Z1867,Z2687,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨Z498,Z1539,(R u110 Z2356 110),Z3430⟩,⟨Z816,Z1751,(R (R Z2567 u58 58) u178 178),Z3824⟩,⟨(R u85 Z1104 85),(R u101 Z1932 101),Z2798,Z4050⟩⟩,⟨⟨(R u20 Z161 20),(R u92 Z1430 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z528,Z1562,(R u110 Z2377 110),Z3524⟩,⟨(R Z908 u17 17),Z1785,(R (R Z2615 u59 59) u179 179),Z3917⟩,⟨(R Z1154 u151 151),(R u37 Z1974 37),(R Z2858 u117 117),Z4076⟩⟩,⟨⟨Z333,(R Z1470 u157 157),Z2253,(R u110 Z3194 110)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1600 u79 79),Z2413,Z3613⟩,⟨Z956,(R Z1817 u97 97),(R u20 Z2651 20),Z3944⟩,⟨(R u120 Z1217 120),Z2022,(R u57 Z2927 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4166,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R u121 Z2974 121)⟩,⟨(R u65 Z440 65),Z1517,(R u37 Z2290 37),Z3321⟩,⟨Z790,Z1724,Z2488,Z3750⟩,⟨(R u85 Z1060 85),(R u37 Z1875 37),Z2770,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1369 92),(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z504,Z1544,(R u110 Z2362 110),Z3473⟩,⟨Z822,Z1755,Z2588,Z3868⟩,⟨(R u85 Z1109 85),(R u101 Z1937 101),Z2824,Z4056⟩⟩,⟨⟨Z178,(R u92 Z1439 92),Z2201,(R u121 Z3137 121)⟩,⟨Z542,Z1575,Z2383,Z3547⟩,⟨Z929,Z1796,Z2630,Z3924⟩,⟨(R u85 Z1159 85),(R u101 Z1987 101),(R u120 Z2898 120),Z4104⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u85 Z1490 85),Z2257,Z3227⟩,⟨(R u92 Z611 92),Z1606,Z2425,Z3641⟩,⟨(R (R Z983 u81 81) u84 84),Z1831,Z2661,Z3950⟩,⟨(R u120 Z1224 120),(R Z2035 u56 56),(R u121 Z2931 121),Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
