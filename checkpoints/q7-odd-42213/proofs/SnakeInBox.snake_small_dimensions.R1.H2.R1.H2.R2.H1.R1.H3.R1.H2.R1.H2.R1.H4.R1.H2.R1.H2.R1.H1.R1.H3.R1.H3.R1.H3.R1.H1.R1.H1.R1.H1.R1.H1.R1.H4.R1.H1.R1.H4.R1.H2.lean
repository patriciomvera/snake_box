import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2516497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 16643981419) (lf 1417261) (lf 1417261)) (lf 12175328519692063703106) (lf 9003074083391570215076)) (node (node (lf 9887797112474236461060) (lf 3211631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8855301943827497320592) (lf 16174948557) (lf 69826572574799)) (node (node (lf 14429642899) (lf 1335403) (lf 14429642899) (lf 14429642899)) (lf 35738222026805) (lf 136904298930389) (lf 1859763)) (node (node (lf 15101075617) (lf 14227767363) (lf 15101075617) (lf 15101075617)) (lf 12953575601) (lf 69825364451415) (lf 69826438225983))) (node (node (node (lf 873787397950718084) (lf 3326251) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 7315628109) (lf 131407143297191)) (node (node (lf 6493974569610265067656) (lf 98965710602256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988906012692) (lf 102157552558725185994768402) (lf 140203773255855)) (node (node (lf 1237141) (lf 1376363) (lf 1237141) (lf 1237141)) (lf 95507501207548606221221916) (lf 14967087323) (lf 16712130775)) (node (node (lf 55528894275589) (lf 16643981379) (lf 55528894275589) (lf 55528894275589)) (lf 55531042086981) (lf 17114587355) (lf 9408965512754617893054))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 7449747535) (lf 1007723)) (node (node (lf 10403111059) (lf 1376284) (lf 10403111059) (lf 10403111059)) (lf 100617327796375) (lf 9003002018649834406084) (lf 508966138500743216)) (node (node (lf 51131384569883) (lf 15772057652) (lf 51131384569883) (lf 51131384569883)) (lf 69823350956091) (lf 53332555767885) (lf 8523833435)) (node (node (lf 10847144907794593103878) (lf 123159664394326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56630151012359) (lf 141302345490653) (lf 141303956250849))) (node (node (node (lf 9731907719) (lf 3277149) (lf 9731907719) (lf 9731907719)) (lf 11215908654132681342992) (lf 8781650092566125265038) (lf 110016824868412175078228012)) (node (node (lf 10182981059645083369476) (lf 17046683676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1581225) (lf 8191327264458147414166) (lf 811059)) (node (node (lf 999903581619568790) (lf 136351656640566) (lf 999903581619568790) (lf 999903581619568790)) (lf 140200551866551) (lf 123709890928845) (lf 68727664771132)) (node (node (lf 11342749833) (lf 139653010145376) (lf 11342749833) (lf 11342749833)) (lf 14564253893) (lf 59930162520133) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3178789) (lf 548871) (lf 548871)) (node (lf 4094009381) (lf 17046683755) (lf 4094009381) (lf 4094009381)) (lf 1695939) (lf 57731273252903)) (node (node (lf 112161729912964) (lf 3309935) (lf 112161729912964) (lf 112161729912964)) (lf 3557187603) (lf 132505178579089) (lf 110620845065368920025317422)) (node (node (lf 12282159239) (lf 16912769148) (lf 12282159239) (lf 12282159239)) (lf 68723570860085) (lf 16711885013) (lf 16712114405)) (node (node (lf 123708011454609) (lf 15033172035) (lf 123708011454609) (lf 123708011454609)) (lf 17248559281) (lf 12913288357382577635406) (lf 69826371108926))) (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 14832771277) (lf 1108012517094375590)) (node (node (lf 7674638256168252850312) (lf 13087408144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148056213) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 1319061) (lf 16912810108) (lf 1319061) (lf 1319061)) (lf 139101174472891) (lf 14967070931) (lf 17114783927)) (node (node (lf 125905692598437) (lf 17046683715) (lf 125905692598437) (lf 125905692598437)) (lf 11953940561512599404548) (lf 17114587343) (lf 141304359002305))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 7449862223) (lf 2056427)) (node (node (lf 14161240211) (lf 548892) (lf 14161240211) (lf 14161240211)) (lf 12282405033) (lf 9003002017000365523092) (lf 141303419363537)) (node (node (lf 51131384569877) (lf 139650057355316) (lf 51131384569877) (lf 51131384569877)) (lf 69823216705591) (lf 53332555702301) (lf 17114833147)) (node (node (lf 127005875314855) (lf 15772336214) (lf 127005875314855) (lf 127005875314855)) (lf 14430101703) (lf 141302345441489) (lf 9482770506746634698944))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (lf 106114751783057) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 12147925125) (lf 12080930868) (lf 12147925125) (lf 12147925125)) (lf 4228358203) (lf 9076798001593970114710) (lf 2056437)) (node (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (lf 17114325175) (lf 9298167940976811344076) (lf 141304224653533)) (node (node (lf 876591) (lf 131956697071716) (lf 876591) (lf 876591)) (lf 972891882010476680) (lf 57731139018789) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 139654083887216) (lf 7315365933) (lf 7315365933)) (lf 1053962173398220994) (lf 61029808136231)) (node (node (lf 13892722831) (lf 3187075) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 132506252353681) (lf 132507192058063)) (node (node (lf 14429642899) (lf 12886278208) (lf 14429642899) (lf 14429642899)) (lf 68723839311925) (lf 2040025) (lf 16980549845)) (node (node (lf 811043) (lf 15435874371) (lf 811043) (lf 811043)) (lf 581699) (lf 123710025162959) (lf 141304358887647))) (node (node (node (lf 13221568645) (lf 3326271) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 13758931085) (lf 66527500755045)) (node (node (lf 3422724115) (lf 125353990062096) (lf 3422724115) (lf 3422724115)) (lf 34638307680279) (lf 1744981) (lf 62129856946225)) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 16846119067) (lf 2039929)) (node (node (lf 125906229436549) (lf 125358553464916) (lf 125906229436549) (lf 125906229436549)) (lf 15369674949) (lf 53332690051105) (lf 141304358904033))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 14966989007) (lf 62129722662957)) (node (node (lf 46731190509587) (lf 15033171996) (lf 46731190509587) (lf 46731190509587)) (lf 1581239) (lf 51682885648454) (lf 1085498367919390896)) (node (node (lf 10805797015) (lf 116560447045686) (lf 10805797015) (lf 10805797015)) (lf 11732696719070832541742) (lf 68725718556701) (lf 17114816699)) (node (node (lf 127005875298439) (lf 139652339056726) (lf 127005875298439) (lf 127005875298439)) (lf 14430036103) (lf 9445746397716005126304) (lf 3187075))) (node (node (node (lf 1122437) (lf 3162467) (lf 1122437) (lf 1122437)) (lf 132503030833321) (lf 12396716465226540220432) (lf 139104127590573)) (node (node (lf 954862087049461892) (lf 548899) (lf 954862087049461892) (lf 954862087049461892)) (lf 12819341499) (lf 14564384981) (lf 2056439)) (node (node (lf 53330676293649) (lf 125357211287616) (lf 53330676293649) (lf 53330676293649)) (lf 35738356260897) (lf 1135028616763703500) (lf 9445872513900345131196)) (node (node (lf 1417379) (lf 15435915366) (lf 1417379) (lf 1417379)) (lf 118761216049288) (lf 468429893160960036) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 7315529805) (lf 495453140528185382)) (node (node (lf 927837190414786694) (lf 3342715) (lf 927837190414786694) (lf 927837190414786694)) (lf 6863008549520194945170) (lf 6107603027) (lf 132507191861423)) (node (node (lf 14429905047) (lf 14362673238) (lf 14429905047) (lf 14429905047)) (lf 33538661785629) (lf 8255152219) (lf 16443416757)) (node (node (lf 1859747) (lf 1597547) (lf 1859747) (lf 1859747)) (lf 1630403) (lf 15101321423) (lf 9445881521099734106302))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 8707854109071898083468) (lf 1925227)) (node (node (lf 3025491222364862709779) (lf 136349106503696) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 30239925518358) (lf 46734747664404) (lf 508967238281003088)) (node (node (lf 14698111123) (lf 123157382692916) (lf 14698111123) (lf 14698111123)) (lf 1135012671898730668) (lf 68725987057755) (lf 2056315)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 125908377182341) (lf 53332622934048) (lf 141304224751841))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 16040714439) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 1925148) (lf 46732801187861) (lf 46732801187861)) (lf 1581237) (lf 122610110881991) (lf 1007715)) (node (node (lf 14966595735) (lf 126456051843126) (lf 14966595735) (lf 14966595735)) (lf 12953575599) (lf 105181121517887267174711324) (lf 68727732019293)) (node (node (lf 11342766245) (lf 15772418144) (lf 11342766245) (lf 11342766245)) (lf 127007486173319) (lf 6913040483) (lf 3260675))) (node (node (node (lf 11342585993) (lf 3342697) (lf 11342585993) (lf 11342585993)) (lf 132504104607913) (lf 132506252353743) (lf 1957999)) (node (node (lf 1252030384766599174) (lf 14362632278) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 12550824091) (lf 16711885015) (lf 2056419)) (node (node (lf 1581217) (lf 131954281152576) (lf 1581217) (lf 1581217)) (lf 35738289143840) (lf 69825498701915) (lf 9445872510601273245884)) (node (node (lf 1532079) (lf 138553901154406) (lf 1532079) (lf 1532079)) (lf 647235) (lf 1099008066820260036) (lf 3293463))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 155653) (lf 155653)) (node (lf 3288703013) (lf 16644923512) (lf 3288703013) (lf 3288703013)) (lf 1695949) (lf 1099008066820014244)) (node (node (lf 9887797121270329483268) (lf 3244399) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 14027432081) (lf 69826572574767)) (node (node (lf 1237127) (lf 1925283) (lf 1237127) (lf 1237127)) (lf 35738222026781) (lf 15101272277) (lf 1728691)) (node (node (lf 12953329809) (lf 14228676692) (lf 12953329809) (lf 12953329809)) (lf 17248559295) (lf 69825364418639) (lf 69827176546398))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 6241755149) (lf 1108016365720846534)) (node (node (lf 7674566190327676371080) (lf 100065222246416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 29140413874196) (lf 14430150867) (lf 9372026984762366017742)) (node (node (lf 1319063) (lf 1925288) (lf 1319063) (lf 1319063)) (lf 95509714830349899919622172) (lf 14832853203) (lf 16712130743)) (node (node (lf 10773348923200854310916) (lf 16644595832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 46734412128261) (lf 140202699579599) (lf 141304359002361))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (lf 11879702671) (lf 6375989319) (lf 1941739)) (node (node (lf 12013723795) (lf 12080021532) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 8117540287063797563540) (lf 141303419363565)) (node (node (lf 33537319477269) (lf 131953475846196) (lf 33537319477269) (lf 33537319477269)) (lf 35738356211759) (lf 68725987057749) (lf 8523833403)) (node (node (lf 100617059377319) (lf 125358687682646) (lf 100617059377319) (lf 100617059377319)) (lf 56630687883271) (lf 123709890961617) (lf 141303419248833))) (node (node (node (lf 92918464454791) (lf 3293533) (lf 92918464454791) (lf 92918464454791)) (lf 11216124826914795126800) (lf 1712209) (lf 139104396091621)) (node (node (lf 12147925139) (lf 1376291) (lf 12147925139) (lf 12147925139)) (lf 2040001) (lf 9076798002144061571222) (lf 679987)) (node (node (lf 999903581619568782) (lf 138550679928886) (lf 999903581619568782) (lf 999903581619568782)) (lf 17114325179) (lf 139103322218709) (lf 68726725247036)) (node (node (lf 792726454291169416) (lf 126459138850916) (lf 792726454291169416) (lf 792726454291169416)) (lf 14564335815) (lf 59930162520101) (lf 3178761)))) (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 3020201997) (lf 17047576702) (lf 3020201997) (lf 3020201997)) (lf 1794255) (lf 61029808365639)) (node (node (lf 9731956871) (lf 3342703) (lf 9731956871) (lf 9731956871)) (lf 3959873587) (lf 16175079633) (lf 110621361578709332567638062)) (node (node (lf 14429642887) (lf 17046986878) (lf 14429642887) (lf 14429642887)) (lf 68723570860061) (lf 16711950553) (lf 16712114389)) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (lf 9445602264933595480224) (lf 123710025195735) (lf 572024230268092478))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 15906513101) (lf 1108016365720617126)) (node (node (lf 7674638256168252833928) (lf 116557896908816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996881045) (lf 14430134419) (lf 1974385)) (node (node (lf 1220745) (lf 17047027838) (lf 1220745) (lf 1220745)) (lf 139100906021045) (lf 16846151899) (lf 16577781975)) (node (node (lf 125906229469349) (lf 17047249022) (lf 125906229469349) (lf 125906229469349)) (lf 14295867589) (lf 9371954918371161194702) (lf 141304358969585))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 7449731087) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 1597468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499317) (lf 9003002018649834291348) (lf 141303419363505)) (node (node (lf 2213753419977885646860) (lf 105565330604086) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 69823216672815) (lf 68725987057693) (lf 16980599003)) (node (node (lf 127004935774343) (lf 131955757547606) (lf 127004935774343) (lf 127004935774343)) (lf 15503843527) (lf 9445746397716005191888) (lf 9482770504547611443392))) (node (node (node (lf 9731907717) (lf 3293535) (lf 9731907717) (lf 9731907717)) (lf 132504104607919) (lf 53331750395921) (lf 139104396091565)) (node (node (lf 14295408773) (lf 12215148598) (lf 14295408773) (lf 14295408773)) (lf 8254890043) (lf 123709622509781) (lf 2007267)) (node (node (lf 35736342732817) (lf 116561118134336) (lf 35736342732817) (lf 35736342732817)) (lf 17114325167) (lf 1008927827197329612) (lf 141304224653501)) (node (node (lf 876603) (lf 136354743648356) (lf 876603) (lf 876603)) (lf 114362498449544) (lf 59930162274341) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 3984766962290204639244) (lf 138555109113976) (lf 3984766962290204639244) (lf 3984766962290204639244)) (lf 1679437) (lf 495453140528414790)) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (lf 12550856883) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 118209782145171) (lf 1376323) (lf 118209782145171) (lf 118209782145171)) (lf 35738221912093) (lf 1794139) (lf 16980549813)) (node (node (lf 1351843) (lf 15436636262) (lf 1351843) (lf 1351843)) (lf 680003) (lf 140202833862871) (lf 141304358887615))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 15906611405) (lf 66528037642343)) (node (node (lf 5570207763) (lf 126453501706256) (lf 5570207763) (lf 5570207763)) (lf 34638307581975) (lf 51132995510293) (lf 62129856716849)) (node (node (lf 1270046982634954770) (lf 13087703092) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 139100905971885) (lf 9224371956933029675162) (lf 17249018101)) (node (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295801989) (lf 53332689952801) (lf 141304358904001))) (node (node (node (lf 11208351879) (lf 3178833) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 16040730831) (lf 68727060930637)) (node (node (lf 46732801122323) (lf 15301640220) (lf 46732801122323) (lf 46732801122323)) (lf 1499305) (lf 51682885648406) (lf 9445818464107209818288)) (node (node (lf 12819112091) (lf 117659958689846) (lf 12819112091) (lf 12819112091)) (lf 12953575611) (lf 68725718491165) (lf 16846119099)) (node (node (lf 6715398561535624495238) (lf 125359358771296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15503777927) (lf 9445746397715736690848) (lf 3195139))) (node (node (node (lf 11342520453) (lf 3228003) (lf 11342520453) (lf 11342520453)) (lf 106114751766673) (lf 15101206735) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 1335363) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 15101272279) (lf 2023651)) (node (node (lf 1297071879269613584) (lf 126456722931776) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 35738356162593) (lf 1135030266232471756) (lf 9445872513900345000124)) (node (node (lf 1532077) (lf 15772467302) (lf 1532077) (lf 1532077)) (lf 647245) (lf 486444291670442020) (lf 3211543)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 6241755205) (lf 495452590436827174)) (node (node (lf 44533509398541) (lf 9663905808) (lf 44533509398541) (lf 44533509398541)) (lf 1482805) (lf 5704933395) (lf 140203773452495)) (node (node (lf 118209782145159) (lf 15033761888) (lf 118209782145159) (lf 118209782145159)) (lf 68723570810925) (lf 6376087635) (lf 9298276040562678857908)) (node (node (lf 1351717) (lf 1925315) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 17114603743) (lf 9445881521099733975230))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 1695823) (lf 893035)) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (lf 34088551759894) (lf 414377900465750036) (lf 508967238281003056)) (node (node (lf 14698373275) (lf 125356405981236) (lf 14698373275) (lf 14698373275)) (lf 1135012671898681516) (lf 53332555816989) (lf 8523849851)) (node (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172895966150788) (lf 436900847076114464) (lf 141304224686305))) (node (node (node (lf 13356032135) (lf 3277139) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 13893165199) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 16107044892) (lf 46732801122309) (lf 46732801122309)) (lf 1482921) (lf 122609976631495) (lf 1007699)) (node (node (lf 10403111055) (lf 12214689846) (lf 10403111055) (lf 10403111055)) (lf 140200686117039) (lf 123709890978005) (lf 68727731888189)) (node (node (lf 11879653543) (lf 131956428636256) (lf 11879653543) (lf 11879653543)) (lf 127008023044231) (lf 106993846205060452603936802) (lf 3293443))) (node (node (node (lf 1384585) (lf 3178861) (lf 1384585) (lf 1384585)) (lf 132503030800529) (lf 123709085573265) (lf 69826572574823)) (node (node (lf 1252047976952643590) (lf 15033720928) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 16845856923) (lf 1777879) (lf 2056403)) (node (node (lf 1843361) (lf 136352327729216) (lf 1843361) (lf 1843361)) (lf 292768064666468384) (lf 53332690001999) (lf 2089087)) (node (node (lf 1925295) (lf 139653412798566) (lf 1925295) (lf 1925295)) (lf 745551) (lf 1099008066820260004) (lf 3326231))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 548869) (lf 548869)) (node (lf 4094042157) (lf 16912449643) (lf 4094042157) (lf 4094042157)) (lf 1679555) (lf 1892455)) (node (node (lf 95117487743109) (lf 3260783) (lf 95117487743109) (lf 95117487743109)) (lf 3691421747) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 1499287) (lf 16107462768) (lf 1499287) (lf 1499287)) (lf 68723839311931) (lf 16711885013) (lf 9224480056518695862450)) (node (node (lf 15100813457) (lf 14362001475) (lf 15100813457) (lf 15100813457)) (lf 12953559217) (lf 12913153249393756520526) (lf 69827176546366))) (node (node (node (lf 2483200005) (lf 3326257) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 3984911095072614285324) (lf 1108016365720846502)) (node (node (lf 7674638247921714299016) (lf 105562780467216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988905898004) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 1237129) (lf 16107503728) (lf 1237129) (lf 1237129)) (lf 95509714816837451367415836) (lf 16846135515) (lf 17114783975)) (node (node (lf 99517413531813) (lf 16912449603) (lf 99517413531813) (lf 99517413531813)) (lf 55531042021381) (lf 14967038159) (lf 141304359002353))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 7449731143) (lf 1958123)) (node (node (lf 14161207443) (lf 12214255644) (lf 14161207443) (lf 14161207443)) (lf 9076653868811560468630) (lf 9003002018649834406036) (lf 132507192107217)) (node (node (lf 51129505521685) (lf 136351522422836) (lf 51129505521685) (lf 51129505521685)) (lf 69823350956087) (lf 53332555767837) (lf 8255135803)) (node (node (lf 96218610196615) (lf 126458199326806) (lf 96218610196615) (lf 96218610196615)) (lf 12027664488512300269574) (lf 141302345474257) (lf 9482770506747171700928))) (node (node (node (lf 9731907719) (lf 3342685) (lf 9731907719) (lf 9731907719)) (lf 97318524493969) (lf 62128917192783) (lf 132507057823949)) (node (node (lf 14295408787) (lf 1376419) (lf 14295408787) (lf 14295408787)) (lf 2039977) (lf 9076770979996205891734) (lf 67076786634802)) (node (node (lf 999903581619536014) (lf 139650191573046) (lf 999903581619536014) (lf 999903581619536014)) (lf 12819292335) (lf 139103322218701) (lf 141304224768221)) (node (node (lf 483373) (lf 15301697636) (lf 483373) (lf 483373)) (lf 14564335813) (lf 55531981545509) (lf 3211529)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (lf 1925327) (lf 61029808365607)) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 15101206673) (lf 110621361574202983892762670)) (node (node (lf 14429905047) (lf 12080971828) (lf 14429905047) (lf 14429905047)) (lf 35738221977645) (lf 1843417) (lf 16712114357)) (node (node (lf 319523) (lf 15301640259) (lf 319523) (lf 319523)) (lf 1597507) (lf 140202833862875) (lf 141304358985967))) (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 14832738501) (lf 9076870067985174806694)) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (lf 9002857884217955877012) (lf 14698569875) (lf 62129856946281)) (node (node (lf 1777813) (lf 100067638165556) (lf 1777813) (lf 1777813)) (lf 106115557138605) (lf 14967070875) (lf 16577781943)) (node (node (lf 125905424130181) (lf 117661971955796) (lf 125905424130181) (lf 125905424130181)) (lf 15369609413) (lf 1843297) (lf 141304358969569))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 4058707078566841466894) (lf 68727060930661)) (node (node (lf 1220629) (lf 14227767324) (lf 1220629) (lf 1220629)) (lf 16711606453) (lf 1761367) (lf 1153054011731837136)) (node (node (lf 3394471143134332141588) (lf 12214362166) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 11732417495893935570990) (lf 68725718556749) (lf 16980598971)) (node (node (lf 127005875364007) (lf 136353804124246) (lf 127005875364007) (lf 127005875364007)) (lf 13893165191) (lf 8302034753247350751392) (lf 9482761497348356702400))) (node (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 62127843418129) (lf 132507057627309)) (node (node (lf 14295670933) (lf 12885426211) (lf 14295670933) (lf 14295670933)) (lf 4228341787) (lf 14564384981) (lf 2007251)) (node (node (lf 53328528777233) (lf 117660629778496) (lf 53328528777233) (lf 53328528777233)) (lf 1581121) (lf 1135030266232520916) (lf 139104127525053)) (node (node (lf 10994736881380318609442) (lf 138553766936676) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 118760544960648) (lf 486445941139456068) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 11879686309) (lf 139654620758136) (lf 11879686309) (lf 11879686309)) (lf 5436448837) (lf 495453140528414758)) (node (node (lf 11745222791) (lf 3277179) (lf 11745222791) (lf 11745222791)) (lf 12282388627) (lf 1728595) (lf 140203907735759)) (node (node (lf 12282159239) (lf 1597608) (lf 12282159239) (lf 12282159239)) (lf 68723839311917) (lf 6376104027) (lf 16443547861)) (node (node (lf 1368227) (lf 876611) (lf 1368227) (lf 1368227)) (lf 811075) (lf 15101321431) (lf 140204578824383))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 14832738445) (lf 66528037642341)) (node (node (lf 3422740499) (lf 15771762704) (lf 3422740499) (lf 3422740499)) (lf 34088551858214) (lf 50583239802948) (lf 62129722695729)) (node (node (lf 1270064576834273307) (lf 116560312827956) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 864795044787683500) (lf 1810525) (lf 17249018073)) (node (node (lf 8412490009117514285188) (lf 14227955796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15369543813) (lf 53332555735073) (lf 141304358772929))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 14027448463) (lf 68727060930605)) (node (node (lf 29139004465157) (lf 15435874332) (lf 29139004465157) (lf 29139004465157)) (lf 2039991) (lf 47834259308566) (lf 1153054011731607728)) (node (node (lf 10805764239) (lf 123157516910646) (lf 10805764239) (lf 10805764239)) (lf 140200686117051) (lf 105180088500219139439820828) (lf 9372081034554964132026)) (node (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023109831) (lf 9445746396616225063072) (lf 3227907))) (node (node (node (lf 11342585993) (lf 3309923) (lf 11342585993) (lf 11342585993)) (lf 132504104607917) (lf 16174948559) (lf 9298240007368015970476)) (node (node (lf 47832446984211) (lf 1597603) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 136904298930391) (lf 2023635)) (node (node (lf 1297089471455658000) (lf 12885778496) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 35738221944865) (lf 1826911) (lf 9445872513899808129212)) (node (node (lf 1925293) (lf 131956831289446) (lf 1925293) (lf 1925293)) (lf 630851) (lf 486445941139210276) (lf 3227927)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 7315497029) (lf 131407143526567)) (node (node (lf 2951695233922430500872) (lf 10939924496) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 33538661720085) (lf 6107619411) (lf 140203773452463)) (node (node (lf 10805764245) (lf 15302197348) (lf 10805764245) (lf 10805764245)) (lf 68723570810909) (lf 8255168603) (lf 17114800375)) (node (node (lf 29140078338053) (lf 16107044931) (lf 29140078338053) (lf 29140078338053)) (lf 1859779) (lf 140202699612375) (lf 9445881521099197104318))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (lf 4058562945784431820814) (lf 5436465223) (lf 909419)) (node (node (lf 10403094675) (lf 286748) (lf 10403094675) (lf 10403094675)) (lf 12819292327) (lf 50583239688212) (lf 508967238280806448)) (node (node (lf 119859250946194) (lf 126455917625396) (lf 119859250946194) (lf 119859250946194)) (lf 1564735) (lf 68725718605909) (lf 8389615707)) (node (node (lf 56628540137479) (lf 138552693194836) (lf 56628540137479) (lf 56628540137479)) (lf 1630279) (lf 53332622835744) (lf 141304224686273))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446957) (lf 16040845519) (lf 110016382146554406048989228)) (node (node (lf 10182836931262867980292) (lf 16643981340) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711590057) (lf 122609976533143) (lf 1007667)) (node (node (lf 14966513807) (lf 15772074038) (lf 14966513807) (lf 14966513807)) (lf 17114341567) (lf 139103322218715) (lf 68727664902236)) (node (node (lf 11879653541) (lf 136354475212896) (lf 11879653541) (lf 11879653541)) (lf 8486466157489704943750) (lf 15504023779) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 132505178595473) (lf 62129856897103)) (node (node (lf 1237139) (lf 15302156388) (lf 1237139) (lf 1237139)) (lf 9224227824150620029082) (lf 16711885015) (lf 2056371)) (node (node (lf 12953329809) (lf 138551351017536) (lf 12953329809) (lf 12953329809)) (lf 35738289045536) (lf 69825498701911) (lf 69827243663455)) (node (node (lf 1925307) (lf 16107044971) (lf 1925307) (lf 1925307)) (lf 745539) (lf 1062975421309026468) (lf 3162395))))) (node (node (node (node (node (lf 155655) (lf 3244321) (lf 155655) (lf 155655)) (node (lf 7315267629) (lf 16913358972) (lf 7315267629) (lf 7315267629)) (lf 1794253) (lf 61029942616135)) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (lf 3959857203) (lf 123709085556881) (lf 69826438291503)) (node (node (lf 1761431) (lf 16644333688) (lf 1761431) (lf 1761431)) (lf 33539064504349) (lf 1777877) (lf 16980582645)) (node (node (lf 15101075617) (lf 14362894422) (lf 15101075617) (lf 15101075617)) (lf 12953559201) (lf 12913288357932669026382) (lf 69827176415294))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 7674638256168252850316) (lf 9664225296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058213) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 1777815) (lf 16644374648) (lf 1777815) (lf 1777815)) (lf 106115557187765) (lf 14832853147) (lf 17114783959)) (node (node (lf 95119098552453) (lf 16913031292) (lf 95119098552453) (lf 95119098552453)) (lf 11953868503918561476612) (lf 17114587351) (lf 141304359002337))) (node (node (node (lf 4765048839) (lf 3162443) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 5302181903) (lf 1925347)) (node (node (lf 12013756563) (lf 12885426204) (lf 12013756563) (lf 12013756563)) (lf 12953510069) (lf 9002984002601856041108) (lf 132507192107185)) (node (node (lf 51131384602653) (lf 138550545711156) (lf 51131384602653) (lf 51131384602653)) (lf 69823350956079) (lf 68725987057741) (lf 114248139091603012690067514)) (node (node (lf 127005338443943) (lf 14362173526) (lf 127005338443943) (lf 127005338443943)) (lf 12027736546106338197510) (lf 141302345474209) (lf 9482770506747171569856))) (node (node (node (lf 11342520455) (lf 3211615) (lf 11342520455) (lf 11342520455)) (lf 132503030849705) (lf 53331750412305) (lf 132507057823917)) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (lf 1116998272919437480) (lf 9076798002144061472918) (lf 2023669)) (node (node (lf 999903581216882830) (lf 12885450816) (lf 999903581216882830) (lf 999903581216882830)) (lf 140200551833775) (lf 139103053717709) (lf 139105067180221)) (node (node (lf 483375) (lf 15772450916) (lf 483375) (lf 483375)) (lf 118761216065732) (lf 59930430971973) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 4094009357) (lf 138554572243056) (lf 4094009357) (lf 4094009357)) (lf 1794243) (lf 56631493189671)) (node (node (lf 11745239183) (lf 3162491) (lf 11745239183) (lf 11745239183)) (lf 12282405043) (lf 16174948497) (lf 140203907735783)) (node (node (lf 12282159251) (lf 12215189558) (lf 12282159251) (lf 12282159251)) (lf 35738221977629) (lf 16711950553) (lf 16980549861)) (node (node (lf 417827) (lf 15302418532) (lf 417827) (lf 417827)) (lf 565315) (lf 15101321435) (lf 141304358985951))) (node (node (node (lf 11074084997) (lf 3309887) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 15906480325) (lf 62129454243941)) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 8043744303020015894674) (lf 62129856946257)) (node (node (lf 972865490509791368) (lf 105565196386356) (lf 972865490509791368) (lf 972865490509791368)) (lf 139101174472885) (lf 14698569883) (lf 16577650871)) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (lf 13758931077) (lf 53332690051153) (lf 141304358969537))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 14027448519) (lf 62129722662989)) (node (node (lf 29139004465171) (lf 14362001436) (lf 29139004465171) (lf 29139004465171)) (lf 12953510057) (lf 52232641372183) (lf 1153054011731837104)) (node (node (lf 3394471143134332141580) (lf 13087719478) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 11732696719620923932718) (lf 51132995575837) (lf 17114816731)) (node (node (lf 127005338427527) (lf 138552827412566) (lf 127005338427527) (lf 127005338427527)) (lf 15503909063) (lf 9445746397716005191840) (lf 3162371))) (node (node (node (lf 11342520453) (lf 3342687) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 62128917192721) (lf 139104127590605)) (node (node (lf 117110136283269) (lf 12886237248) (lf 117110136283269) (lf 117110136283269)) (lf 8254906427) (lf 136903762043093) (lf 2007219)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 35738356260913) (lf 1135030266232520908) (lf 9445872513900345131228)) (node (node (lf 1433773) (lf 139653278580836) (lf 1433773) (lf 1433773)) (lf 118761216065672) (lf 486445941139456036) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 12685025453) (lf 139654889193596) (lf 12685025453) (lf 12685025453)) (lf 6241787981) (lf 468430992672604198)) (node (node (lf 13892706439) (lf 3309947) (lf 13892706439) (lf 13892706439)) (lf 12550824083) (lf 5839167571) (lf 140203907735727)) (node (node (lf 14429642887) (lf 14228455508) (lf 14429642887) (lf 14429642887)) (lf 68723839311901) (lf 6241869907) (lf 16443547829)) (node (node (lf 1466531) (lf 1925187) (lf 1466531) (lf 1466531)) (lf 1614019) (lf 140202833862863) (lf 9445881521099734106334))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 15906480269) (lf 1621357445551800420)) (node (node (lf 5570224147) (lf 131951059927056) (lf 5570224147) (lf 5570224147)) (lf 34088551858198) (lf 50583239802900) (lf 62129722499121)) (node (node (lf 12550627475) (lf 117659824472116) (lf 12550627475) (lf 12550627475)) (lf 1135012671898730676) (lf 53332555817045) (lf 1153058410315284696)) (node (node (lf 8412526040113556504708) (lf 15772319828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125908377247941) (lf 53332622934096) (lf 141304224751857))) (node (node (node (lf 11208417415) (lf 3260753) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 14966972615) (lf 62129722466349)) (node (node (lf 46731190509573) (lf 876572) (lf 46731190509573) (lf 46731190509573)) (lf 12953493673) (lf 51682885550102) (lf 1153054011597390000)) (node (node (lf 12819112087) (lf 125356540198966) (lf 12819112087) (lf 12819112087)) (lf 140200686117047) (lf 105181121531399715726917660) (lf 2072701)) (node (node (lf 8486322024707295297670) (lf 15033262176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 118211393151111) (lf 1859683) (lf 3252619))) (node (node (node (lf 1187977) (lf 3342691) (lf 1187977) (lf 1187977)) (lf 132503030833297) (lf 14027448465) (lf 9298226494919463764140)) (node (node (lf 47832446984199) (lf 14228414548) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 15101272279) (lf 2023603)) (node (node (lf 1319057) (lf 15772155968) (lf 1319057) (lf 1319057)) (lf 35738289143856) (lf 53332690034775) (lf 9335178535360133824700)) (node (node (lf 1433763) (lf 136354877866086) (lf 1433763) (lf 1433763)) (lf 745549) (lf 125909316706469) (lf 3277079)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 5167947789) (lf 127008828350631)) (node (node (lf 114908697059465) (lf 11275468816) (lf 114908697059465) (lf 114908697059465)) (lf 32988906012708) (lf 5839151123) (lf 131407143362735)) (node (node (lf 10134659209) (lf 15436415078) (lf 10134659209) (lf 10134659209)) (lf 68723570745373) (lf 4501428942933745877018) (lf 16712130791)) (node (node (lf 55528894341157) (lf 16107724912) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 14967070935) (lf 9445881518900173848766))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 6376005711) (lf 876643)) (node (node (lf 14161191059) (lf 1335324) (lf 14161191059) (lf 14161191059)) (lf 12282290327) (lf 121510330671253) (lf 508967238012370992)) (node (node (lf 33537319477275) (lf 12080472116) (lf 33537319477275) (lf 33537319477275)) (lf 35738356244535) (lf 68725718605853) (lf 8389615675)) (node (node (lf 10846928735012479320070) (lf 139652204838996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 56630687948871) (lf 53332488618016) (lf 141304224555201))) (node (node (node (lf 145136138895364) (lf 3244381) (lf 145136138895364) (lf 145136138895364)) (lf 62126769446929) (lf 16040714383) (lf 110016824881924623630434348)) (node (node (lf 10182981046450943836164) (lf 16912449564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 2039989) (lf 9076798002144061571270) (lf 811091)) (node (node (lf 999887088542466190) (lf 131953610063926) (lf 999887088542466190) (lf 999887088542466190)) (lf 12819325111) (lf 139103053766869) (lf 68727664902204)) (node (node (lf 97318121808009) (lf 138553498501216) (lf 97318121808009) (lf 97318121808009)) (lf 14027382981) (lf 1876069) (lf 3326211))) (node (node (node (lf 9887652997286160605188) (lf 3342701) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8855301943827497320616) (lf 15101206733) (lf 62129856897071)) (node (node (lf 12282159251) (lf 15436374118) (lf 12282159251) (lf 12282159251)) (lf 1548349) (lf 15101272277) (lf 1859795)) (node (node (lf 15100813457) (lf 139650862661696) (lf 15100813457) (lf 15100813457)) (lf 35738154827808) (lf 69825498701903) (lf 69827243532351)) (node (node (lf 1053944579064430754) (lf 16108052592) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 876635) (lf 1099004218327990436) (lf 3293467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13423a3c6410e8d 0x257a50cc3bf0af6 0x237250dc9590c66 0x1cec3c34a1d861e) (w 0x288624b84d2943f 0x288e3ae86db0969 0xd561aa835b03fd 0x82512c6db0f0d)) (q (w 0x1752513c06900e2 0x1ba43ba4a298f6a 0x168c26f47758ef2 0x1bac30147798e4e) (w 0x20240d145fd8bfa 0x180e00687cf0fa2 0x1892515c2510131 0x1e12516c6f70e02))) (q (q (w 0x1bec3cb4a2f8cf6 0x1b7415b4a318dea 0x16642c784109467 0x28de37184d2946b) (w 0x130e26586ed0985 0x1c443b786fb0989 0x28e614282b68997 0x28ee38887490edd)) (q (w 0x138a51ec497096d 0x29060838a3f8e4e 0x290e07e81030041 0x138627086f509cd) (w 0x131a522c5910792 0x29260778a478766 0x292e4bd82e51221 0x250c4a386631275)))) (q (q (q (w 0x293e378876e949b 0x294616d82d91221 0xd4e1a9835903fd 0x2772529c5d90c25) (w 0x24ba52ac5110a1a 0x29664868a5785c2 0x1dca52dc5071269 0x131252ec7490f52)) (q (w 0xb8c5254a5f81da 0x298e449884894c3 0x292c53082e1124d 0x2996281891a9497) (w 0x1d243b94a67922e 0xcbc3898a5c94d3 0x29b624b84d094d7 0x1cda537c7070e6d))) (q (q (w 0x1ed42e74a718e16 0x29d60c0859b14e7 0x29de16d82df124d 0x1dca53cc17b025d) (w 0x29ee3d387490666 0x26ba53ec36b03fd 0x1cda53fc50d0a0e 0x169c51f4a818f46)) (q (w 0x24dc49a89490946 0x2a1631986be9507 0x2a1e28684fb1381 0x25aa544c3d100b9) (w 0xb4c4a54a8b8a0e 0x243a547c911151b 0x2a4654782d105c2 0x1392549c3cf0c51))))) (q (q (q (q (w 0x1cec3c14a95879e 0x2a662ca84e2952f 0x134454dc6db0f05 0x2a7e1d584c0953b) (w 0x25ba550c4970971 0x1cec3c24aa38a1a 0x24341728944954b 0x1dc2554ca77154f)) (q (w 0xf442734aab8e92 0x297a273c7270b4e 0x279c0ff4a5f8e32 0x6960c981a50356) (w 0x2542556c3d109c1 0xd143c34aaf8a0e 0x29a2559c73b1563 0x18c44e94ab58f4e))) (q (q (w 0x2ae63f980f8956f 0x2aee46e82e51181 0x2af646180ed1199 0x2afe46382e11181) (w 0xad2560c2850545 0x130a11ac239046a 0x122c2ea42398756 0x2b1628688d09587)) (q (w 0x2b1e38e872113a1 0x2b2648b80ed1219 0x1fe2565c6630ee9 0x1c444dd47dd8fba) (w 0xb8448647f98e0e 0x2b3e5288a58959b 0x26fa568c7111269 0x2b42569c94901da)))) (q (q (q (w 0x3b44dc4ad18e26 0x19ec5424ad59286 0x207c436884e95af 0x7fa56cc1ed0802) (w 0xcc43228adb8d2e 0x112c54e4add8652 0xf44010444b888e 0x2b7e3888772953b)) (q (w 0x20860f687e11041 0x1312570c6ed09c9 0x28942684ae38946 0x2b9e3a681fe95cb) (w 0x1fd2520c5a71481 0x19ec3c447f5911a 0x2434169892c95d3 0xb6c165890e95d7))) (q (q (w 0x2312575caeb15db 0x2bc64608aef85a6 0x2bce1f6842707dd 0x823fdc7e10ff5) (w 0x256a4d1c9071346 0x258257ac92105a6 0x273257bc2d305ca 0x139257cc4fb0a22)) (q (w 0xd840ff4afb87a2 0x24e40c3892e86c3 0x2a761cc8a9c95fb 0x2ab257fc70309c9) (w 0x16542704b018b16 0x24aa582c3d11607 0x1d043c34b0785ca 0x2c2e3a585329613)))))) (q (q (q (q (q (w 0x12e2586c5650b95 0x207c0f64b0f8dc6 0x1c442b18ab4903f 0x5ec2cd85d29623) (w 0x246c17289dc9627 0x2c5e29385ce962b 0x104258cc4590d51 0x115c58dc521085a)) (q (w 0x1e2258ec5d30baa 0x9c436b4b1f8cf2 0x28942694b218cd6 0x23e44c38a429647) (w 0x23dc5214b25820e 0xc743b04a439306 0x19343b14b278a96 0x2cae14282a09653))) (q (q (w 0xeac1f884290985 0x12942538411144e 0x19dc36887c8944f 0x14842af85250f42) (w 0xeac1d883df0822 0xe6451384c7098a 0x3ac0728020944f 0x289e1cc8a27165b)) (q (w 0x2742597c077025d 0x2462598c9cb0f56 0x19345984b3385ca 0x2cc63b087630e76) (w 0x131259ac3b9098d 0x2c6e59684c71636 0x7e4295878f0ea9 0x2c6c2714b2d83f6)))) (q (q (q (w 0x1cec3b04b378946 0x2cee1a282b49673 0x289a59ec3111671 0x188402d81950796) (w 0x2cfe4488816944f 0x2d0606f81ed0fda 0x1f9a5a1c3b10bfd 0x2cfe04181ed167e)) (q (w 0xad25a2c6e30541 0x298c4404b47867a 0x2ac25a4c6890802 0x2d3659d8b4b8dba) (w 0x1d243cb4b4f8afa 0x206c44687d496a3 0x88433a4b53801a 0x7fa5aac5f90bfe))) (q (q (w 0xa7a199c32b0666 0x22344254b57850a 0x2d6e36c85ee96b3 0x17e25aec57d09a1) (w 0x19bc2fd4b5f8cde 0xa5c3a6870496c3 0x2d9637082b496c7 0x1f7a5b3c2850569)) (q (w 0xa4406547df8fc2 0x12d436f85ec8fc3 0x2dae149870496d3 0x2db625a839f0bf1) (w 0x1c125b7c3bd14d9 0x1cec3ae4b718a5e 0x2dd61a28b6696e7 0x12da5bbc74b0e09))))) (q (q (q (q (w 0x2dee2a28b7981b2 0x1e5a5bec3bd16b9 0xc443b04b7f8b4e 0xa1418882a09703) (w 0x113c33684109707 0x2e161cc86d50d9e 0x2e1e36a821b0d99 0x2e2638584ef0e6d)) (q (w 0x1c2c5c5c5050e6d 0x2e3e1888378971b 0x2e463668b870ced 0x2e4e11f81db03a5) (w 0xdfa5cac75103fd 0x19543af4b978622 0x2e6e358875e9733 0x16fa5cec46f0b79))) (q (q (w 0x150c5c04b9f88c6 0x1f540064b818e76 0x1c242fc47d58fae 0xa8c37184b68faf) (w 0x2e8e5a789189743 0x1d725d2c8211115 0x94c1be4ba7883a 0x2eae0e381fe9753)) (q (w 0x7b25d6c64d0eb9 0x1b741504b5396a6 0x2ec614b8704975f 0x1d7240dc81b03d9) (w 0x17b25d9c4b70db6 0x212c2004bb58db2 0xc9e19381fe9097 0x12d45dbc6db0ec1)))) (q (q (q (w 0x2d8e2558b629773 0xa625ddc5450979 0x19c42fd40c7818e 0x2efe36e8786977b) (w 0x1f3e3e887cf0019 0x29b23e8c5450b71 0x3cc26b4bc18afa 0x2eb639d8bac9787)) (q (w 0x2e525e2c3171189 0x16843d04b958c92 0x12b43824bc78e9e 0x25b459d89d09793) (w 0x2f362ba85b89797 0x1b6c3eb839f0969 0x1d8c3b089c30c96 0x7244884b319662))) (q (q (w 0xdf435985be979f 0x2f4e3a4879897a3 0x13525c9c1951725 0x15144624bd5892e) (w 0x2f665bd88c697af 0x8ec34483411749 0xae25edc7830f0e 0x12545ae4bdd850a)) (q (w 0x2f861dc85fe97bf 0x1d825f1c3690f41 0x1ff25f2c2a10dba 0x152c46047fd9122) (w 0x1e3c29585aa97cf 0x334264478f88ae 0x24642be892a97d3 0x129c14a870497d7))))))) (q (q (q (q (q (q (w 0x2fbe1b187a097db 0x2aa25e7cbcf1295 0x144439b4bf18e62 0x3642a28a3c97e7) (w 0x2e8e5d1890e97eb 0x24aa5fbc0750151 0x1cdc17287a31746 0xb541e7871f0a22)) (q (w 0x2f044b54ba38372 0x289c4958ba312da 0x74c0f781fb048e 0xb941718b930f46) (w 0x6541e785110e6e 0x16b402d83bd0e3e 0xb944944ba385aa 0x1c125d1cba317f3))) (q (q (w 0x2d1a5fdc13d0192 0x258c5a3c2850372 0x1e842ba8b6e97fb 0x285a5b7c9cf17fa) (w 0xf3c4e78b6f1782 0x1ba4383870b137a 0x1c7c5f882d51746 0xa825b7c621077a)) (q (w 0x2ff618e8ba381b2 0x2f2a5ffc0cd096d 0x4f25e5c953050a 0x2f2c27184a90956) (w 0x7e4124824702ce 0x144417282e303a6 0x2f2e02d81950372 0x1c7c2ba857d05aa)))) (q (q (q (w 0x231455888c69803 0x2cb4382828317fa 0xb8c0e98bcb09b6 0x1d5c02d819505ca) (w 0x2ac44b64b2d8e76 0x1cec596895305c6 0x1c7c6008bc105aa 0x2dbc399861f077a)) (q (w 0x2f2e3aa8bfa965b 0x2dc65e5853116e1 0x9241238167018e 0x74c0fc81fb1797) (w 0xa6c02d819505ca 0xb8c558896a97f7 0x65427e8b3712a2 0xb8c5a7896a966f))) (q (q (w 0x144458d8951135a 0x6e459b85ab0a52 0x16b402d8399032a 0xb940e94b1b88ae) (w 0x2fec58d81fb166f 0x16c38f819505aa 0x1cec39987570c3e 0x138a58dcb2d16de)) (q (w 0x27242848b4f8946 0x7e45e54bfb936e 0x65416a82e503a6 0x1d5c30f805b0e3e) (w 0x15d42be8bfb16de 0xa6c38f8b2d1636 0xa645b84b1b8e66 0x92412380fd02c6))))) (q (q (q (q (w 0xb9409181d303f2 0xa6c3ab819505aa 0xbec17c8704965b 0x16c38f8b2c85f7) (w 0x2c6c3998b6f0c3e 0xb940fc81d2965b 0x41407e87050532 0x115c3c785ab0a52)) (q (w 0xa6602d819509ba 0x2cb40fd8105166d 0x1c7c0ca8b1b0532 0xa6c2d6861f00b6) (w 0xc6c3af42998e66 0xa6458344dd8caa 0x100453188668533 0x2cc22c4c5890a53))) (q (q (w 0x16ae2a1896d0622 0x226a3c7c75117dd 0x1042531c17102de 0x91c0548483178e) (w 0x1dc0fd823f0492 0xb9416a81d28493 0xf2c12481951637 0x188402d83990e3e)) (q (w 0x5a414c8a630493 0x2cc607984d4965b 0x92614c81770491 0x125c5b8cb7b11b5) (w 0x16fc237889a9797 0x2f2c24b854316f6 0x1ebc2d58b2d0492 0x187c5b782990f56)))) (q (q (q (w 0x2cb65fa88c68493 0x16aa5e5c31d118d 0x92430f8b6f165a 0x1342124c2990f5e) (w 0x289c48b45ab8db6 0x74c0f781fb048e 0xb945c987350e66 0x16b402d871f032a)) (q (w 0xabc12482990f5e 0xb54172890e8493 0x2fc41e782490533 0x187e0b788c28493) (w 0xc9a39ac3171185 0x9ec5fb4327865a 0xcdc0f9833a865b 0x16c0ca8b36866f))) (q (q (w 0x1e643748bf28677 0x289e5c689168f5f 0xb7c5308b3d1219 0x71c51385430e62) (w 0x1c7c12482d50676 0x71c3d7892b16de 0x92416a833b048e 0x2c6a0e3c6210e3e)) (q (w 0x65458387af048e 0xc443af424980b6 0x1c7c31082488677 0x18862ca85cc8493) (w 0x23823d7c55111c1 0x1c41f84a2781b2 0x2c6e25184c694c3 0x71c58ac7311629)))))) (q (q (q (q (q (w 0x9261248b070f5a 0x59a59bc55111a1 0x2dbe1af810f026e 0xc745f7c5510ec1) (w 0x1b5421586ce97ef 0x184c36c878a97f7 0x300636f86128f17 0x1e0a601c5511479)) (q (w 0x154425b4c058cf6 0x302627983ec980f 0x302e38f85dd0c51 0x137a606c69d03fd) (w 0x162c26f4c0f8b22 0x12ac2724c118952 0x1e6a609c72f0226 0x176430a4c158b36))) (q (q (w 0x306639d8bee982f 0x2b6260dc4590d4d 0x185a60ec6850d0e 0x17743124c1f8dbe) (w 0x308e36c86129843 0x1594612c47f0ba9 0x24cc4a08a34984f 0x30a62ca85d2946b)) (q (w 0x30ae23c85910ba5 0x1352616c64d0ebd 0x13ac5a74c1f983e 0xb0c02b81d2985f) (w 0x198c3b842c3848e 0x30ce02786289863 0x1e6261ac0ed098d 0x1c943144c378df2)))) (q (q (q (w 0x30ee395862c9873 0x30f638c84a31869 0x3261fc42b0ba9 0x1c9431247df8fbe) (w 0x310e2c584e09883 0x18a2622c59309c1 0xd40554c478e56 0xd861b383609893)) (q (w 0xfba1b3c48b0dad 0x164c51f4c4b87a6 0x313e33d86ba989b 0x1dda628c5d90c2d) (w 0x2442304c538e72 0x315e5ca879898ab 0x131262cc48b07dd 0xeb42fc4c5b8ac6))) (q (q (w 0xca40ff4c5d8cca 0x3646034c5f8662 0x318e2ee862298c3 0x258a632c3d318b1) (w 0x1a5c5ca4bc5978a 0x1e6a633c79f0f36 0x1b7439c82b7067a 0x10045ac883698d3)) (q (w 0x319a635c3a916b3 0x1c94347878f14fa 0x31b637c860094fb 0xd8c3cd4c6f8ede) (w 0x1e7a638cb9503fe 0x28aa3cec79d0de2 0x654161479f88be 0x1d5632487548587))))) (q (q (q (q (w 0x1a8a354c6450d51 0xe641ee46a38c8a 0x1a9632286a487bb 0xeea257c39b095d) (w 0x13cc52243bb872e 0x74e0ca81d29457 0x7520ebc19503ad 0x191435341d5832a)) (q (w 0x19ce32186728d4f 0x19da33ac6430ce9 0x64c0da46778c86 0x6ce0c981b2836b) (w 0x2c620dbc193036d 0x1c845c44a458c8a 0x31e17c80c69633 0x306a17cc4f11879))) (q (q (w 0x18ec3304b898c8a 0x197e31d865e8cc3 0x6fa32ec63b0cb9 0x6340e041bf831a) (w 0x7061c984a0831b 0xf121d4c38f0751 0xe441e343c58722 0x128631e868a878f)) (q (w 0x1a321d3c38f074d 0x18f4344468b8c7a 0x176e31f85da8d13 0x29ea0d1c18b0345) (w 0x45c273468d8e26 0x29ee3878b6089cf 0x2ef25a1c7151685 0x1c545f04b618e1e)))) (q (q (q (w 0x2f8638c8c34977b 0x2c7260dc70f18dd 0x7d45c24b1d872e 0x112e2c1844a970b) (w 0x180a60ec63d1839 0x1f6c00646038316 0x1f4e3e9800c8fb7 0x7b2006c7d90019)) (q (w 0x20640f647d9902e 0x7b640e81ec902f 0x100240cc8470801 0x2134200481d9092) (w 0x21264278400908f 0x702200c8510801 0x21cc2ed41c190b6 0x213e43b85da909b))) (q (q (w 0x176a428c8750bb5 0x22543a345db90e2 0x21c644c874690b7 0x1d1a439c8970e8d) (w 0x22443ec4747911e 0x206644888188fb3 0x1d1a2edc8910bb5 0x224c3e947479122)) (q (w 0x205e44988168fa7 0x1fba40ec8931039 0x223440547ef911a 0x204644688109017) (w 0x210241bc88d106d 0x22344264841911a 0x21d64438884909b 0x215a41cc8871071)))))))) (q (q (q (q (q (q (q (w 0x221c0064857910e 0x7b644381ec801b 0x1fc2423c887108d 0x21b43ff47f190da) (w 0x20ee436883a8fff 0x218a421c86d1085 0x21b4435486390da 0x1f6e43687da90d7)) (q (w 0x20c2424c86d1091 0x20cc40048319066 0x205641988149003 0x20923f5c8330fd5) (w 0x266c01048259066 0x102620480209067 0x821cdc39b0041 0x26640104397872e))) (q (q (w 0xe361c6802090db 0x821ccc3990041 0x1014010439d873a 0x103e2078020880b) (w 0x8243bc9150041 0x260c0104885931e 0x22364b48020910f 0x82447c9a70041)) (q (w 0x267c01048919356 0x22564c380209127 0x8244bc94f0041 0x262c01048999326) (w 0x24ce4998020922b 0x82454c8a90041 0x7c20840219196 0x232e47a8410803f)))) (q (q (q (w 0x104200ac0150821 0x240c465401b8036 0x20ce48188328823 0x21b2063c197018d) (w 0x23cc1c6486d9202 0xe760cc839c871b 0x2142427c191109d 0x6442ed48518322)) (q (w 0x6460c8884c8bb7 0x2212426c8e510ed 0x23dc443487791fa 0x221e477888c910b) (w 0x2242446c909111d 0x2414449488f9216 0x224e47c88949123 0x226244ac8eb112d))) (q (q (w 0x23ec48a489791fe 0x232e47489329133 0x8244ec89d1151 0x192c3004021917e) (w 0x131c29a86ff0ec6 0x3192454c7150986 0xecc1cd48f580d2 0x158c26284c3094e)) (q (w 0xc4446f49158e22 0xa1c5a94933861e 0xec41f8494f8512 0x7c4d149698916) (w 0x260e50180150036 0x261e24583b507e1 0x18a24c5c30f06fd 0x264e0e4898f8e5a))))) (q (q (q (q (w 0x1b5c3a682710669 0x1c3c33187750ede 0x16342cb801a9333 0x267e11287729337) (w 0x10bc37d89a78ce6 0x132c38884c50986 0xe7c26344cb8ac6 0x213261ac4951357)) (q (w 0x2b6261ec0e501d6 0x17c431d8207083a 0x1a3c3674c658bde 0x250c33d893c98df) (w 0x31d612f837c98e7 0x31de4a186351275 0x31e64f786351421 0x31ee4ab863512bd))) (q (q (w 0x31f64f68635141d 0x31fe318863513e9 0x1dba39ac3110e69 0x11e42e549a7934e) (w 0x129c1cb4c818b2e 0x269a641c4c314be 0x28ec3a484c1085e 0x17b2642c5630e22)) (q (w 0x3fc4264c87873e 0x72431240ff8212 0x322e11086729913 0x2b9a646cb0f0541) (w 0x2b9e3ba87730436 0x7fa647c7490f35 0x2c22648c27304d2 0x11a42004b098af2)))) (q (q (q (w 0x1bec2724c9388ca 0x212443e8660992b 0x326620e84bc992f 0x12e264dc28d056d) (w 0x14dc25a4c9d819a 0x32862bc85b8993f 0x1c9c6474ca38a6e 0x1dc42198672994b)) (q (w 0x32a604880a6994f 0xc9619281ed1051 0x1ea42d3835d1949 0x328629d8ca09957) (w 0x1312218c4310111 0x169c26f4cad89da 0x39c077838c995f 0x32c61e4877881df))) (q (q (w 0x260a659c567153d 0x184a65ac5a50b3e 0x221a65bc5d90cf6 0x32e600a801b003e) (w 0x223a65dc6dd0569 0x32f650580150036 0x323a65fc06d0155 0x14d425b4cc18f52)) (q (w 0x331632586b89987 0x16fa663c35d0715 0x18f435c4cc988d2 0x112435c4ccb8c76) (w 0x333e08b8aac999b 0x26344d2864d0bd9 0x2812668c38f072a 0x334e31d86410ebe)))))) (q (q (q (q (q (w 0xc8266ac73b1859 0x7b44164321904e 0x1312413c2e9069e 0x19043ae4cd7819a) (w 0x336e14586e499b3 0x1d8266ec5a509c1 0x33861858cdf8e7e 0x268a524c7191491)) (q (w 0x1e12671c111022e 0x12d2672c22f0462 0x197a673c393071e 0x21f2674c81910f6) (w 0x18ec6744ceb9092 0x32ec6724ce9840e 0x214a65dc22f045a 0x137a429c4711032))) (q (q (w 0x197a676c72b079e 0x1f7c41e4cef840e 0x33c61c78027074e 0x33ce25184ed09c5) (w 0x323a67ac7a516a1 0x18fc2f74cf786d2 0x8bc11682ba99f3 0x336631d8cd899f7)) (q (w 0x1d8a67ec5d90dc9 0xe845b44cff840a 0x337e1828cde9a03 0x305a681c0450c2d) (w 0x17ba682c231045a 0x11243094d078bb2 0x10c6814d098886 0x1c9c2d3879a9a07)))) (q (q (q (w 0x252c685c74906d2 0xe9a686c97d12fe 0xf3c6234d0f882a 0x344634786d4988f) (w 0x11c2689c5d90bd9 0x17d268ac3fb07ee 0x32b22fac41b0842 0x208443f4cad8946)) (q (w 0x1e0a677c63b19de 0x1e1a68bc6410c7a 0x25e268cc3410e86 0x284268dc7a50f52) (w 0x346e68d897f0f7a 0x285a68ec4b319e1 0x346c507897d0f66 0x347e21085ec9a37))) (q (q (w 0x188a690c48f0da1 0x34963478d23879e 0x1e0a693c5d91a05 0x34a62bf85bd0882) (w 0x1b9267cc63b19f1 0x1d663ac85e38bc6 0xe5a5dacbb50ebd 0x6c43b4d2b807a)) (q (w 0x1002696c015003e 0x81c67f4d2f883a 0x34c620a84b499ff 0x1e6c3d0868f0f99) (w 0x34d634787a09a67 0x34de25184ed1529 0x34e6393868f0c55 0xb12695c1931a55))))) (q (q (q (q (w 0x15d42704d3b8232 0x34fe041814e9a7b 0x138a65cc9771971 0xef469e4d418e06) (w 0x18ec31f85ec9a7b 0x35163a187849a87 0x15ba6a3ccf31301 0x131a6a4c4c7085a)) (q (w 0x1e945344d4b872e 0xe626a7c7131a9b 0x10645114d51803e 0x21f432e4a23882a) (w 0x222c3444d539092 0x321e64384c89aab 0x18926abc68f0c49 0x224a6acc693039a))) (q (q (w 0x272400f80150036 0xd4641683509ab7 0x1a3c27486ff0c45 0x152c46e482d879e) (w 0x357e37c87a09abb 0x34e441686230586 0xb0e1e7872b0d1e 0x1382416c4990969)) (q (w 0xada671cce3196a 0xd5462b4b4b9696 0x315e3d9827504d6 0x34e627684a319d9) (w 0x55605581550149 0x1dc26b0c3cf07dd 0x179c3ae4d638e9a 0x19ac3b84d65896a)))) (q (q (q (w 0x34aa6b3c1ff0666 0xdac6334d2b8036 0x152c18b87609ad3 0x15fc2bc88489ad7) (w 0x15fc2bc884a9adb 0x327e24c8c9e9adf 0x32f6505801f1979 0x35c625184ef0989)) (q (w 0x26a258cc7ab1631 0x169465c4d738b4e 0x152c2dc4d758b3e 0x9d413581fe9aef) (w 0x13a437f862884eb 0xf241e88d509af3 0x7c00d88909aa3 0xebc1f84d7b93fe))) (q (q (w 0x137a6bfc4831afb 0xfb26c0c3c90b4a 0x10426c1caf30776 0xe741cc819716ee) (w 0x2d2e1a28b4a9b0b 0x18a4311824b03a5 0x35fe0368d7e9b0f 0x3626032848f07dd)) (q (w 0x362e1f7803107cd 0x1a926c6c3bb07cd 0x32945a88d8f849e 0x364e02583e89b23) (w 0x1b41d7848307d1 0x3656255839a80db 0x2e540ff83630f31 0x2e42136c27704da))))))) (q (q (q (q (q (q (w 0x159c51d42778d2a 0x23c0534d978cd2 0x1a5c1b587989b33 0x9b613686d49b37) (w 0x367638e87ab0e6d 0x12826cfc43f0b11 0xdf26d0c1bb174a 0x339c4c04d059a0a)) (q (w 0x36962d387a09b47 0xf12684cd090b79 0x20ec43e4da7808e 0x9c6d4c65d0752) (w 0x1d8a6d5c4b70422 0x1cf43b04dad8cb2 0xd0c0dd82b49b5f 0x36ce0de82b89b63))) (q (q (w 0x36d6220843d0c25 0xac0534d099a12 0x96c1bf4db78152 0xf040de86169b73) (w 0x36ee32587628783 0x188a6dec59d09bd 0x1c9c6924dbf8d1e 0x188c12486249a4b)) (q (w 0x15b2124c71d0ef6 0x6d22b6c573080e 0x1fdc07c41b58762 0xac0444573801a) (w 0x1f42015c0a70152 0x15444604dc182de 0x371623985d29b87 0x93404c4dc78b32)))) (q (q (q (w 0x163c04cc16102be 0x116c1ee424d8816 0xcc21a80889b93 0x10d605180a90432) (w 0x131a6e5c45707b9 0x1a44264dcd8e16 0x37463948bd29b9f 0x374e07e81031099)) (q (w 0x13426eac7bb0edd 0x158c2614dd78aea 0x376e331876e9bb3 0x315a6eec64d1769) (w 0x2a6262bc7250d1e 0x30ca54cc4f7020e 0x199436b4c33809a 0x378606c88c09bbf))) (q (q (w 0x378e460854b1251 0x37726f2c1011099 0x4342714ddd8622 0x247431a89249bcf) (w 0x37ae3d48bd29bd3 0x333a6f6c0690735 0xecc0da4def8aea 0x359639d8d64836b)) (q (w 0x37c63e788350751 0x247c6f9c6331249 0x188c0e386249beb 0x37de2ee85fa838f) (w 0x13926fcc5dd0fad 0x6d42614dfb8946 0x37f612986ba836b 0x37fe38f85dd038d))))) (q (q (q (q (w 0x1302226c44b0899 0xec42604e018946 0x13fc0da4e0389fe 0x38162b18774836b) (w 0x381e2ec862f0bdd 0x382618a8cff06fd 0x13cc705c48b0ba5 0xe8e1d184bc9c1b)) (q (w 0x383e28a851b096d 0x33464c6863519a1 0x1efc4d4873b1349 0x384e2e78e118f6a) (w 0x26a270ac2e51225 0xec2624e17868a 0x386e3858e198982 0x31d270ec54319cd))) (q (q (w 0x2f41c64e1f868a 0x2e6e5cd87849c43 0xe4c711c2850dc9 0x15144644e25872a) (w 0x38a65ae89a89c4f 0x3702715c16f0b71 0x15446734e2d8afa 0x38c634b879c9c5f)) (q (w 0x38ce3ce825102c9 0x2322710c0eb1c41 0xb644984e3596f6 0xe3c1c984b89c6f) (w 0x38ee17089129c73 0x38e671c80d91191 0x184a71ec9811262 0x19e434789910c62)))) (q (q (q (w 0x1b9439d89a90f2e 0xe4c1c88cd1133a 0x38fe4c68757072a 0x297a720c50d0b9d) (w 0x38bc4644e438a06 0x13cc2e54e459302 0x38d44984e478916 0xe4c38887131302)) (q (w 0x389c6d14e35934a 0x1312725c9811c93 0x392c7108e4d8a0e 0x38d671a85270a5e) (w 0xa14150830f1191 0x3340778e4f9262 0x39460f6885a81df 0xd0c1a2833f0406))) (q (q (w 0x5bc1bc829f06fe 0xff44ca88f1061e 0x385c1bc4e53850a 0x39560b788c89c2f) (w 0x2642077c0ef1c99 0xd1431889a914fa 0x265c47983790bda 0x198c4c68395071e)) (q (w 0x1dbc17f82250c96 0x14b429887bb0ee6 0x18d42f64a7d8a4e 0x385a726c395071e) (w 0x1ddc3b782ff0f4e 0x26142c384d09c2f 0x26a44108ca510de 0xd0c1a2833f04ba)))))) (q (q (q (q (q (w 0x1dac1bc837f067a 0xe4c1fc839105fe 0x1dae1fe899511e2 0x2a401985c9025d) (w 0x4e4047838d0142 0x13540798075030a 0x1732050c3930722 0x123427985c982fe)) (q (w 0x229c0ff80a1130a 0x94c12f89130276 0x1dcc4d4834506fa 0x2634338876b156a) (w 0x23cc70b864b1c9a 0x149c2968531132e 0x38d44c48a7d133a 0x51425c40a1934a))) (q (q (w 0x1734281898119ce 0x23240b588a7091a 0x149c296838f0726 0x12342e6476b82d2) (w 0x14bc71084c494fb 0x5ac4644e178a4e 0x26243b580a09caf 0x5ec72040a19c6a)) (q (w 0x1c443898e3c8ed7 0x26844a689a50142 0x28671d89671c2a 0x1b9271ac64d1c99) (w 0x2ff44644e598e76 0x38fc72dc7151302 0xa14373852d0a62 0x396c6684e5d929a)))) (q (q (q (w 0x26a472e87b1133a 0xe4c14286e50e76 0x2843ab894d072a 0x391272dce151342) (w 0x28472d89310e32 0x397616d89129cb7 0x260270bc5031c2d 0x2844648e171c5e)) (q (w 0x26c59f4e179cb6 0xde41bf83430137 0x16fc0a78cdf1c12 0x3954464854b062e) (w 0x259c0508e171312 0x144ca88f11c76 0x286098894d07ea 0x53c704809b06fd))) (q (q (w 0x152c0b783170b7e 0xfd4002899511e2 0x26443928d348137 0xe444ce84a10c36) (w 0xfd64d4839507f2 0x2322250c077114d 0xcfc1a181310136 0xe4c1c88b30967f)) (q (w 0x1f4189814a9663 0x216c3f681ed01c2 0xac43728e530e8e 0x23c41c9839109aa) (w 0xe540058005132a 0xd0c098807d87fa 0x1f2070c33f068a 0x1f619f83450686))))) (q (q (q (q (w 0x97c12d8ba507e9 0x3ba0a5c99511e2 0xf2c31140ef8e22 0x34d6392869b174b) (w 0x38659f80e11191 0x32400f856701dd 0x141c09740ef932e 0x244077838d00d6)) (q (w 0x384453817702ca 0x2cfc4d28b31067a 0x23240b789811c42 0x3861c983911bae) (w 0xfd412e830d06fd 0x1fb443a81ed01ba 0xacc372874710b6 0x15142d885750562))) (q (q (w 0x1d246d18a6d09aa 0x12c470e8aa1134a 0xd1419f89a901c2 0xe4c1c8833d0686) (w 0x2c002899511e2 0x3861fe8395071e 0xc3c077ce5d1261 0x1e5a1fac3791192)) (q (w 0x2d723a3c7250d1e 0xfd243ac3930722 0x2844b38e5501c2 0x8b45a040e1929a) (w 0x1cfc0b785b119fe 0x1b941bc83770542 0xe4c142831116ce 0x2c002899511e2)))) (q (q (q (w 0xc5c4644005872a 0x1b941168e5087eb 0x24c41428b670602 0x23c41c9877b1cba) (w 0x8141fe8395132a 0x206a59fc37d06f2 0x28e418080fb0fea 0x2c004899511e2)) (q (w 0x81465d80ef0013 0x336a005c37906fa 0x1fd61ca839305d6 0x2d0625184f11481) (w 0x2cfc70e8cdb9302 0x2e4c2800b1352 0x351c59fce2719cd 0x26a46b98727020e))) (q (q (w 0x262472a800b068a 0x2624070898512ce 0x118c2e6400b929a 0x173423f801481c3) (w 0x13dc08385951456 0x348a67fc997071a 0x1ec4894d478e56 0x2f4060812f1c2f)) (q (w 0x33fe0bd84f719fe 0x39461c9839109a9 0x3340758aa11301 0xe3c2868071025e) (w 0x26140bd8e5101e6 0x396e050800b19fe 0x161c372886b10e5 0xde41a2833f0562))))))))) (q (q (q (q (q (q (q (q (w 0x368c7178149028a 0xe3c1c983f91542 0x13444c083fd072a 0x16b41c983910293) (w 0x4bc03d82e68563 0x232415885031906 0x3cc72d838d017a 0x261439888f31ca2)) (q (w 0x259c005817b19fe 0x368a158c94d0142 0x1e721fec5350a06 0xe3267fc6950b2e) (w 0x11e4717c01f002a 0x2c4a72dc9970852 0x38940774e5f8f62 0x26a42b189a50e76))) (q (q (w 0xac41fe8e5b1cbe 0x396e4a680a10016 0x364730c30f0541 0x339a732c2851cc7) (w 0x396c4c08e678a6a 0x6c41734e5b8562 0x19d437f8601035a 0x4f41dc81f3098e)) (q (w 0x28638a80a1071a 0x324734c3b1098d 0x38d44c687150142 0x26042b18561134a) (w 0xac41fe87311cce 0x2e72d899d0016 0x26040748e651261 0x2f4710838d1192)))) (q (q (q (w 0x2e4a689670016 0x22a2050c2210365 0x184c4c842b18762 0x2e71d800a87fb) (w 0x368c2868e271311 0x2622710c5071302 0x389e4c081871c92 0x384a54ac72b1529)) (q (w 0x11447174e138b26 0x17542e784c3084e 0x39264cb81870a06 0x1e7272dc59b0f39) (w 0x39ae34a8e678b52 0x1dc26c6cd8b1b19 0x19c438787490662 0xe4c39c86e49cdb))) (q (q (w 0x202c0d14e6f872a 0x39ce18e82a09ce3 0x2d0a73ac48b0b99 0x1c4462d4e778bba) (w 0xab438085fe9cf3 0x39f63a48d9a9cf7 0x2c73fce151341 0x1c8427784e28017)) (q (w 0x2cbe0bb8b2e9d03 0x1cda540c71d1501 0xd141bc4e838e3e 0x1c1c2808c5a9d0b) (w 0x131421684c69d0f 0x35266a484c49d13 0x98a745c27b0155 0x19e43094e8d9046))))) (q (q (q (q (w 0x165426889849d1f 0x3a461c983910aea 0x15d42cd8ab31351 0x118c29a85cc9d27) (w 0x137c02c84e29d2b 0x3a6621786729d2f 0x3a5a74dc3d709c1 0x3a7639084a309de)) (q (w 0x188c0e7845d0d4d 0x114400d4e9f8c52 0x1144254801a9d43 0xfbc57984e509c2) (w 0x13402b872109f2 0x13d43e08736809b 0x198c2fd4ea38e42 0x3a9e02b84e49d4b))) (q (q (w 0x17ea754c7090e6d 0x16642e54eab854e 0x5ec08181649d5b 0x1e5c6c7879a9d5f) (w 0x17e2759c71d1d63 0x9ec36a4eb58762 0x3ae62be8ab29d6f 0x53275dc0cd0541)) (q (w 0x23242a5831d02da 0x22c0668931114e 0x5e40b2812f05b2 0x1344079857506ba) (w 0x38744c085071ca2 0x269403483930722 0x259c43a89a90f52 0xc5c03e414d8262)))) (q (q (q (w 0x26a03ec37f06fa 0x1e944d2854b19c2 0x1f412f8255133a 0x2cbc0b488a71192) (w 0x3cc43a89a9025e 0x26e28384b11ca2 0x26c06680ed1c9d 0x2c0a681311c96)) (q (w 0x26e0058069129a 0x16e20a6c7151cd1 0x128c26285351bde 0x169400d4e4f89da) (w 0x32ce3888cb29cd3 0x4f275ec4a309da 0xc92298c74d0a62 0x1fd410285450012))) (q (q (w 0xdf41bc8ce71976 0x261a2899511e2 0xc3c49880ed1c9d 0x23244c0834506f2) (w 0x261400489810e22 0x1f1c004ce550eae 0xc964d485ad06da 0xe3c1c98c9d025d)) (q (w 0x42c27d806902f2 0x13842968e688feb 0x13c464ec3d11d7a 0x42c4cb87f51302) (w 0x389471b47f592ce 0x259c3fa89a50e76 0xc964d48985064a 0x13823fac10b1939)))))) (q (q (q (q (q (w 0x42c1e884fb1ae6 0x26c4c283250ef6 0x26e4a68e150016 0x2692192cb3f19b5) (w 0x24c4712873b0fea 0x26a44cb84f105b2 0x1a40974325864a 0x389c0668e210feb)) (q (w 0xe4c19289810972 0x6a192c10b071e 0x297c1eb8e890a4e 0x24c427080ed0e32) (w 0x1cec5598e250aea 0x13c4251810b132e 0xf5c00489a487af 0x2d044d44009899a))) (q (q (w 0x2619289670012 0x392a192c06705cd 0x264a6800b0012 0x6a1ebc0671225) (w 0x5942938567012e 0x259c388835d0ee6 0xbfc18e830f134a 0xa1471282a10e72)) (q (w 0x33407689311192 0x32760818997025e 0xde40d5830f1261 0x6e4159898d03c6) (w 0x2644309861b0c62 0x97c4ce89130d1e 0x229c33c807d04a6 0x5dc4b3879d1192)))) (q (q (q (w 0x32740b4817902a6 0x39444c08131072a 0x15d45ae89a907ae 0x1f61c9839109a2) (w 0x4c629785270989 0x2cfc4c0850700f9 0x26840058009130a 0x2604d894d1c2a)) (q (w 0x390a03ec5a5199d 0x89409e83350a5e 0x14c43b9876f05ea 0x26e1b687110ac6) (w 0x54e12f816b06f9 0x15d42e6848d114e 0xf5e1c9839109a2 0xf5a59fc3d307d9))) (q (q (w 0x26741a2850302f6 0x26c3d387bb1352 0x23244a6800b002e 0x26e00489890ac6) (w 0x14b40c08b3102c9 0x317c09e8359012a 0x259c3df877305ea 0x23cc2b187110136)) (q (w 0x14c40048989132e 0x376a04dc00b002e 0x1efc72043598e1e 0x25c75743d7830e) (w 0x159409e801b05ee 0x29b42ba83d70a4e 0x14c600b89970722 0xe4c1c881491ca1))))) (q (q (q (q (w 0x2604464853112ce 0x2534005809b1312 0x375c2e7409b8012 0x5261c983911c42) (w 0xf4c2ee81cb1871 0x173c2178ea08a63 0x173a598c76f0baa 0x2caa61cc7bf030e)) (q (w 0x42c5824c9d861e 0x26c4c28b0589ee 0x26e00489890016 0x12444538e5706f1) (w 0x173c2e683170f8a 0x1dec1a2817b1192 0x149c29689a506da 0x97c1fa837e99b7))) (q (q (w 0x12344ce88a71cae 0x14b42e785cd0f62 0x5321fac17b0a4e 0xfd44d44d73819a) (w 0x39121fac9a519b6 0xfd64d283f50a06 0x15404b8af30035 0x265c09e82f71d5e)) (q (w 0x5c749850d00d2 0x262404d83f5134a 0x25340058e150012 0x2e72889848013) (w 0x2c5a04dc2851ce5 0xeb41f443f58a5a 0x19ec552452d88fe 0x2471d8966962f)))) (q (q (q (w 0x336e13c86d68013 0x3b46edc3b10985 0xa4425580ca9c4f 0x6a071c10101c6) (w 0x172a148ca2b1602 0x6c7174b018b26 0x38de0b5837e9c5f 0x38ba6b1c6631ac5)) (q (w 0x42c74d4e2f932e 0x391603889869c77 0x42c1e8852d0521 0x89c33a429180d2) (w 0x392e2ae85328a5b 0x532727c0f3025d 0x17742ff4e55894e 0x39a62cc85cc9caf))) (q (q (w 0x2a739c58b1615 0x30c2005c10701e6 0x397471e4c318e1e 0x3a4e1a283769c7b) (w 0x1e7274dce391301 0x2612750c45108a6 0x5260c381491c26 0x12940c38b311c91)) (q (w 0xa8406684c318b6 0x2694388877305fe 0x265c0a489a90e76 0x38ba0a4c739050a) (w 0x5ec2e785990b1e 0xa8406684c3084e 0xa140a48967061e 0x5ec2ea41499c4a))))))) (q (q (q (q (q (q (w 0x2620a4c1491663 0x4bc0248455013e 0x3a442e6800b02be 0xc3c15080cd02f6) (w 0x240a48e1112ce 0x232471e82850a1a 0x253472e89311c4a 0x26741588cd08017)) (q (w 0x5ec23985d30f62 0x26a4066819b0b2e 0xc7439d82a1053e 0x156c2b089a51c5e) (w 0x2324712800b0ac6 0x2534142850d1c7a 0x3962005ce5d1262 0xfba04fc3950726))) (q (q (w 0x1bec3b7414980f6 0x1c44213842b0982 0x334603883e88563 0x384639583cf0c55) (w 0x2e62709c1870ba5 0xd1415b4b99862a 0x2c73f4e3d850a 0x3926072838c8017)) (q (w 0x16fa72cc311053d 0x152c4644e7f8a6a 0x11bc25083ee9d23 0x12ac54a4eaf88c6) (w 0x361c02686289d7f 0x1b52026c3cf0e42 0x3b0e34c8ec188ea 0x3b1636b84530d9d)))) (q (q (q (w 0xde273ec7a51cf9 0x1cac6c04ec785fe 0xe4431a8cb71322 0x38544d08cb11352) (w 0x102403483ec9b03 0xec40a680eb01ca 0x23cc1e48d81131a 0xf9a6c0c4a309e2)) (q (w 0x3b261e484750762 0x1b3a765c19b0bf9 0x5bc4c546998d32 0x11d470b83ee9d9b) (w 0x13c46c0899d0792 0x36062b3855f1c5e 0x385e3d286950d99 0xbc767ce490299))) (q (q (w 0xf9c1f886ff079a 0x141c1d885f90bfa 0x3b4e1e583ee9da3 0x18c4489899100f6) (w 0x3b4276ace151342 0x3b5e23a87110cc6 0x2d743258e171351 0x3b5c4c68ed50bda)) (q (w 0xe444ce850708ea 0x26241ca838f0726 0x5bc1bc4e178016 0xcf41ae89671dab) (w 0x59c22f879c9daf 0x243b882ff1dae 0x3b663a4800b1312 0x3abc35783cb07f9))))) (q (q (q (q (w 0x1ea44b3816f0b7e 0x26a42ba80f31db2 0x192c5ae84d11ca2 0xe4c1c886351c9a) (w 0x26840058989072a 0x1a472443fd9c2a 0x1bfc1f6814d005e 0x3b442fc85fd089e)) (q (w 0x3b3a724c3b10a0e 0x114c03480711462 0x141c1f383ed08a2 0x6cc5a14e4d8762) (w 0x2f84379807b00e2 0x113c518879707e2 0x1d24726845708b2 0x392433883b10a0e))) (q (q (w 0x39243b48e290e22 0xe4c1c883fd131a 0x385c28387110a6a 0x38bc4648d81130a) (w 0x2c4c485670abe 0x42c080838c87fb 0x32c1e8838c9b03 0x385e0048d8109ca)) (q (w 0x3144309819f1b41 0x27c37285f10e7e 0xe4c1fc83910c62 0xe541c7899511e2) (w 0xa1470a89a11c6a 0x144b3409f929a 0x1e843d9833d07f3 0x2c4c485751c7e)))) (q (q (q (w 0x1c942ef8739050a 0x267404f89910d1e 0x389439d89a91c6a 0x23c64a68e151342) (w 0x26562688b411309 0x12c41c9839111e2 0x2534712873b1352 0x2652478c3fd134a)) (q (w 0x2cd24cac3930722 0x1c9c2718d8101d6 0x2cd638a84f10946 0x262419e835d07f1) (w 0x186a1fcc94d0016 0x259c4c880050566 0x1e843d986790d1e 0x26241ca83910f36))) (q (q (w 0x162ba894d0016 0x1bd415085071ae5 0xfe44648005063a 0x15d459a89851ca2) (w 0x1ce414284b1132a 0x2534712873b1352 0x23c44c683fd134a 0x16fc23788a6800b)) (q (w 0xfe40b0816902ee 0x2cd44c28e5101e6 0x2c4c480090aea 0x389439d89a90962) (w 0x12841f8461b929a 0x186c2db846308de 0x144ce85070762 0x2c4c488f1131a)))))) (q (q (q (q (q (w 0x161fe89a50a6a 0xe32250c107025d 0xbe4250803100d2 0x26140b484f101c6) (w 0xe4c1c884d10b72 0x3b400589890012 0x3604556838c8c37 0x2425180e31492)) (q (w 0x52a071c61b0aea 0xdfc39c83430566 0xc5c3b08ed706f2 0x229c464896719c2) (w 0x39440b4817702f2 0x2c4c48b5d1352 0x52e4a683930722 0x1c41c684a70fc1))) (q (q (w 0x52c0af812f0092 0x38c4c28e5101e6 0x186c2ba80ed0012 0x14d400289310a0e) (w 0x2602002c3fd134a 0xe4c29a8005096a 0x141c7134005871e 0xecc3778e168093)) (q (w 0x128c00284c3098a 0x3874283898081c7 0xff60058989134a 0x3946c08afb0719) (w 0x128c1fe80e301d6 0x26244d28e1d1302 0x27c4c640e38016 0x1cac26089910762)))) (q (q (q (w 0x1425180e30dce 0x39744988e1d1302 0xff40058989134a 0x584748814a813f) (w 0x1344079857507f2 0x389439d89a91ca2 0x24c470e809f130a 0xe4c1c889a51cba)) (q (w 0x253400589890012 0xd740bc8160813f 0x15d44648e5312ce 0x394426889a901e6) (w 0xe4c1c88e2516ba 0x27c3ab894d0012 0x38e077800b1312 0xe541c786310bd9))) (q (q (w 0x167459d89a88297 0x6e4170853312ce 0x1b14717862b0952 0x13ec1e78d6108ea) (w 0x1cac4ce866900f6 0x1ce448989910c6a 0xe4c372814b0bda 0x140048395071e)) (q (w 0xa140718985013e 0x192c70a89a1129a 0x26043888ae28013 0x2cac46480cd16f6) (w 0x2c4c4839305fe 0x38840718985013e 0x3a6a0a5c94d000a 0x140a587770e22))))) (q (q (q (q (w 0x253404f82851cde 0x15146d140098012 0x2e00589890962 0x264c6800901dd) (w 0x2e4c0800b1191 0x2c077c3b11c01 0x2404f870f09f6 0x1600280e3130a)) (q (w 0x26254859f09c5 0x244a005c4a909c5 0x1bfc2fc409f85a6 0x17fc05085f881c7) (w 0xfc2050c6ed0dfe 0xc3c1bc414b8916 0xff60728e5487f3 0x1dba30dc72f0589))) (q (q (w 0x1c3c3a486630f4a 0x23263948be2914f 0x122c478c07b07e1 0x158c3d38a3a929b) (w 0x26363978b4e930b 0x6ca4cac5930f2d 0x27c002499d843e 0x362c21783ba813f)) (q (w 0x11e413b49a587ce 0xae213bc7b10806 0x7c4424a49946e 0x2ab64db801b002a) (w 0x138427183db1b29 0x2bc5a94ae38e56 0xad46d882b9067e 0x2cd612286a695f7)))) (q (q (q (w 0xfc422c804f07b9 0x12fc1dd4b4f87ce 0x1c9431143bb8076 0x108428a840096a7) (w 0x31463958d3697c7 0x18aa5b5c72d16d5 0x2b6269bc68f0e4a 0x29c26b9c3490696)) (q (w 0xf40d94a718a02 0x17ec3eb821d1b03 0x198c565876f0df2 0x8dc0df4d958f6e) (w 0x264a6d0c6130c2e 0x11dc62a4da38bba 0x34c06d87de98ab 0x38562a18bb89c03))) (q (q (w 0x385e2ae84a91ce5 0x6a09ec2f70279 0x374217bc47308fe 0xbc40ff4dd186c2) (w 0x38763b9876f044a 0x35ee4ff80151af5 0x1d7c01287df17c5 0x388614f87610542)) (q (w 0x3ba4a7c94f0541 0x12a46de40ef8e2a 0x4f40af4dbd8e4e 0x389e39d8b269c4b) (w 0x15ca714c31b0ec1 0xa9414282890052 0x2a7a2b9c4b30542 0x39c440d4a9f8ac2)))))))) (q (q (q (q (q (q (q (w 0x38d628e88709c5f 0x1a9271fc20d0ec5 0xa7a724c25108be 0x135271fc31b1c7e) (w 0x393607b82b9008e 0x2c8a728c43d078d 0x4ba591c3450afa 0xef426b4e5382d2)) (q (w 0x39762848be09cab 0x2ce2737c10d09c9 0x2d646874e718a6a 0x3a4618b83789ce7) (w 0x308274dc48b0da1 0x21044414c21839a 0x12440c280a89107 0x2a6e54d84d29d5f))) (q (q (w 0x2d82767c2db11c5 0x13b40a64ed1835e 0x1c945e94ed78946 0xbfc3bb4ed98d1e) (w 0x1b041bf85350c96 0x97c23781710b7e 0x348e2ee8d229db7 0x301276ec8470381)) (q (w 0x15f43c14edf8aea 0x150c51e4ee18e76 0x3b960838a949dc7 0xfc2760c6951d81) (w 0x10ac2fc4ee78856 0x92634782489dd3 0x2b0a775c50b0e6d 0xc3c14f4ac38a1a)))) (q (q (q (w 0x332245ec8ed117a 0x33415248ed8a82 0x3bb634b8c5e9993 0x4ba471c2e111c5) (w 0x238c45e4eef80f6 0x3b3c473818b031e 0x63e22885d48317 0x156245ec7410dc9)) (q (w 0x13fc2ea48e3882e 0x1b6c5ae48e78916 0x3082767cd29087a 0x118c2de4c218e5a) (w 0x3bce1de83ec9de3 0x3afa77ac30f0549 0x13ec54a4ebf8202 0x3be619e8c8e9def))) (q (q (w 0x128c38884eb18b5 0x3bee1e78da298b7 0x642428c39510a1 0xe544274191872a) (w 0xe561ca85da909f 0xeea296c4370a59 0x1c2c6b843bb885a 0x35c62518e808bb7)) (q (w 0x3b62736c7a91cd9 0x13b40774e818f4a 0xff628383fc81df 0x25a275fc4fb1d7d) (w 0x143447a496989fe 0x32063d88c8091eb 0x71a76cc6311a4d 0x1c5470141c78e3e))))) (q (q (q (q (w 0xac621482b09c07 0x39126b1c70f1ac5 0x13b47644e458a1a 0x2f8e31d8be29d93) (w 0x32da48ac4ff1229 0x18c46834cb78c5e 0xa4627d82909a0f 0x321213bc40d04ed)) (q (w 0x3b4641440d8f4e 0x321631d8c969907 0x365264bc7271b21 0x1c4c6b34d918e12) (w 0x34ce3928d329acf 0x189e31386f30c55 0x22ca315c54d1445 0x1002458c8b10c62))) (q (q (w 0x34aa459c5370a82 0x6841514a23803e 0x36560c58df09a57 0x1dba6f8c7a716a1) (w 0x1ca467b4efd9986 0x8bc5b2861499ef 0x279c6964b658462 0x122c27f85ca9a5b)) (q (w 0x5c00780f09dff 0x207443385869e03 0x1c9c25484e89e07 0x3d414682b89e0b) (w 0x15345d384b49e0f 0x3c2e11b868a9e13 0x62c3e787ed01b9 0x3c3e2a58b389e1b)))) (q (q (q (w 0x30325adcb5b1859 0x3036392862d0c8a 0x17c42f6820d0cbd 0x63c2e74f118dbe) (w 0x3d407b8f0c831f 0x8b411b86be9e27 0x11cc2cb85d09e2b 0x30561ae8c149e2f)) (q (w 0x1ae435f82071909 0x3c6e18a87609e33 0xadc15a804301f5 0x15c02d84e09e3b) (w 0x12c02784e09e3f 0x3c860888ae2809f 0x4600e80110b2a 0x17bc20e865115b1))) (q (q (w 0x3042791c18b0be2 0x1e0a608c72b079e 0x1e12792c7410b02 0x21141e34f279466) (w 0x3cae66185cc9e53 0x62c2c0858315b1 0x3cbe3d38cf69e5b 0x3cc64d386710edd)) (q (w 0x3cce2de84170b71 0x29be39087b714dd 0x30725edc18b17b5 0x62c6324c1d8316) (w 0x1f3e0c587ce98cb 0x1f4a006c18b0019 0x62c3ef47d38316 0x1f560c587d48fbf)))))) (q (q (q (q (q (w 0x207a3edc18b0fb5 0x62c410481f8316 0x206e0c5881a9043 0x205a3ecc18b0fb1) (w 0x62c0f648178316 0x2b660c58ad883db 0x33c268ec18b1a39 0x62c6774cf18316)) (q (w 0x209e0c5882699df 0x35ca57dc18b15f5 0x62c2b94d738316 0x253e0c5894e8ae7) (w 0x3802710c18b1c41 0x62c7174e018316 0x38be32786c08317 0x63279ac0f309a5))) (q (q (w 0x256279bc7db1026 0x258a79cc9570c62 0x211c4304f3b85a6 0x3cfe3ed881e9e7b) (w 0x2b627a0c8090345 0x32227a1c85304b6 0x107432f4f458bba 0x88410a86d08cbf)) (q (w 0x206c40881be9e8f 0x3d2e2c187889e93 0x22627a6c57d0f11 0x276400f80150036) (w 0x19a424086cc9e9f 0x3d4e3ef84009ea3 0x29427aac16f1aed 0x44c2714f5786da)))) (q (q (q (w 0x1b5a7acc4ab0e5e 0x37aa7adc48b0cc6 0x196456c4eed9dda 0x1d843b1873f0e7a) (w 0x2eae0ca8baa9ebb 0x3d7e085804f025d 0x42c78f804f1511 0x2636086898c9e3f)) (q (w 0x155640c885d0aa9 0xa7c15080250c05 0x2a9411b8b669ec3 0x153429e8d7315b2) (w 0x1ae27b1c31b0612 0x3d963408783087e 0xcd255cc7d31571 0x18a27b3c1ef03f2))) (q (q (w 0x3da639581cb07b6 0x212a7b5c0af1e19 0x2f927b6c57b0aee 0x17327b7c55101b2) (w 0x130a7b8c4330856 0xecc0758f738a0e 0x3dde0e4862c9eeb 0x3d127bcc0d911b1)) (q (w 0x1c5475a4f7b8e5a 0x279c7bec6470c86 0x32263968c889eff 0x1914312805b0c45) (w 0x21041e34f818c8e 0x8dc0c64f839096 0x3e1e32a8ad89f0b 0x26da419c0e51065))))) (q (q (q (q (w 0x3ca27c4ca211efa 0xef45e14f298fbe 0x1cb43168bc3858a 0x3e360cd85fa9f17) (w 0x36062fd8d810bf1 0x1b927c7c2e11245 0x3345954f91893e 0x3e5607a84d29f27)) (q (w 0xe626f5c7251bd5 0x236201dc03b017a 0x1c443b74f9782de 0x17ea7ccc6430c92) (w 0x7f40fd89e7034a 0x32220d2c6470c86 0xad20fdc6470c8a 0x76c4914c89977e))) (q (q (w 0x3e7616d89229f37 0xddc7cfc30f11b1 0x3e867c7897704a6 0xd1450587250f41) (w 0x3e8e3228649067a 0x3e8c7ce8fa11281 0x25727d2cf8f12ee 0x3e964918fa503f6)) (q (w 0x1c94505834515c9 0x19143968f7695cb 0x19143134f778c8e 0x2d4c5a68a0a9f4f) (w 0x3ddc4ae8fa70372 0x3e3c4bb86470c8a 0x2d367d285751246 0x1892419c0eb1065)))) (q (q (q (w 0x27244ae8f9b15ca 0x2d341de83cf03f6 0x19144918fa50aea 0x2b967c789770c8e) (w 0x8446da8db115b1 0x1b7436c87410832 0x28bc62786bf1a8a 0x265c31c86330cf6)) (q (w 0xd1457289f304a6 0x23625a6cf8f12ee 0x27fc13d88b502d6 0xd14749837d169a) (w 0x2d367c7897704a6 0x2d346dac2d312b9 0x161c2d88f5c969b 0x1b941df851d10b6))) (q (q (w 0x1f5424f84d509a6 0x17644cb82b9037a 0x205c43381ed1036 0xacc57d4f778c72) (w 0x67c0d08f7701ee 0xdfc14f82a1067e 0x94c4cb863906ee 0x2b944f982851b62)) (q (w 0x3e7c572cf8f12ee 0x12d27bbcf8f12ee 0x3e7c14f4f9b8a6a 0x3ddc4f385fb0336) (w 0x257416d8941050a 0x282c39387291392 0x191c32186e7169a 0x23625a6cf8f12ee))))))) (q (q (q (q (q (q (w 0x1c3c4db8a071ede 0x3e7c0ee85fb0e2a 0x3e3c4bb86470c86 0x3e3c7cf897683bb) (w 0xd146d28a0a9eef 0x1924169895d1b4b 0x1e827d2c33d0c8a 0x3e9e32286490b26)) (q (w 0x94c7bb8fa506ed 0x2d367c78977169a 0x3e3c4bb83451b69 0x3ea62cd87a09f4b) (w 0x3e947bb8ae51b69 0x279c5a689c91f42 0x1c5c0d241dd83ba 0xb6c4a041a593ce))) (q (q (w 0xcf46d241dd83ba 0x17ba572c6450c92 0x282a5a6c2090422 0x2b9657283450e4e) (w 0x26526d2c6311efd 0x265632286490e4e 0x2b627bbc31106ed 0xb945014f7f8476)) (q (w 0xc3441041dd83ba 0x3e964598fa18602 0xfba7d5c3111d25 0x1f7c4224fad80ee) (w 0x3eb627d8fac9f5f 0x307a7d8c7b10d99 0x248a60fc3c301ee 0x14f43ae41dd83ba)))) (q (q (q (w 0xcf472d4fb38e7a 0x41c2704e5b8c8a 0x3a9e02d8ea69f6b 0x248a7dbc8211115) (w 0xb944914fb9834a 0x3ef639d875e9f77 0x2c5a7dfc3450f11 0x14e460e4fc1868a)) (q (w 0x3f160cd82a49f87 0x22d27e3c57d0b6d 0x193c56c4fc980ea 0xe40d94fcb8ca2) (w 0x3f3e143829e9f9b 0x3f462bf86850f05 0x21ea76cced90fb5 0x1c446564fd38fb2))) (q (q (w 0x3f563e98822995b 0x18827ebc3411a89 0xda47d4462189e6 0x3e9e3938fa69f53) (w 0x3f6639e85150eb9 0x3f6e39f83090ebd 0x1dd27ccc5631f31 0xa8429a8fdd85fe)) (q (w 0x1e9c4ca4fdf896e 0x19143248fa89fc3 0x1cec6024fa98e52 0x3f9610386b89fc7) (w 0x4d27f3c39f1541 0x205c4074fe985da 0x3fb620b86c09fd7 0x1ae27f7c33d06f1))))) (q (q (q (q (w 0x3fc6329875d082e 0x632617c119185d 0x1cbc6174feb9fd6 0xd1c1a0881e985f) (w 0x3fd66118a2e9fe7 0x3fde45a816b06f1 0x1b4a7fcc4971e11 0xb4c4914ffb8916)) (q (w 0x19143dd8ffa9ffb 0x3fee50381dd0c86 0x4ba7ffc50d13b1 0x3a4c066825f1f92) (w 0xd1415b80f31656 0x5ec7ff8f9f050a 0x3e744a08ffb13fe 0x3ff44ae892313b2))) (q (q (w 0x1cb41624fc992ee 0x51470085549ff7 0x112428a8be30086 0x2cac15b878506f2) (w 0xa141a28b751566 0x2ce42108ffd12ba 0x3f2439d83110ebe 0x25044cb863912ee)) (q (w 0x125c7ef4fc99f3a 0x2a627efc2850c86 0x3e3c7e450018dda 0x400e40a81be9f93) (w 0x5d2802c1b90c31 0xddc1bc89ff04be 0x1e843cb833d0f62 0x27642cd86450c92)))) (q (q (q (w 0x26dc7bc8fdea00f 0x1b027bcc7a71f32 0x83471f82031d2a 0x206c39f8c2c9d2b) (w 0x265c31c8e951ec2 0x1ec43674f99853e 0x27cc6d88f9913fe 0x1f5440390070e4a)) (q (w 0x125c7b780d31c9a 0x7744cb86430c8a 0x166c595829f004a 0x281c188817b050a) (w 0x25044bb895d1ef2 0x282c7ce8fff1f52 0x3e627efc9d91f92 0xadc11680430faa))) (q (q (w 0x5ec4cb837716ce 0x2cac142829f004a 0x26ac6ee4f998622 0x1e840c586e70dea) (w 0x3e6419e833f0686 0x18e432286491d2a 0xa7c012817b019a 0x281c2cd83111656)) (q (w 0x3fda324c2851ef2 0x1ec436984911cb6 0x2364067864913fe 0xc445958fdf136e) (w 0x3ea44ae8f79140e 0x774321864512ee 0x25047e48a0b13b2 0x19267c78fff1f3a)))))) (q (q (q (q (q (w 0x257459580d31f31 0x3e744a083111ffa 0xcf47f08a070b26 0x1ec44ff89771f4e) (w 0x26543da8b41136e 0x282c32489c909ee 0x3a6a324c9d91f92 0x27640ee86430c8a)) (q (w 0x27fc31a8fb8932b 0x19247dd8a03132a 0x18cc74d89fe932b 0x280c0ee86430c8a) (w 0x192632489d91f76 0x26ae7b08203053d 0x27642cd8fa316cd 0x3e3c4bb89951282))) (q (q (w 0x6e449181fb12ba 0x3f2450587250c4a 0x191432489f30c8e 0x16f40b888b483f7) (w 0x1b440fd8463091e 0x19260ee86430c8a 0x30144cac6d90c29 0x19244ff49d98cf6)) (q (w 0xc340ce829e9bbb 0x63440788170fa6 0x1e245ae82370c22 0xd1407a80f7144a) (w 0x18e41428b4b16ea 0x7ec2be8d19132e 0x250450589231b6a 0x3e3c4bb419d9f3a)))) (q (q (q (w 0x7ea0cec19d1b6b 0x39546064e5b9d9a 0x240c0fa81b90566 0x34820fac64703fa) (w 0x7f60ee86430c8a 0x2502481cf9703f5 0x3dc3ea4c0d9f3a 0x39567838a491a43)) (q (w 0x207a74ac33f1035 0x3e243ed89e7033e 0x135c4f9849f0786 0x18e415981f509a6) (w 0xa7c012819d132e 0x3ff44ae82850542 0x365464f41f5981a 0x1b0406f84691926))) (q (q (w 0x8340cf87ed1cb6 0x206c3e787df04ba 0x3c1c5248e5501ee 0x18e419f834303ea) (w 0xa8414f8025132e 0x3ff44ae828503f6 0xe8421241f5981a 0x212c4598c930c9e)) (q (w 0x125c3728a190e8a 0x63403f80df0bb2 0x203c3f387ed103e 0x1f3c3ef87db0faa) (w 0x3dc07a8f610fa6 0x97412f825702de 0xddc1bc8b67056e 0x944cb863903ea))))) (q (q (q (q (w 0xa140fd82a1053e 0x37746068ffd12ba 0x25da03fcc0d1f3e 0x248c03f81f585c2) (w 0x127c67e81a280ff 0x7b43ed880b10b6 0x265c31c881f1036 0xdfc2d986c08567)) (q (w 0x307a212c25d041a 0x1d5c15987e7837a 0x3e8c3ce89f30f9a 0x191419e833f0686) (w 0x15d40ce877b0b5a 0x109415080250aee 0x25dc142829f13fe 0x25747dd8c0d00fe))) (q (q (w 0x37a159c1fb1ffa 0x3db43f6864f1a02 0x3d43ea87cf1ec2 0xadc0b785b101ee) (w 0x27fc21282b306f2 0x25dc03f89970c72 0x7ec150829f004a 0x30347fe895d050a)) (q (w 0x202c7ae81a28567 0x18e456c881b0a8e 0xdfa212c1fb132e 0x10941018e3f0b62) (w 0xd0c3ce87a5140e 0xa14322833d067e 0x98a212c1fb0aea 0x5c407b80f51faa)))) (q (q (q (w 0x2d9c15b822d0406 0x1aac212837706f2 0xa8414f80250566 0x2574142819d132e) (w 0x15dc2bd8c0d1ffa 0x3e7c0fd897700fe 0x185203fcc0d12ee 0x1fa0cec2330476)) (q (w 0xde203fc92305c2 0x343fb42639206 0x2b9413142b39e3a 0x3ff44ae807f1392) (w 0x30347cf8f8f12ee 0x2dea03fcf8f12ee 0x57a131ce630dc6 0x13ec777442580aa))) (q (q (w 0x240e3928f808c73 0x694368863513fd 0x98c2df894108c6 0x190c322816f0a8a) (w 0x3eec501807f03ba 0x1f520d2c92303f6 0x69446c494181b6 0x20cc26141a59b6a)) (q (w 0x2d4c481853507be 0x15f40b88a0b0b7e 0x7f43248463116a 0x279c31a89ff0da2) (w 0x190c32285071efa 0x36944f981dd0c8e 0x7ec03f81a5136e 0x7d44e48fbb1406)))))))))) (q (q (q (q (q (w 0x36944f98d471246 0x280c03f81a5136e 0x1fe32286471f76 0x696224843f0d7d) (w 0x3cba0eec0451ed5 0x50c1bb41f58b36 0x3ebc72841fb86fa 0x190e07b87de83fb)) (q (w 0x12d2322c7a7191d 0xf0c26a46479b2a 0x20ce7f98f4a8c93 0x22d61d08d1f0969) (w 0x2a5a46cc5190dc9 0x160c2688903888a 0x211c43085569247 0x116c04583dc92bb))) (q (q (w 0x155a4bbc3eb0152 0x3944268499787f6 0x272660188c0936f 0x36ba4f3c3691d01) (w 0x14dc42549f38a7a 0x134479985b9087a 0x1e0a4ffc4970b7a 0x1d7a501c7770e72)) (q (w 0x1ae44fe4a078e7e 0x2b961a287849417 0x361a606c41b1b29 0x247c49585dd0e4a) (w 0x31ac02083c30b02 0x247449089131b2a 0x16fa60fc443077a 0x7b44144c9f882a)))) (q (q (q (w 0x3fe420043238646 0x20a62c085830e76 0x33f6186819f0549 0x125c680cb7b1181) (w 0x351e3dd8ac29a3f 0x122c1f34da582f6 0x1a3c2cd8b509b6b 0x2c7c3134ddd8e4a)) (q (w 0x281e1828a06963f 0x3e272ac50d165d 0x22cc63587fb0006 0x396e29b841b013e) (w 0x1b9274dc1d10c51 0x1ae2766c6410c7e 0x1002797c43d088a 0x1e243c384450e82))) (q (q (w 0x3de62868db49ebb 0x1727bec6830f11 0x35c55c4f818116 0x1e1a7c4c0af013e) (w 0x2d4a7c7c74305d2 0x27ba7cbc68f0bba 0x3e664ab89d303ea 0x155c43088390751)) (q (w 0x21244284f9d8836 0x20d41df83949f3f 0x1d6c37283a918d6 0x1b927cec41b1f3a) (w 0x1ca4162485190a2 0x37441ab88ee9f47 0x374603f872917a6 0x3e9e2a6853d1095))))) (q (q (q (q (w 0x3f3a7d4c6630bf9 0x3abc4504faf8612 0x265e1f989969f73 0x303625b8c0d0971) (w 0x191e1f989970c8d 0x146628c82eb10e1 0x191e3ef88650c8d 0x3eee15a82ef0dc9)) (q (w 0x24ec4a388a71285 0x9c0ee4fc99292 0x125c51084b509a2 0x1e944ed41dd813e) (w 0x3f1460d4fcf8f4e 0x3f563318acb05fe 0x319c5a882f115b5 0x17e40c9821d0de6))) (q (q (w 0x30c4331870f1f52 0x382a56dc07f0e92 0x3f7e3dd8e0b8a1a 0x1ef44b74fe182f6) (w 0x10743604ff78f76 0x25742108fec9ffb 0x267601a899c9fdb 0x3fb60d285151fd9)) (q (w 0x3ff66498ffd0801 0x330639483571981 0x355a7ffc0f50171 0x1e6a803c7250bba) (w 0x250a1abc72906ae 0x2142804c9390f76 0x1b32428c77d0cf6 0x5ec705500b88b2)))) (q (q (q (w 0x1be42fc500d91b6 0x404637985f8a01f 0x404e4aa87bb12bd 0x6ca64dc0f51935) (w 0x17742fc50158ce2 0x24f4526870f202f 0x1fc1aa4a4d9276 0x7fe03f81fe86ab)) (q (w 0xd4a58ec07f1639 0x1fc5aa435380fe 0xc9e03f832696ab 0xd825c8c07f1721) (w 0x1fc62f436180fe 0xcce03f833298bf 0x52638c07f18e1 0x1fc573401580fe))) (q (q (w 0x324603f8c9095cf 0x7a00dc07f0035 0x1fc4cd401f80fe 0x359e03f8d669337) (w 0x9b213ac07f04e9 0x1fc62b426d80fe 0x354603f8d5098af 0x3872148c07f0521)) (w 0x1fc0264e1d80fe 0xbde03f82f6809b 0x511c07f1445 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,1108005919353659542),(5,9076798003793396162710),(6,1805979735667294212),(8,1040455223477985427),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(21,62871669684270893737582734),(29,7342691439533838475398),(36,125908847075509),(38,9187519004480523124904),(39,999917878961578119),(54,972890232742617221),(62,118761685901447),(63,235),(76,67102983767830900373586054),(77,562980193548083220),(79,67),(80,8449559153044570308740),(99,100067639189659),(112,8302034753247350358097),(113,1099008066820137156),(119,125908847091925),(127,100616589467780),(152,9002997515050206584980),(158,119859586490514),(164,118761216065705),(165,1085491219751534728),(166,1031443076219551892),(169,508942496181755921),(170,7674638251220450508936),(197,32040223829836485148057604),(198,1324114368627269638),(199,9445746396616225054880),(200,218259904036963),(206,468430992672546863),(209,1315106069726666756),(210,508963938873499696),(217,810742502202318980),(218,68010194880076613185478804),(219,1026919682631049348),(223,1324087980348203014),(224,14757800630218742456338),(227,1121527164602957921),(233,819750800968704134),(234,1035923583082487942),(235,1035927981531652230),(238,28413151353713248478396437),(246,1806001728584532012),(250,140204712927415),(253,292768063861006357),(254,30830597092504843537399812),(255,102266259734690),(282,30239925592079),(284,990910679573176468),(292,1148554810352263394),(294,68010157747887788702957702),(305,436895897461628957),(310,633902378211998715989378482321),(314,1085473625552068770),(315,9408974517204422500559),(328,125909182636167),(332,2039862),(344,9445872495206566863053),(345,212945636320753039272520499204),(353,9408924972110560551080),(379,123709689569415),(380,118211795779765),(381,9076897086833086128283),(400,117268165960611931365933084),(401,307041168638452088749129302044),(402,9150449851756031582343),(403,869298644079460514),(406,8892267485169968095374),(409,1139514621721690274),(411,138551351550132),(413,563017030878896181),(424,14757962747159199006766),(425,106115691282594),(426,1148524020670759074),(427,9445881521098123124919),(428,9445872513900143747292),(432,1148522920622260386),(435,1153054011597529264),(454,80273342496835),(458,213861857525859),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,414377900129812485),(467,1459212463857246212),(468,1459221259950268420),(477,125359158239381),(480,3837386691974577709063),(482,1468220762757849094),(483,1468229558850871302),(491,1139534415682830529),(494,1035945575865442438),(506,9445746396066468855963),(508,292768064196575261),(510,15369674899),(512,15053020595190753755202),(514,923326993851793540),(516,932334193106534532),(518,631425893449098665299034153170),(519,986377388634980484),(520,119860593524899),(530,8191250673024153862279),(536,108313439215748),(538,66800826099900788803485832),(549,69824827482127),(550,38387453479846891496267846),(592,972895727750643848),(599,981902380739747986),(609,990910679573102740),(613,633901773527669425848832401556),(622,563017031214342189),(624,999917878962077846),(627,140202229817479),(652,15053110685878018875453),(660,12950091770787864870978),(662,138554573168781),(664,1148544913941799047),(682,2150173130585465956269840052797468),(694,138553499295956),(697,230282539526695494737429979142),(708,311992929939422362203222278210),(725,67626274054214),(740,8302034753247350751377),(749,1121517267924459668),(753,4501496501875354517541),(762,468429892825489444),(766,129757741613220),(769,30225580658762184805892100),(781,7932955736241568268438),(783,810701263603138593),(784,1013430876867526816),(787,130857387475110),(789,68725181653069),(796,968366839355850900),(801,123615875086332472095555588),(802,9408979023552627589310),(803,168796671290054585869378163136593479647236),(804,463918595878076423),(814,13429734148748914294828),(815,13429788193594314104876),(816,13429788191944442740780),(825,1080994217999302828),(826,1135039063399170220),(827,1135037413527748780),(836,13503521126143398363182),(837,13503584176538181550126),(838,9408979012007419617453),(844,9445818463005751771311),(849,1144046262788341966),(850,1080995317645164718),(851,1144046262788145326),(852,1144045712428351662),(922,98964435640381),(931,9445881521099398504670),(938,1144052860663316666),(940,37782953708079925550268453),(949,140752589668572),(954,1153060608667254972),(956,9408812373322977894598),(965,38387453524891684802445374),(967,1148553160883421371),(974,1153061708313116862),(975,131401304367238),(983,1143983582974025813),(999,1751936540138848260),(1000,436900846605959197),(1001,1769950938648330244),(1002,1787965337157812228),(1003,1121526064957112516),(1004,1751958533056086060),(1005,1823994134176776196),(1006,3318039),(1007,1842008532686258180),(1008,7748447747163028619411),(1011,468430991934283783),(1013,3350797),(1015,3252501),(1016,3318037),(1018,972865490509791367),(1020,139104663568468),(1021,3350807),(1022,3186971),(1023,3318043),(1024,3350811),(1029,3252517),(1032,3252519),(1034,3350823),(1035,1769972931565568044),(1036,14352044320389790793794),(1037,1783483730447679532),(1038,14499618272979467206722),(1039,1819512527466643500),(1040,1842030525603495980),(1042,3350833),(1043,38085074315869460290191404),(1044,1010197460063806521014512951362),(1046,50583642480708),(1048,3350847),(1049,1000293939196121152205449863212),(1051,3252549),(1052,3285317),(1053,3318085),(1056,3252551),(1057,3318087),(1059,14794766178158820032578),(1060,14942340130748496445506),(1061,14610298737421724516418),(1062,92368775725188),(1063,224307217989731),(1064,1000293939306824141793743487026),(1065,277330608654923736974124138512),(1067,3285329),(1069,14757962780698666025018),(1073,3318109),(1077,3318111),(1078,80273342496875),(1080,15053110685878018850874),(1081,14905536733288342437946),(1082,69825498636355),(1083,1026900988382969956),(1089,3006791),(1090,954843394345042004),(1091,864771401797632064),(1094,1134987379439861884),(1095,1143994578694602878),(1096,1080944183911415920),(1097,963850593599782998),(1098,819735405523927094),(1099,1035908187637710950),(1100,1008886589873487968),(1102,657604719426961424),(1107,1148557009375502556),(1108,567041827846159126976353247292),(1112,8486529173794392449040),(1113,123314344747336099095494722),(1114,3837377684775725842509),(1118,572011034853392434),(1124,1148555359906676919),(1125,810728206269186100),(1132,441403896880578610),(1137,105181121517887267174752284),(1139,9445818456959310536864),(1142,508960089911697440),(1144,118761216049321),(1146,132506655137927),(1153,572025878461669447),(1162,9335065928322052685958),(1169,572025877991931983),(1177,138542827675701),(1184,119989023840511190087385094),(1190,1085491219751534761),(1191,2150098844208105591415719610859524),(1198,2515281263158786803703400460992540),(1204,1085493419378909320),(1211,569517103277352646072343863432),(1217,1117012568181407864),(1218,1148557009039925461),(1219,8892362091552226476165),(1221,292763116058705949),(1222,999917878962200759),(1223,1040455772025577638),(1225,1040455772025577641),(1226,554003234286264358),(1227,12839492374438441771036),(1228,5192923329040936262423042153939113),(1229,1148541615004549255),(1230,98967322140813),(1231,77380587633871627382128813),(1233,1116972980930379896),(1234,8744783630414852522182),(1235,633901773896676373164203933900),(1237,247607957346947703477683503110),(1243,98531217857769513719308294),(1252,756673462714146836),(1260,4685981958661636603942),(1267,1148557009375518903),(1273,68725584339004),(1279,980480551227332701892322541600),(1281,626471413061253009550160543838),(1283,68726725025851),(1285,8854932610720404930640),(1292,463924093772251215),(1293,8855473083358559150134),(1294,1116958682648125493),(1295,69827377741886),(1296,51682885672982),(1297,981897982156251301),(1298,69825297276990),(1299,1143983580289343509),(1300,77077323026176458423279776),(1301,123709488226454),(1302,130857387319462),(1303,572024230469492798),(1304,1153061708313116883),(1305,67624126308374),(1306,1013432525396541492),(1307,51682885394454),(1308,34088551882774),(1309,9445881522748330311893),(1310,50583374045204),(1311,9408839395470833500310),(1312,140202229817554),(1313,116558367064148),(1314,1144045712428294318),(1315,9002984002601855647877),(1316,423386197419933718),(1317,983104),(1318,626456903884949910397247062068),(1319,9445872512251077689564),(1320,1482816),(1321,495453140528439366),(1322,14563606624),(1323,98967388422196),(1324,12080119860),(1325,119309091897396),(1326,9408979022452780179644),(1327,990910679573217461),(1328,118761216049285),(1329,79171347292193),(1330,119311307178080),(1331,119308286689364),(1332,9445881522748867182780),(1333,1148557007965921461),(1334,51682885673030),(1335,1139547611097399511),(1336,1153058410315129045),(1337,77077323035185857238147232),(1338,1148541614803321025),(1339,1482872),(1340,1013428673481703560),(1341,1139536614974398628),(1342,8302034753247350358161),(1343,14563410004),(1344,1148557009912496344),(1345,65288635762665729982890036),(1346,4464621033075656753200),(1347,14563410006),(1348,7932847631706153353351),(1349,119309897203776),(1350,105564458188854),(1351,12885426230),(1352,524342),(1353,1108012517094514854),(1354,1040450275608510614),(1355,69827377872990),(1356,135255031472338),(1357,572017632124526614),(1358,968383332164452484),(1359,9003024536647971258573),(1360,47834460618772),(1361,119309897302080),(1362,69827377872958),(1363,12080578612),(1364,983092),(1365,9445881522748867313852),(1366,981901280825409620),(1367,119309226115126),(1368,572024229194113079),(1369,572025878461554743),(1370,9408979022453115945148),(1371,8412724170455587283040),(1372,2435213424755130548228),(1373,983068),(1374,81919253839900),(1375,524316),(1376,30240126828564),(1377,1153054010859290784),(1378,14563409948),(1379,136905774579798),(1380,92368976642100),(1381,9445872508951536042172),(1382,12953485364),(1383,524340),(1384,139104663273524),(1385,1143996227424780340),(1386,1080945831702069300),(1387,4686017992406457778224),(1388,262470492037476332793191841836),(1389,77380661434357071298150596),(1390,77078356138432821710004386),(1391,9445872513898734330044),(1392,9076901584935490994326),(1393,69823657410009289765077124),(1394,572024230267854903),(1395,633901773675207329297907171490),(1396,572019281996005438),(1397,442420),(1398,1482806),(1399,11341840412),(1400,442396),(1401,118761014739080),(1402,876598),(1403,11342381110),(1404,14563606614),(1405,144296838723723621971026709771024144056324),(1406,810736450055700532),(1407,9076770979995400429718),(1408,77380661308244735987212496),(1409,1013428677844189334),(1410,15101255815),(1411,17047691390),(1412,69825498669118),(1413,9335052421375286984858),(1414,77380587521269540660576461),(1415,46733808001044),(1416,1148557008301629628),(1417,1153061707440652496),(1418,16711942240),(1419,572025879736934462),(1420,1148554810352132309),(1421,9002984003701568995476),(1422,77379554463061318557016224),(1423,8523287566048020906046),(1424,9445872508950126370985),(1425,4685909891719199383574),(1426,10134519894),(1427,563017030140600349),(1428,563012082607030332),(1429,32989040254996),(1430,7083986621302783344693),(1431,118757323341969),(1432,1153045214430691536),(1433,16711860310),(1434,1144046262788145329),(1435,1008875042450939989),(1436,69827377725500),(1437,571992890495352870),(1438,572025878327337013),(1439,1040450274332835975),(1440,17114521813),(1441,125909249728676),(1442,45633759518740),(1443,105014568083509),(1444,2271904730338006202848682145497134),(1445,572008834085085206),(1446,468429893160902701),(1447,8818579613909079687364),(1448,9445881522749001547998),(1449,1148548762367180998),(1450,76171329727819428086251716),(1451,32989040255012),(1452,11990861078954968186946),(1453,37783101313563761207377956),(1454,572010484829143110),(1455,9335151505515361181892),(1456,1139536614974136484),(1457,76473634987712128721838227),(1458,3837386668333064380454),(1459,34088551882790),(1460,3984965149814021595204),(1461,75566866777478066511241399),(1462,73753182891143736221933650),(1463,999901933895573646),(1464,8854941611870869143605),(1465,69827377856604),(1466,571992890495377446),(1467,76473634987712128990462130),(1468,414377900465627165),(1469,436895898602479645),(1470,896286151345365074),(1471,9445881521099734106327),(1472,4686035998007666155573),(1473,562985691240636436),(1474,77380144857956366622785709),(1475,1153054011731607725),(1476,1144046262788087982),(1477,1153058410315284693),(1478,140754200477909),(1479,562985691710398496),(1480,77380550699847784177729740),(1481,100067437764742),(1482,1148555905367113890),(1483,562985691106377760),(1484,563017031214440493),(1485,38388007008284184792236081),(1486,508960090515308561),(1487,114905475416096),(1488,414377898519330836),(1489,382838957232504861),(1490,1108016365720846543),(1491,563017029805252677),(1492,97311141642272),(1493,8634116660276118233255),(1494,572025879736918108),(1495,67623992074260),(1496,75566940623001156505264275),(1497,563009333223923732),(1498,4612172464368527114300),(1499,68725651431484),(1500,563000536661000252),(1501,436895897662758932),(1502,1031448573777313925),(1503,69825297104947),(1504,572010484829167686),(1505,609126650398519927660924878935),(1506,1135007166018068534),(1507,1148553160883396798),(1508,75566940623001157109170323),(1509,864759852227338293),(1510,122602056810528),(1511,1040437078246555702),(1512,34156250018197383458308128),(1513,9445881522749001547966),(1514,47834460635158),(1515,819708464737198134),(1516,7083986620203070390325),(1517,2576168110887181895000463889670188),(1518,30240126844950),(1519,950329346873811014),(1520,972894631594852533),(1521,15053034108739421585474),(1522,563000534983155732),(1523,92367366135901),(1524,9003002017000365522965),(1525,1144031964371361887),(1526,75566940623001156706558099),(1527,563017029335351325),(1528,2039860),(1529,140754200477940),(1530,436896998315434013),(1531,563017029335293981),(1532,16913473660),(1533,1153054011731583152),(1534,562996686222671901),(1535,81919790981202),(1536,495453140528291910),(1537,562997787881611284),(1538,572024230469492830),(1539,562996688168656916),(1540,1013428126947508360),(1541,1121523316177813670),(1542,247613700556306142509884555268),(1543,74357239914028594649227462),(1544,1040455223679320279),(1545,972895730301067411),(1546,9445881521099733999809),(1547,495453140528439334),(1548,572025877857533981),(1549,77380587570812985120686244),(1550,314470321470415540720478142508),(1551,30243344596536972644560517616753590276),(1552,1071983720276615343),(1553,554003234286264390),(1554,9445746396616225038496),(1555,9445872500154570481824),(1556,9445746394417134698656),(1557,77380144799408473029337248),(1558,563017031214735420),(1559,1013431976379195575),(1560,9445872513900143747260),(1561,1108012517093875847),(1562,9002984002597694365765),(1563,9445881518900173889726),(1564,9335065933273747882177),(1565,8781690634858913120422),(1566,117109263868038),(1567,77379997225458082443272352),(1568,1148548762367180966),(1569,8302021240249378193558),(1570,9408852906269715513494),(1571,127008761372838),(1572,62870636617056572025143429),(1573,1040450275138142343),(1574,9408852906269715611798),(1575,4685981960860727042096),(1576,127008023158934),(1577,9335151509363249086587),(1578,1071978770998018193),(1579,9408924972108614082722),(1580,1085491219751551112),(1581,1139534415213011092),(1582,1099010815599329485),(1583,1139516821281816738),(1584,562996688168853533),(1585,1108016365720871110),(1586,17282012711237326575327518455906025508),(1587,633902378211998707192077582498),(1588,77380661402821421431185430),(1589,262473514794756239832709087236),(1590,9261364533069014925476),(1591,9445881516151260635312),(1592,77380661402821424854696098),(1593,8855473082259450224692),(1594,508942496181780497),(1595,8855464075059792781364),(1596,9372026978707803414633),(1597,8855464076159304409142),(1598,9298240002412830990441),(1599,1080990362527146085),(1600,9408924968811891458255),(1601,66498890031610684440100996),(1602,307042076661112988414421516332),(1603,4949452701291341344346171952111714),(1604,572008833883758630),(1605,1080994217999302821),(1606,382843355748802580),(1607,9445881522749001416894),(1608,869296994543485073),(1609,123314603042287727034376258),(1610,9261373529272213880982),(1611,633902378470248625024578281678),(1612,490942942623146004),(1613,47832917008403),(1614,292764215905853460),(1615,436899746557763616),(1616,572010485097168925),(1617,572010485097603104),(1618,9445881522747390746814),(1619,5192923331761572848961158693486764),(1620,7674777876553801015436),(1621,140204712845505),(1622,1139531666433941652),(1623,9408947481861890392262),(1624,1148536666665402575),(1625,1139529467276443853),(1626,1117015317564457080),(1627,572019281996062790),(1628,981897982156210240),(1629,69822679752751),(1630,1144034165945630846),(1631,7674638256168252833925),(1632,1148557008100139191),(1633,121501739794452),(1634,1067415241476603984),(1635,9445881489759759892640),(1636,81917643235364),(1637,62129588469840),(1638,4169450606599095320655),(1639,122060287959175),(1640,972891882010476677),(1641,16912310332),(1642,572025879736918076),(1643,9003002018649834405909),(1644,8389484636),(1645,9445818463005819019433),(1646,972895730905170070),(1647,68725651284027),(1648,68725651234845),(1649,74961370777932934717407352),(1650,69827176046639),(1651,6174711875),(1652,307042983687519092713074475057),(1653,13466600604851732316226),(1654,1040453574210543826),(1655,307042983687456031321362907180),(1656,3099395315889445421062),(1657,1108007568553975958),(1658,9408979023553701462238),(1659,1153061709319749815),(1660,58830852235300),(1661,30239858483222),(1662,454899300049461268),(1663,9445881516150522241214),(1664,756658069417115701),(1665,468430992672219143),(1666,31435871794158843363450912),(1667,544994935452770340),(1668,3837386691975785865248),(1669,1153061709319692471),(1670,77379185420048368298098742),(1671,1459212464192790532),(1672,9445881516150924902576),(1673,486445941273698372),(1674,1513271053555212304),(1675,8523702366),(1676,69825297129531),(1677,1157494381789184064),(1678,3431436709216217350150),(1679,756658069551358005),(1680,119989097627488584571437060),(1681,1108016365720871127),(1682,1148550411634622679),(1683,468430992873545735),(1684,572024229395554336),(1685,454892702778163205),(1686,1026940575633997924),(1687,123314455468331288261861442),(1688,414377900465856589),(1689,5172638446277990141194655717916862),(1690,140203236540623),(1691,1148550411634393254),(1692,127008492937429),(1693,9076766462650871070886),(1694,972895727079120967),(1695,44531004028663239178086170507977293828),(1696,9076798002144061317270),(1697,58830852235332),(1698,69826370846779),(1699,1139543211977179296),(1700,623995532539951399431013286036),(1701,4949442797771027124376360593703044),(1702,9408979022454189686972),(1703,9408979020803512697013),(1704,8043748802220791185540),(1705,2271899778577775274351287710793772),(1706,15053047628335000698926),(1707,9408947495606859612326),(1708,9076883578784056795311),(1709,981902380337037398),(1710,1116961435118477405),(1711,9408947493957323702462),(1712,1040450275608494216),(1713,9445872508951535780027),(1714,38388006931716396070641746),(1715,633901773896662832675353378978),(1716,633902378211998707191070949538),(1717,563017030140698653),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1720,1121518367436087446),(1721,2576128490155799620174094440783916),(1722,1004420928095387712),(1723,563003286043754525),(1724,74357461301979076122427542),(1725,1080983771162443888),(1726,972891882479747205),(1727,118761014304901),(1728,73753182891143742128226472),(1729,8412688191692588777604),(1730,42041825443638678169279933591151755396),(1731,74357461319984127709347974),(1732,1085486270740832391),(1733,118761216065669),(1734,8412688191693260423366),(1735,1080995317645164735),(1736,76473745654667421699965096),(1737,7969930297429825085575),(1738,30225949706249592599789572),(1739,9445881522748665798861),(1740,7674638264415596716172),(1741,9445881521099734130863),(1742,1148554810553671896),(1743,311992929939422362203423604802),(1744,88859885128367218314625030),(1745,1040457421293019305),(1746,139104395993308),(1747,1468220762757849127),(1748,33853944789819434383802372),(1749,2271899776764091374508365482336317),(1750,563005484933161020),(1751,68725651497020),(1752,463906499438460975),(1753,463901001544548359),(1754,1085491219751551172),(1755,7674638256168252850309),(1756,292766964148076561),(1757,130300517253180),(1758,1148538315999994054),(1759,9408947495606859612358),(1760,436900846606229533),(1761,92367366103125),(1762,9445746397715736682656),(1763,1153045214162182304),(1764,1035945575395221638),(1765,1035950524204638342),(1766,9187451443338951557268),(1767,92368775749764),(1768,77380661434355418943291456),(1769,11275526276),(1770,76473782561672966145056988),(1771,122601385640006),(1772,9335065929974743072916),(1773,1031445275444158612),(1774,9445881522748665946337),(1775,9445818459157528420528),(1776,92364681420821),(1777,138549740183645),(1778,968366288995926148),(1779,9076798002144061571255),(1780,1080989266169765993),(1781,9408979019154983493822),(1782,950348591616041092),(1783,118761685311583),(1784,9408979023553500029150),(1785,1080956277666685031),(1786,1080990365681393769),(1787,1099008066954502308),(1788,1121526065091354820),(1789,9076770979996407218326),(1790,797199263834407016),(1791,1121527164602982497),(1792,15089819494550180372486),(1793,1031448024491663570),(1794,9445872506202488479932),(1795,508966138433806372),(1796,563000535318634528),(1797,1153054010859307168),(1798,9445818456959444770976),(1799,52232909922324),(1800,130857387614374),(1801,9445746397715736690881),(1802,563003285440069692),(1803,1139534415481462938),(1804,9003002018649834406021),(1805,9187469459386929922181),(1806,633901773896676362166604251298),(1807,4685981937217938128913),(1808,170161456337575601869779096912309474443270),(1809,549493036112338997),(1810,67103426629303556386209934),(1811,572025878662783005),(1812,563017029805056045),(1813,436900847075991581),(1814,4685909891720541642781),(1815,4169432590550311739440),(1816,9445881516150320775343),(1817,77380661294717441678770326),(1818,15053110685878018891834),(1819,292766964349378577),(1820,5704802357),(1821,999917878962151559),(1822,571992890495377430),(1823,563000534513369133),(1824,1153045214564941984),(1825,1013430876733325493),(1826,132506520920197),(1827,9445818456959444811991),(1828,131957436235919),(1829,76473782476094126723580058),(1830,391858251249369095),(1831,972865490375475223),(1832,1468229559052197894),(1833,972859992817336353),(1834,123705125666961),(1835,1099005318040944804),(1836,562985691106394148),(1837,17614299425298978765985462970919084038),(1838,1121513419298078901),(1839,1148550411231887568),(1840,292763116192899092),(1841,382841706011574301),(1842,382841706145816605),(1843,1153061708312993982),(1844,8302025743848535875744),(1845,1153061708514320574),(1846,1148557008569901229),(1847,9076770979996205891767),(1848,121504558719036),(1849,2150158272584579369157601102675972),(1850,8892344075504718643360),(1851,127008962683044),(1852,9335065929974743187604),(1853,73752924488087031837393044),(1854,1148557009711145135),(1855,121502545084448),(1856,1148557009375518910),(1857,1153058410180960472),(1858,571992890830938144),(1859,9335174021313602404500),(1860,9002984002601856114836),(1861,72845455238512378637287560),(1862,14462751783887676211216),(1863,1076417492459208774),(1864,562985691710226461),(1865,571992890830938160),(1866,119687567144360528807575596),(1867,9076798002144061571207),(1868,1080994217999245484),(1869,9076838540037124972679),(1870,1121518367436087431),(1871,628947897750357090497287733383),(1872,1153061706366836926),(1873,1121530463808921815),(1874,9335151512112632447140),(1875,9076770979996205637767),(1876,1153058410315161816),(1877,9003074083391570157749),(1878,9445746396616225063119),(1879,8892344050210917433480),(1880,633902378359595187678180262094),(1881,633902378359608698477062373582),(1882,1099008066820260053),(1883,9445818464105330450577),(1884,4686035998007800373303),(1885,81917643235378),(1886,139102651064525),(1887,15503909011),(1888,1153061708514320560),(1889,1153054009650970799),(1890,1153054011597381808),(1891,103908211408928),(1892,1085493418707820751),(1893,129757741613093),(1894,7181320242),(1895,4685909891720273322016),(1896,1139536614974202029),(1897,1040450275138723976),(1898,436884902144081949),(1899,125908511531156),(1900,1002768005627685544232784904196),(1901,626473226744648405331644784657),(1902,2150158273189152981948456065581074),(1903,1004372544080191591),(1904,572025879535558743),(1905,563003285574426644),(1906,127008090284242),(1907,1067471872701530248),(1908,9003042556543770403012),(1909,1153058410315284705),(1910,5172640920948884651417298712109218),(1911,972870438983221396),(1912,114905475432480),(1913,118760410251335),(1914,292763115253374996),(1915,127008023134358),(1916,9445881522749001416767),(1917,1040457422433869993),(1918,633901773896676370955582980116),(1919,9445818456959444811989),(1920,116560313360519),(1921,311992929976338370547801489474),(1922,9408839397120100843670),(1923,47832447107091),(1924,563017029335531597),(1925,13503584176538181550119),(1926,19949194611137382822494212),(1927,572025878662840349),(1928,901257829432703996034072281156),(1929,215421516141055859897210675204),(1930,508963937866604583),(1931,9445881507354093674656),(1932,20605326119329653072614739004164243522),(1933,563017029805154349),(1934,10256777048639016419346),(1935,999917878961619079),(1936,69823657410009289765052548),(1937,153825244228829027910474014717492913881124),(1938,69826371084375),(1939,572017629976780822),(1940,30830486412040401280090116),(1941,557140121031340012155456602132),(1942,2576128491667288936085707345477676),(1943,508966138500735047),(1944,633901773896676373163666931885),(1945,53332622811168),(1946,83019436843090),(1947,30830043577577798159613956),(1948,8486529194685113376822),(1949,138549807513654),(1950,12876304794493026664514),(1951,262463237744553761983627837444),(1952,1747451633954234372),(1953,152464114477142015958780054190553332850734),(1954,9076870067985376010409),(1955,1085498366040055973),(1956,32038674285319895036256262),(1957,572017631654699070),(1958,572017632325853246),(1959,1008926177124515936),(1960,1153060609002946765),(1961,262470492037476332790507159556),(1962,563003286044024861),(1963,1581237),(1964,999917878961954963),(1965,9445872508951536083120),(1966,1010197459362776192571587182654),(1967,8191327264454791561351),(1968,247607957346947703477347958790),(1969,21104029996757394931255398484823957557),(1970,4686022496006420889679),(1971,105565801316527),(1972,1040455773166313607),(1973,19949194611138482535448580),(1974,119687567288493311217205314),(1975,562996686692458525),(1976,8744770122914773704864),(1977,120960574849172),(1978,14765695109),(1979,562985691710398512),(1980,132506252263620),(1981,1071983720276615337),(1982,572019281391763503),(1983,2251609936497372893390938420232236),(1984,7305658333200229924999),(1985,262474119257666047147430658054),(1986,1324119320187691014),(1987,20771479616327491572077834781940203566),(1988,3136189702854964060166),(1989,4827785482278566801817606686490711),(1990,1099008066820259877),(1991,69825297096763),(1992,549493036447842323),(1993,81917643251765),(1994,423386199232012307),(1995,1148550411634647238),(1996,9335079391288017813558),(1997,121501739794500),(1998,79327752317018450845533381432954128795916466720571396),(1999,262474119626695511910847709250),(2000,15089914069593136472110),(2001,9408695262138332397718),(2002,17614238568164229386743457245607403566),(2003,119688268305299409180672066),(2004,1139543212245418148),(2005,4686035980413466746928),(2006,118211460251793),(2007,68723436593188),(2008,9408924975959790854352),(2009,68726725238869),(2010,122060287959238),(2011,1652879341253935148),(2012,596755107654527193536763691024),(2013,3615931166055800913958),(2014,69827377856572),(2015,572017632124346423),(2016,4686036006804967137335),(2017,21104030009139818081447655068085469228),(2018,90713736257556),(2019,572010485164728400),(2020,66497561474192870334038068),(2021,2292182188181463838263381710028846),(2022,810742502202318997),(2023,1157565308946219104),(2024,572024229798355023),(2025,1643872141999194156),(2026,633901773564567414845756317716),(2027,69826370871355),(2028,68726725271643),(2029,68726724976693),(2030,1153060608667254845),(2031,1139543211977195680),(2032,139104395993310),(2033,572025879736934494),(2034,4169459613797343174701),(2035,108307734503444),(2036,1270064577169817627),(2037,32040297616812779986280454),(2038,20605326109426132610780269359451734044),(2039,105007723020320),(2040,4612235519711716900941),(2041,14905541226988472623148),(2042,38387564232378275183771710),(2043,1157564208629153856),(2044,563017029469773901),(2045,8523251546600273920150),(2046,67792919959790646135736381902550482992),(2047,26297162090371741957390355),(2048,135256373731543),(2049,1842001937495810054),(2050,752161617890566214),(2051,1148550411634647206),(2052,9482765963555997745204),(2053,9445818463005819134151),(2054,1153045214564057116),(2055,1130537662728151236),(2056,1112523264218669252),(2057,9482765964655509372982),(2058,76473302878739515617616004),(2059,1099008066954502340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516497,get4 s2516497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bb25d5c07f1755 0xa2c7dd407f80fe 0x5bc64f84009ddb 0x9c04f8f0d0fbe) (w 0x27c0578ab8993f 0x241480388fe9f77 0x40660ca88fd1216 0x9c80dc09f18d5)) (q (w 0x407e00a88caa03b 0x207a810c17506fd 0x1f6419050238686 0x40966b98f028643) (w 0x1dbc245847f0ce5 0x1e9c3a4868d0b96 0x7c44a50278e26 0x6c44b5029802a))) (q (q (w 0x1352815c015003e 0x3784486502d877a 0x40c61428e4ca05f 0x3f64781843f1999) (w 0x3dc26a4ccd8c9a 0x40d606c88c6a067 0x40c47005037925e 0x7c00d901ea073)) (q (w 0x12dc528902ea077 0x9640b9502f892e 0x3d841018ffca07b 0xa14818829f1c02) (w 0x17f281fc0d3092e 0x2522820c1a90cce 0xb848175043944e 0x201c81e881aa05f)))) (q (q (q (w 0xfcc1fb8586a07b 0x2132823cd95208b 0xbdc824c015003e 0x366e6cd8c70a097) (w 0xccc826c36b1c61 0x41461b581fea09f 0x40c04b8e2502c9 0x2b3c81a84b69c4b)) (q (w 0x40e2817c497205e 0x3dc67d5035892e 0xd0c64d837d0faa 0x40e6704881e99f7) (w 0x40e2829c25b10a5 0x415667d903999be 0x1d8a82bc929121e 0x407437288730cb6))) (q (q (w 0xdc40c6860f103e 0x326c7838343067e 0x204406e8007051a 0x15ec7b688490fde) (w 0x41660b780270aee 0x38fc40585eb0345 0x107436e8f6d053e 0x243418887630ec2)) (q (w 0x8bc1bc505b9252 0xc4482ed03906fe 0x251a82fc92d12c6 0x417c81a8cfb2072) (w 0x125c25a802719ce 0x416426a5039947a 0x417e81a90599e26 0x258c830c3110ec5))))) (q (q (q (q (w 0xdc45195063925a 0x3c4c832cff90ec6 0x10740138ce7128e 0x4162833c497096a) (w 0x3db4424905702de 0x415e01385770af6 0x5bc1b88f131465 0x10747fc85bf0ec6)) (q (w 0x2bac4949057082a 0x339c14d82db0596 0x28ce24b84b5004e 0x38fc14f85eb0cb9) (w 0x418c18887610dba 0x417c1698aeb1e76 0x212443e903902de 0x15dc2bd8f6d0802))) (q (q (w 0x9c519905b05a6 0x125c25a8ce7147a 0x1e3c5d5487da05e 0x25dc392868f200e) (w 0x410403d848f04f6 0x419c83089ed1176 0x418c0b4816f02e2 0xe8420a841d0b7e)) (q (w 0x28cc82d82d310fa 0x1cc426687cd0d56 0x339c2d6836d0aea 0x125c25a8027073e) (w 0xfaa3c7d02f147a 0x4192803c4d5077a 0x415e24b84b5083a 0x68c82cc6dd053d)))) (q (q (q (w 0xc4432686550ec2 0x24b44b1906312be 0x28cc51e505fa0be 0x5bc82f5065a05e) (w 0x21f440590390d56 0x15ec7b684011092 0x12d40138ce70aee 0x40bc8328a3d092e)) (q (w 0x3ff41ba903e90fb 0x1a3c4bb4375a06a 0x283c13d848f0daa 0x418445d807506ea) (w 0x5a40b7817120ce 0x105420e85bf20c6 0x419482d887d0742 0x339c2bb857b099a))) (q (q (w 0x125c25a8027073e 0x1e3e3c7902f147a 0x252481a8d2f20c1 0x1e3c50b89651466) (w 0x339c24b84b5147a 0x1e3e817857b0aee 0xb4c82d487d8596 0x339c013878f10fa)) (q (w 0x40bc24b8a3d096a 0x1f641a182ba8f1f 0x37478687ed008e 0x22ee410884e90fb) (w 0x1b941a185e10c1e 0x21f40588c9b1e0e 0x3c6c18b8f1309aa 0x3c0c28e8fd913e6)))))) (q (q (q (q (q (w 0x21a4435905490fb 0xc5c789858720ae 0xfdc1f980270ec6 0x21a624b84b5083a) (w 0x41740b58e55113d 0x3c4c07b83170fb6 0x110c26a80f3015e 0x125c25a8027019a)) (q (w 0xb6c48d887d147a 0xa6c002878f15d6 0x28f424b84b5004e 0x39ea435d02f19be) (w 0x243c0d5871705fe 0x107443489570ec6 0x1e3c817886b0742 0x28f4066829b000a))) (q (q (w 0x21ae24b84b5073e 0x21ae43582db1251 0x66c2f585fd12ad 0x192c3b086dd053e) (w 0xe7c49690630622 0x125c817886b096a 0xa7c2f58f6092ef 0xa1483083111c7e)) (q (w 0x12d425b80d32062 0x14340974a33892e 0x41740b588a100ea 0x3dc0bd83170fb6) (w 0x135407980af1e26 0x243406684970886 0x25dc519893910fa 0x12d401380050f1e)))) (q (q (q (w 0x21ac66f8497096e 0x4184434487da05e 0x1e3c43e841d20c6 0x21ac25a84b7000a) (w 0x3bba3c7c497205e 0x80c1bb48698a1a 0x21a243ec29f1ec2 0x183c0c6497781e6)) (q (w 0xadc15c834319cf 0xc3440f4d2f899e 0x36446f4e7b8602 0x12dc3c789471ddf) (w 0xb2c3c7c49710d6 0x3c3618b88c090d7 0x14347ecc07b07d9 0x40e6765829e9ffb))) (q (q (w 0x17ac81fd0590ec1 0x2434830831120ab 0x1b7481c505785a6 0xc4481cc64b0ec2) (w 0xe7c486891d20c2 0x125c25a886b20ae 0x1e3c169902f0f1e 0x143403d8c588f1f)) (q (w 0x251c77784b6a0af 0x1e3e24b878f10d6 0x34bc19f88730dc9 0x1c0588c9b09aa) (w 0x2c604f80dd1e26 0x2d341bf820318c9 0x3934370828b15b2 0x5bc0688cfb193e))))) (q (q (q (q (w 0x1e3c3ab890f0162 0x212451e80270536 0x20443f785770af6 0x40bc25a83a11eda) (w 0x21ae16d809f092e 0x5bc2df841518d5 0x15ec04f88c110e7 0x125c25a80270aee)) (q (w 0xb6c435902f147a 0x2c4c6e3904a90d7 0x15742b2850d02f6 0x1e9c2869027169b) (w 0x1e3c2ba892b1236 0x31962ef82db10d6 0x17c24a6c50d1299 0x12447454cfb8bb2))) (q (q (w 0x40cc6ca4d2f830a 0x12342e94c1f983e 0x1b0412f889f030a 0x249460f8415083a) (w 0x27c2ba850d15b6 0x307e3d3891d073e 0x1e74745ce4902c9 0x31c40ff872506c6)) (q (w 0x38ce1b58e329ddf 0x246c46080d1183d 0xb6c01384971256 0x319457684b7096a) (w 0x1e3c817849710d6 0x1e9456d486b8596 0x49c77984d495b7 0x98c462412781e6)))) (q (q (q (w 0x2c260fc92d15db 0x10043f78811206a 0x15ec24b8f6d1092 0x118c80340b18aee) (w 0x327c2df807b01ee 0x40d40b780d1121a 0x1d5c1d084010162 0x9c1cf80050f1e)) (q (w 0x125c43584b7096a 0x319681785770af6 0x319449d826311a5 0x3196817886b183e) (w 0x21ce01388731185 0x16fc1ba8adb11b5 0x21cc13180b1082a 0x15dc60f8c650bbe))) (q (q (w 0x1e3c3ab85750af6 0x12d4013839f000a 0x125c817886b096e 0xdd606c88c48163) (w 0x125c43584b7125a 0x634776881a90e7 0x294c12b825d0bc2 0x10fc22481a50d72)) (q (w 0x8dc35d4c1f8886 0x206c1a1825716ce 0x179414f8301061a 0x3c0c28e86e50bc2) (w 0x407a60fc285183e 0x309c2ae80fd0206 0x5ec6e385cf10d2 0x243449c87a70a1a))))))) (q (q (q (q (q (q (w 0x307c8064c658aea 0x234482288130f4e 0x21bc3ed87d511a6 0x40d481880d901a6) (w 0x143c7857518ca 0x12dc25a8027019a 0x2c424b902f10d6 0x5ec49c478f90e6)) (q (w 0x21a260fc86b0162 0x1e72632c07b024e 0x38cc7774c9f8cf2 0x24e460f8c649c67) (w 0x12d41cf80cd121a 0x2c424b886b096e 0x3bb60bd88d0983f 0x198c82090111b35))) (q (q (w 0x1c3c3a48fcf13b6 0x21bc8234d9b91f6 0x307c81a903101a6 0x2c4439878f0bbe) (w 0x12dc25a8027000a 0x410c25b40b1892e 0x2c424b886b0f1f 0x21ae1578aea8163)) (q (w 0x226a439c7a51249 0xabc5784c1f82ee 0x28f443580d91ddf 0xb4c48d40b18162) (w 0x403616d88c0a00f 0x353a808c0b10a8a 0x1dba6a7c7a5209e 0x544265027998a)))) (q (q (q (w 0xb6c48d502f8036 0x1e9c3468e32a067 0x1a3647289291a9e 0x5ec26a80f305b6) (w 0x153c78184432066 0x15d424b900d0aa2 0x404405885150a6a 0x2f522a7c2cb000a)) (q (w 0x15444614e3381e6 0x230a808c54f0162 0x2c449c90418a8a 0x1e9c3b550458a9e) (w 0x15d48088947208a 0x153e2a780b10a6a 0x4046133827103fd 0x150c59b504583c6))) (q (q (w 0x3fa47ff50478162 0x12e401487d51936 0x40c414290350546 0x2bc4400c801092e) (w 0x15142a088b31096 0x153c05885150af6 0xb4c4aa4fe9813e 0x3fa4827c91b2097)) (q (w 0x21bc70084b8a0b7 0x145478185870836 0x2194400885e8b0f 0x40c428a8587132e) (w 0x200604f8587892e 0x398c42fc2e112dd 0x246c82d82851002 0x153c05890471fd2))))) (q (q (q (q (w 0x21be0c388c69003 0x39027f4c0cd10d1 0x29f2823c9630f4e 0x416e44f8a7d8a1a) (w 0x243a82ec17b1001 0x244282fc92903ea 0x3306494890f1982 0x417482f82d3208d)) (q (w 0x14d42ba8af10aa2 0x3902823c8010162 0x21bc29a89110f6a 0x390640085750162) (w 0x25e40148ccd1b29 0xb843d88ac10972 0x143443485cf019a 0xabc00285ad0aea))) (q (q (w 0x110c26a80f301ea 0x16b428a85351e06 0x21bc2a684972062 0x153c82382af000a) (w 0x333672088010162 0x3906157873105cd 0x27282ec7591769 0x3902831c20b0406)) (q (w 0x3cc0668eed10d2 0xdb418884d51656 0x15347818ccd0886 0x16b414d80b10a2a) (w 0xabc00284971002 0x1b92666c54f208e 0x33342c34ce799ce 0x1440085ad0162)))) (q (q (q (w 0x20062a79047055e 0x202437285e50345 0x3ffc3ef87cf10e2 0xa418381410632) (w 0x154456082a10972 0xa14002880101b2 0x153c82382af2062 0x153e0588515092e)) (q (w 0xd7e1b2835f03fd 0xd962a787af0161 0x2c42a7854511c1 0x200616989648f5f) (w 0x39062a78ccd9256 0x153c781c2db1255 0x398c1eb897ea08f 0x411c4a482850b0e))) (q (q (w 0x285c72087af13c2 0x14d42a789a906ca 0x2ae2058c5750162 0x36c7dd4365808a) (w 0x13440228a3d07af 0x7722a7ca21092e 0x125c25b85b902de 0x1ebe0b688c08b0f)) (q (w 0x2dec55f4e41913e 0x2302823c497159e 0x146437250658a8a 0x3034833c7df0bca) (w 0x91419950698052 0x3d443b886d720d7 0x41b638986690902 0x41be2d085a91971)))))) (q (q (q (q (q (w 0x2cac25c90691581 0x34ac8335069850a 0x419e25c82a30542 0x19440cf825d0425) (w 0x1b943a2881b061a 0x11c46d885d90102 0x3ca420082850fd2 0x153c3ea8d9510b2)) (q (w 0x9c7008415087a 0x161c0b78171015e 0x16e451e85b7096a 0x125c2688045013e) (w 0x25402e40819442 0x6c0104095838a 0x230a0e2c015003e 0x1514460821385b6))) (q (q (w 0x11c605890470102 0x95c1b9818d16cd 0x150c46f454f8d7e 0x2c482380810a8a) (w 0x1fa60b88b9c8b0f 0x2166268804507ad 0x2d1e69b8b471d01 0x411c040854515e1)) (q (w 0x153c46d50718162 0x10f422288d5168e 0x22cc4ff880f1432 0x36c70087d50fa6) (w 0x161c83880f520d2 0x2042a1854508e2 0x288426883bd008a 0x2c424b809f208e)))) (q (q (q (w 0x11c639e851e8103 0x153e24b8f89096d 0xd0c0fd822d0569 0x365432d881b0a9e) (w 0x1d8c3b0841d0dba 0x77406b83170faa 0x12dc25a8cdf015e 0x125c2688045013e)) (q (w 0x154480641dd9442 0x7742a888c303ba 0x16842d48f4e83bb 0x5ec5a6868c8a9f) (w 0xb6c49487a70b36 0x7748198a2101e6 0x161e0588081159e 0x3fa2346c39f1299))) (q (q (w 0x288407984b702f6 0x125c2c3890d1272 0x1daa4ffc0b10102 0x24e44a387a70b36) (w 0x7744ff85350b0e 0x77604080b1159e 0xa8c83380291819 0x1b942f28f9c8b0f)) (q (w 0x1344014875b0a7a 0xa8463084b70972 0x217c48d476b9582 0x1d7c2f58c0c93ff) (w 0x12e436e82890052 0x2d3624b82a1054a 0x82c101809d2041 0x10f42238f6100be))))) (q (q (q (q (w 0xa7c2b98fa720ba 0x20141eb82851466 0x36c3e987d50fca 0x31841888b4d015e) (w 0x1144c4820b892e 0x12e42c384b6888f 0x2016040904e8b0f 0x10043728745103d)) (q (w 0x1d161df85d91b62 0x1b9414f82eb103d 0x1afc2f085eb04ae 0x3ca472884451e5e) (w 0x21143ed82850e8a 0xc340cf829e85d7 0x2d1c17589da8bc3 0xe842f0874513aa))) (q (q (w 0x380414283bd092e 0xbae4c480db0fb6 0x366c23a85a11e9d 0x97457d4a3393b6) (w 0x28cc35c86c10c22 0x105420e8f2907d6 0x274c6ca86470826 0x262424b839f05d6)) (q (w 0x398c4ef83bd1236 0x1d12175c0db050a 0x125c2f085d9116a 0x3f3c1ac4647850a) (w 0x207a3a2c74913b6 0x155a519cf610602 0x1aec20b860b11b2 0x97414f820d0d82)))) (q (q (q (w 0x274c3a28a33061a 0x265c7948db10c8e 0x1ec17584b50a6a 0x398c4ef891b092e) (w 0x219406d87db050a 0x3d42c389891c02 0x1142238805050a 0x26244ff8a2109a2)) (q (w 0x77404080b1092e 0x111e43488c085d7 0x3340588a2101e6 0xbac0ee80d910de) (w 0x2a44142876a8c8f 0x77404080b1092e 0x180a3a2c647013e 0x12e4014820920ce))) (q (q (w 0x3d456082a1096e 0x2a4414290311442 0x2c424b86470e8a 0x5d2323c09f03ba) (w 0x27c1054175813a 0xd0c5b3420b808a 0x111a345c68b1e16 0x3cc06680d91dda)) (q (w 0x77417580b11442 0xc3c2b944478102 0x11404f8eed0e8b 0x1dae24b84b9096e) (w 0x309c402c01b2091 0x1344105905e90cb 0x191c0588a21092e 0x21be04081dd05d6)))))))) (q (q (q (q (q (q (q (w 0xb4c46cc01b2051 0x3c5c2e78c270b1a 0x14d479d87a70a1a 0x1dac4378497096e) (w 0x2c451084d10416 0x125c223808105d6 0x180a175c1dd0c8e 0xa848338029061a)) (q (w 0xbac14280f51582 0x82c22384b70972 0x191c51084d1008a 0x125c04081dd013e) (w 0xb844bf40818162 0x3c0a0eec0811256 0x204821820b8102 0xd0c12b837c85d7))) (q (q (w 0x180e12f898a888f 0x161a323c0811999 0xa1407a82a10622 0x134402289a90c8e) (w 0x82c4a48a21092e 0xbac05881dd0102 0x326c119818c8103 0x192c2f740b19e0e)) (q (w 0x264c44b41dd8336 0xbae0c089548417 0x339a0e1c1c303fd 0xadc15c877f0696) (w 0x17be42183c68b0f 0x11c323c18d1026 0x3c9c15d8611046e 0xd142c1849709aa)))) (q (q (q (w 0x35c460476b8102 0x14343fa486f9392 0x20a443787de8feb 0x2492437c0811226) (w 0x23040b58c751fbe 0x24a40bd8e55113e 0x15f448d857510de 0x31d4492486f8102)) (q (w 0x173c494816b0f76 0x230429a855120b6 0x21bc066812d147a 0x326c3b580f301ee) (w 0x246c0bd8aeb068a 0x20456785750afa 0x21be71688c0825b 0x111430882370c8d))) (q (q (w 0x1141a287891912 0x204510849709a2 0x2b3c0968aeb0c8f 0x82e1ce820a825b) (w 0x3724cbc6830f09 0xb6c09640dd8002 0x22d62ec88b4825b 0x272602283911571)) (q (w 0x1cb46d18b891e89 0x1d5c0b585569573 0x22843e2886118ea 0x12342e788471286) (w 0x3cac29a841b0916 0x21a40668a3d0972 0x24e4079850d02f6 0x15f42c085830ed6))))) (q (q (q (q (w 0x2bac1a286470aea 0xdb40968931121a 0x1dec3988497159e 0x83414f412d8102) (w 0x97c3ab8fec8ed7 0x3641708a910f8a 0x228c245895f0972 0x14d453e85cd0b9e)) (q (w 0x143400285750e62 0x1dec0bd84b512aa 0x4b424b82d312aa 0x12e25a6c0810afa) (w 0x4b424b8b4d1bc2 0x339e6728376969b 0x366e67e8ff31e5a 0x125c0968c611189))) (q (q (w 0x5ac3014f0385a6 0x253453e895f1146 0x5ec1cf8575025a 0x257429a82d312aa) (w 0x1604781841b0b06 0x2042be8b4d071e 0x28f40668c648c07 0x25540bd8a910c06)) (q (w 0x2042be849705a6 0x1aea301cb4d073e 0x366c1d44a3d8d06 0xa9436e82870052) (w 0x12cc096830f1cc6 0x106c40c88351092 0xe3c04085810b06 0x319663088c0906b)))) (q (q (q (w 0x366e301812d092e 0x15f420d883512b9 0xe3c04085830b02 0x3c0e6f084b6906b) (w 0x180c6cd8a91106a 0x180e0968497169a 0x34c06d87d51f4d 0xd925a6c4b9096a)) (q (w 0x12e426880d301b6 0x4b424b8e391442 0xe3c3a243658c06 0x198c387900e8e8b) (w 0x20ac1a64d9b86b2 0x20444254f0b902e 0x3bcc26841bf837e 0xe7c30184970a1a))) (q (q (w 0x25521b2c07b06ca 0xd96169836517ae 0x12dc30188591441 0xd960968365092e) (w 0x2302408c3d70971 0x11409688110e8a 0x180c510849709a2 0x12da1b2ca9106ca)) (q (w 0x114096836507ae 0x180c510849709a2 0x1b9430783c686cb 0xadc409877f1086) (w 0x160c26785870572 0x8d40ba837c8b0f 0x28ca0bac3451976 0x22d4301c87d061a)))))) (q (q (q (q (q (w 0x203c02f8175031a 0x105c21188070fc6 0x1f543e787d30fb6 0x12e45a680db12ba) (w 0xd145ba82af000a 0x15ca20bc2851cc6 0x1420b88351ec6 0x3d42c18581055e)) (q (w 0xa14818858709aa 0xd9424b812d0102 0x1cec7b18e20882f 0x108e1578005050a) (w 0x33406c8eed10d1 0x3d4a408c5ad0e8b 0x12e4151841b0052 0x135407980f51022))) (q (q (w 0xa142c085830b0e 0xabc00284972062 0x20461b2812d0102 0x204e5b38f850f11) (w 0x1d162d687450971 0x1f5440d834b1eb9 0x3e3c01482090fbe 0x106c2b982a3106b)) (q (w 0x3cc07a87450966 0xa144088a6d1442 0xabc00284972062 0x15ce1b2812d0102) (w 0x2042be841710bd 0x106c41a47458ae6 0xa1425c82a30542 0x272408c2af000a)))) (q (q (q (w 0xa7a107c20f040a 0x206c0b9820f20c6 0x112c1a583490b7a 0x15044598f5d087a) (w 0x29b41578005050a 0x17c42f820f900e 0x40d43ea87cf0fc6 0x3d440880d901b6)) (q (w 0x1d1453686471442 0x1424b90310ae6 0xd940968081055e 0xd140ba86028897) (w 0x5d61578005050a 0x217a2b9c8510d71 0x5d4301ceed10d2 0x107c20a84d501e6))) (q (q (w 0x10042c3805f0742 0xa142be85810b06 0x36406684b50102 0x1f5440387db206a) (w 0x40c406d87cf0fc6 0x12dc06982af000a 0x4b41b284970896 0x180e066860282eb)) (q (w 0xea420085d91179 0x16dc21e84151ca2 0x191c51080f30c06 0x20f4422817514da) (w 0x12dc06c80db206a 0x40c4142844b096a 0x2041578005092e 0x24a20bac365025a))))) (q (q (q (q (w 0x135461c80f50846 0x105c2c389110a1a 0x125c81882850a6a 0x160c2ba812d06ca) (w 0x5d4040857d1236 0x3f842b98924882f 0x24a41d08415083a 0x40d43ed88290802)) (q (w 0x12d425b80d301b6 0x16042c1891b082e 0x40c414285750afa 0x2041578005092e) (w 0x105e0ba8365025a 0x125c8188de11021 0x105c51080f514da 0x5d41b2812d0102))) (q (q (w 0x4b424b81751e06 0x4b613a838a8103 0x24fa0bac0d90c05 0x204490836585b6) (w 0x1b941428af4882f 0x105c31f84970c82 0xa1476640818102 0x108e5c48624882f)) (q (w 0x112e2fe852d007d 0x8ec190c2110641 0x161e20d895c8ae7 0x24ea301c7a314d1) (w 0x6a45b0463f8c9a 0x3f408189a28353 0x1d1634986248c8f 0x932408c3a112b9)))) (q (q (q (w 0x16844c1424d8272 0x20d63dd83589053 0xdea428c67b1845 0x3f444a437b84be) (w 0x1dbc2158b3090b3 0x2cd431148b5934e 0x25760b588ae917b 0x3ca2519cce51479)) (q (w 0x80c35d4a69808e 0x2cd62a184b69663 0x19fc5a6c1bb0c29 0x2d863298f868cff) (w 0x232a611c1851141 0x196c7964f0381fa 0x228412f86c09e2f 0x38b44614f2b891a))) (q (q (w 0x109602c84249e8b 0x2aa27b1c2370f09 0x1eb439b4f858102 0x35a463847378e3a) (w 0x19941d685fc9ad3 0x20a62d488289f0f 0x15aa7c4c3632021 0xf3400d4f9d8a42)) (q (w 0x15742b2903a9fbf 0x339e1a38ce69fc3 0x3e1424b8c6111b9 0x2ebc19d4fe98102) (w 0x3fa45094fed8622 0x95c51e4fe98102 0x40361888cd4947b 0xf72810c3bd09a1))))))) (q (q (q (q (q (q (w 0x40a61f683f1089e 0x234a819c6790c4d 0x39243d0504781b2 0xed42fe504982ca) (w 0x2ff446e505d835a 0x419e0148c8ca0c7 0x2372834ce6311bd 0x1bcc2ff507181b2)) (q (w 0x40c42c50738dce 0xae42218a6890b3 0x29a624b84d51442 0x3db45368e510b6d) (w 0x41d60dc82b894db 0x197283bc0290971 0x2c744a64fd39fa6 0x260a83cc48b20ae))) (q (q (w 0x2dec46e507b88f2 0x26de4db85b6a0fb 0x1b5a83fc4850ba9 0x16344c150818902) (w 0x3fa61728fe8a107 0x3d4a842c19f15b1 0x3cfa7a9c3c3077e 0xef48195087837a)) (q (w 0xa8c83b8c0ca067 0x31ae2a08c6a981b 0x303425c84b70006 0x4d43fe8808a0ef) (w 0xc3418081a30a6e 0x12dc00180f50172 0xa1460682a10546 0x2a205cc49716f6)))) (q (q (q (w 0xd1440947fd8122 0x68a844c7d3101e 0x422e15082a3061a 0x398c25c8811096d) (w 0x160c14289a1092e 0x3d460648118b02 0x41c44088a3901ee 0x26847f48757092e)) (q (w 0x2041a28f85050a 0x2ba44d090889023 0x20424b84b9074a 0x288407a80f71f0a) (w 0x3d48388c0d068a 0x28344088a2101ee 0x27743d387bb142a 0x292c4d08fe9092e))) (q (q (w 0x2047c28af7050a 0x60008c6a874b 0x996137826503fd 0x125c7c2907d0749) (w 0x184440943a58102 0x20465ba8bc10f12 0x155c34088631065 0x125c83e45578b0e)) (q (w 0x15742b289828b0f 0x371c2ae89829027 0x5ec52a8c270b9e 0x277452a8c269067) (w 0x371c2c7898290c7 0x31ae19f902295ef 0x1c9434e836b17a5 0x20ce41989dca047))))) (q (q (q (q (w 0x1c3c41a86f91d49 0x20cc4318af6a0fb 0xe944ee817b14aa 0x2aaa1d2c0811fd2) (w 0x161c7c248338ce2 0x7fa1d2c3a50102 0xb1438082930e8a 0x288a2c3c72d06be)) (q (w 0x366c3a58479090a 0x266641a907d1332 0x234257bc25f06fd 0x40c4434fe981b2) (w 0xd14574507d81fa 0x66c1cf8e56a113 0x423e2858e82a11b 0x2382848c6af14a5))) (q (q (w 0x3a9448250939cca 0x1cc452550958326 0x192607b8648a12f 0x301284cc71f17e5) (w 0x39b41aa509b8dba 0x1e6422e8c8e9cdb 0x329c573509d8e92 0x324413482730e9a)) (q (w 0x157440242738716 0x427e6e38804994f 0xdac199883318e1 0xfd47254833991e) (w 0x1a4431343f58b1e 0x392e335835498e3 0x249a850c6910d99 0x428e84b8081074a)))) (q (q (q (w 0x1c3c2fc90150bfd 0x3a0472586cea02b 0x17fa62bcc570d1e 0x18a2725c3b50362) (w 0x380442250a580ae 0x429e24b84b7136e 0x1b1c37386eb0c45 0x1ce40b4838b0ee6)) (q (w 0x3d2c3c185bd067a 0x1dd47c18445087a 0x429c29a85410a6e 0x2d7451083bd008a) (w 0x427a363c4970afa 0x19a448d850d0aba 0x9d4573874d0ee2 0x19ac1b3509f84d6))) (q (q (w 0x42a61c5891b06a6 0x2b0c2b28dc7205d 0x246c09b813b0a1a 0x427c3a686ef05fa) (w 0x4de854838104ea 0x9d41d68ec51445 0x1bbe2fd85f90e96 0x15942ae8dc70821)) (q (w 0x4dc47d850d1586 0x4de04f86c702f2 0x1b1e36a848b1235 0x23ec561876d06cd) (w 0x2dec363869318be 0x4dc1c383851182 0x1c3c7524137892e 0x1b9c37588bc870b)))))) (q (q (q (q (q (w 0x1ce40b487730716 0x3d2c3c185bd067a 0x3e0c21d8445087a 0x429c29a85410a6e) (w 0x2d7451083bd008a 0xe1e3bd84970afa 0x20143a5855d0ee5 0x246c2868c271b8e)) (q (w 0xe1c0bc8de90e1e 0x428c5258137013e 0xe7c7e285fe870f 0x3643b6caa10d8f) (w 0x17741c382ff1182 0x428c09b8de90e1e 0x1bba09bc2e11496 0x1c3c6188d630df2))) (q (q (w 0xb8448f43878cc6 0x24aa09bc1370ddf 0x405245ec8e518ae 0x6c00f8015072e) (w 0x39b4647909d0a42 0x2974555843311ca 0x1c3c2ee892b0e4a 0x37aa752c8bd1bd2)) (q (w 0x39b462f8deb8d3a 0x22f46f4892b11ca 0x18d44e948bd9d4a 0x1a743124ea593b6) (w 0xa6c17088bc8d3b 0x292c85181370dde 0xb644864137959e 0x35c02281fc8ddf)))) (q (q (q (w 0x2d7451085b7015e 0x15142be8497096e 0x24ac3df891b1182 0x4de09b809f0f52) (w 0x7f61da81ad1cad 0x303415081411ffd 0xa1424b80d9096e 0x4de17081368283)) (q (w 0x4de09b82e11241 0x239449283871239 0xb8449248bd85c2 0x18c445e87bd1d8b) (w 0x4dc52580810c66 0xa145d18abe826f 0x2b3c09b82ff1522 0x14d437c8b6c826f))) (q (q (w 0x1c3c3318acb1862 0x108e2118628917b 0x317c19883551bd5 0x4b61a9812c957f) (w 0x247a1a9c4971985 0x17a45504cc38c62 0xa926f5c0811582 0x25527e2caa10bd2)) (q (w 0x18cc4f1502f859e 0x358c13a509f93d2 0x83e02f820e84eb 0x41e281bc137206d) (w 0x2a8e4b78aa302f6 0x25c481bd0371bd5 0x25ec4978497117a 0x26da851c137212e))))) (q (q (q (q (w 0x21142be87e5041e 0x40d40ba87d30faa 0x125c81880db01a6 0x2a848468ac0841f) (w 0x50483e820f0fcb 0x25cc387903103fa 0x25e431a863312e2 0x25d44b384972146)) (q (w 0x25ec0408911125e 0x42365488137212e 0x24ba638c3cb18e1 0x4dc84b897b206e) (w 0x2f6455150379522 0x4dc488892f092e 0x50410782a09547 0x125c142903120fa))) (q (q (w 0x2a44488897512ce 0x25e4319897303fa 0x204488892f1546 0x423417f909712f6) (w 0x4dc81b89710e1e 0x7fc5d5869c841f 0xeb45af469d8e4a 0x1c142568cb916bf)) (q (w 0x34d434e8bd9852e 0x17740fe88870352 0x25cc38785310e4a 0x25e431a863312e2) (w 0x83c4bf87491546 0x25ec04088ef1222 0x83e5289097026e 0x12d2551c0f314d1)))) (q (q (q (w 0x2cb4497508d892e 0x2cb609b820f1fee 0x36c0698aa302e9 0xb120bac2850fca) (w 0x93c44382951c66 0x2ae439683bd07a6 0x252c5e78da31ef6 0x1dec3e585ad02ea)) (q (w 0x18cc4b981fd12ce 0x25ec04089791222 0x1a745ec888682eb 0x1d2439285311a6a) (w 0x7f40d4817512fe 0x18cc48889730bba 0x25c43878b2d12f2 0x204477892f206e))) (q (q (w 0x83c84b813712f6 0x19ac0ff413794a2 0x1be43a68d590eea 0xd8c0ff41758ee6) (w 0x19ac10b86ce841f 0x2a8e3488ba494a3 0x2cba55cc4752075 0x8542fd4b2d819a)) (q (w 0x6e48194ba59b02 0x2f66437892a979f 0x329a6accd1f1219 0x5ec5618dc7184e) (w 0x246a653c7b70a16 0x329e4938ca71ab2 0x189a6acc36320a1 0x2dc44ed4da38372))))))))) (q (q (q (q (q (q (q (q (w 0x274c5bd88d296e3 0x1a963528bd29c67 0x30fe3b78c3f134d 0x4dc3ab8e6520bd) (w 0xb140dc86149ef7 0xcd42e5815905e6 0x8942158c271c3a 0x1dcc3b789a71ece)) (q (w 0x18bc2ec88e506da 0x3ab20acc925123a 0x15d484d42f388e6 0xbcc402847f0b96) (w 0x56439c874b0dca 0x3994487872306a6 0x4dc2ec850b092e 0x23047bd892b0cf6))) (q (q (w 0x423c48f8925123a 0x378468f87071236 0x90c13f4159994e 0x39ea121c0ab0146) (w 0x2f6448d42f38fb6 0x4dc0ac87b90f46 0xd4e3378efc82b3 0x12e22a7c54f19ed)) (q (w 0x683b84b70002 0x2fca5ecc5a11009 0x1c1c49587a30e3a 0x347e4248ff297e7) (w 0x243c7bdd089123d 0x1c1c49282d52132 0x394a81bc1370afa 0xfd44024e5381e6)))) (q (q (q (w 0x1bd41a9817b1b8e 0x246c2858eeb0de2 0x1c1c6538497206e 0x5666f08bf302b2) (w 0x1ee448d886f026d 0x5664868bf302b2 0x269a1a9c5a12055 0x427435243f58856)) (q (w 0x21be17883348d4b 0x23221fac3f50edd 0x23261b481051d16 0x17fa5f9d0830b9d) (w 0x1c41da812f0072 0x37861b885b8994f 0x12ba745c159124d 0xbf4064c0c90a5e))) (q (q (w 0x10c2257c29316d6 0x13cc6084431806e 0x2dae2ce8f048a5f 0x2632608c72b1a45) (w 0x1d6c28c498d89e2 0x1d6e08288588a33 0x347242cc7091d05 0x1ed460a4d1d8836)) (q (w 0x348e27d8f1e982b 0x34ba53ec18514f9 0x1c247754d2f80ea 0x3c160cc90949dd7) (w 0x3d6a725c7171c95 0x81c6774f1f8f76 0x313e3198c4e99df 0x35e21c7c38f1b29))))) (q (q (q (q (w 0x27c7b54d798e56 0x29363ab8a4c9b2b 0x3ffa794c3911e51 0x5c1264f5b851a) (w 0x3dae2869078849b 0x153a62bc7b318ad 0xe447c1454f83ea 0x389600b8e249f07)) (q (w 0x3f2a5b0c63b16c1 0xe447a94fcb8c76 0x2d960dd8b649ea7 0x3d72058c0070161) (w 0x345c5ed4f5d8722 0x496092812697b7 0x29a2093ccf91e45 0x1c3c7824a69813e))) (q (q (w 0x3c8e24f8f5a9e0b 0x38927adc31d1edd 0x345c7ae4e258816 0x1c1c3dc908e9ebb) (w 0x40de1b18d669fff 0x172a419c59b1065 0x371a828c58f0aba 0xb7c0ac505f82f6)) (q (w 0x41de227862282b3 0x56283cce6511a1 0x1cdc495415985ca 0x21966e388648e6f) (w 0x22d2841c17b20a2 0x2192844c74b0aba 0x10b43b7486582f6 0xb1419e8788a12b)))) (q (q (q (w 0x426e31387010cf2 0x428e37886fd0589 0x1e72745c2d31d15 0x3b0634a8ec11f12) (w 0xfbc31384550d4d 0xf4c0e5805d012a 0x4dc64e88dc812b 0x5647458961128a)) (q (w 0xe7c807877688ab 0x5644934e8b8a6a 0x220e44186889f13 0x115622a82db1f11) (w 0x3e2623f84730029 0x1d2481190371d01 0x1a6c62a500f8f4a 0x41ac3664c558b52))) (q (q (w 0x2fce0c78bf2a047 0x2fcc40985971b89 0x204e4ee87a710c6 0x122c331900b07b9) (w 0xed41f6486398b2 0x904290879c97e7 0x198c83686cf0ad6 0x30c4199869706b2)) (q (w 0x2352805c7a50e92 0x41b649e906b81b2 0x1e72854d0471275 0xf2c62a50ab8482) (w 0x2a063838a8098ab 0x16344cd801f203d 0x2512856c597203f 0x29dc0ac845520e2)))))) (q (q (q (q (q (w 0x1156661891c82b3 0x125c5508e8b096d 0x1894375877094ef 0xd8415e866b14a2) (w 0x1d243d28e810d1e 0xdc45d747718e5a 0x16f43c1878907ae 0x2d74022843d088a)) (q (w 0x294624b857d09a6 0x429c2a085371f05 0x294424b84d3008a 0x330e24b857d16ba) (w 0x42a425b85351b49 0x125c4f28cc31236 0x243422a8605013e 0x3a2e0ac81370102))) (q (q (w 0x2bc406c830f1f89 0x24343b8892b1d16 0x239409b82af0596 0x3a2e0ac808108aa) (w 0x20422a88e5201d 0xdb43988e8b05ce 0x1e227e2c159026e 0x15f45ae8c89179e)) (q (w 0x122c2869082979f 0xd145e7891b0f76 0xa6c7e2892b15d6 0x125c22a8e8b05ce) (w 0x4dc1b680810e62 0x11145ed4e8b82b2 0x125c2be8b5d1406 0x3f163bb8739026e)))) (q (q (q (w 0x1eec7e28fe91271 0x2a8425a88bd0a6a 0x3604100821d1256 0x239424b82cb0ee2) (w 0xe7c6fb86050d56 0x198c38785dd0bf2 0x3e6c3bb421d9d16 0x1b427e2c6630e1e)) (q (w 0x188c0e78b9307be 0x1d340ff86930e8a 0x3b441538fc50de2 0x17e41cf821d05ce) (w 0x1cc424b85dd1bee 0x564472813706da 0x87674586630e1e 0x14d45758b7915e1))) (q (q (w 0xabc7458497114e 0x41b47f38b4e8d27 0x1eec245850d0d9a 0x24f44f88cc31236) (w 0x1d1609b809f099a 0x1e0c36e83d70001 0x288402286071e4a 0x125c2be8b5d14a2)) (q (w 0x3647f340018102 0x14343668af1169e 0x448d87bb0916 0x24ac3a2892115d6) (w 0x133415782cb0d26 0x198c2ef809f026e 0x1a4e0ac821d1d16 0x122c19986970d99))))) (q (q (q (q (w 0x1d243d2900b1862 0x38b446a46978cc6 0x3efc5754745826e 0x15f45ae87450c0e) (w 0x4dc14d8081092e 0x408c45e474582b2 0x246c3dd848b1e3e 0xb9c34b892b0e8a)) (q (w 0x3a2c331821d0d26 0xdb439884970962 0x8760ac88e5026e 0x1a4e2be8d171985) (w 0x1d1606c830f0ed9 0x4dc165890d1182 0x37cc48f85dd0e1e 0x564040821d1bd2))) (q (q (w 0x10542bb901a8edb 0x16fc3e88027087e 0x15140b784b5096e 0x177c09b84971182) (w 0x20410e89211bd2 0x1e9c4194b4f82b2 0x24ac3928b4f1236 0x1c3c6f9891f11ca)) (q (w 0xdb439882e71bd2 0x20410e876d026e 0x163c2e7483382b2 0x5ec4328b4f8aba) (w 0x1da45b64b798a1a 0x39a25b6c70f0a6a 0x54c82d4b9388e6 0x24945c988050b1e)))) (q (q (q (w 0x14344608b7916da 0xd145e7891b02f6 0x2d7c3b6890f1066 0x37cc387891f0bba) (w 0x20424b821d1bd2 0x2f3a0a9c159026e 0xd14487421d868a 0x125c10e86928edb)) (q (w 0xf4c1cc46939c72 0x25245fa88e09067 0x279e4f389e113ce 0x25244b290431bd5) (w 0x2e1434e4e2d93de 0xd8c5a985a12022 0x1e94740868f0e8e 0x6543124b858e92))) (q (q (w 0x38b43478725170a 0x39a64f3815302b2 0x40440ff866b18dd 0x1e947408e7d06c6) (w 0x279c0a981591c5a 0x279e73481990de6 0x264c07983bd17a9 0x5d22c3c1c90b0e)) (q (w 0x1cb42c382ff0dd6 0x17a429a8965054a 0x410c55084b71bd6 0x242c4a4848b1642) (w 0x54c040849713de 0x37744f387bb02b2 0x27ea4f3c9e70f76 0x3f72637c9ef0c62))))))) (q (q (q (q (q (q (w 0x17a481582a50cd2 0x12dc29a8e330c62 0xabc04083d71542 0x16843948369213a) (w 0x15d426984d1008a 0x56424b87a519ee 0x24ec318893c8bd3 0x25648368dea9bbb)) (q (w 0x2046ee8e2d8c62 0x17a47198e6982b2 0x279c6ee8c6f092e 0x27522f4c1590102) (w 0x38b40404ab7956e 0x5044694e2d82b2 0x7d47168f992062 0x17a42d68c6f092e))) (q (q (w 0x2044f38ddd1c72 0x5ec7b5414182b2 0x3cc84d86288bd3 0x1cb45ae84d3077a) (w 0x2f8c2f949e78afa 0x100436c83a1096a 0x1e247a58785053a 0x32ec11b8e931e4a)) (q (w 0x326c06d8e011e6e 0xd145ba8deb2062 0x125c34989d712aa 0x24e22f9c0050c0a) (w 0x255a716c92d043a 0x38b42f989d3043a 0x5040a982d3092e 0x54a2f9c159026e)))) (q (q (q (w 0x17a40a94e3385a6 0x17ce2f98e7d8f76 0x27c44ea82af1985 0x377471c86311cd2) (w 0x4dc0a080810be6 0x18245ba4cc382b2 0x27944e9800116ba 0x38e4040849713c6)) (q (w 0x2042f98ddd1986 0x39f40ac81370282 0x213c28c8e228003 0xa1481a84b5053e) (w 0x26a4550858712ca 0x134a0a0c605092e 0x15f410e8b5d1392 0x1d1406980db11a2))) (q (q (w 0x4dc24b81411542 0x37dc0cd81a90bbe 0x1c3c33185f9073e 0x17743558f05170a) (w 0x161c716414182a6 0x125c5c281411292 0x6a43558f05026e 0x50600081530bba)) (q (w 0x1594511848b2141 0x5043dd89990aba 0xdb42ee8df70bf2 0x198c3878153026e) (w 0x40d445941418002 0x28244fd89651432 0x2a8425a8535114e 0x140a08001092e))))) (q (q (q (q (w 0x34c06d82f28a33 0x2b048188db1053e 0x28244fd8965050a 0x23122c3c005092e) (w 0x1e9455582ff16ae 0xe7c7d4819b0b0e 0x198c3878bf50a32 0x146609b81410002)) (q (w 0x38cc28c907912a9 0x2e7c36b4519826e 0x5bc2c3c37f04a6 0x2aac29a82ff1186) (w 0x25247e489390f4a 0x177c09b87570a32 0x1aac00086630e1e 0x12dc72d84b88a33))) (q (q (w 0x345c269804507ae 0x125c2be8b5d14a2 0x3ea21ebc1370bbe 0xbfc1cf82a50336) (w 0x1c3c24b8a770972 0x181c26845f38cc6 0x182411b8f368c0f 0x1141a28b750f12)) (q (w 0x15f45ae83d71696 0x4dc71c8081092e 0xbcc43e43d782b2 0x2dd414290310376) (w 0x27544eb8955068a 0x34c06d8e3307ae 0x177c24b8e390be6 0x4dc28c81410002)))) (q (q (q (w 0x14647a2893885e7 0x223a179c2f3026e 0x11745b78167022a 0x1aa422f8d6305ea) (w 0x1b34133901106be 0x122c82e8f1f1642 0x1aac782866303ea 0x40a082f30f76)) (q (w 0x424c4b2411582a6 0x3bf208ac137022a 0x1eec331870f0e92 0x1ec7ef886283eb) (w 0x7d406c8ac520ae 0x454453855d0aca 0x40a98497099a 0xbcc3dd85ad0282))) (q (q (w 0xa14818887c822b 0xb4c4628141868a 0x36406988bd05fe 0x125c08a8e390be6) (w 0x42ef8153026e 0x415a08ac2f30f76 0x1b344cc8fe108b2 0xbcc3dd81150916)) (q (w 0x4dc1b680010cc6 0xb6c0a9400182a6 0x23fa000c001022b 0x31020fac8fd0c62) (w 0x6540cc890b0d1e 0xbce3dd85e884cf 0x6c00f80150739 0x146663f909e87af)))))) (q (q (q (q (q (w 0x17ce37c86eb0ee5 0x125c6f590310171 0xfb407a902c8173 0x37ac818839f181a) (w 0x143414284971542 0x1ec63b80b91d4a 0x38cc63d809f02a6 0x56409b80810002)) (q (w 0x218e31a88da8c13 0xe7c77948bd91a6 0x18224cccaa117aa 0x23f2304c15305b6) (w 0x2dc24d4c9050c6a 0x20463b84970c6a 0x18224e4c1590002 0x20463b89c9208e))) (q (q (w 0x25da4e4c1590002 0x25de2d68a691dda 0xb4c63d82851392 0x31dc06c80d301b6) (w 0x428c860502a6 0x182406681590102 0x24f2304c15305b6 0x276a4e4c9430c66)) (q (w 0x2252511c9d50c66 0x14c438288d9095a 0x25943a487251a6a 0x2b0415182830d26) (w 0x6b40cd8605026e 0x17e433781531cae 0x1c3c2ee8aa1073e 0x12dc2a288c30c12)))) (q (q (q (w 0x2ec2528ce33092e 0x14c446c8895095a 0x1d243928d350d3a 0x1a4c0fe8b5f12ca) (w 0x1814387813711d6 0x18240a985dd0352 0x7941808f608d27 0x14dc1d4882c83cb)) (q (w 0x79453bc87107ee 0x40d441e884f1c46 0x1a4c10e82852062 0x125c3ab80d301b6) (w 0x38cc00286090bbe 0x8765288605026e 0x232c14b8bc9003d 0x7f45af8d350a62))) (q (q (w 0x25243a487250d3a 0x1c3c24b88e91c5a 0x17740d481371c66 0x234214bc60902a6) (w 0x177414b8745043a 0x87609b86090e1e 0x17fc43885d71c45 0xe7c1c7819b07ee)) (q (w 0x39ec25a8141053e 0x125c50c8db11166 0x1f6c2ef828503ca 0x50605c80d301b6) (w 0x29dc1a2857d1021 0x203c0a0884f1c46 0x40d40f287d3107a 0x177c05c80d301b6))))) (q (q (q (q (w 0x125c1428ecd2062 0x8744e48a1b1446 0x2043ab8e33000a 0x1c3c0008159026e) (w 0x17bc7f940b98c12 0x28842688bbf008a 0x25942ab83fb0b02 0xa8c17f830d156a)) (q (w 0x106c72b819b054a 0xe7c4af895b0a6a 0x1d5c55087e5096e 0x2e42d68001092e) (w 0x38cc3a28605000a 0x4dc30485dd0e1e 0x231414289768283 0x1d140a986050172))) (q (q (w 0x18242ee870f1c66 0x36c06980cd026e 0x5ec12641418282 0x3cc24688cb003e) (w 0x26641f883d30796 0xe7c286807b1ffa 0x3c0a0f2c1fd1542 0x5ec434821d8206)) (q (w 0x7f45af81e5019a 0x1c3c0a985dd0282 0x31aa0a0c0b90c12 0x106c64d83a91076) (w 0x12dc6068029061a 0x40c45508ac11656 0x79624b82851d9a 0x236a126c0f31c79)))) (q (q (q (w 0x36c4bb82978c66 0x398c0f280cd01a6 0x5044e48a1b050a 0x177c00081530102) (w 0x38cc00280b90c12 0x608a8159026e 0x33f415281a1129d 0x394428b84d08173)) (q (w 0x28d208ac8431092 0x1d2c3b741378562 0x405401c8dd88283 0x17741d88b4309fe) (w 0x79623d85cc82a7 0xfee2af85671009 0x2972298c0651f01 0x9a45734557957e))) (q (q (w 0x19a420845ef8716 0x17cc39681751546 0x5d63b9874b0eea 0x1c443a4899f1475) (w 0x1a4e76785bc8c13 0x16dc4db849d1925 0x7441e985308d3b 0x28942228f7e8a63)) (q (w 0x134c26b8a9b093a 0x1d162be8d191e66 0x1f9632586af1405 0x20463dd87a513c1) (w 0x59241ec347132d 0x21c62cc884f8122 0x22ce2ae85651559 0x1b8637083a70be1)))))))) (q (q (q (q (q (q (w 0xd424a7ca1d06f1 0x159c4c1435183da 0x9040ff49778abe 0x266618788c48483) (w 0x267e2af85670389 0x26de2d485a12075 0x2382501c25d1fe5 0x6b45de4a1d861e)) (q (w 0x28b45e14a238bba 0x1e0c19e86790c4e 0x15f44f386db144a 0xe644c949e78e5a) (w 0x39ec05c4993873a 0xc0c189881e946b 0xde4501837e94a3 0x12743a0851e9407))) (q (q (w 0xc6440f451f8b02 0x1bec6ea4a77860e 0x3e0254dc6691966 0xa1c150406380c6) (w 0xec424683f0958b 0x80c1bf4ae789fe 0x1af2590c30d054a 0x15ec2bb868b1926)) (q (w 0x1af644582af000a 0x2f3a5b7c71f1715 0x135a5b8c57d144a 0x2e1607b82b9008e) (w 0x376a5d8c4530c59 0x7c1cb4bc389fe 0xee41db84110036 0xe441c984d0876f)))) (q (q (q (w 0xee619e8ec68723 0x2f262af85672075 0x2f3e01b80310145 0x2dd407b82571e6d) (w 0x134a5face3d1d26 0x32ec0c64c0d893a 0x1fb440780df03f6 0xd1404f87cf0fa6)) (q (w 0x1fb406f41fb96ea 0x3e5263fc09f0f9e 0x127c2694cc3893e 0x2d7267ecc7f1f76) (w 0x28943c481b92066 0x358e1a2857d1676 0x227a41ec6dd1079 0x22da6edc25f0a62))) (q (q (w 0xde46ed816b0a62 0x744162833d06ee 0xa84141884d0212 0x3bbc169830f0e5a) (w 0x42606680e501d6 0x2494141c25f113d 0x14c60b481851316 0x1fd245bc0cf0fb5)) (q (w 0xb4c7ba884d02f6 0x39e42538563020a 0x401c0008a7f0212 0xb4c16889108213) (w 0xb4c48641098212 0x82084c1090feb 0x28a6edc895193a 0x32744af4deb8116))))) (q (q (q (q (w 0x140c04a4e2d91b6 0x3ac0958ddb1c67 0xdb417380cd01ca 0x39460bd88689c73) (w 0xdb408482e71c72 0x396e170884c9c73 0x4ac04a4e69910e 0x140c07280eb1cd2)) (q (w 0x6c0a99088812b 0x1efc2ea818f0562 0x4a4734809505ce 0x39428185630e22) (w 0x25671c810901d6 0x1efc265818f076d 0x158c0978031110e 0x39e425284a71bb2))) (q (q (w 0x140c09780690a06 0x38e404a817b1cd3 0x4ac71982e6812b 0xdb407280eb1196) (w 0x30e409b85d48257 0x4ac4978afd0f7e 0x42404a85030ac6 0xdb419288ca8257)) (q (w 0x5ec0978e690062 0x4ac73c8dd9094e 0xc62818109012a 0x39407581031bb5) (w 0x38f44474095819a 0x114c311412b912a 0x1734213812b002a 0x134c26a8575077a)))) (q (q (q (w 0x3764079856302f6 0x129c37f84950dea 0x140c04a8e79094a 0x109c229801a812b) (w 0x42408180948257 0x6e45d840958062 0x109c14282b9002a 0x30e42e6894b20fa)) (q (w 0x134c26a8575077a 0x37642b1817b01e6 0x129437f84950dea 0x25409085031cf2) (w 0x232a04ac0310212 0x158c07e81031eea 0x2342018c031012a 0x3345958095861e))) (q (q (w 0x2cac06a8bf48243 0x4de71e80f5061e 0x276c04f860511a2 0x24e44aa89ff13c2) (w 0x2b0a018c1090062 0x5ec084c7bb0ac6 0x35525d8c031064b 0x940fd4bf59042)) (q (w 0x7ee1428b2b053e 0x38f464d80f7012a 0x25543028001068a 0x19ac0964c39a00e) (w 0x4b63b987750e9a 0x355606780d50fb5 0x2ec44f08c3913fd 0x30e419289389873)))))) (q (q (q (q (q (w 0x3ffc58a40318062 0xb4c48b40318062 0x38ce01880011873 0x7ec71cc30f1199) (w 0xd1464d8e3d01ee 0x25440008605137e 0x401889351c66 0x25ac170891683f7)) (q (w 0x401881fb1c67 0x7ee07284c48063 0x198c1d880e30299 0x35469540e38e22) (w 0x157c25284c09cd3 0xc644134e798e22 0x297456e879c904f 0x1c4440283fb0b42))) (q (q (w 0x2b761ae8e6b1b2e 0xb844724e7d85c2 0x4ec19a4e7d9cfa 0x157c29986090ee6) (w 0x39ac3cd8cb90dea 0x1d246cb906f0e22 0x85c23a86d29d17 0x32e433586951556)) (q (w 0x38741b1855f03fe 0x23bc837904d1d16 0x1d2414d87111cfa 0x125466b46d39b2e) (w 0x335e51b84d30542 0x40ec0ff85a12099 0xcbc198832911d2 0x2b72777c35d1cd6)))) (q (q (q (w 0x157c81d841105ae 0x365c7358eef14ba 0x39aa777c35d0e22 0x359c65c8ef386c6) (w 0xcc41aa807e9dfb 0xd564cc894a80ff 0x26663a4836b1c39 0xd646cd874b076d)) (q (w 0x3c0e3a583589b37 0x28ec4d3842f0985 0x1302782c7490e22 0x3347ea4f458df6) (w 0x13227a5c7110992 0x153a7bfc6011f9a 0x16343a3454f9b2e 0x3e562d4904c9f03))) (q (q (w 0x3d3c2ec84a5190d 0x26647408e6b13aa 0x365c47d87110242 0x4112643ca3b0c96) (w 0x387417881b7048e 0x2adc740807b1eea 0x1d243b9860911f6 0x153c4aa8c870e22)) (q (w 0xb6c4b789d31272 0x7fc33586ce848f 0x3e5473583632022 0x153e4f0869511f6) (w 0x3d3a643c47507dd 0x365c123855f0a9e 0x159c7a7424793c2 0x1a640ff454f8abe))))) (q (q (w 0x1be43a681a92022 0x141c65946998cc6 0x140c0768f049f33 0xe5c2604fbb8ac6) (w 0x39415884110036 0x175484486fb01d6 0x140c0c388b50996 0x63a45ac5630e22)) (q (w 0x18b20c7c503030e 0x73e34f81cf07b2 0x2cac3f380cf19e1 0xf662ec85ed0002) (w 0x1d241fa85031625 0x316c5630e22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1491011),(4,1108005919353659542),(5,9076798003793396162710),(6,1805979735667294212),(8,1040455223477985427),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(21,62871669684270893737582734),(24,9372085527155850346583),(29,7342691439533838475398),(36,125908847075509),(38,9187519004480523124904),(39,999917878961578119),(49,7305671852795540676743),(54,972890232742617221),(62,118761685901447),(63,77078356160951919358484642),(64,66527433515093),(74,1008859097451700277),(76,67102983767830900373586054),(77,562980193548083220),(79,67),(80,8449559153044570308740),(88,1324114371378864147),(92,2150185501824687082370019671310342),(99,100067639189659),(100,117661972979867),(110,10182836931262867980295),(112,8302034753247350358097),(113,9335137994715808047252),(119,125908847091925),(127,100616589467780),(132,1139543211977121952),(138,551275048751903001356574278560723528859654),(144,8264812434147277987893),(146,107762273673298),(147,18777455061154226417482989511427604516),(149,1076480171736342663),(150,5192923329948073348983536458416288),(152,9002997515050206584980),(155,2576145824943459070698610758164509),(158,119859586490514),(160,9445872510601273245915),(164,118761216065705),(165,1085491219751534728),(166,1031443076219551892),(169,76473081517835373134643368),(170,7674638251220450508936),(172,139096274690133),(186,633901773675301928532467744951),(197,32040223829836485148057604),(198,1324114368627269638),(199,9445746396616023728321),(200,218259904036963),(206,468430992672546863),(209,1315106069726666756),(210,508963938873499696),(212,1139536614974136489),(217,810742502202318980),(218,68010194880076613185478804),(219,1026919682631049348),(223,2150158270771006118239628545024006),(224,14757800630218742456338),(225,6863013048721104756898),(226,119860593524764),(227,1121527164602957921),(231,9076838540037728886919),(233,819750800968704134),(234,1035923583082487942),(235,1035927981531652230),(238,1067443828376248418),(242,68010268698602297288294545),(246,1806001728584532012),(250,1035953269560516713),(253,9003002018649834406035),(254,1099005318040723589),(255,102266259734690),(261,59848580340443732211957862),(263,1148522920018280610),(265,11341824028),(270,98966181019700),(282,30239925592079),(284,990910679573176468),(288,860289795288826018),(289,4868293345967529398097962876371080),(291,348491185451032967396647962663733271928928),(292,1148554810352263394),(294,680113367083835445),(305,436895897461628957),(306,837766848812695697),(307,132506654630014),(310,633902378211998715989378482321),(313,348491185511909907976733763917101919371409),(314,633901773564567400001813487778),(315,9408974517204422500559),(321,756683909819277361),(328,125909182636167),(331,1080930438069674012),(332,2039862),(344,9445872495206566863053),(345,212945636320753039272520499204),(353,9408924972110560551080),(373,869294794445946934),(377,139104395993257),(379,123709689569415),(380,118211795779765),(381,9076897086833086128283),(400,269902967459890680502558244892),(401,307041168638452088749129302044),(402,139104395993301),(403,869298644079460514),(406,8892267485169968095374),(409,1139514621721690274),(411,138551351550132),(413,563017030878896181),(424,38085074311363111413989420),(425,9408875428115539132518),(426,864791188107345973),(427,9445881521098123124919),(428,9445872513900143747292),(431,105015642783906),(432,1148522920622260386),(434,11342274612),(435,1153054011597529264),(442,819701865049923605),(445,4169256928723025002513),(450,1139543212245663908),(451,77380587593330981445533858),(454,80273342496835),(455,3689691126247949647876),(456,6308945987),(458,213861857525859),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,414377900129812485),(466,9150346227178059522133),(467,1459212463857246212),(468,1459221259950268420),(475,1031444175731146949),(476,105016044560416),(477,125359158239381),(480,3837386691974577709063),(482,1468220762757849094),(483,1468229558850871302),(491,124809201172684),(492,344383702011558466345672837588179411705885),(494,1035945575865442438),(506,633901773896676373164203933905),(508,292768064196575261),(509,1139532216055480488),(510,15369674899),(512,15053020595190753755202),(514,923326993851793540),(516,932334193106534532),(518,631425893449098665299034153170),(519,986377388634980484),(520,119860593524899),(523,58829375463477),(529,76775866424604137023193254),(530,999908529421893767),(536,13221855373),(538,66800826099900788803485832),(547,508942495712141344),(549,623994323798500117755466940549),(550,38387453479846891496267846),(554,1035953269896061033),(568,4612109407376003186714),(592,972895727750643848),(599,41543324348218522390642658449754120375),(609,990910679573102740),(613,633901773527669425848832401556),(622,563017031214342189),(624,999917878962077846),(627,140202229817479),(652,1080990369707925609),(655,572007736318550042),(660,12950091770787864870978),(662,138554573168781),(663,127008694296791),(664,72543850968404172227387421),(679,9335061429123894853728),(682,2150173130585465956269840052797468),(683,77078356151939224357576866),(694,138553499295956),(697,2251617368972795316747496375877660),(707,633898146602046584692788396064),(708,311992929939422362203222278210),(725,67626274054214),(740,8302034753247350751377),(749,1121517267924459668),(752,454899300049502253),(753,4501496501875354517541),(756,140753663434921),(759,42540427918928269018182463084981125265),(761,1153060608063275196),(762,468429892825489444),(766,129757741613220),(769,9408979025203170083004),(771,4095650118955552137298),(772,9445881522747256512685),(781,7932955736241568268438),(783,810701263603138593),(784,1013430876867526816),(787,130857387475110),(789,68725181653069),(790,77380661434356521475252437),(796,968366839355850900),(799,8412526014271543156788),(801,123615875086332472095555588),(802,9408979023552627589310),(803,136349576364152),(804,463918595878346759),(814,13429734148748914294828),(815,13429788193594314104876),(816,13429788191944442740780),(825,1080994217999302828),(826,1135039063399170220),(827,1135037413527748780),(831,4169432591651031146543),(836,13503521126143398363182),(837,906210194015852816455990435893),(838,132506252025925),(841,4685909895568966672416),(843,77078356138427325426868386),(844,633901773933556344464017268898),(846,555394991147974567026202939902962109530118),(849,1144046262788341966),(850,633902378470275652120437309614),(851,1144046262788145326),(852,1144045712428351662),(862,37269696852711108419847148909293599194629932490800),(867,73752924623129591595573268),(873,77380661434357070223114293),(880,802216581254857045536068108292),(887,12953387060),(922,98964435640381),(923,9187577550725990121598),(930,2576128492271751800856474963673110),(931,9445881521099398504670),(938,1144052860663316666),(940,37782953708079925550268453),(941,10134519862),(949,490925348289396781),(950,819747499681521727),(952,9408979020804250853538),(954,1153060608667254972),(956,9408812373322977894598),(965,38387453524891684802445374),(967,9371756706652786171986),(974,1153061708313116862),(975,131401304367238),(983,92365486563345),(999,1751936540138848260),(1000,436900846605959197),(1001,1769950938648330244),(1002,1787965337157812228),(1003,1121526064957112516),(1004,1751958533056086060),(1005,1823994134176776196),(1006,3318039),(1007,1842008532686258180),(1008,7748447747163028619411),(1010,5132053810960900509428407146889297),(1011,468430991934283783),(1012,508960090515578897),(1013,3350797),(1015,3252501),(1016,3318037),(1018,12282396724),(1020,139104663568468),(1021,3350807),(1022,7674777876553801015432),(1023,3318043),(1024,139649319157814),(1026,119860593524904),(1029,3252517),(1032,1157564208629399648),(1033,77078356169945372502720608),(1034,3350823),(1035,1769972931565568044),(1036,14352044320389790793794),(1037,1783483730447679532),(1038,14499618272979467206722),(1039,1819512527466643500),(1040,1842030525603495980),(1042,3350833),(1043,311992928795602618697717760029),(1044,1148554259388268664),(1046,50583642480708),(1048,3350847),(1049,1040440926202380420),(1050,9335178533710396661980),(1051,3252549),(1052,3285317),(1053,3318085),(1054,572019279445516335),(1056,3252551),(1057,3318087),(1059,14794766178158820032578),(1060,14942340130748496445506),(1061,14610298737421724516418),(1062,92368775725188),(1063,8191286718314249896081),(1064,4686026999605779816518),(1065,277330608654923736974124138512),(1067,3285329),(1068,1153058409308528856),(1069,14757962780698666025018),(1071,123156644495424),(1073,1080930438069657628),(1074,9445872500154704789672),(1076,1013402835629555860),(1077,1499188),(1078,80273342496875),(1079,864796144500637868),(1080,8301967182756507205777),(1081,1157565308946677872),(1082,69825498636355),(1083,1026900988382969956),(1086,2028404388097684947838993942331398),(1089,12064675088394053337134),(1090,954843394345042004),(1091,864771401797632064),(1094,1134987379439861884),(1095,1143994578694602878),(1096,1080944183911415920),(1097,963850593599782998),(1098,819735405523927094),(1099,1035908187637710950),(1100,1008886589873487968),(1102,657604719426961424),(1107,1148557009375502556),(1108,567041827846159126976353247292),(1112,8486529173794392449040),(1113,9335065932723455115348),(1114,633901773527669425848631017665),(1115,122406174444905658178387972),(1117,32040297805993102333558828),(1118,1080989263015518236),(1124,77078245453459833969107104),(1125,810728206269186100),(1132,981897982156128310),(1137,105181121517887267174752284),(1139,9445818456959310536864),(1142,508960089911697440),(1144,118761216049321),(1146,132506655137927),(1153,572025878461669447),(1162,9335065928322052685958),(1169,572025877991931983),(1177,138542827675701),(1184,119989023840511190087385094),(1190,132506252247209),(1191,9150125528253511147552),(1198,8264789916149140955165),(1204,1085493419378909320),(1211,9335169515514951745656),(1217,1117012568181407864),(1218,1148557009039925461),(1219,8892362091552226476165),(1221,292763116058705949),(1222,122060220833975),(1223,1040455772025577638),(1225,69822218352273219801628804),(1226,554003234286264358),(1227,572024230469156911),(1228,77380661434358719961358498),(1229,1148541615004549255),(1230,98967322140813),(1231,1139532216055480348),(1233,1116972980930379896),(1234,8744783630414852522182),(1235,633901773896676373164203933900),(1236,1080989265834221673),(1237,247607957346947703477683503110),(1243,1148540514217656372),(1252,8855473082259047522356),(1260,4685981958661636603942),(1267,8523220012053610373207),(1273,68725584339004),(1279,15033172032),(1281,122106193763037305243140128),(1283,68726725025851),(1285,8854932610720404930640),(1292,463924093772251215),(1293,8855473083358559150134),(1294,1143983578947231797),(1295,69827377741886),(1296,51682885672982),(1297,1040457422299537541),(1298,69825297276990),(1299,1143983580289343509),(1300,77077323026176458423279776),(1301,123709488226454),(1302,130857387319462),(1303,572024230469492798),(1304,1153061708313116883),(1305,4686022496006420889647),(1306,8194355953691415560143200380420102),(1307,51682885394454),(1308,34088551882774),(1309,9445881522748330311893),(1310,4685981960860726730799),(1311,9408839395470833500310),(1312,140202229817554),(1313,116558367064148),(1314,1144045712428294318),(1315,9002984002601855647877),(1316,423386197419933718),(1317,983104),(1318,76471790025011701868167220),(1319,9445872512251077689564),(1320,14905446628856040898589),(1321,495453140528439366),(1322,14563606624),(1323,98967388422196),(1324,12080119860),(1325,119309091897396),(1326,9408979022452780179644),(1327,990910679573217461),(1328,118761216049285),(1329,79171347292193),(1330,119311307178080),(1331,119308286689364),(1332,252566065286988412263367589892),(1333,1148557007965921461),(1334,539061437393782748522743209248337298997254),(1335,1139547611097399511),(1336,1153058410315129045),(1337,77077323035185857238147232),(1338,1148541614803321025),(1339,14905446626656480772125),(1340,1013428673481703560),(1341,1139536614974398628),(1342,123709958094993),(1343,14563410004),(1344,140204713124056),(1345,65288635762665729982890036),(1346,4464621033075656753200),(1347,14563410006),(1348,7932847631706153353351),(1349,119309897203776),(1350,105564458188854),(1351,12885426230),(1352,524342),(1353,1108012517094514854),(1354,1040450275608510614),(1355,69827377872990),(1356,135255031472338),(1357,626471413245742985883552489677),(1358,968383332164452484),(1359,9003024536647971258573),(1360,47834460618772),(1361,1108018014988288207),(1362,69827377872958),(1363,12080578612),(1364,983092),(1365,9445881522748867313852),(1366,981901280825409620),(1367,119309226115126),(1368,572024229194113079),(1369,572025878461554743),(1370,9408979022453115945148),(1371,8486529217774857560160),(1372,8892312543159427432500),(1373,983068),(1374,81919253839900),(1375,9408979015304142626978),(1376,30240126828564),(1377,1153054010859290784),(1378,32989308690452),(1379,136905774579798),(1380,92368976642100),(1381,9445872508951536042172),(1382,12953485364),(1383,524340),(1384,139104663273524),(1385,1143996227424780340),(1386,1080945831702069300),(1387,4686017992406457778224),(1388,262470492037476332793191841836),(1389,9408979020804116955332),(1390,633902378470253119276410273954),(1391,9445872513898734330044),(1392,9076901584935490994326),(1393,69823657410009289765077124),(1394,572024230267854903),(1395,1031448024021344392),(1396,572019281996005438),(1397,442420),(1398,6715051738727738425397),(1399,11341840412),(1400,442396),(1401,118761014739080),(1402,876598),(1403,508942496047562769),(1404,14563606614),(1405,144296838723723621971026709771024144056324),(1406,810736450055700532),(1407,9076770979995400429718),(1408,77380661308244735987212496),(1409,1013428677844189334),(1410,15101255815),(1411,17047691390),(1412,69825498669118),(1413,9335052421375286984858),(1414,77380587521269540660576461),(1415,46733808001044),(1416,1148557008301629628),(1417,1153061707440652496),(1418,16711942240),(1419,572025879736934462),(1420,1148554810352132309),(1421,9002984003701568995476),(1422,77379554463061318557016224),(1423,8523287566048020906046),(1424,292763115857379348),(1425,4685909891719199383574),(1426,10134519894),(1427,563017030140600349),(1428,563012082607030332),(1429,32989040254996),(1430,118757323317269),(1431,118757323341969),(1432,4169459615997977010213),(1433,16711860310),(1434,563003285440184340),(1435,1008875042450939989),(1436,69827377725500),(1437,571992890495352870),(1438,572025878327337013),(1439,1040450274332835975),(1440,17114521813),(1441,125909249728676),(1442,45633759518740),(1443,77078356138428423997939765),(1444,2271904730338006202848682145497134),(1445,572008834085085206),(1446,4058752127208773836847),(1447,9445872500154771898528),(1448,9445881522749001547998),(1449,1148548762367180998),(1450,76171329727819428086251716),(1451,32989040255012),(1452,11990861078954968186946),(1453,37783101313563761207377956),(1454,572010484829143110),(1455,1139544861513105613),(1456,309519165997544756919495245870),(1457,76473634987712128721838227),(1458,468430989786751023),(1459,34088551882790),(1460,3984965149814021595204),(1461,1148538315932745878),(1462,77682818994189795821527122),(1463,1153058410180960469),(1464,8522967772538641825847),(1465,69827377856604),(1466,571992890495377446),(1467,76473634987712128990462130),(1468,140754468741288),(1469,436895898602479645),(1470,896286151345365074),(1471,9445881521099734106327),(1472,4686035998007666155573),(1473,562985691240636436),(1474,423386197420032007),(1475,1153054011731607725),(1476,1144046262788087982),(1477,1153058410315284693),(1478,140754200477909),(1479,562985691710398496),(1480,77380550699847784177729740),(1481,1013430876934627488),(1482,1148555905367113890),(1483,562985691106377760),(1484,563017031214440493),(1485,38388007008284184792236081),(1486,508960090515308561),(1487,114905475416096),(1488,414377898519330836),(1489,382838957232504861),(1490,73753182891143742128267432),(1491,563017029805252677),(1492,97311141642272),(1493,1040433780048076967),(1494,572025879736918108),(1495,67623992074260),(1496,5152358511949326915397789655236695),(1497,563009333223923732),(1498,4612172464368527114300),(1499,68725651431484),(1500,563000536661000252),(1501,436895897662758932),(1502,1031448573777313925),(1503,69825297104947),(1504,572010484829167686),(1505,1031448024491663508),(1506,1135007166018068534),(1507,1148553160883396798),(1508,9335047913926496256052),(1509,864759852227338293),(1510,122602056810528),(1511,7674732831760427630725),(1512,34156250018197383458308128),(1513,9445881522749001547966),(1514,47834460635158),(1515,819708464737198134),(1516,1148540514352070824),(1517,314473646348514927369418973228),(1518,30240126844950),(1519,950329346873811014),(1520,972894631594852533),(1521,15053034108739421585474),(1522,563000534983155732),(1523,92367366135901),(1524,9003002017000365522965),(1525,1144031964371361887),(1526,75566940623001156706558099),(1527,563017029335351325),(1528,2039860),(1529,1031443075212312709),(1530,277332120402588641210264829996),(1531,563017029335293981),(1532,16913473660),(1533,1153054011731583152),(1534,562996686222671901),(1535,81919790981202),(1536,495453140528291910),(1537,562997787881611284),(1538,572024230469492830),(1539,562996688168656916),(1540,1013428126947508360),(1541,1121523316177813670),(1542,51683154124822),(1543,74357239914028594649227462),(1544,130857387729111),(1545,972895730301067411),(1546,1148555360443572417),(1547,495453140528439334),(1548,572025877857533981),(1549,77380587570812985120686244),(1550,314470321470415540720478142508),(1551,10804756496),(1552,1071983720276615343),(1553,1013408883009814544),(1554,9445746396616225038496),(1555,9445872500154570481824),(1556,9445746394417134698656),(1557,77380144799408473029337248),(1558,563017031214735420),(1559,1013431976379195575),(1560,9445872513900143747260),(1561,1108012517093875847),(1562,9002984002597694365765),(1563,9445881518900173889726),(1564,14228578388),(1565,8781690634858913120422),(1566,117109263868038),(1567,42540427933790804778689814218214670496),(1568,1148548762367180966),(1569,8302021240249378193558),(1570,9408852906269715513494),(1571,127008761372838),(1572,62870636617056572025143429),(1573,1040450275138142343),(1574,9408852906269715611798),(1575,4686017992406793510960),(1576,127008023158934),(1577,9335151509363249086587),(1578,140203236384913),(1579,9408979020804250935458),(1580,1085491219751551112),(1581,1139534415213011092),(1582,1099010815599329485),(1583,1139516821281816738),(1584,562996688168853533),(1585,1108016365720871110),(1586,756673462579904565),(1587,633902378211998707192077582498),(1588,77380661402821421431185430),(1589,14905446628856175190060),(1590,9261364533069014925476),(1591,9371981942711529709673),(1592,132506654990502),(1593,8855473082259450224692),(1594,508942496181780497),(1595,8855464075059792781364),(1596,9372026978707803414633),(1597,8855464076159304409142),(1598,9298240002412830990441),(1599,3099179116718851145732),(1600,9408924968811891458255),(1601,66498890031610684440100996),(1602,307042076661112988414421516332),(1603,1085486271345246344),(1604,572008833883758630),(1605,1080994217999302821),(1606,382843355748802580),(1607,9445881522749001416894),(1608,869296994543485073),(1609,123314603042287727034376258),(1610,9261373529272213880982),(1611,633902378470248625024578281678),(1612,490942942623146004),(1613,47832917008403),(1614,292764215905853460),(1615,1153061707239112815),(1616,572010485097168925),(1617,572010485097603104),(1618,9445881522747390746814),(1619,73752924623210412411895941),(1620,7674777876553801015436),(1621,140204712845505),(1622,1139531666433941652),(1623,9408947481861890392262),(1624,1148536666665402575),(1625,1139529467276443853),(1626,1117015317564457080),(1627,572019281996062790),(1628,981897982156210240),(1629,69822679752751),(1630,1144034165945630846),(1631,7674638256168252833925),(1632,9408839369076446330934),(1633,51682885427219),(1634,1067415241476603984),(1635,9445881489759759892640),(1636,81917643235364),(1637,62129588469840),(1638,17046683702),(1639,122060287959175),(1640,972891882010476677),(1641,16912310332),(1642,572025879736918076),(1643,4949452702198146146315658387169302),(1644,8389484636),(1645,9445818463005819019433),(1646,972895730905170070),(1647,68725651284027),(1648,68725651234845),(1649,74961370777932934717407352),(1650,69827176046639),(1651,572024227247915055),(1652,307042983687519092713074475057),(1653,13466600604851732316226),(1654,1040453574210543826),(1655,37480832969660160073408558),(1657,1108007568553975958),(1658,9408979023553701462238),(1659,1153061709319749815),(1660,58830852235300),(1661,468430992873914404),(1662,232759024621524324023240015876),(1663,9445881516150522241214),(1664,756658069417115701),(1665,468430992672219143),(1666,31435871794158843363450912),(1667,544994935452770340),(1668,3837386691975785865248),(1669,1153061709319692471),(1670,77379185420048368298098742),(1671,1459212464192790532),(1672,9445881516150924902576),(1673,486445941273698372),(1674,1513271053555212304),(1675,8523702366),(1676,69825297129531),(1677,1157494381789184064),(1678,418872699906048006),(1679,2576128490155799620174094575067180),(1680,119989097627488584571437060),(1681,122060220252295),(1682,1148550411634622679),(1683,468430992873545735),(1684,572024229395554336),(1685,454892702778163205),(1686,1026940575633997924),(1687,1085491216597000332),(1688,414377900465856589),(1689,5172638446277990141194655717916862),(1690,140203236540623),(1691,1148550411634393254),(1692,127008492937429),(1693,9076766462650871070886),(1694,972895727079120967),(1695,44531004028663239178086170507977293828),(1696,9076798002144061317270),(1697,58830852235332),(1698,69826370846779),(1699,1139543211977179296),(1700,623995532539951399431013286036),(1701,4949442797771027124376360593703044),(1702,9408979022454189686972),(1703,77078356138423477673042082),(1704,8043748802220791185540),(1705,2271899778577775274351287710793772),(1706,14942159966419147726854),(1707,9408947495606859612326),(1708,140200551743650),(1709,981902380337037398),(1710,1116961435118477405),(1711,9408947493957323702462),(1712,1040450275608494216),(1713,69820151992636554038665266),(1714,38388006931716396070641746),(1715,633901773896662832675353378978),(1716,77380661402831873436385442),(1717,563017030140698653),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1720,1121518367436087446),(1721,2576128490155799620174094440783916),(1722,1004420928095387712),(1723,563003286043754525),(1724,8523395679381877997718),(1725,1080983771162443888),(1726,972891882479747205),(1727,118761014304901),(1728,73753182891143742128226472),(1729,8412688191692588777604),(1730,42041825443638678169279933591151755396),(1731,74357461319984127709347974),(1732,1085486270740832391),(1733,118761216065669),(1734,8412688191693260423366),(1735,1080995317645164735),(1736,76473745654667421699965096),(1737,7969930297429825085575),(1738,1918587497101152796676),(1739,9445881522748665798861),(1740,7674638264415596716172),(1741,77380587593330983257678030),(1742,1148554810553671896),(1743,311992929939422362203423604802),(1744,88859885128367218314625030),(1745,130857387474983),(1746,139104395993308),(1747,1468220762757849127),(1748,33853944789819434383802372),(1749,2271899776764091374508365482336317),(1750,563005484933161020),(1751,68725651497020),(1752,463906499438460975),(1753,463901001544548359),(1754,1085491219751551172),(1755,7674638256168252850309),(1756,292766964148076561),(1757,130300517253180),(1758,1148538315999994054),(1759,9408947495606859612358),(1760,436900846606229533),(1761,92367366103125),(1762,9445746397715736682656),(1763,1153045214162182304),(1764,1035945575395221638),(1765,1035950524204638342),(1766,9187451443338951557268),(1767,92368775749764),(1768,77380661434355418943291456),(1769,11275526276),(1770,76473782561672966145056988),(1771,122601385640006),(1772,9335065929974743072916),(1773,55011511845290072835792916),(1774,8486529193585601749044),(1775,9445818459157528420528),(1776,3579091739246523310141),(1777,138549740183645),(1778,968366288995926148),(1779,9076798002144061571255),(1780,1080989266169765993),(1781,7674566190327542120583),(1782,950348591616041092),(1783,118761685311583),(1784,9408979023553500029150),(1785,1080956277666685031),(1786,1080990365681393769),(1787,1099008066954502308),(1788,1121526065091354820),(1789,9076770979996407218326),(1790,797199263834407016),(1791,1121527164602982497),(1792,15089819494550180372486),(1793,1031448024491663570),(1794,9445872506202488479932),(1795,508966138433806372),(1796,563000535318634528),(1797,1153054010859307168),(1798,9445818456959444770976),(1799,52232909922324),(1800,130857387614374),(1801,9445746397715736690881),(1802,563003285440069692),(1803,1139534415481462938),(1804,9003002018649834406021),(1805,9187469459386929922181),(1806,633901773896676362166604251298),(1807,4685981937217938128913),(1808,170161456337575601869779096912309474443270),(1809,549493036112338997),(1810,122059683528839),(1811,572025878662783005),(1812,563017029805056045),(1813,436900847075991581),(1814,8855256872089779871764),(1815,4169432590550311739440),(1816,9445881516150320775343),(1817,14227767360),(1818,15053110685878018891834),(1819,292766964349378577),(1820,954809304853487669),(1821,999917878962151559),(1822,571992890495377430),(1823,563000534513369133),(1824,92368641204257),(1825,1013430876733325493),(1826,132506520920197),(1827,9445818456959444811991),(1828,131957436235919),(1829,125909249466501),(1830,391858251249369095),(1831,972865490375475223),(1832,123706400751764),(1833,972858892499558423),(1834,123705125666961),(1835,1099005318040944804),(1836,562985691106394148),(1837,106112671072388),(1838,1121513419298078901),(1839,1148550411231887568),(1840,292763116192899092),(1841,382841706011574301),(1842,382841706145816605),(1843,1153061708312993982),(1844,454892702778236933),(1845,1153061708514320574),(1846,9408979014204631015586),(1847,9076770979996205891767),(1848,121504558719036),(1849,2150158272584579369157601102675972),(1850,8892344075504718643360),(1851,127008962683044),(1852,1139531116745236676),(1853,14905446628856040955950),(1854,9445881522748665798849),(1855,121502545084448),(1856,1148557009375518910),(1857,1153058410180960472),(1858,571992890830938144),(1859,9335174021313602404500),(1860,9002984002601856114836),(1861,5192928284428313553111804684959808),(1862,14462751783887676211216),(1863,1076417492459208774),(1864,562985691710226461),(1865,571992890830938160),(1866,119687567144360528807575596),(1867,9076798002144061571207),(1868,1080994217999245484),(1869,9076838540037124972679),(1870,1121518367436087431),(1871,628947897750357090497287733383),(1872,1153061706366836926),(1873,1121530463808921815),(1874,8855464099249048592480),(1875,9076770979996205637767),(1876,1153058410315161816),(1877,9003074083391570157749),(1878,9445746396616225063119),(1879,8892344050210917433480),(1880,633902378359595187678180262094),(1881,633902378359608698477062373582),(1882,1099008066820260053),(1883,9445818464105330450577),(1884,4686035998007800373303),(1885,81917643235378),(1886,139102651064525),(1887,15503909011),(1888,77380661380303428932411554),(1889,1153054009650970799),(1890,16107708528),(1891,103908211408928),(1892,1085493418707820751),(1893,129757741613093),(1894,7181320242),(1895,4685909891720273322016),(1896,1139536614974202029),(1897,1040450275138723976),(1898,436884902144081949),(1899,125908511531156),(1900,1002768005627685544232784904196),(1901,626473226744648405331644784657),(1902,2150158273189152981948456065581074),(1903,1004372544080191591),(1904,572025879535558743),(1905,563003285574426644),(1906,127008090284242),(1907,1067471872701530248),(1908,9003042556543770403012),(1909,1153058410315161825),(1910,10805313564),(1911,77380661434357070224171060),(1912,114905475432480),(1913,1153061708514320571),(1914,292763115253374996),(1915,127008023134358),(1916,9445881522749001416767),(1917,1040457422433869993),(1918,2854842515468085685201174899046118281360719936),(1919,9445818456959444811989),(1920,116560313360519),(1921,9445872508951536042203),(1922,5192928284428276727193046584303764),(1923,47832447107091),(1924,563017029335531597),(1925,32038895686787773938122796),(1926,92367365873725),(1927,572025878662840349),(1928,901257829432703996034072281156),(1929,215421516141055859897210675204),(1930,508963937866604583),(1931,172884213794315999365151217887529065201710),(1932,20605326119329653072614739004164243522),(1933,563017029805154349),(1934,10256777048639016419346),(1935,1139543212245655728),(1936,69823657410009289765052548),(1937,391843405895991315),(1938,69826371084375),(1939,572017629976780822),(1940,3763487110841554223108),(1941,4564059674163878467607950323621940),(1942,2576128491667288936085707345477676),(1943,508966138500735047),(1944,633901773896676373163666931885),(1945,53332622811168),(1946,83019436843090),(1947,30830043577577798159613956),(1948,8486529194685113376822),(1949,138549807513654),(1950,12876304794493026664514),(1951,262463237744553761983627837444),(1952,1747451633954234372),(1953,152464114477142015958780054190553332850734),(1954,9261364524272049627332),(1955,1085498366040055973),(1956,32038674285319895036256262),(1957,5192923329040936262425792141099061),(1958,572017632325853246),(1959,1008926177124515936),(1960,1153060609002946765),(1961,262474421489161483201370275844),(1962,563003286044024861),(1963,1581237),(1964,999917878961954963),(1965,68725181423645),(1966,15053115172981817532478),(1967,8191327264454791561351),(1968,247607957346947703477347958790),(1969,572024227046481959),(1970,4686022496006420889679),(1971,105565801316527),(1972,1040455773166313607),(1973,1153054010858872992),(1974,119687567288493311217205314),(1975,562996686692458525),(1976,8744770122914773704864),(1977,120960574849172),(1978,14765695109),(1979,562985691710398512),(1980,132506252263620),(1981,69519433305869225346736183),(1982,572019281391763503),(1983,332154806985943009991273135773549839351976),(1984,77380661420846272550281435),(1985,32040297760945562395926534),(1986,57180443811892),(1987,132506520756388),(1988,123709689569413),(1989,4827785482278566801817606686490711),(1990,1099008066820259877),(1991,69825297096763),(1992,549493036447842323),(1993,81917643251765),(1994,1153061708514320559),(1995,1148550411634647238),(1996,139102516822221),(1997,121501739794500),(1998,1008928926910283980),(1999,262474119626695511910847709250),(2000,15089914069593136472110),(2001,9408695262138332397718),(2002,17614238568164229386743457245607403566),(2003,119688268305299409180672066),(2004,1139543212245418148),(2005,4686035980413466746928),(2006,118211460251793),(2007,68723436593188),(2008,9408924975959790854352),(2009,68726725238869),(2010,122060287959238),(2011,1652879341253935148),(2012,596755107654527193536763691024),(2013,633902378470248623925267964085),(2014,69827377856572),(2015,572017632124346423),(2016,4686036006804967137335),(2017,21104030009139818081447655068085469228),(2019,572010485164728400),(2020,66497561474192870334038068),(2021,279807395833728110513388732462),(2023,1157565308946219104),(2024,572024229798355023),(2025,277331515939669825596911108140),(2027,69826370871355),(2028,118760544960681),(2029,68726724976693),(2032,9335065932723052249140),(2033,572025879736934494),(2034,4169459613797343174701),(2035,108307734503444),(2037,32040297616812779986280454),(2038,563009331411722260),(2039,105007723020320),(2040,4612235519711716900941),(2041,14905541226988472623148),(2042,38387564232378275183771710),(2043,1157564208629153856),(2044,563017029469773901),(2045,8523251546600273920150),(2046,123708347285673),(2047,139104932913377),(2048,135256373731543),(2049,1842001937495810054),(2050,752161617890566214),(2052,9482765963555997745204),(2054,4686036006804832919605),(2056,1085469776657326242),(2057,9482765964655509372982),(2058,76473007717332334281031812),(2059,1099008066954502340),(2060,734156016010969188),(2061,32040223973969267557703684),(2062,32040223973969267557703701),(2063,77077323039681759478710324),(2064,109407715909714),(2066,17614218290707897049534109230584750124),(2067,5192923331761572758825936777707600),(2068,8486475169086804394118),(2069,1035947774888738918),(2071,1008912430745255990),(2072,391858251249393671),(2074,123615875171906914477318165),(2075,5192928284428645720605370663420066),(2076,69218234859624297375694901),(2077,981897982156111924),(2078,8032114009533835648090066039087132),(2079,563000534983155748),(2080,810701265482457140),(2082,72844643581776435227148424),(2084,5172633493308612027649046307143830),(2085,123156644495414),(2086,1153061708514443439),(2087,15033172022),(2088,9445872500154771898576),(2089,18611342099260499994968268333807706157),(2090,37782953708079374922121269),(2091,132506252263593),(2092,67623992074276),(2094,129757741392005),(2095,140752589619407),(2096,563009333223759925),(2097,9150148076489761267762),(2098,92365487054933),(2099,3136216737647807332357),(2100,9297717506237014646834),(2101,1035883995092918293),(2102,1035926877187514389),(2103,1148540514217754688),(2105,135805055565988),(2106,91812912316438),(2107,9076870067985174896847),(2108,8264573737319713398837),(2109,74962293160180313788874872),(2110,105563250786368),(2111,77380144799410672119685280),(2112,1153054011597365424),(2114,17614319690372888063741565640496234533),(2115,17614360195764928077432756408097587204),(2117,88255274473445787856699396),(2118,50583374045252),(2119,1153058410180960481),(2120,34156176262752335741722694),(2122,77380587633871627314897093),(2123,2039872),(2124,140754200461543),(2126,9445881522749001294014),(2129,1130507972356915350),(2130,9076838540037124710535),(2133,9445881514501053227183),(2134,9408852910117267865652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d234fc4730b95 0x172a678c563031e 0x1be47554fc588fe 0x198c1ac8acb1b22) (w 0x131417f8eba9b23 0x3ab2755c7110ee6 0x10441cd4ead88f2 0x21bc7b386a49f9b)) (q (w 0x158c3888ab50c12 0x11e42cc85d29fab 0x3dae0c38f6a9fbb 0x83a7efc349103d) (w 0x2f62107ce6b1f2a 0x16a41a94fe98b52 0x359c779902a86a7 0xd4c6a7904d0abe))) (q (q (w 0x365c3a488ff127a 0x3bce2d08d4e9acf 0x24aa803c5490b7d 0x2b7648888e515ba) (w 0x131409784a71bd9 0x335c06680f32017 0x3dd409682ff1656 0x4b60bc85070e22)) (q (w 0x227c13e80770ff9 0x16e413ec47502da 0x5e4096853507f6 0x2a442be88e51182) (w 0xb644888add121a 0x41bc6a7412d9222 0x1ff66cb8a6b11de 0x157c837904d1df9)))) (q (q (q (w 0x23bc6cb87490ffa 0x402a3fec29b1dde 0xaa535c5071eea 0x3f41cb4d4f8122) (w 0x141c53584c30206 0x4b448d4eef9eea 0x39ac2528804825b 0x1d2438889991d56)) (q (w 0x3b5277ec8e51b2e 0x39ac187900b867a 0x3bf2807c3fb1182 0xa14495900f0a0e) (w 0x33dc7358bd89dfb 0x24ac4878d9706d2 0x40da1b4c12d1dfa 0x2f663a48e6b1f2a))) (q (q (w 0x2f6440283fb1de5 0x2394495890d1b2e 0x220c1e3436986d2 0x2d743088237088a) (w 0x28943c48bbf056a 0x15f4591834501ee 0x341c6849084878f 0x2fb442644458bb2)) (q (w 0x3dd40e887670c3a 0x5d44f386d70daa 0x247a0bac7110e5a 0x33bc0ba8455088a) (w 0xde41bf834704a6 0x21d43ab830f1942 0xf1c4878d191a2e 0x16f42318f330d56))))) (q (q (q (q (w 0x23020bac8c10afa 0x5d60ba861d82de 0x14d43b3c61d0b71 0x24320bac57d02ea) (w 0xf1c0ba890f0596 0x4b609683690d56 0x24720bac16f11a5 0x3dfa096c91b025a)) (q (w 0x1bec198832f0762 0x1c441ac8acb0df2 0x5a413e43698cc6 0xda429a83fb0b72) (w 0x24444608add0afa 0x88c015427d825a 0xec47a54369814e 0x1322441c3590df6))) (q (q (w 0xec43888c1b0556 0xd6437d8663121a 0x39aa155c8831596 0xfec460816f1fde) (w 0x220e15582ff1256 0x1c444418aab1255 0x15f43b348838cc6 0xaae15585351106)) (q (w 0x230c45f8bd9133d 0x9f23b3c16f11c2 0x4b648d812d0556 0x16f4687853b16b1) (w 0x68466085750b72 0x341c1ec8d090bda 0x155c460891f0bb2 0x2484488892b121a)))) (q (q (q (w 0x1d5c489891d11ca 0x37a417f87110002 0x89433984130c96 0x227c6488d9884fb) (w 0xca462f88c102da 0xaae0b488e51222 0x19cc21b842b04fa 0x5f4053427d844a)) (q (w 0x317c44f8c91011e 0x24944888b9d0652 0x10dc215857d11ca 0xaac13e82250ce6) (w 0x894339842b086e 0x1d2c7cc8804814f 0x1c44053876f0df6 0x29c1978910814f))) (q (q (w 0x60c01540a7825a 0x227c2318c910126 0x23942018b9d0b7a 0x24c23b802a84fb) (w 0x5a40b6889f1922 0xcc462f88c104fa 0x100c47289251222 0x1d243a6892b0afa)) (q (w 0x29c3888403134e 0x1a8473340a7825a 0x24c015427d86b6 0x5b4231889f1922) (w 0x2fac2dc85b702d2 0xca41988c5f04fa 0x239448883fb1182 0x24e2b38535099a)))))) (q (q (q (q (q (w 0x5a466340a7814e 0x227c0be8ca884fb 0x9f42df846308de 0xfec339821b044e) (w 0x2aac52e84330a6a 0x17ba113c9250e22 0x1ebc5ce41838306 0x23943888183113e)) (q (w 0x1ce43c3833d124a 0x2fac49587110ee6 0x2a20c1c4cd044e 0x9cc04880770702) (w 0x5a40b68463113e 0xfec2dc85b71182 0x89c5f581830a6a 0x1c4426688e51222))) (q (q (w 0xfa2053c12d014e 0x141c03b84952042 0x269c21781839f32 0x24ac14187491476) (w 0x118c1bf8711124a 0x31ac48742278b7a 0x1e6c20987291092 0x15d42bd8577134e)) (q (w 0x24ac113825d0e92 0x1c444898921124a 0xbfc1bc833d06fe 0x29c30e812d014e) (w 0x2b6419f890e844f 0x24ac12e846919ee 0x8bc4898921124a 0x15d42bd857704e7)))) (q (q (q (w 0xdfc1bc85b90b7e 0x89c29a861d05fe 0x2122113c12d014e 0xdfc50186b31e4a) (w 0x16f47998ecf124a 0x18742be8d1710ea 0x4b405382ff044e 0xde412b8a50844f)) (q (w 0x243c4248c6b06fa 0x16fc67b857708d2 0x8040b785a90b72 0xfec33988c10876) (w 0x2aac3b984330a6a 0x248448987110e92 0x1145ae42ab924a 0x3fcc56c8115093a))) (q (q (w 0x7340ff82010e8a 0x19e448f890f1f16 0x1e0c6028ab1067a 0x1bf439c874d0f0e) (w 0x3b3c3b985f3147a 0x16f479985350fca 0x248447289130b72 0x24ac5f5861d1a32)) (q (w 0x1c4426689250556 0x4b405382271bd2 0x1bd45f48b2a814f 0x1c446e88bd3121e) (w 0x80c66484c88403 0x1aec4028261094a 0x209410086790d42 0x14ec2378c930762))))) (q (q (q (q (w 0x244c38885b90b7a 0x24444728e6d1242 0x28ec337864b0456 0x33c5988f608403) (w 0x2cac3f38679053e 0x15d4660879d050a 0x24c51d864b0402 0x2304486891f1be6)) (q (w 0xcc41978e6d157e 0x2494488892b18be 0x177c3ab891311ca 0x806053812d05fe) (w 0x89e59580cd1ddd 0x2434168890f0126 0x1c444728911065e 0x806100816905fe))) (q (q (w 0xe2a155ccc318fd 0x1e740be86791bfa 0x16e42378575113e 0x16a464f43298b7e) (w 0xca413e82530d76 0x4274392891f1be6 0x2974325853507f6 0x24444958e6d1556)) (q (w 0x80438888e5124a 0xfc2100c0a7025a 0x306a13ec50700ee 0xda46db866f0366) (w 0xec4134808f02fa 0x16f45ce8463113e 0xcc44728c5f0afa 0x5f6488832f0126)))) (q (q (q (w 0x5f40b482271521 0x2444197890d0126 0xbfc38888e5124a 0x5f624a8f348127) (w 0x804053812d0125 0x9a628384c08127 0x16e429a87730df6 0xca62be83b10e22)) (q (w 0x29a134c3b104d1 0xcc604982010652 0xd6e3888f450ee5 0xef41b4cbdf0299) (w 0x1dc04883e9086a 0x16dc231846f113e 0x141c1ad853507f6 0xe060b4857d0762))) (q (q (w 0x24920e7c1cf0035 0x804053812d0702 0x2492049c3310126 0xf344024201825a) (w 0x60c73c884d07d2 0x141c1fe8f7500ee 0x16f429a84630762 0x331451d41838b72)) (q (w 0x16fc48f85351be6 0x1e7413987250cf2 0x15d42bd85770f36 0xa0c1bc833d0306) (w 0x9ce495874906fe 0x9ca198c33d2139 0xbfc04980a7025a 0x60c14142738402))))))) (q (q (q (q (q (q (w 0x9cc17f857d06fe 0x18741008093014e 0x91485542738126 0x5dc015424584fe) (w 0x2442df8463048a 0x227c460816f0b52 0x19c4337853507f6 0x1d2455587731db6)) (q (w 0x4b41b687111256 0x8041398093014e 0x177469a83fa8057 0x37cc3a4891f0ee6) (w 0x4b4388802b1256 0xca2015c273014e 0x24c139802b0c3a 0x89a015c91b014e))) (q (q (w 0xd2c7be409391ca 0x33469587db14ee 0x330c0bc80931dde 0x24744898285170a) (w 0x24ac488892111ca 0x24e54884cd17d6 0x1dc053c3890151 0x11bc0b4889f0122)) (q (w 0xfec2db85b908c6 0x2fac38880930a6a 0x1ef449284cd0f52 0x2b3c2d6802b1222) (w 0x5dc77740939182 0x239459580cd025b 0x2cb41504201861e 0x141c7ba828701fe)))) (q (q (q (w 0x16f429d846515b2 0x24844898f330b72 0x29aa07fc30f02de 0x4140b2808b187a) (w 0x243c07f857502ee 0x95c12e833d0402 0x2434187898b06f2 0x3b6c44f816f11ca)) (q (w 0xac3d289250e22 0x31aa07fc7490b5a 0x8061bf837904ba 0x3b6c44f88e50259) (w 0x249407f80ed0e22 0x24ac3a487a51bd2 0x3fe04985ad0056 0xdfc1bc90531fe5))) (q (q (w 0x21241e38aeb061e 0x3ccc2de86ab1d9e 0x1dec2be8ca10f96 0x16b4015873101fe) (w 0x5bc1b689211226 0xd0c52840ff8126 0x4141bf837d121e 0x10d4054812f04a6)) (q (w 0x5dc03b80910a0e 0x3b6c234889f1092 0x118c3d28de9124a 0x16fc21d857717d6) (w 0x14d43b283fb0b72 0xac38884cd01fe 0x5bc49089130b5a 0x11a480340938126))))) (q (q (q (q (w 0x24e04988c081ff 0x17d4096cf3d0ab1 0x13140be8a6a844f 0x22c053417d8a0e) (w 0x242c569817c814f 0xe446618642848b 0x9cc51b8b8484e7 0x9ce66183910fbe)) (q (w 0x9fe23485490b6d 0xca633e83bf14a5 0x5f21c0cd171411 0x227a1c8c711117e) (w 0x2fac0498b9d0306 0x1ef449284cd0f52 0x60e2d6802b1222 0xec40248f752029))) (q (q (w 0x1e0c11d8688879b 0x10de36d8a2507b3 0x134426980451f05 0x17e43b483cc8993) (w 0x1c4448f83b10bba 0x120c23b88048aaf 0xef461e83688ab3 0x1dc2ac83e9014e)) (q (w 0xec40b4816d113e 0x24ac73c88c10a0e 0x24443d483b10a0e 0x60c04985ad0056) (w 0x60e37f8600814f 0xda62bb853b0b71 0x3dd413480490141 0xec42dc85350bdf)))) (q (q (q (w 0x16b4439802a8beb 0x33477a8ad28c87 0x1f2c7d480e30336 0x19ce28383b106da) (w 0x227c03b855907e1 0x19cc3a486431db6 0x141c73c85f50afa 0x1cc438880010762)) (q (w 0x29c04985ad0056 0x1760e8805c8c87 0x131a2f7c3b10bdd 0x28c21a80350306) (w 0x389404880770042 0x1da44cf889b08ee 0x236c76d8c1f0bde 0x15f447087490f4a))) (q (q (w 0x141c1fe85f50aea 0xac38886430762 0x60e05380930b5a 0x60a21acf531e51) (w 0x3dca0c1c0a70c3a 0x5bc2fa45ef8762 0x29c04987111182 0x17d63d28bea814f)) (q (w 0x29c2fa8df30aad 0xac26680930306 0x1ef473e40938b5a 0x60e1708092814f) (w 0x51e0a381451655 0x14ec64945578b6e 0x232a2fac5bd0b72 0x354370464381d6)))))) (q (q (q (q (q (w 0x19ce0cf82a5053e 0x22fc46a89991d01 0x1b4c4bf468991c2 0x3d846a1881e8d43) (w 0x8bc101833f0fb6 0xdfc1bc8d1d004a 0x1aee1428b2b053e 0xc3c3b9874911c1)) (q (w 0x2e1435086bb05fe 0x330c04f8711050a 0x24ea369c5b90a6a 0x125436f8a5f0bda) (w 0xfbc1cf83bd09a2 0x192c283807b07e2 0xb6c4a446e19476 0x24c36986e10dfb))) (q (q (w 0x14d42de84630306 0x6843e746d38b72 0x297c2f8887b1292 0x3dc24a86df1e22) (w 0xe7c1de84d709a2 0x141c03d83f107de 0x14d436987a513de 0x16f42dc8f3308c6)) (q (w 0x1aac04f80930eae 0x21bc74545f19986 0xa7c0128c7f02de 0x18243b982ff1656) (w 0xa1414d87110002 0x24419646d38e92 0x1d163fe892e8dc3 0x267c44d84750dc1)))) (q (q (q (w 0x1b4e0b480930da6 0x1a840b7817111c2 0x2e142f88cc30306 0x5bc47046e1850a) (w 0x1aac3ab87a51a36 0x1f960b782128ecb 0x9123a2c0930e8a 0x1b843a2897f0ece)) (q (w 0x42f881690eca 0x3c42122c1830e22 0xef4268849d19d6 0x1ec1f883ef073e) (w 0x118c1e389711516 0x1d5c34985bd1e66 0x60c04f80930002 0x17c61228d170d56))) (q (q (w 0x41f4072855f14d5 0xecc1d583971972 0xcb41f880910116 0x231c0b688a5091e) (w 0xf1c4778a8b00f6 0x412285f102d2 0x1aac0c180930e22 0x17c65468092848b)) (q (w 0xb4c4ab895b0889 0x3a044ac4445813e 0x68473946e192ca 0x111468385ed03d6) (w 0x27c2ec8d0919d2 0xb4c4ab41eb8d56 0x7ac16986e0888b 0xde4117833d088a))))) (q (q (q (q (w 0x1d5c1b4830f1316 0x9142f880930002 0x7ae79985bd0306 0x33e46a181a11a1d) (w 0x20e42ec8d091032 0x1b86471885d10c2 0xef41698aaf0291 0x1d5c370849d09a2)) (q (w 0x16e404f80930002 0x5262de84631e66 0x14d438887a50d11 0x11140a485b911c2) (w 0x526122809303d6 0x5240f5c16f15dd 0x60c12285f10126 0x3d0a0a4c24515d6))) (q (q (w 0xc3c4c58379045e 0x36e468a45f19942 0x1f7440b88571cf6 0x2f6a344c7f30fee) (w 0x2d459086e50c16 0x11434480f9015e 0x3c9426984d1068e 0x4b424e87411612)) (q (w 0x27c5488d190be2 0x16f43498d170d56 0x1d5c5758f330b72 0x2d60a482450002) (w 0x2d407cc1eb1521 0x250a05ac093048a 0x9cc2fa414985b6 0x3bbc06688c71a56)))) (q (q (q (w 0x22945678177050a 0x25d44b8897908de 0x60c04f871111de 0x16e429a85bd016a) (w 0x2a46358ba8848b 0x226c0d0808b0fb6 0x2b046ed88d311ae 0x3dd41c880cd01ca)) (q (w 0x236c2378c1f00f6 0x2e1435d830f061a 0x2d404f8093050a 0x16e429a85bd08c6) (w 0xe461228cc3055e 0x17c64828ad51ddd 0x5f42fac2db11d1 0x111c528460b8e22))) (q (q (w 0x24fc344c8490402 0x17c4232860b01da 0x17c604f87110002 0x52423782db1141) (w 0x24c1b485f102ee 0x16e429a8f330b7a 0x11bc60f860a8be3 0xe442f88abd11b6)) (q (w 0x2d40498001048a 0x9162dc85350b7a 0x228a1c8c2d312bd 0x3cc09782d302ee) (w 0x17c6283807b19ae 0xa841438af515b1 0x8bc12e85f1019a 0x27c187898b06f2)))))))) (q (q (q (q (q (q (q (w 0xe44232846f15d6 0x9145488af106d2 0x16f42dc8f330a6a 0x91605a80930e22) (w 0x2e14232849d0869 0x16dc26984d70046 0x14d4079907d050a 0x330c0be8b2f159e)) (q (w 0xfc2011c97511de 0x37ac054826f0862 0x51c04585b708c6 0x3ac072892f110e) (w 0x1ec13f802301da 0x5b45458979114a 0x1022011c16902de 0x22fc1d980fd0206))) (q (q (w 0x125426284c7133e 0x1ec09780f309a6 0x5f604987110a0e 0x3c546d885b50d39) (w 0x1f6c5b38845146a 0x104695837104e6 0x234c46b82851656 0x3ac0728abd1bb6)) (q (w 0x236c463817d019a 0x41578cc30046 0x60c04f80930e22 0x3e41228169016a) (w 0x336a05ac093048a 0x354595417d8f7a 0xec44784245861e 0x5f6331817d1516)))) (q (q (q (w 0x9ce1d8850707e1 0x16f4231827f80f6 0x2d41c8c09306e3 0x118c2ab892e8863) (w 0x416d817d0306 0x10c40b780b50126 0x10d41708022886b 0x24c38880010862)) (q (w 0x39e423b81c48047 0xec4283827f0906 0x231c0b884359136 0x24c011839105c2) (w 0x3e42184023816a 0x3a2a011c0930046 0x23bc38887a51332 0x3e607a8d20816b))) (q (q (w 0xae41a1833f1fd5 0x18f450544319472 0x294410045578c76 0x14d417f85868b6b) (w 0x1d2445387a51862 0xb844bc45878cc6 0x25cc0b788d48be3 0x1a7617089728c17)) (q (w 0x1d243d287470c15 0xa6c05380b48c17 0x129c020839a814f 0x33406784c50fbe) (w 0xadc11988271656 0x100473480f90572 0x15ec2be85491eda 0x231c29a82850aee))))) (q (q (q (q (w 0x2a2c4b888ef1eea 0x29c2f88ccb05c2 0x1c4400085bf0a6a 0x29e011809f0126) (w 0x2d63d281830d41 0xd3c33982ed1a7d 0xae415b8233104e 0x20dc4638e6901f2)) (q (w 0x324c7b688310fd6 0x11a4170897112ea 0x405385af08de 0x17c41428577013e) (w 0x24c011857d016a 0x29dc79187da814f 0x38ba1a7cb2b027e 0x67c411840104c2))) (q (q (w 0x33c14f87d30fbe 0x176433f834f0286 0xa147348ccb0fce 0x72c1e980628ce7) (w 0x3bbc83e80e5110e 0x3b4a35dc8ef1eea 0x159c65c86e188ee 0x19cc34e86bb0abe)) (q (w 0x231c03d816d114a 0x16cc1708a8b12e2 0x1c4400080a702d2 0x17c42bb857b013e) (w 0x24c011857d016a 0x17c637f8b5e814f 0x113c29a8cb904d2 0x118c73c83ed0b7e)))) (q (q (q (w 0x2a2c03d827f0762 0x24c388800105c2 0x120c23b8cb88ce7 0x9fc1d888a51cf2) (w 0xb844638a8b02da 0x24c00080a70ce6 0x1bd477c40a7959e 0x141c17f8eab06f2)) (q (w 0x1d2438887a51a9a 0x80c4104673850a 0xa7c2008343067e 0x262c187854906f2) (w 0x20540584549850a 0x1a2c440888b0fa6 0x68436f85d92062 0x106c21082270bda))) (q (q (w 0x108435c88d3025a 0x155c2a488db025a 0x27c00087570ce6 0x15dc2bd857d0aea) (w 0x16fc29a80a70046 0x236c76d84348163 0x2c42c385570a92 0x27c04987110b7e)) (q (w 0x1d2401185770af6 0x141c6a540b1814e 0x7c00d80150dea 0xcf47358c8f0822) (w 0x1c445958379019a 0x3b02113c7a51b2e 0x89c187899f117e 0x24c3d286730abe)))))) (q (q (q (q (q (w 0x89e05380230aea 0x3d0c40b846b1d19 0x30d2339c9fd0bdb 0x279420b8d430a0e) (w 0x80c339846915b2 0xa7c0668343067e 0x262c1878b2b06f2 0x802345c285013e)) (q (w 0x235c34ec8491cf6 0x27c46d8469088e 0x1aec13f868a8d77 0x1c440588463044e) (w 0x8c2bb857b0126 0x17840ba40b1814e 0x183c372885b03da 0x326c20b84d5067e))) (q (q (w 0x1b4c24f80f51e0e 0x5bc2bb857d0eae 0x182c6d887e702e2 0x15d4058836d0f4a) (w 0x10d405382850046 0x2c40b8816f0126 0x3f2c36041ed814e 0x89e1b98343067e)) (q (w 0x33451a8d2b0fb5 0x3c5407980f7025e 0x89c5b382b71936 0x27c283807b02ea) (w 0x236c2ab8169050a 0x5c40f6843502de 0x24c05885b302de 0x29c01185770af6)))) (q (q (q (w 0xef45298fc88163 0x1b1437a83ef14be 0xcf43ce8c8f0cf2 0x353451d82ff06f2) (w 0x1e9435587110eae 0x3b0481d41ed8a0e 0x157c2fa87a505b6 0x365c6b3807b03da)) (q (w 0x7b63a487a50e8e 0x84c113c0ff0d11 0x24c0f6814906ca 0x15ec2be8575013e) (w 0x2c405380230aee 0x24c05380b10fca 0xcfc10185ec814f 0xde414f85bf0686))) (q (q (w 0xa144c5830f0a92 0x238437e816f044e 0x29c50482e112fe 0x15ec2be809f0126) (w 0x7fa053c0230aee 0x1294299813b0c12 0x23ac76088d90abe 0x1e946cb8cf7209a)) (q (w 0x14d40a740b18e92 0x3340128eef0106 0xa1c17682a1053e 0x100456c81770fd6) (w 0x3b6c07f825d1146 0xb4c4ad88eb12be 0x262c1878379045e 0x2bbc3a4809f0e22))))) (q (q (q (q (w 0x2a442bb857b0162 0x24c0118575014e 0x24c54881eb15d6 0x15f40538801014e) (w 0x401a011c0930046 0x1e94760408388d6 0x141b48226814f 0xdc428c40b1855e)) (q (w 0x39e400d41498c0a 0x3ac23a8481110e 0x38c0be83fd0762 0x5240c18a8b12e2) (w 0x8c31880930002 0x25e405a897e829f 0x53c2be8183125e 0xfb205ac0230c66))) (q (q (w 0x1ec1fe83b11066 0x1a820a7ca230a0e 0x25c20bec77b0f4a 0x7ae4778635029e) (w 0x22241f7843716f9 0x118c545811500f6 0x2e142de85b91e66 0x5f44bf857d0d26)) (q (w 0x252c14281eb12f2 0x60c4ba892f12e6 0x8c0498001016a 0x26ac1bf40b5800a) (w 0xbfc1428cc3170a 0x14d44538d4d1e72 0x18c430280050b72 0x157c2528eaa822b)))) (q (q (q (w 0x141c0538d2d0307 0x18c4302874903ea 0x3ce414287a51b2e 0x1c4408a85750b0e) (w 0x181405a80230126 0x157c55c827e814f 0x1d5c0538ddd1f92 0x18cc302877b0126)) (q (w 0x1e946cb80230c62 0x14d406685ee814f 0x9fc23185bf1c5a 0x18cc05389c90a32) (w 0x2d401180930c0a 0x3b040c1902a814f 0x23fc142850706a6 0x1d240498959127a))) (q (q (w 0x1b5208ac7a51b2e 0x15d41be82531de2 0x1a3c7408747067a 0x1d2405a87a5022a) (w 0x15dc209869c822b 0x113c2de902b0af6 0x111c23183ed1cf2 0x141c03d827f0762)) (q (w 0x24f44f8851913ea 0x14011809312b2 0x129c0fd4183816a 0xfbc1f883d3072e) (w 0x26a4283807b1eea 0x16e4231853504fe 0x8c04987110b7a 0x2b64339900683db))))))) (q (q (q (q (q (q (w 0xdfc1bc8343067e 0x27a446d85e1061e 0x234a143c28513fa 0xa1c31a89e50162) (w 0x2d4002802318f6 0x10ac21385f88163 0x39dc0c9814e850f 0x15ec2bb80b105db)) (q (w 0x31da058c09303da 0x60c05888e9029e 0x24c05381150163 0xf1c79c40a78046) (w 0x456319860518de 0x141c1878f9301c5 0xe442be896511c2 0x38e01180b5022a))) (q (q (w 0x38c49683c71291 0x38e0118633016a 0x38c508857d0291 0x29c01180930c66) (w 0x25641e389fa81c7 0x78c07c9074822b 0xd0c19f819b1036 0xdfc1bc829f04a6)) (q (w 0x1ec4708e69061e 0x358c50489ef0bc2 0x7ea0a4c093050a 0xf2c46c8895094a) (w 0xfbc7ba83ab07a6 0x16e4231853507e2 0x15f4283807b0b7a 0x1c4408a814912ca)))) (q (q (q (w 0x38c05380050126 0xbb408a4149816a 0x29c05a80930292 0x2dc208ac6ab01c6) (w 0x24b44a4893d068a 0x38c05380b5022a 0x8c04980e30162 0x29c16d8092814f)) (q (w 0x2c60f58978814f 0x2d64b9863112e1 0x38e011809305c2 0x3e6473c84751971) (w 0xec4283827f05c2 0x1c441d885f90dfe 0x38e04980e30cc6 0x3cdc0668e4f1491))) (q (q (w 0xd2c4638e69069e 0x15f45b88b851986 0x25c40be828512fe 0x1ec1708975125e) (w 0x5a400280930a0e 0xbb40718605014e 0x38e071809305b6 0x24c07182e11295)) (q (w 0xfbc02a8dc881c7 0x141c03d848f065a 0x10d404941159162 0x5a40b8811502de) (w 0x13340498023014e 0x123c136411581c6 0x238444d87250d1e 0x1aac1e3876504ce))))) (q (q (q (q (w 0x5bc462817102de 0x38e08a80a701c6 0xf7400d85f11f31 0x9fc73c83ed089e) (w 0xec4388850700f6 0x52614b88d4822b 0x13340a7c1150a31 0x5f607180230126)) (q (w 0x5f404982e10161 0x5d2058c02301c6 0x53c176816f10c6 0x8c07180a70162) (w 0x24a011c4cd0126 0xe6a011c02305a6 0x133408a4093802a 0x25e43198972814f))) (q (q (w 0x64c0cc8b428163 0x25e431a897081c7 0x5d6011891a829f 0x5f61a386870f09) (w 0x2a6a0c1c1811221 0x7ae27f85630e22 0x1eec75690511009 0x158c27f848b03d6)) (q (w 0x2d3c81541ed82ea 0x63c28185d50562 0x24aa0fdc563030e 0x9b6492891d196e) (w 0x39e214bc0eb0141 0x309c40288b50762 0x158c3df8187031e 0x1bd47ea42b189fe)))) (q (q (q (w 0xd3e3d3840d1f76 0xc3c05c883d0541 0x3bbc46080cd1592 0x24ac13683c302f6) (w 0x1c44000891d069e 0x249449088e51226 0xac448884ff0ac6 0x9b60f680231236)) (q (w 0xb14495833d15d1 0x16c48785750f4e 0x2cac2e685d500b2 0x1a4187853107d2) (w 0xe6c06682f71182 0x39e448686f50e06 0x1247018bc307fa 0xac4488826d0762))) (q (q (w 0x7b449288e51eea 0x8c48d84ff0ac6 0x7b64858eee8093 0x217a024c049123d) (w 0xac6024826d8046 0xac21a9c18111cd 0x1efc6784365864a 0x229423686b886e3)) (q (w 0xc1c0318ad91f96 0xa8c1508887033e 0xa1433f80cd01ca 0x41f44a58869118e) (w 0xef40dc82d302f6 0xca465b8c171e4a 0x17644ba85631eea 0x25fc4b889790cf6)))))) (q (q (q (q (q (w 0xdc41a78acf06e2 0xac404f80490a06 0x6fa031c3650a32 0x6fe35c8f150c9e) (w 0x4bc468816907f1 0x4840798a7f00f6 0x8c00083451c7a 0xd96011904b0563)) (q (w 0xd941b8c2db1271 0x8c1b682470046 0x2044158837086cb 0x8c1b2904b0046) (w 0x80472982b68563 0x2cac06787db18d6 0x1784468830f048a 0x276c4eb8121050a))) (q (q (w 0x1ec1b883658a0e 0x124031809f0562 0x8c55b89d30fce 0xdc62678f268563) (w 0x8c02482b12095 0x1f6c07c8db28563 0xe4619f8c6b1036 0xf1e65b84cf15d1)) (q (w 0x7b40668c9d11c1 0xf1c71641ed8e22 0x38f40798869019a 0x158c0bd81ed068a) (w 0x2ba20f6c325055e 0x1bf21b8ccb706e2 0x31cc1b843c7868a 0xf1c37e82db1286)))) (q (q (q (w 0x124192834f03da 0xac4281806306da 0x1b64267861283db 0xd1479387850f12) (w 0xd3c4f489ef0cf6 0xdb428181ed064a 0xac20f6c0630562 0xd3c4004371864a)) (q (w 0x18c1b680490a06 0xd3e1b881ed0562 0x49c7a48203189d 0x305c79283c31f96) (w 0x256c33d8cb70652 0xd1c16985d912be 0x3840df43c78682 0x305c79283c30aea))) (q (q (w 0x32dc574832902f6 0xb4c4af895b0cf6 0x11142b18503078e 0x6fe12e8c4e81c3) (w 0x7b41b880e1069d 0xac404f80630092 0x18c192851880c7 0x120400a40638562)) (q (w 0x29c03140e188ea 0x1dac62740638092 0x7ea053c25d061a 0x8c4ea89730f7e) (w 0x1e9c31641ed80c6 0x1244fd82f303f7 0xac6031802313aa 0x18c4c8813711a9))))) (q (q (q (q (w 0xb4c4ac413783da 0xac419289f5026e 0x18c024802313aa 0x4dc16d893c826f) (w 0x12408a80630092 0x1c046c34049899a 0x9b40ba40638dee 0xd041818378822b)) (q (w 0x153c19882b6826f 0x91c1b28f0501ee 0x2784392836d1312 0x24e44e98121050a) (w 0x1ec0008a7f022a 0x7b60ba80490046 0x3bbc45786e10a9d 0x23ec388816902d6))) (q (q (w 0x78c07b9074848f 0x262c10082530fb6 0x1ec0f68fcf048e 0x275c4c4800114fe) (w 0x12409089e102ea 0x66c59580cf048a 0x4541878285053e 0x5d482580231272)) (q (w 0x45601188d10046 0x12408a877b0061 0xb6c0ba41158046 0x7ec5d84115822a) (w 0x1240118731064a 0x322c1564023822a 0x73c19941218eee 0xc9409088e5122a)))) (q (q (q (w 0x1c0c37f84a50756 0x390c6ec86f50df6 0x124388850301da 0xb6c08a80230ac6) (w 0x2bc63f40238046 0xf343b4802a822b 0x1c441d885f902a6 0x8c02482ed0bba)) (q (w 0x12417681748057 0xf4c1f341218046 0x39e4073839b05ee 0x158c27f81b51c06) (w 0x19c401581b10242 0xec40c985f905da 0x12401185dd1cee 0xbfc62940238e22))) (q (q (w 0x1263b6892a8057 0x39e3a183490f0d 0x68440b8301053d 0x17840c68f37101e) (w 0x2d9c64d82b701ee 0x43477b4121850a 0x164c27984de82a7 0x6362a1876082eb)) (q (w 0x11c1e290031089 0x25d20dac6130c2a 0x318a0e7c93f0676 0x46427041ed8d22) (w 0x91637684de83f7 0x12da123cd8b072d 0x19942b7426d968a 0x130c37f84a50bf2))))))))) (q (q (q (q (q (q (q (q (w 0x3d1a158c3b1029a 0x7bc20184810d52 0xbb61e7893c83df 0x3e32179c64b0675) (w 0x192c48e829f0bba 0x247c39d833b185a 0x1f0449589251f82 0xb94494891b0f5a)) (q (w 0x2fc414289330e66 0x163c2ad85cc8653 0x130c14b84c08663 0x7962cc81e4852f) (w 0xb541728329121d 0xcce012818a8653 0x277c4de896913d9 0x188c02d81d2869f))) (q (q (w 0x1e9c64b41d38c4a 0xfd472589a286cb 0xfd21b8c48b160a 0x15743a5848b1c06) (w 0x3cc41b883348787 0x2c37386f30ee6 0x385c0a881390276 0x173c0c0874b080e)) (q (w 0xdc62ae85cb0916 0x26ec3fc84a50785 0x41b889cc878f 0xdc62ae85cb078e) (w 0x272c4568e1f12a5 0x1c843918ac712da 0x1c1c24583f51dd6 0xdea1e3c74b0aba)))) (q (q (q (w 0x22ac4dc89bf068a 0x1c8c1e1895112d6 0x3acc1fa8eeb0dea 0xf1c0ac908f0916) (w 0xdc4383877305fe 0x172c0b4874b0816 0x15742e7817f0302 0x1dcc17f837e82b3)) (q (w 0xdc44c58ad086e3 0x22ac24589b904be 0x401188cd12d6 0x272a1b8c55d0e96) (w 0x6c4207437b95ee 0xf7c00590730326 0x22b21e1cb0509c2 0xfd41e1896d06f6))) (q (q (w 0x5a40ac83710916 0x4e417f85cb02fe 0x60409d833502a2 0x1dcc3b782250b9e) (w 0xdea19ac74b0aba 0x25b4456837b8916 0x1dcc17f83351c2e 0x6040ac83710e96)) (q (w 0x172c2e7817f02d2 0xc3c1bd43358aba 0x25b446788ad126e 0x1c4c299815109c6) (w 0xdc419a86e70dda 0x1d2c0c0817f02b2 0x15742e781690b96 0x56671e896082a3))))) (q (q (q (q (w 0xcd64b5802312d9 0x38721b8c7271829 0x664382437b8dda 0x449b43c3832e) (w 0x8c48b43c7926a 0xd5e2c68356879b 0x105e01180011109 0x1a7a21ac3c909bd)) (q (w 0x87c6c044378b22 0x448c44458bf6 0x16442798434888f 0x13cc2c88dc4886b) (w 0x127e613880508db 0x35ec1cb8d511b69 0x13cc00d801f002a 0x111e2238916899f))) (q (q (w 0x2ab2298c72f1cdd 0x137a2a4cd5b0002 0x17fc839854f8dfe 0x1c9c6f845578e1e) (w 0x17c63738a4e8bdf 0x9122fac58b02a1 0x17d424f42458dce 0x3ff40c387bf09ee)) (q (w 0x7c20883971aa2 0x17d461380150036 0x1efc0c3846d09ee 0x5d63938174893f) (w 0x1dba305c6f11929 0x182e30585f115c2 0x183e34d83d516a5 0x18b632a864d1ec1)))) (q (q (q (w 0x193e18a83051e59 0xd7c08c81db0c35 0x1c9c2c9864483b7 0x1ddc3a487ca86bf) (w 0x1dc45046458eea 0xedc2b084c08ce3 0xaae1558cfc8ce7 0x100219cc2f50671)) (q (w 0x95c429468b8a72 0xe6c26f469384aa 0xb94426469d8732 0x254c00089508d3f) (w 0x1aee040896c8d43 0x1986410887f0cc1 0x66c36e82f30bf9 0xbce18882a50542))) (q (q (w 0x1b160008023135d 0xf3c0ca81990c51 0x40ea369c8f90e56 0x91a370c5a30b3a) (w 0x3afc27d83e71d4e 0xf1a123c3cf0e56 0x3a0a37ec9370046 0x65461d47138f82)) (q (w 0x1a7c48347338332 0x1d0e00e80130032 0x1d1638e87a30d49 0xf0e25187110785) (w 0xab23b2c4f70ba5 0xc5c4748abd0e32 0x64c0cb82ff0622 0x6400e8013110a)))))) (q (q (q (q (q (w 0x22543ad8ffa8ecf 0x15523adc33d068a 0x2d04447476b8842 0x14a629485848edb) (w 0x17ba3efc2db1099 0xd1479345ef8b26 0x1fae169884c8fcb 0xe7c23188f111c9)) (q (w 0x1fde3268bb50d72 0xd1c3af84211e2d 0x1cec59c8a970682 0x1fdc4488267154a) (w 0x1d9c2838e7710ee 0x743698081110a 0x23cc0c980190026 0x3a4c44a47f79202))) (q (q (w 0x1ec0f182d304a6 0x39dc4d4826711ca 0x4c00e88850ece 0x1fdc0ca81930032) (w 0x2a941a288948ffb 0x26a4472826705a6 0x64009801d0bbe 0x65c00e875a9003)) (q (w 0x65e0ca80190026 0xb6c1298f771195 0x74472807b03c6 0x6540c980190026) (w 0x395435e88fa8eb7 0x3d40668e010c5a 0xa14150903101e6 0x232c26a84d10622)))) (q (q (q (w 0xef41298281112a 0x18a40f182d305b6 0x239480c872500f6 0x1d6c0cb888f04ce) (w 0x1b4c3fe84971002 0x6540c981f10fee 0x240447981f70332 0x64009801d110e)) (q (w 0x311c449419791fe 0x19e40cb8909082e 0x4c00e8199032a 0x1cca0cbc8ff0032) (w 0x3eac46541f7879e 0x1ec0f182db04a6 0x105c48481950326 0x2134009801d0032))) (q (q (w 0x7400c81f711f2 0x1cb444a88ff0026 0x64009801d0c4a 0x7de47f8199032a) (w 0x99e26185350ec5 0x65c0fb8c41111d 0x221c0cc819511fe 0x65e00c8013003a)) (q (w 0x1334814807b1099 0x640cb86050a0e 0x22fa0fbc013003a 0x9ec1bf889d02d6) (w 0x239403d81e304a6 0x22442588767032a 0x7dc1cf8d130c9a 0x65c30281f5110e))))) (q (q (q (q (w 0x2d0c43b84171212 0x4c00e81990326 0x318445f41f58032 0x125c47282db1196) (w 0x105c48481f511ee 0x1d0c00c8013003a 0xe7c2f5826683eb 0x341e0884683ef)) (q (w 0x1d6428b80b30382 0x362ec890111e6 0x19640068b390ed9 0x2d5c0d081f7176a) (w 0x1d9c44284f1050a 0x7400988930c62 0x1fac44a400d8032 0x74009800d0343))) (q (q (w 0x2cac0d0400d8032 0x68600c8013003a 0x1d9c0d080cd0019 0xf245928cdc801b) (w 0x13c4656855f0822 0x7400c88931d7a 0x2cac44a41a18026 0x64009801d0e5e)) (q (w 0x741e48d848383 0x1042133c0190026 0x1d2c13384df0b4a 0x68406681c10786) (w 0x3af43888021061e 0x221c0cb800d1212 0x224c44284f10946 0x3600c801d0026)))) (q (q (q (w 0x64c0068b4311f9 0x4c00e88850332 0x1f7c474400d8032 0x64009801d001a) (w 0x23a416d88e4801b 0x1d243d28c308327 0x4c00e87ea832f 0x36c15941998032)) (q (w 0x376a0d0c28501a6 0x74443802101b2 0x66400680190026 0x363a181f50326) (w 0x3c720c9c63905cd 0x34c4a041998936 0x7d624d84b68383 0x116c0af426781a6))) (q (q (w 0x32140c4e10132 0x4c00e884d05c2 0x158461240138032 0x1ed42c987648033) (w 0xf0e1a48d448783 0x116e30a8da70c25 0x30a225cc4950971 0x10a42e745178302)) (q (w 0x1cce2ad85ce8d7b 0x1cec1a28b9b1d25 0x15842ad84108e87 0x1d6e24686208eb3) (w 0x1d9627b81071605 0x7123b3c0130732 0x103c3b38f4f02de 0x1d9e00984050812))))))) (q (q (q (q (q (q (w 0x1c9c44a8345111d 0x169c274476d8e5e 0x2c9427447df964a 0x8418788ca8fd7) (w 0x14d43b047f785f2 0xe6c1cc87de8ffb 0x1f7e0098727099a 0xe6c1cc810709c9)) (q (w 0x225a400c4fb0026 0x15d4400872b15d2 0x2252400c7df111e 0x138439780f31696) (w 0xe6c1cc84fb09be 0x20043ef888f0026 0x13dc4768f4e9023 0x9742708ad9110a))) (q (q (w 0xdf407984430fee 0x36c415b861306f2 0x351436e86d90a3a 0x21b4319867b145e) (w 0x1d9c1cc8397071a 0x4c2078409080a 0x1f7c44788111002 0xe6c1cc87ea871b)) (q (w 0x1c844c14767899a 0x1cac44a8897071a 0x101440087670e5e 0xe36009840f0812) (w 0x1db459284fb09c9 0x4c1cd8399071a 0x396c65c438d899a 0x10142078409071a)))) (q (q (q (w 0x1b7c25a47678026 0xfb23b6c41d08b6 0x1a9a3efc399072e 0x1fae31486230496) (w 0x212c3fbc84108b5 0x18d45aa8d2c9003 0x1c5c69648118d56 0x2d5240ac6351022)) (q (w 0x67c82c48198e12 0x3f6226ec4dd0636 0x4c1cc83970a0e 0x2ff40e24825909a) (w 0x18cc1058895050a 0x34b440c89a3074a 0xe5c436839d0d56 0x356c442884d0732))) (q (q (w 0x1d9c4128549111a 0x4c2048405081e 0xe9438d8810838b 0xe5c436839d1346) (w 0x1d9c2a488851ab6 0x4c2048405081e 0xa6c0e285df0a22 0x3f620e2c825109a)) (q (w 0x21340098399072e 0xb7446541c5838a 0x141c442420b838a 0x71446588151f0a) (w 0x356c20b839d072e 0x103c10589a30ece 0x2f8400984050812 0x105c40a8f85110a))))) (q (q (q (q (w 0xe5c1ce820b1346 0x103c3b38d5b0736 0x232c00984050812 0x1c7c6c341c5838a) (w 0x7160e2884c8417 0xc2c18f8a3315b1 0x389216ec5530a7e 0x3a5a1d2c59902f6)) (q (w 0x162c74b44178b22 0x1d9e0c38a728e37 0x2d52408c7a702a1 0x131a40ac3e71dd2) (w 0xb74616481981d6 0x193439d8b731eca 0x398c06c8b0e85bb 0x17640ce8d04904f))) (q (q (w 0x35ec00a81c49063 0x11fc17b801f1067 0x7b61ea81ec9073 0x28241ec1811b8d) (w 0x31aa050c14d0762 0x4e4299484784b6 0x116422e84e090a7 0x216e8528d8690af)) (q (w 0x217639583d5181d 0xdfa42fc56120fd 0x131a430c211040e 0xa1472c4863894a) (w 0x21ce18b8e3690db 0x395a43ac58b0015 0xf3c6da487b8e12 0x20661d988189103)))) (q (q (q (w 0x3a12441c4f914dd 0x1ec46884889862e 0x150c31585be9117 0x19b633690808c57) (w 0x16e244dc10109c9 0xf2400a489d8afa 0x2d8c5d548a59aa2 0x1cac0d48a931196)) (q (w 0x1c3c2ee81fd1ed2 0x22c663b890d1392 0xf1e35583c71552 0x22d63558d391391) (w 0x148422884292075 0x152c55e84c4917f 0x40ea471c4b10a6a 0x11ec81d48f38ab6))) (q (q (w 0x165449b4487890e 0x23e608088ca91ef 0x1ec48648fd8216 0x2406172890c91ff) (w 0x3012482c24f03fd 0x210440e8d6f0e82 0x2bfc1624841907e 0x185430981b9077a)) (q (w 0x23b46848800920f 0x1fde3fb881a9003 0x33cc2cf88a509c9 0x2e2a48ac4a31d7a) (w 0x46448a49418f6e 0x45c088869c922b 0x16c41be411795c6 0x41fc81d469d8f12)))))) (q (q (q (q (q (w 0x256e2fa8c2b1fc2 0x25a623c84852075 0x92674186eb0491 0x1b5c36a82251209) (w 0x80c70346d585e2 0x24b2328c651189e 0x3ac10e49058232 0x32dc49e4991926a)) (q (w 0x71a4ccc3bd079e 0x2dba0e3c71d186e 0x165c81d499f8e16 0x116a4d3c5210ac2) (w 0x19e454b49a99082 0x24e457e83c09357 0x12046ef49e586da 0x9ac62f827493d3))) (q (q (w 0x230c39a8e3684d7 0x14bc1d5903a84eb 0x27f6251885d1102 0x3bc7648a9f11e5) (w 0x128c4fe8ddd0e2a 0x19cc81d48f389d6 0x1cac0f646738e2a 0x27f6332901683db)) (q (w 0x34e41e788bf07cd 0x5b473f80ee9407 0x118c24788a11186 0x280c4e4890d04fe) (w 0x3582501c3b101de 0x3dd447e4a0b80f6 0x28be2cf903a9447 0x34e4505848108a2)))) (q (q (q (w 0x280c63b8ddd121a 0x162c3394a0389da 0x272463b88b510ba 0x24e427588f31286) (w 0x28fa339c4a31406 0x94c36848b58dc2 0x46439784e891e7 0x24dc04089349407)) (q (w 0x3ed2505c4f70a06 0x1bf445f8a3389f6 0x5bc5674a37889e 0x230c29a84630b7e) (w 0x28dc7f08a499272 0xf3c0d68ddc946f 0x13ec27184df11fa 0x29763978de6949f))) (q (q (w 0x123c450816d0b7d 0x29ae27d8a5c94bf 0x288401380451b29 0x5c42df404589a2) (w 0x29ce51b856c94df 0x250c13ac25f04e9 0x29cc24688a10916 0x29de5678a37128e)) (q (w 0x2a2e239852f2075 0x156c546c4732075 0x2d5254dca770852 0x31dc1d887150bba) (w 0x14d4461842914be 0x2a6c49c8a3708c6 0x297c4e44a7794ee 0x14d423188c314ee))))) (q (q (q (q (w 0x15ba52fca9b1272 0x28dc214903b08e6 0x1ae40a6863e94ef 0x1e840b086791322) (w 0x15f44a4872506ba 0x5bc4978a5b0b6e 0x24e446185bf02d2 0x12942ad85250a4e)) (q (w 0x12c469c893714ee 0x297c45f853508c6 0x29ca31fca37128e 0x24d404089371516) (w 0x10a452f89430c7e 0x1d1a539c48b0c7f 0xf3c5194a778f66 0x41c0054a8b917e))) (q (q (w 0x29dc0b7892e9537 0x25242b785251186 0x24dc2df85b70afa 0x22fc29a84631516) (w 0x29cc49c863f0852 0xc1452b463f946e 0x294c32c8c1d121a 0x192c10885f91276)) (q (w 0x1b9c3798b3916e6 0x24c445a800b1292 0x148c083851309f6 0x23a41de88a507be) (w 0x251c21488bf0a6a 0x18fc49e8a5f146e 0x29ce45f84fb1f6a 0x1de2545cf011ebd)))) (q (q (q (w 0xd747504aab9462 0x10a42e2855b2076 0x29cc49b8081126a 0x131a557c92f14be) (w 0x26443d083b30dce 0x58c0b08e49043a 0x148c0b4850706ba 0x15bc2df85250a4e)) (q (w 0x118c4978aaf1272 0x18fc21488bf0a6a 0x29cc49b8081126a 0x87651b86ab14be) (w 0x14d4231861f0b7d 0x9d44504523843a 0x148c49c855b090e 0x20449a8a37128e))) (q (q (w 0x87452f8a73126e 0x148e2ad8968843b 0x24d410e89431492 0x297c53989370102) (w 0x1afc12c8f2c843b 0x33844508c050ca6 0x230c243894318e6 0x3f1c49c855b0a46)) (q (w 0x1cec59c8b730422 0x20449a821d1292 0x18fc49e8a73126e 0x24c451b894714be) (w 0x87629a8463127e 0x1cec29a87350ec1 0x121e10e8aa884b3 0x148e229844f1555)))))))) (q (q (q (q (q (w 0x18fe2478a6f1141 0x22fe39084fd1535 0x1c8427784a309bd 0x264633d8ff492d3) (w 0x118c237867107d1 0x12d41cf84fb0b7e 0x154418b816f176e 0x8a251bc081126e)) (q (w 0x7fc019803904ca 0x64c7b882e70132 0x22941b5813d06c6 0x12a41cd90491192) (w 0x290408386fb0956 0x23a4393859302f6 0x1d5c19b86ab0e62 0xf441e484f306da))) (q (q (w 0x2522019c081126e 0x154418b80331672 0xce04089370eca 0xf243b087391d61) (w 0x15d44a48a370e4e 0x1f340b785b91672 0xdb439880331272 0x20449b87570d56)) (q (w 0x28da019c3170aa2 0x20449b8033079e 0xe43b289388073 0x20449b8033079e) (w 0x16fc35b837e8067 0x5bc2a583170ec6 0x2662ba8fb48073 0x1b9c26083ab145d)))) (q (q (q (w 0x288c27084e508a2 0x99627684a3090e 0x16fa1b1cd031b65 0x23f477b4451a082) (w 0x1ef462f83868d6f 0x293401e86b6870f 0x177c38786631bee 0x22c41e386050952)) (q (w 0x24044a286fd0ce6 0x151404c85b6807b 0x1ec1f7893908c6 0x24d446184fb20ae) (w 0x22c41e7890d0ce6 0x24044a28ddd0dfa 0x1f36781903a8d6f 0x27a436b8ec3090e))) (q (q (w 0x23a43de826b070e 0x1bf445886b70cc6 0x1f32135c901128a 0x27a436b848708ea) (w 0x1bf445886b70cc6 0x11423e6c901128a 0x118c24788a102e2 0x3c7c49c826b125e)) (q (w 0x19cc49a86b71162 0x114648089450dfa 0x1b6c2ba8b6d10a5 0x2bac1a28ae50f12) (w 0x411454485f7072e 0x13ec03d88f111fa 0x1d2c254867911d2 0x243482e825103f2))))) (q (q (q (q (w 0x102c01e86a90496 0x252433184510da2 0x19cc49a87cd0f4a 0x251435b86fd1162) (w 0xf6135892f1202 0x232c0ec81e11511 0x280c37f84ab070a 0x22c4331905d0232)) (q (w 0x1adc48089450dfa 0x78627d84e083b3 0x229433c87e501e6 0xf481d845d11d2) (w 0x24b433184510da2 0x22c43e687a51292 0x24044a286b70dfa 0x24340ec826b125e))) (q (q (w 0x229481d845d08be 0x114436888e9007a 0x1bf445886b70cc6 0x293a01ec901128a) (w 0x24b41a287890aea 0x92c127890d1a76 0x1c0437f85dd0d52 0x100c5af8f870de6)) (q (w 0x11443688679007a 0x1c3c3e687a51292 0x1bf445886b70cc6 0x9ac4978901128a) (w 0x167c2d2903a807b 0x198c82e890c83b3 0x251437e88b10d6e 0x5c41be42519202)))) (q (q (w 0x402427985f488a3 0x24044a286fd1272 0xd142c389488bef 0x1aa60b8892d08a2) (w 0x1174515804f11f1 0x23a4452903b07de 0x1b342b284f30916 0x40242fb848b106a)) (w 0x94433983c71272 0x198c48690110e9a 0x1bf445888e90d6e 0x94601e8901128a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,1491011),(4,1108005919353659542),(5,9076798003793396162710),(6,1573027),(8,1040455223477985427),(9,163),(10,119860593524869),(12,9445746394417000456352),(13,119860593524871),(15,119860593524883),(16,80273342496796),(17,139102516093015),(21,9335151509363248554045),(24,9372085527155850346583),(25,3651143250241297497303515759280157),(28,563012082338373661),(29,7342691439533838475398),(30,1139509673583255604),(34,232759024658543935502294417429),(36,1144014372185055295),(38,9187519004480523124904),(39,999917878961578119),(46,69822771817639228533178503),(49,8523287574847604195462),(54,972890232742617221),(62,118761685901447),(63,77078356160951919358484642),(64,66527433515093),(65,436891497200328721),(73,65894242622850079749456006),(74,1008859097451700277),(76,118761685827679),(77,562980193548083220),(79,67),(80,69218973125743050730143876),(83,314473344153957999514575323181),(88,8855473088856117289024),(90,8486529200182671515712),(92,2150185501824687082370019671310342),(99,100067639189659),(100,117661972979867),(110,10182836931262867980295),(112,132505782591621),(113,15369674915),(115,69825297080375),(119,125908847091925),(124,14647106643980540108804),(127,508960089374457885),(132,1139543211977121952),(138,3099179117818564100100),(139,74357461301979627019059332),(144,17614340000019892293845105676510470190),(146,107762273673298),(147,18777455061154226417482989511427604516),(149,1076480171736342663),(150,2515281262251981731506388558430236),(152,9002997515050206584980),(155,571992890763640861),(158,119859586490514),(160,9445872510601273245915),(163,418865005472260125),(164,1080990362527146012),(165,1085491219751534728),(166,1031443076219551892),(167,8855464081656862548032),(168,9445872500154973249752),(169,127008023134391),(170,7674638251220450508936),(172,74960116002972966844801046),(186,1148541614467727558),(190,572024229798092847),(193,123706333732928),(197,32040223829836485148057604),(198,563017030140862524),(199,9445746396616023728321),(200,218259904036963),(201,614083246332722381071540469908),(203,1148557009375502524),(204,84023517686049007905202226),(206,468430992672546863),(208,212951378866001689299296362502),(209,1315106069726666756),(210,508963938873499696),(212,1139536614974136489),(217,810742502202318980),(218,272378244514564320068234559534),(219,1026919682631049348),(223,38387859393796452441923629),(224,14647097636781151133702),(225,6863013048721104756898),(226,80273342496881),(227,77380661416341023655182433),(231,7084360440965059412075),(233,74357719596934550942761128),(234,1035923583082487942),(235,1035927981531652230),(236,1004420928095289396),(237,64986515114355347831464098),(238,1067443828376248418),(240,122060220711062),(242,8302025743848468381841),(245,1139543211977121997),(246,1085494519158989007),(247,9372031483412244439205),(250,50583239294995),(251,534854477731978009061391564837),(253,999917878962077879),(254,1099005318040723589),(255,102266259734690),(256,122105677222655503660146720),(261,75264155684695099590377606),(263,9445881516149313994914),(265,11341824028),(270,995410428694569012),(275,18777495616067495112125664433872830493),(282,30239925592079),(284,990910679573176468),(288,860289795288826018),(289,4868293345967529398097962876371080),(290,1103503968993730758),(291,8523364151436378431650),(292,9445881520549642690776),(294,680113367083835445),(296,1139509668818452532),(300,995394482219229249),(305,436895897461628957),(306,7933059333327991242804),(307,50583239565331),(308,1099004217925476562),(309,1139516820677271604),(310,414377898989232148),(313,125908377272456),(314,6641390878615629365265),(315,9408974517204422500559),(318,117111948607633),(319,125908377272489),(320,549710667369788644338594611334),(321,756683909819277361),(323,1099004218328096973),(328,125909182636167),(331,604183958291978798733882458280),(332,2039862),(341,28412966872730374338822148),(344,623995533167190241931286978708),(345,212945636320753039272520499204),(353,9408924972110560551080),(366,314474553079791146386330239005),(373,869294794445946934),(374,968383333372051508),(377,8449491560009778503700),(379,123709689569415),(380,118211795779765),(381,9076897086833086128283),(400,269902967459890680502558244892),(401,307041168638452088749129302044),(402,139104395993301),(403,869298644079460514),(404,1157563659410210881),(406,8892267485169968095374),(408,8302021240249244057760),(409,32040223829836485148057621),(410,9335016377178527531072),(411,138551351550132),(412,1135012671898615963),(413,563017030878896181),(423,76171218578922891765350484),(424,38085074311363111413989420),(425,9445818456959310536897),(426,864791188107345973),(427,77380661420837475651690679),(428,9445872513900143747292),(429,77380587498748243787415740),(431,1148557008301646014),(432,1148522920622260386),(433,3837386691972967055367),(434,631425893449107672498691563726),(435,1153054011597529264),(436,436899197472735261),(440,1148555359034204353),(442,819701865049923605),(445,633901773896568270827745034402),(448,17046528094),(450,1139543212245663908),(451,9335137994714264223906),(454,7932757550916841644097),(455,3689691126247949647876),(456,1182079706313987707294388824990926874981056516),(458,213861857525859),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(465,414377900129812485),(466,15101190279),(467,1459212463857246212),(468,1459221259950268420),(475,1031444175731146949),(476,105016044560416),(477,125359158239381),(480,9408852905719489896608),(481,69826370822199),(482,1468220762757849094),(486,1139503072822354004),(491,124809201172684),(492,906210496653181138927253831743),(494,1035945575865442438),(506,633901773896676373164203933905),(508,292768064196575261),(509,1139532216055480488),(510,15369674899),(512,15053020595190753755202),(514,923326993851793540),(516,932334193106534532),(518,631425893449098665299034153170),(519,986377388634980484),(520,119860593524899),(523,74357239914028594649227399),(529,76775866424604137023193254),(530,999908529421893767),(536,2150187977402165231818591191613446),(538,1108009217821393103),(539,9445746396616225120463),(546,73753182891143742128193677),(547,139102583947432),(549,623994323798500117755466940549),(550,38387453479846891496267846),(552,436884902143983633),(554,1035953269896061033),(557,98531513050719486512644174),(566,1153045214095073440),(568,4612109407376003186714),(579,121510062096436),(591,139103322169537),(592,972895727750643848),(599,41543324348218522390642658449754120375),(604,116004181540884),(609,990910679573102740),(612,262474119405294048980687765580),(613,633901773527669425848832401556),(615,68010121102126211715580016),(622,563012082606710829),(624,999917878962077846),(627,140202229817479),(651,9445746394417134698689),(652,1080990369707925609),(655,572007736318550042),(657,77380661294731738014687439),(660,262472306053458114634320543810),(662,138554573168781),(663,127008694296791),(664,972895731106496695),(676,9335034403677772824780),(679,9076820523440800456902),(682,2150173130585465956269840052797468),(683,626466879072902621076550877348),(684,119860794556561),(694,138553499295956),(697,2251617368972795316747496375877660),(707,77078356138427317708398624),(708,311992929939422362203222278210),(725,67626274054214),(730,1000289707807993883234538881053),(740,8302034753247350751377),(749,1121517267924459668),(752,454899300049502253),(753,4501496501875354517541),(756,140753663434921),(758,1248986026960004440160805156375748569702187052),(759,1148557009174143191),(760,1153060609405583580),(761,1153060608063275196),(762,9445872500154771898583),(763,9335038888578990735412),(766,129757741613220),(769,9408979025203170083004),(771,4095650118955552137298),(772,9445881522747256512685),(773,633901773380059439514267467926),(775,1148544913740849359),(781,7932955736241568268438),(782,92365486825505),(783,810701263603138593),(784,1013430876867526816),(787,130857387475110),(789,563003285440143392),(790,2535581007851001123897026340339718),(796,968366839355850900),(799,596750271950892923157953912884),(801,7859123705256610938932),(802,5132063721736688662495436910100668),(803,136349576364152),(804,463918595878346759),(807,21104029996757999467943174895263260718),(808,4686017992406457950253),(814,13429734148748914294828),(815,13429788193594314104876),(816,307042076882518952194490089516),(822,1153054009516753069),(824,98965240840208),(826,1135039063399170220),(827,1135037413527748780),(831,4169432591651031146543),(836,18777495598732707710884520402922766365),(837,1010196854899879905402200621122),(838,132506252025925),(841,2150158271677774314969489882882095),(843,77078356138427325426868386),(844,633901773933556344464017268898),(846,38387453493360987906490416),(847,136898996650116),(848,1139528367697477686),(849,1144046262788341966),(850,633902378470275652120437309614),(851,1144046262788145326),(852,42041723994443995291916452537085329425),(859,1139536062130757684),(861,7896071221203576725568),(862,77379554490087315038904480),(866,1139533859148005463),(867,73752924623129591595573268),(873,15503482966),(874,77380144722833533723607202),(880,9408843898519966613556),(887,12953387060),(894,1139528365549494324),(905,9187577559523090243800),(909,74357239927539943622721671),(921,77379554490088964776173728),(922,98964435640381),(923,9187577550725990121598),(929,4686036006802416959543),(930,77078356174462170967818414),(931,9445881521099398504670),(938,1144052860663316666),(940,1013431426489106595),(941,1013430876867133585),(946,15101255878),(947,9408852909568586088641),(949,2211045119104011747347490360803356),(950,54168272163194087940543309825207550029),(952,9408979020804250853538),(954,1153060608667254972),(956,9408812373322977894598),(965,38387453524891684802445374),(967,9371756706652786171986),(974,1153061708313116862),(975,131401304367238),(983,92365486563345),(999,1751936540138848260),(1000,436900846605959197),(1001,1769950938648330244),(1002,1787965337157812228),(1003,1121526064957112516),(1004,1751958533056086060),(1005,1823994134176776196),(1006,3318039),(1007,7969723103255637049476),(1008,7748447747163028619411),(1010,572017630178107414),(1011,468430991934283783),(1012,508960090515578897),(1013,76775866424604137023455430),(1015,3252501),(1016,3318037),(1018,12282396724),(1019,18279035134983241956655650267629731884),(1020,139104663568468),(1021,3350807),(1022,121504424476732),(1023,3318043),(1024,1260141845572805990214877411374053060770283552),(1026,119860593524904),(1029,3252517),(1032,9408979012007554146520),(1033,77078356169945372502720608),(1034,623995533130296754883379380420),(1035,1769972931565568044),(1036,1098997070630109317),(1037,1783483730447679532),(1038,14499618272979467206722),(1039,1819512527466643500),(1040,1842030525603495980),(1042,117107787350148),(1043,382843356084346909),(1044,1148554259388268664),(1046,50583642480708),(1048,3837386693622905561120),(1049,8855419053362740609158),(1050,9335178533710396661980),(1051,3252549),(1052,1080987620258488526),(1053,3318085),(1054,1153045214162182337),(1056,6632662411320140293001569326694466),(1057,3318087),(1059,122105418783589787157012497),(1060,14942340130748496445506),(1061,14610298737421724516418),(1062,92368775725188),(1063,8191286718314249896081),(1064,4686026999605779816518),(1065,9224371956933029675155),(1067,1076479072627450006),(1068,1153058409308528856),(1069,74357461319984127709347991),(1070,8523409190731657134287),(1071,77380144799408472895103136),(1072,59927746158624),(1073,9002997515050206920852),(1074,9445872500154704789672),(1076,1013402835629555860),(1077,1499188),(1078,562985691240636452),(1079,864796144500637868),(1080,8301967182756507205777),(1081,562985690770677777),(1082,9076811514592278274198),(1083,1026900988382969956),(1085,1121523316177797284),(1086,2028404388097684947838993942331398),(1088,8892371098751481864388),(1089,139104932995287),(1090,954843394345042004),(1091,864771401797632064),(1092,4686035980413466574877),(1093,9408924972110761820336),(1094,1134987379439861884),(1095,1143994578694602878),(1096,1080944183911415920),(1097,963850593599782998),(1098,819735405523927094),(1099,1035908187637710950),(1100,1008886589873487968),(1101,9076770979996205891731),(1102,572010485164728352),(1106,981902929958592674),(1107,1148557009375502556),(1108,567041827846159126976353247292),(1112,76473413496153559937130548),(1113,9335065932723455115348),(1114,631414709962848949953109344308),(1115,122406174444905658178387972),(1117,32040297805993102333558828),(1118,1080989263015518236),(1119,136904097620183),(1125,810728206269186100),(1132,981897982156128310),(1137,604180029024783564174210605108),(1139,9445818456959310536864),(1142,508960089911697440),(1145,1085498367919390769),(1146,132506655137927),(1147,1013432523785158708),(1148,7932910682650155450420),(1150,968372886065676340),(1151,12080717876),(1152,16711581748),(1153,572025878461669447),(1154,968372886065037364),(1155,40878142403232199473932784204241494114),(1162,76473634861605291707261090),(1169,572025877991931983),(1177,138542827675701),(1184,9335174032860555124949),(1190,132506252247209),(1191,9150125528253511147552),(1197,5192923329040788670459901453271092),(1198,8264789916149140955165),(1204,1121518367436087494),(1211,9335169515514951745656),(1217,1117012568181407864),(1218,1148557009039925461),(1219,8892362091552226476165),(1221,292763116058705949),(1222,122060220833975),(1223,1040455772025577638),(1224,4685981958661636407358),(1225,69822218352273219801628804),(1226,554003234286264358),(1227,572024230469156911),(1228,64987105419145414041182260),(1229,1148541615004549255),(1230,98967322140813),(1231,140754200355029),(1233,1116972980930379896),(1234,8744783630414852522182),(1235,77077323039690006419898420),(1236,1416251146015577968656245512340924377781076034),(1237,131400163369054),(1243,1148540514217656372),(1252,8855473082259047522356),(1260,4685981958661636603942),(1266,77076954037239142440239156),(1267,8523220012053610373207),(1268,1153054011127603376),(1273,68725584339004),(1278,9003096602489420095684),(1279,15033172032),(1281,999917328870719671),(1283,68726725025851),(1285,8302012213252605149236),(1292,463924093772251215),(1293,8855473083358559150134),(1294,1143983578947231797),(1295,69827377741886),(1296,51682885672982),(1298,69825297276990),(1299,1143983580289343509),(1300,77077323026176458423279776),(1301,123709488226454),(1302,130857387319462),(1304,1153061708313116883),(1305,14899929286),(1306,8194355953691415560143200380420102),(1308,34088551882774),(1309,9445881522748330311893),(1310,4685981960860726730799),(1311,9408839395470833500310),(1312,140202229817554),(1313,116558367064148),(1314,1144045712428294318),(1315,9002984002601855647877),(1317,983104),(1320,14905446628856040898589),(1321,495453140528439366),(1322,14563606624),(1323,98967388422196),(1324,12080119860),(1325,119309091897396),(1326,999917878962176183),(1328,118761216049285),(1329,79171347292193),(1330,119311307178080),(1331,119308286689364),(1332,252566065286988412263367589892),(1333,122060220809399),(1334,539061437393782748522743209248337298997254),(1336,1153058410315129045),(1338,1148541614803321025),(1339,9408965510005369061569),(1340,1013428673481703560),(1341,1139536614974398628),(1342,123709958094993),(1343,14563410004),(1344,140204713124056),(1345,65288635762665729982890036),(1346,4464621033075656753200),(1347,14563410006),(1349,67103352950442241920598151),(1350,8302016732800721780788),(1351,12885426230),(1352,524342),(1353,1108012517094514854),(1354,1040450275608510614),(1355,69827377872990),(1356,135255031472338),(1358,968383332164452484),(1359,9003024536647971258573),(1360,47834460618772),(1361,1108018014988288207),(1362,69827377872958),(1363,12080578612),(1366,981901280825409620),(1368,572024229194113079),(1369,572025878461554743),(1370,9408979022453115945148),(1371,8486529217774857560160),(1373,983068),(1374,81919253839900),(1376,30240126828564),(1377,1153054010859290784),(1378,32989308690452),(1380,92368976642100),(1382,12953485364),(1383,524340),(1384,139104663273524),(1387,4686017992406457778224),(1388,262470492037476332793191841836),(1389,9408979020804116955332),(1391,9445872513898734330044),(1393,69823657410009289765077124),(1394,572024230267854903),(1395,1031448024021344392),(1396,572019281996005438),(1398,6715051738727738425397),(1400,442396),(1401,118761014739080),(1402,876598),(1403,508942496047562769),(1404,14563606614),(1405,144296838723723621971026709771024144056324),(1408,77380661308244735987212496),(1410,15101255815),(1411,17047691390),(1412,69825498669118),(1413,9335052421375286984858),(1414,77380587521269540660576461),(1416,1148557008301629628),(1417,1153061707440652496),(1418,16711942240),(1419,572025879736934462),(1420,1148554810352132309),(1421,9002984003701568995476),(1422,77379554463061318557016224),(1423,8523287566048020906046),(1424,292763115857379348),(1426,10134519894),(1427,563017030140600349),(1428,563012082607030332),(1429,32989040254996),(1431,118757323341969),(1433,16711860310),(1434,563003285440184340),(1435,1008875042450939989),(1436,69827377725500),(1437,571992890495352870),(1438,572025878327337013),(1439,1040450274332835975),(1440,17114521813),(1443,77078356138428423997939765),(1444,2271904730338006202848682145497134),(1446,4058752127208773836847),(1447,9445872500154771898528),(1448,9445881522749001547998),(1450,76171329727819428086251716),(1451,32989040255012),(1453,37783101313563761207377956),(1454,572010484829143110),(1455,1139544861513105613),(1456,309519165997544756919495245870),(1458,468430989786751023),(1459,34088551882790),(1460,3984965149814021595204),(1461,1148538315932745878),(1462,77682818994189795821527122),(1464,8522967772538641825847),(1465,69827377856604),(1466,571992890495377446),(1467,76473634987712128990462130),(1468,140754468741288),(1469,436895898602479645),(1471,9445881521099734106327),(1472,4686035998007666155573),(1473,562985691240636436),(1474,423386197420032007),(1475,1153054011731607725),(1476,1144046262788087982),(1478,140754200477909),(1479,562985691710398496),(1480,77380550699847784177729740),(1481,1013430876934627488),(1482,1148555905367113890),(1483,562985691106377760),(1484,563017031214440493),(1487,114905475416096),(1488,414377898519330836),(1489,382838957232504861),(1490,73753182891143742128267432),(1491,563017029805252677),(1494,572025879736918108),(1495,67623992074260),(1497,563009333223923732),(1498,4612172464368527114300),(1499,68725651431484),(1500,563000536661000252),(1501,436895897662758932),(1502,1031448573777313925),(1504,572010484829167686),(1505,1031448024491663508),(1506,1135007166018068534),(1507,1148553160883396798),(1508,9335047913926496256052),(1509,864759852227338293),(1510,122602056810528),(1511,7674732831760427630725),(1512,34156250018197383458308128),(1514,47834460635158),(1515,819708464737198134),(1518,30240126844950),(1520,972894631594852533),(1521,15053034108739421585474),(1522,563000534983155732),(1523,92367366135901),(1525,1144031964371361887),(1527,563017029335351325),(1528,2039860),(1529,1031443075212312709),(1530,277332120402588641210264829996),(1531,563017029335293981),(1532,16913473660),(1533,1153054011731583152),(1534,562996686222671901),(1535,81919790981202),(1536,495453140528291910),(1537,562997787881611284),(1538,572024230469492830),(1539,562996688168656916),(1540,1013428126947508360),(1541,1121523316177813670),(1542,51683154124822),(1544,130857387729111),(1545,972895730301067411),(1548,572025877857533981),(1550,314470321470415540720478142508),(1551,10804756496),(1552,1071983720276615343),(1553,1013408883009814544),(1555,9445872500154570481824),(1556,9445746394417134698656),(1557,77380144799408473029337248),(1558,563017031214735420),(1559,1013431976379195575),(1560,9445872513900143747260),(1561,1108012517093875847),(1564,14228578388),(1566,117109263868038),(1567,42540427933790804778689814218214670496),(1569,8302021240249378193558),(1570,9408852906269715513494),(1572,62870636617056572025143429),(1573,1040450275138142343),(1574,9408852906269715611798),(1575,4686017992406793510960),(1576,127008023158934),(1578,140203236384913),(1579,9408979020804250935458),(1580,1085491219751551112),(1581,1139534415213011092),(1582,1099010815599329485),(1583,1139516821281816738),(1584,562996688168853533),(1586,756673462579904565),(1587,633902378211998707192077582498),(1588,77380661402821421431185430),(1589,14905446628856175190060),(1590,9261364533069014925476),(1591,9371981942711529709673),(1592,132506654990502),(1593,8855473082259450224692),(1594,508942496181780497),(1595,8855464075059792781364),(1596,9372026978707803414633),(1597,8855464076159304409142),(1598,9298240002412830990441),(1599,3099179116718851145732),(1600,9408924968811891458255),(1601,66498890031610684440100996),(1602,307042076661112988414421516332),(1603,1085486271345246344),(1604,572008833883758630),(1606,382843355748802580),(1612,490942942623146004),(1613,47832917008403),(1614,292764215905853460),(1616,572010485097168925),(1617,572010485097603104),(1618,9445881522747390746814),(1619,73752924623210412411895941),(1621,140204712845505),(1622,1139531666433941652),(1623,9408947481861890392262),(1624,1148536666665402575),(1625,1139529467276443853),(1626,1117015317564457080),(1627,572019281996062790),(1628,981897982156210240),(1629,69822679752751),(1630,1144034165945630846),(1631,7674638256168252833925),(1633,51682885427219),(1638,17046683702),(1639,122060287959175),(1640,972891882010476677),(1641,16912310332),(1642,572025879736918076),(1644,8389484636),(1646,972895730905170070),(1647,68725651284027),(1649,74961370777932934717407352),(1650,69827176046639),(1651,572024227247915055),(1654,1040453574210543826),(1658,9408979023553701462238),(1659,1153061709319749815),(1661,468430992873914404),(1663,9445881516150522241214),(1664,756658069417115701),(1667,544994935452770340),(1669,1153061709319692471),(1670,77379185420048368298098742),(1673,486445941273698372),(1674,1513271053555212304),(1675,8523702366),(1676,69825297129531),(1677,1157494381789184064),(1679,2576128490155799620174094575067180),(1681,122060220252295),(1682,1148550411634622679),(1683,468430992873545735),(1684,572024229395554336),(1685,454892702778163205),(1686,1026940575633997924),(1687,1085491216597000332),(1688,414377900465856589),(1689,5172638446277990141194655717916862),(1690,140203236540623),(1691,1148550411634393254),(1692,127008492937429),(1693,9076766462650871070886),(1694,972895727079120967),(1696,9076798002144061317270),(1698,69826370846779),(1699,1139543211977179296),(1700,623995532539951399431013286036),(1702,9408979022454189686972),(1703,62871780490838325389951121),(1705,2271899778577775274351287710793772),(1706,14942159966419147726854),(1707,9408947495606859612326),(1708,140200551743650),(1709,981902380337037398),(1710,1116961435118477405),(1711,9408947493957323702462),(1712,1040450275608494216),(1714,38388006931716396070641746),(1716,77380661402831873436385442),(1717,563017030140698653),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1720,1121518367436087446),(1721,2576128490155799620174094440783916),(1722,1004420928095387712),(1723,563003286043754525),(1724,8523395679381877997718),(1726,972891882479747205),(1727,118761014304901),(1729,8412688191692588777604),(1731,74357461319984127709347974),(1732,1085486270740832391),(1733,118761216065669),(1734,8412688191693260423366),(1735,1080995317645164735),(1736,633901773859782885566607753384),(1737,7969930297429825085575),(1739,9445881522748665798861),(1741,77380587593330983257678030),(1742,1148554810553671896),(1743,311992929939422362203423604802),(1744,88859885128367218314625030),(1745,130857387474983),(1746,139104395993308),(1747,1468220762757849127),(1748,33853944789819434383802372),(1749,2271899776764091374508365482336317),(1750,563005484933161020),(1751,68725651497020),(1752,463906499438460975),(1755,7674638256168252850309),(1757,130300517253180),(1758,1148538315999994054),(1759,9408947495606859612358),(1760,436900846606229533),(1761,92367366103125),(1763,1153045214162182304),(1765,1035950524204638342),(1766,9187451443338951557268),(1767,92368775749764),(1769,11275526276),(1770,76473782561672966145056988),(1771,122601385640006),(1773,55011511845290072835792916),(1776,3579091739246523310141),(1777,138549740183645),(1778,968366288995926148),(1780,1080989266169765993),(1782,950348591616041092),(1783,118761685311583),(1784,9408979023553500029150),(1785,1080956277666685031),(1786,1080990365681393769),(1788,1121526065091354820),(1789,9076770979996407218326),(1791,1121527164602982497),(1794,9445872506202488479932),(1796,563000535318634528),(1797,1153054010859307168),(1798,9445818456959444770976),(1799,52232909922324),(1800,130857387614374),(1801,9445746397715736690881),(1802,563003285440069692),(1803,1139534415481462938),(1804,9003002018649834406021),(1805,9187469459386929922181),(1806,633901773896676362166604251298),(1808,170161456337575601869779096912309474443270),(1809,549493036112338997),(1811,572025878662783005),(1812,563017029805056045),(1813,436900847075991581),(1816,9445881516150320775343),(1817,14227767360),(1818,15053110685878018891834),(1819,292766964349378577),(1820,954809304853487669),(1821,999917878962151559),(1822,571992890495377430),(1823,563000534513369133),(1824,92368641204257),(1826,132506520920197),(1827,9445818456959444811991),(1828,131957436235919),(1829,125909249466501),(1830,391858251249369095),(1832,123706400751764),(1836,562985691106394148),(1838,1121513419298078901),(1839,1148550411231887568),(1840,292763116192899092),(1841,382841706011574301),(1842,382841706145816605),(1844,454892702778236933),(1845,1153061708514320574),(1848,121504558719036),(1850,8892344075504718643360),(1851,127008962683044),(1853,14905446628856040955950),(1856,1148557009375518910),(1857,1153058410180960472),(1858,571992890830938144),(1859,9335174021313602404500),(1860,9002984002601856114836),(1863,1076417492459208774),(1864,562985691710226461),(1865,571992890830938160),(1866,119687567144360528807575596),(1868,1080994217999245484),(1869,9076838540037124972679),(1870,1121518367436087431),(1871,628947897750357090497287733383),(1872,1153061706366836926),(1873,1121530463808921815),(1874,8855464099249048592480),(1876,1153058410315161816),(1879,8892344050210917433480),(1880,633902378359595187678180262094),(1882,1099008066820260053),(1883,9445818464105330450577),(1884,4686035998007800373303),(1885,81917643235378),(1886,139102651064525),(1887,15503909011),(1889,1153054009650970799),(1890,16107708528),(1891,103908211408928),(1892,1085493418707820751),(1893,129757741613093),(1894,7181320242),(1896,1139536614974202029),(1898,436884902144081949),(1899,125908511531156),(1900,1002768005627685544232784904196),(1901,626473226744648405331644784657),(1902,2150158273189152981948456065581074),(1903,1004372544080191591),(1904,572025879535558743),(1905,563003285574426644),(1906,127008090284242),(1907,1067471872701530248),(1909,1153058410315161825),(1910,10805313564),(1911,9003002016997144002708),(1915,127008023134358),(1917,1040457422433869993),(1919,9445818456959444811989),(1923,47832447107091),(1924,563017029335531597),(1925,32038895686787773938122796),(1926,92367365873725),(1927,572025878662840349),(1929,215421516141055859897210675204),(1930,508963937866604583),(1932,20605326119329653072614739004164243522),(1933,563017029805154349),(1934,10256777048639016419346),(1935,1139543212245655728),(1936,69823657410009289765052548),(1937,391843405895991315),(1938,69826371084375),(1940,3763487110841554223108),(1941,4564059674163878467607950323621940),(1942,2576128491667288936085707345477676),(1943,508966138500735047),(1945,53332622811168),(1948,8486529194685113376822),(1949,138549807513654),(1951,262463237744553761983627837444),(1952,1747451633954234372),(1953,152464114477142015958780054190553332850734),(1956,32038674285319895036256262),(1958,572017632325853246),(1959,1008926177124515936),(1960,1153060609002946765),(1962,563003286044024861),(1963,1581237),(1964,999917878961954963),(1965,68725181423645),(1966,15053115172981817532478),(1968,247607957346947703477347958790),(1969,572024227046481959),(1970,4686022496006420889679),(1971,105565801316527),(1973,1153054010859069609),(1974,119687567288493311217205314),(1975,562996686692458525),(1978,14765695109),(1979,562985691710398512),(1980,132506252263620),(1981,69519433305869225346736183),(1984,77380661420846272550281435),(1985,32040297760945562395926534),(1987,132506520756388),(1988,123709689569413),(1991,69825297096763),(1992,549493036447842323),(1993,81917643251765),(1995,1148550411634647238),(1996,139102516822221),(1997,121501739794500),(1998,1008928926910283980),(1999,262474119626695511910847709250),(2000,15089914069593136472110),(2001,9408695262138332397718),(2002,17614238568164229386743457245607403566),(2003,119688268305299409180672066),(2006,118211460251793),(2007,68723436593188),(2008,9408924975959790854352),(2009,68726725238869),(2010,122060287959238),(2011,1652879341253935148),(2012,596755107654527193536763691024),(2014,69827377856572),(2015,572017632124346423),(2016,4686036006804967137335),(2017,21104030009139818081447655068085469228),(2018,9445746397716005191885),(2019,572010485164728400),(2022,65894242622850078675615876),(2024,572024229798355023),(2025,277331515939669825596911108140),(2027,69826370871355),(2029,68726724976693),(2030,9445818456959042052256),(2031,122106193731488467680346156),(2032,9335065932723052249140),(2033,572025879736934494),(2034,4169459613797343174701),(2035,108307734503444),(2036,140202699489448),(2037,32040297616812779986280454),(2038,563009331411722260),(2040,4612235519711716900941),(2041,14905541226988472623148),(2043,1157564208629153856),(2044,563017029469773901),(2047,139104932913377),(2048,135256373731543),(2050,752161617890566214),(2052,9482765963555997745204),(2053,860240859504279581),(2054,4686036006804832919605),(2056,1085469776657326242),(2057,9482765964655509372982),(2058,76473007717332334281031812),(2061,32040223973969267557703684),(2062,32040223973969267557703701),(2063,77077323039681759478710324),(2066,17614218290707897049534109230584750124),(2067,5192923331761572758825936777707600),(2068,8486475169086804394118),(2071,1008912430745255990),(2072,391858251249393671),(2074,123615875171906914477318165),(2076,69218234859624297375694901),(2077,981897982156111924),(2078,8032114009533835648090066039087132),(2079,563000534983155748),(2084,5172633493308612027649046307143830),(2086,1153061708514443439),(2087,15033172022),(2090,37782953708079374922121269),(2091,132506252263593),(2092,67623992074276),(2094,129757741392005),(2095,140752589619407),(2096,563009333223759925),(2097,9150148076489761267762),(2098,92365487054933),(2099,3136216737647807332357),(2100,9297717506237014646834),(2101,1035883995092918293),(2102,1035926877187514389),(2107,9076870067985174896847),(2108,8264573737319713398837),(2109,74962293160180313788874872),(2115,17614360195764928077432756408097587204),(2117,88255274473445787856699396),(2118,50583374045252),(2120,34156176262752335741722694),(2122,77380587633871627314897093),(2123,2039872),(2124,140754200461543),(2129,1130507972356915350),(2134,9408852910117267865652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2516497 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa40edc29303b5 0x9ec80888a104a2 0xf4129890d04e2 0x22c435b826b125e) (w 0x24044a286fd11d2 0x404413881da807b 0x28ac7f041db91d2 0x24044a286fd106a)) (q (w 0x944354893884a3 0x22843a6892f03b6 0x9ec808827911fa 0x251437e88e920ba) (w 0x76e12986631202 0x1bf40778ec91791 0x2432128c901128a 0x175c5b641db83b6))) (q (q (w 0x10fc3c081b50dbe 0x8742df85b90dae 0x198c01e84cd0a6a 0x24d40ed8f1f1272) (w 0x1bf477d893d04a2 0x6d64968901128a 0x1d3485181a90385 0x23a40da87770df2)) (q (w 0x24b419e86630e1e 0xd1c4968119121a 0xdf417f8949068a 0x24e437e837f0b0e) (w 0x24044a281db1e3e 0x6d630f89388353 0x3d0a0e1c1db1e3e 0x184c11586df1a62)))) (q (q (q (w 0x1b4449e8679148a 0x26423183bd079e 0x4dc3e885bf0afe 0x1aac49f89310a8a) (w 0x13ec4a4803d1946 0x230c48089450dfa 0x24e40e181a90b0e 0x94449a81db1e3e)) (q (w 0x121c0a041378cc6 0x27a436b8ec32076 0x4dc49787bd070e 0x1c3c474866303b6) (w 0x19e46088c72826f 0x1bf40ec8a328283 0x19408881c48353 0x1bf41f78d8b09c2))) (q (q (w 0x12da032c901128a 0x3ba0e1c4b5203a 0x24044a286fd1792 0x1b7c2d781c283b7) (w 0x70e47688011e32 0x1e0a10ec107165d 0x200436c8d290386 0x7f40e241c39946)) (q (w 0x15c06182c100c6 0x40ec2548b6b0e0a 0x1774314869b16be 0x250c38783cf1822) (w 0x251437e8727026e 0x1622031c7491202 0x13ec37e40c38a6e 0x30a0fec901128a))))) (q (q (q (q (w 0x24d42de85bf11da 0x1da41be80ef0d66 0x1b843d08b51067a 0x133449f89310cde) (w 0x17bc49c867d0e4e 0x24f40a089490e92 0x2b3c37e86791822 0x24044a281371286)) (q (w 0x1e841dc87768187 0x16f42df85750a6a 0x14d45e642518e92 0xbfc19e86450f42) (w 0x944359837f06fa 0x1c9c1b6870f0186 0x25242f789390e92 0x2b3c37e86790282))) (q (q (w 0x24044a281371286 0x25242f789390c3e 0x2b3c37e86790282 0x30e4808945026e) (w 0x128c0778cb11791 0x7f448089450dfa 0x94608384e281df 0x5bc3e8826b8aea)) (q (w 0x3bc49a87271186 0x24044a286fd159e 0x11dc03240ef83fa 0x23a4370903b114a) (w 0x1c3c76d88a103fa 0x4dc4a18acf0e92 0x1bf407784a9007a 0x1bfc5af8901128a)))) (q (q (q (w 0x184a032c70f01de 0x125436f84df077a 0x5a463a8c2281df 0x1e9c19e8d8f08da) (w 0x19449c85ef06be 0x4dc4a18acf0dfa 0x18e480894500c6 0xf3c2ee824b0c51)) (q (w 0x19635186a70e56 0x2282125c06907d1 0x1bf404c87e91f5a 0x4dc4a18901128a) (w 0x3012149c1fd159e 0xdcc35f86d90b66 0x24d44c886130386 0xf241e781db127a))) (q (q (w 0x133449f8931077a 0x2b3c2ef803d0dfa 0x252406181371286 0x1d5c480894500c6) (w 0x40ec3a590268387 0x121c45084770906 0x26414987e908c6 0x250c387803d0dfa)) (q (w 0x1f2c4a280c303fa 0x2404567836d026e 0x70e49c81c300c6 0x46448382ed09c1) (w 0x1b6449685950e5e 0x1e243c1833d068a 0x4646a08d3a83b7 0xd140dc892d0e5e)))))) (q (q (q (q (q (w 0x24f44c88619067a 0x2412149c3bd079e 0xa4c27080f30fca 0x25240e181db0aea) (w 0x2b3c0fe80c300c6 0x251437e81371286 0x1bf2031c03d1202 0x30e480894503f6)) (q (w 0x3cc06187e51259 0x24044a286fd09c2 0x251437e84fb0187 0x1bf44cc85751202) (w 0x24044a280631276 0x24ec4cc86fc826f 0x70e480894500c6 0x744450806d0389))) (q (q (w 0x24f43818d3b0fd2 0x241c272893903b2 0x13ec3b280c31826 0x1e0c36c833d0e5e) (w 0xf40e187890232 0x24044a286fd026e 0x70e0238f488187 0x4dc0618fbf1259)) (q (w 0x19e46d18c888187 0x1bf40618c73079e 0x2514355892d068a 0xf3c0f041379202) (w 0x1aac37e80c318e6 0x4dc2ba8901128a 0x3cc6d182ba826f 0x19e44968345026e)))) (q (q (q (w 0x1aac0618c73079e 0x1fd448089450dfa 0x251408386fc8187 0x3af445a41379202) (w 0x251437e84a309da 0x294c49e41db9202 0xfa4217909483c3 0x294a0fdc6ed09b6)) (q (w 0x3bdc272893d077a 0x1c9c031893b007a 0x252409b86fd09f6 0x7f648089450186) (w 0x37b2149c48707e9 0xa4c0fd42bb80e2 0x24044a286fd0f22 0x7ee376874900c6))) (q (q (w 0x13841de83cf03c1 0x12a481d82bb03f6 0x19e442b81fd0956 0x18c49d803d11d2) (w 0x4dc37e84fb0d56 0x24044a280c31292 0x230c2a28bd083c3 0xef41e7893d14a6)) (q (w 0xf43d084e1067a 0x1d2439380631276 0x76c49a86fd09f6 0x25140618949026e) (w 0x25220edc1e11202 0x1bf40ed80c30b4e 0xdea0edc901128a 0x28ac6268fe1049e))))) (q (q (q (q (w 0x24e42f7835f0f4e 0x1bf447484fb03b6 0x25243a48901128a 0x6d20edc1370186) (w 0x13841e483cf06ca 0x4dc0ed84fb0b4e 0x251437e80c31292 0x2002061c6ab1202)) (q (w 0x39446541b59946 0x30e0618ace83b7 0x33d20f0cbc91c31 0x20c6b641fb8e4e) (w 0x20e0b5893f1262 0x122c2798fe10b95 0x251437e89392012 0x7f606189431202))) (q (q (w 0x24fc1bc808314a1 0xf242ba81fd02da 0xf3c49e86870f02 0x20e48089450dfa) (w 0x1304452803b1615 0x24d456884a31d7a 0x251437e83d111d2 0x20c56742939202)) (q (w 0x7ec4a440839186 0x251437e86790106 0x15d406189431202 0x18c49d803d14a6) (w 0x1bf41e7893d077a 0x32b2041c901128a 0x24d429a84ed0526 0x7f40b687d10b72)))) (q (q (q (w 0x24044a286fd0792 0x24d40b687d08527 0x7642ca8ebd1272 0x1bf446180830526) (w 0x20e4508901128a 0x78a149c48f1d6d 0x9ec03c86d103ba 0x185c33c81b9121a)) (q (w 0x17641de803d14a6 0x251437e83cf127a 0x123c031893b1202 0xf606189430106) (w 0x24e4201859503f9 0x20e48089450dfa 0x40ec21b85631b19 0x17dc01e80630106))) (q (q (w 0x30c4a190090916 0x251437e893909e6 0x13ec04c40839202 0x24d401e8dc10133) (w 0x251404186fd1d7a 0x333c47c41dd9202 0x77446141fd89c2 0x7f62cf81fc83bb)) (q (w 0x24044a2803d0351 0x7620eec1dd0353 0x1bf4270860b0cd2 0x30c4a18901128a) (w 0x5b445042c1807a 0x764461806d0fa2 0xf437e813709c2 0x1b648089450106))))))) (q (q (q (q (q (q (w 0x24d456884a303c1 0x24044a286fd00da 0xfa41dd82c080db 0x5b43388107025e) (w 0x24d446187d102d2 0x7f481d84811d7a 0x1ef401e86fd00da 0x30c4a181dd125e)) (q (w 0x24044a280630106 0x24044a286fd09f6 0x24044a286fd0132 0x100c0d4403d807a) (w 0x168c0fd403d807a 0xf643c340638d2a 0x1d742b98a9680db 0x1cec50f8b3905d2))) (q (q (w 0x174c24385ce8107 0x146c0598edc8133 0xfa41d581d88167 0x1a4085826509c2) (w 0x2a0a061c4ed07a2 0x13c425884cd0ef6 0x30c3214137820e 0x24bc0bc812f01ca)) (q (w 0x15d401e89471566 0x24b408388ff09e2 0x3ee2061c1371292 0xde41bb816b04a6) (w 0x230c6b583171272 0x5ec2b7417980aa 0x4bc74484c50262 0x1bdc37380e50196)))) (q (q (q (w 0x232c12c8e188353 0x1d5c39d81790352 0x251a0bcc3450dce 0x29640bc81a9807a) (w 0x4dc4a4892d11fe 0x128c06184e309c2 0x24ba061c10709e2 0xc5c787417985a2)) (q (w 0xf44a381791186 0x5e609b89490186 0x1cbc0bc8a991271 0x262061c4a30186) (w 0xe449c859502f6 0x13c41b687c51186 0x30c4a181370e62 0x138a01cca590eae))) (q (q (w 0xe40d440c38e56 0x2ec1cc4039954e 0x4de4b48e9d1ae2 0xd320bcc5612075) (w 0x8ec7c78ad9062a 0x20bc39d8787152e 0x1f0c42f41d99092 0x130401d853283bb)) (q (w 0x230c2a581a88077 0x7ee3a78eb083c3 0x365a0fec1e11271 0x93c5a842598f4a) (w 0x9963a4879b1c3a 0x13bc70d81370bb5 0x1e9413241378946 0x156c0bc42c18e22))))) (q (q (q (q (w 0xbb612786a682f3 0x17603483d300b9 0x1d8c36c83630c59 0x18cc59580cf0ec2) (w 0x9021b2c31d050a 0x355a10bc2f1042e 0x3eda1b9c6eb0dce 0x287c0368f8f0476)) (q (w 0x1b639d85811e4a 0x1c0c1de90051a75 0xdee08c84e309c2 0x3a6a1a7c34f141d) (w 0x24a21c3c72d07a6 0xbb431242c98592 0x1cb425782bd06c2 0xafe15f87e08773))) (q (q (w 0x734610824f0589 0x31741dc424f8e5a 0xb1422c82f1003e 0xa3c2ee872d131e) (w 0x1bec0f9801d0e2e 0x12b406284ab094e 0x19d4551801e818b 0xbc62ff85fb085e)) (q (w 0x1cb4257832b054e 0x1bec0f987170bba 0xa9e25684ab094e 0xa9c15e80c50c49) (w 0x7a062c5dd0e5a 0x189422c8b8918ba 0x1c145ca8753131e 0x1cb42ee828f018a)))) (q (q (q (w 0x7cc0fc801d0e2e 0xafc15482f083f3 0xbec3a6875303f2 0x1cb40f980c50e0a) (w 0x31638b828f0bba 0x7ce2058d350ea9 0x7e64b583171199 0x230448d854b16e5)) (q (w 0xf841ef85cb1256 0x14ac3a787c50fd6 0x1c140f9801f0a4a 0xb1c16680bf0592) (w 0x192c1128667055a 0x3b442ff85fb085e 0x7240e681ff035e 0x1c5c14785dd0e5a))) (q (q (w 0xbb20e4c0c5003a 0xaa43ca85fb0cce 0x93c162870503fe 0x1c5c14780bb017e) (w 0x263c22c80c5003a 0x1cb42ee81c90c4a 0x17ec11282ac8177 0x93a05fc717035e)) (q (w 0x2ec05f81ff021e 0xa3c2ee801d018a 0x2ee2ee8386803b 0x7405d89931099) (w 0x7600985dd1c96 0x3a6a05dc1c51121 0x2dda05fc72d07b6 0x2ff446740c58952)))))) (q (q (q (q (q (w 0x43e4d68937139e 0x26ec4a290631425 0x24640408916838b 0x73650589448393) (w 0x7ce4dd80011399 0x11c2127c99d0871 0x2d22153c4990a7a 0x8c435884490a2a)) (q (w 0x334c1bb87870f0a 0x1cec19d84210eae 0x32a154c3111672 0x201425380e50272) (w 0x4e61d983ab072e 0xaf607280eb0811 0xafe2ad85611009 0x22743b0873f06a1))) (q (q (w 0x95412d82bf1236 0x227c0b5887306f2 0xabc2618b2f0a6a 0x24a418b85071242) (w 0xa5409c42558046 0x30f412a83b3072e 0xa0c71b41399182 0x2cbc12ac317113e)) (q (w 0x24a42838c3d1182 0x249c62889190046 0x17214ac92505aa 0x1766388295012e) (w 0x193448683111769 0xec448e8de90596 0x141c1f68925073e 0x24aa04bc2d5124e)))) (q (q (q (w 0x23d469b891b13ce 0x24a41e98069012e 0x249c62889190046 0x249c02e813905aa) (w 0x245c62882d51232 0x6ca02ec36d001a 0x5ec198409794c2 0xb2624083f0858b)) (q (w 0x261c15842cd8756 0x2d540d980eb00e2 0xa5c2fc84330442 0x1c542ee8e770762) (w 0x2ce449542978a0e 0x13146a487b10a6a 0x11d437586ff1722 0x102c14a8aa30d22))) (q (q (w 0xc4409c8c3d0806 0x243448c892703a2 0xb2c169805d052e 0x12c43968c5105aa) (w 0x3408285070eae 0x106456c405d86da 0xde43b18139845e 0x7467048cdf06fe)) (q (w 0x1d7a117c2e90641 0xa5618a8377040e 0xa5e50f823b152d 0xac62ad85611305) (w 0x922165c5631165 0x165461742498f56 0xbc62c6881085db 0x417a17dc59f117d))))) (q (q (q (q (w 0x1c3c5af43158a1a 0xcae0bf88708643 0x9a21c3c7c31ed5 0x13fc54f42698e2a) (w 0xd5e3a783568773 0x1c6a1ddc4f3086d 0x5fc3ad43c78952 0xf6e255889a87b3)) (q (w 0x25021f0c4f31101 0x168c29143f58e0e 0x10de3978d3a885f 0x1a620e6cbf10399) (w 0x1c246c844398026 0x11de31d866088e3 0x1b5208bc72b022d 0x18ec1174217842e))) (q (q (w 0x129e31e8bf4845f 0x133a256ca551025 0x65412344118822 0x91e2868864832b) (w 0xb720f4c1e90d25 0x7a47a142dd8c6a 0x68604f81a083d3 0x89a0eccd1703b1)) (q (w 0x33640e8422782de 0x27e431889ec83a3 0x133e7ad88c0895f 0x4170890d1252) (w 0x18cc4fc44db85b2 0x133e267890c89cb 0x37228dcfe705e5 0x3e9c7c187ef000e)))) (q (q (q (w 0x12d42a685510a7a 0xef42218815073e 0x125c0008bd51442 0x10741c740dd813e) (w 0x154425a87630a47 0x2304292c31701ae 0x125c06e80f501ee 0x44948df31242)) (q (w 0x136c28689110bbe 0x7448785dd0e2e 0x2046fa8de9121a 0x37460388c081bb) (w 0x3760008929092e 0xe7c259903920c1 0x319406e40f58622 0x37600084971252))) (q (q (w 0x2722259c4e5141d 0x5242598c6105b6 0x37400084970102 0x21a41cf81248967) (w 0x300c2a880cd096a 0x251a092c0dd092e 0x4109812505b6 0x2cac79d421381ba)) (q (w 0x25f446f893301b2 0x3cc1428a6889cb 0x34c06d886915e2 0x3d6c463851b019a) (w 0x426d821309ca 0x376259860501ba 0x37463e81251179 0x3760bd80010102)))))))) (q (q (q (q (q (q (q (w 0x2f5406680f31ca1 0x25341de839f1542 0x2312092c0dd20ae 0x93c7c342139eb6) (w 0x494494424f8cca 0x61c70544b38002 0x336480e44db8f86 0x3bb2272c4b5096e)) (q (w 0x18ec0e7452b8b5a 0x14ac28685cc839f 0x27f229bc5750a57 0xe042644573875a) (w 0x14d42a885368703 0x37424584e50702 0x1cec7fc877b0c0a 0x1b229bc4971246))) (q (q (w 0xffc4f98fb30422 0x125c25989230a6e 0x18142ef80dd0d56 0x3ecc6d5882c80db) (w 0x125c1fb853d13e6 0x541cc8f9687ff 0x12ce65e801f0036 0x3742598d351255)) (q (w 0x1b400981250bba 0x189411f81d28a6f 0x318447041d38da2 0x74c3478a171292) (w 0x19942b986e70e2e 0x122c24b80010a6e 0x1b409285dd01ba 0x1e3c3478fb083a7)))) (q (q (q (w 0xeb4332824f0a6a 0x743968aa30966 0x374245849703a6 0x1b400981250bba) (w 0x1ec43a78f80803b 0x1b400e892b03a7 0x12d200ec0dd024a 0x25341cf88e10aa2)) (q (w 0x125c000892b142e 0x33453c406d81ba 0xf741cf80591542 0x143403d9057129a) (w 0x14aa127c0dd099a 0x139429a85510b1e 0x125c39d8ff91246 0x24a428980dd0916))) (q (q (w 0x742ef8001049e 0x24ba036c06d0816 0x231c48882db18c2 0x136e2c684da8967) (w 0x301c06886490a49 0x247c46080d1892e 0x21e481a851a8a4b 0x177c0408637127a)) (q (w 0x16b47768e0a8a37 0x146c068858d0f62 0x136c259852505b6 0x742ef86ab092e) (w 0x34603680dd000a 0x406885e91251 0x34603680dd0f62 0xe7c29a8bc51771))))) (q (q (q (q (w 0x252c286894d0b96 0x3444b1890f09b6 0x403687b10b1a 0x1742036c0dd0916) (w 0x24441be81691f36 0x9c410a85fd073e 0xd84333836704a6 0x16343cd800d067a)) (q (w 0x1ec439483570e9e 0x3cec49440d18916 0x1b21abc2af042b 0x370c272436185a6) (w 0x24ac39d8ff91246 0x34428985df06c2 0x3740368357092e 0x1544295406d8002))) (q (q (w 0x181c54b40d18a6a 0x2e4c201857086af 0x12c4286824f02f6 0x400e892900da) (w 0x201429a8c80849f 0x24ac1cf83ad096a 0xd5c1de90571ef2 0x1b406e849709a2)) (q (w 0x1b6040850d049e 0x93c06e848b01a1 0x397c49540d18aea 0x10ec2728f090e76) (w 0x3de40a5806907ba 0x34425a839f129a 0x125c26683ff00da 0x177c06e848b0d56)))) (q (q (q (w 0x1b6286824f003a 0xe7c55082db20d9 0x1b400e80dd129a 0x7600e806d123e) (w 0x3ecc1ff85e71059 0x14aa036c0810a7a 0x134425a85750a6a 0x415c4a683bd073e)) (q (w 0x115406e848b092e 0x12d2068c081003a 0x12bc06885510d1a 0x125c000808108aa) (w 0x1392068c01d01ba 0x173429a824f9aca 0x3fe41c0857502f6 0x204036873b1246))) (q (q (w 0x37424586ab092e 0x1dec28680d10c0a 0xef46eb85ca86c3 0x2e4436689a50866) (w 0xd84495868f0f62 0x12c4092850d1252 0x37424584970002 0x189200ec0d1003a)) (q (w 0x1c9437c8b95047e 0x37623c846081a3 0x1b92092c1330a3d 0x2d5a099cecd1f3e) (w 0x83618d8fbd041a 0x7b429783ad0821 0x22520f6c6ab07c2 0x8fe1cc839b0a62)))))) (q (q (q (q (q (w 0xd8639e85150ec1 0x164c3d3824504c9 0x25ac00e896c8703 0x110425343e192f6) (w 0x16dc60e823b0d5e 0x17fa1ffca1f152e 0x17745494433876a 0x31b461844618e56)) (q (w 0x12ce38787bd0cc6 0x30a226dc7bb1c09 0x26ca28ac5950d7a 0x256228dc0010046) (w 0x110c48145258e5e 0x110421f8a968a57 0xf361e689288a63 0x258a29bc58f0e65))) (q (q (w 0x2c740a5457385da 0x175e1778e348b13 0x25f210ec4fb0439 0x251c14282e120d2) (w 0x179e4948f3b05b6 0x71a1c8cdb10721 0x1e6a0e3c7ab0d1e 0x216a2f4c74f0b42)) (q (w 0x1cac2cf84e91406 0x5a41bf45f78952 0x4042558c4c8c0f 0x3f5c3fb460b89ee) (w 0x18a63188d128c2f 0x10046b987fb1e39 0x18b637184990936 0x38242df843f0271)))) (q (q (q (w 0xdfc3b1836106f2 0x230c18b816f1eaa 0x251c498893f19be 0x397a09cc1e1007a) (w 0x4e449c41e18916 0x20a09cca5b03c2 0x147c2dc8b39027e 0xa5a28fc57d0a72)) (q (w 0x42b404c42978afa 0x243229cc7b110be 0x1d8c326893b04fe 0xcc49a8535090e) (w 0x73404c87b11286 0x73649c8bf1128a 0x21ca13fc7b11dfd 0x12342e4464384be))) (q (q (w 0x172627f86431142 0xfc2330c7091d45 0x17f2332c3b500e6 0x1cc6be45fd8856) (w 0x187e30f892e80e7 0x15a6201840b0ad1 0x230a333c5432119 0x10ac04b466f9eaa)) (q (w 0x21ec6fc8b550442 0x3240638704812f 0x88678d8d528193 0x1cec5b9822f0ec1) (w 0xd4e3e18352845f 0x39140f7894d0365 0x16fa0d9cf87075a 0x152c18b81d183a2))))) (q (q (q (q (w 0x8b4118861883df 0x18661d990288463 0x151c2db84190eb9 0x19ce0a184bc8ce3) (w 0xea233ac3430fb1 0x1b8c0cc43a9804e 0x1a3675c8ace8333 0xf44a38039126e)) (q (w 0x1a463fa892d1272 0x24e401e868d128d 0xa9a346c7f5125a 0xd2c1178ad9027e) (w 0x2a5c50f85b70882 0x16e43388ab301ce 0x2dcc1088931127e 0x24b439d818d0a86))) (q (q (w 0x1074339413f8fea 0xd2c1178d730c56 0x844498893f068a 0x1cec0c6854316e6) (w 0x15fc2bc87f5125a 0x50449d413f827e 0xf44a386ab175a 0x94c22888a08283)) (q (w 0xdb43e386cf0526 0x192c0a08943159e 0x4fc552867916e6 0x24d42a1868d126e) (w 0x243401e89470d22 0x4fe49c89010ef6 0x133437e866f128d 0x2b3449789390af6)))) (q (q (q (w 0x18fa0a0c901128a 0x5bc0f7422f88c6 0xef426a8f130527 0xe7c013822f07d6) (w 0x125c03684b7096a 0x1fd449689310272 0x1bf44a3813f1292 0x24e44808945099a)) (q (w 0x1ec35581fd0282 0x4e64868a57121a 0x230c3b0873d044d 0x251c498893f0e6a) (w 0x24044a284cd0dfa 0x7f40a087f5125a 0x2b3c49c81391286 0x12545ff86388273))) (q (q (w 0x16e40b48a41020e 0x13ec09f8949121a 0x24e401e89470a86 0x4e449b8039126a) (w 0x16fc21f81ee827f 0xf44a3831706c2 0x151409f8931159e 0x24dc01c89351186)) (q (w 0x187a01ec9390272 0xf649c803d159a 0x4e601e85030a71 0x24dc2c984f70131) (w 0x251409c8935003a 0x5ec01e87b11202 0x5ec01e4139807a 0x1fd4742892c827f))))))) (q (q (q (q (q (q (w 0x50639a81391292 0x57404381db025d 0x5e419885cd2076 0x244045803d0a06) (w 0x76c5f7893483b7 0x12446978075065a 0x1cd40a0816b1142 0x4e44a4803d0e76)) (q (w 0x13dc4ad41399186 0x24044a286fd0f76 0x4e44a34141807a 0x4e6497813f0282) (w 0x13dc49a801d126d 0xf448089450a06 0x4e609c890c827f 0x24d20a0c74f06e1))) (q (q (w 0x4e401e801d06a6 0x23dc0edc901128a 0x391c49b41fd807a 0x4e43e181fd03b6) (w 0x20f40bc41db807a 0x1f0c00e893509fe 0x25140ed803d0272 0x13cc28b41fd9202)) (q (w 0x4e43e181fd126e 0x4e60ed8487007a 0x1ed43b3818f203d 0x1934795418f807a) (w 0x131438a893b18ee 0x250c37e8947094a 0x24d424384630272 0x24044a28937003a)))) (q (q (q (w 0x63c4978a8d007a 0x7449a84c3084e 0x24044a2803d126e 0x172449741db890e) (w 0x4e44a1818f136e 0x2af424386fd128e 0x24dc00e893503b6 0x11fc01e8901128a)) (q (w 0x269c514418f807a 0xf43da81890132 0x6262cd803c8133 0x243463b807915cd) (w 0x4e401e8901128a 0x17240bf81cc80f3 0x624461873500f2 0x24d42d68099125e))) (q (q (w 0x251c01e8937003a 0x251409c89430dfa 0x251a03cc18f1202 0x4e44a186fd04ea) (w 0x1e44508901128a 0x1e453a892e80f3 0x165c7094099807a 0x24bc3da809902f2)) (q (w 0x7449a818f00f2 0x24044a2803d126e 0x24dc00e893509fe 0x252401e8901128a) (w 0x266246803c80f3 0xf453a8275125d 0x4e44a184871292 0xf427980991142))))) (q (q (q (q (w 0x102c0fd409980f2 0x24343328c7682f3 0x230c54580331196 0x4e44a18901128a) (w 0x2524305813f0b26 0x1e401c8935007a 0xce04c803d02f6 0x26401989e5125d)) (q (w 0x1e44a4803d0b5a 0x1cd43a140338352 0x1fd449681a9159e 0xce09c89430066) (w 0x35ca01cc17b0941 0x28943c183190882 0x1b6c24c84151656 0x16dc06c8b7b097a))) (q (q (w 0x2d3c6ad403d8a8a 0x36404d4079984e 0x4e622186128133 0x356a09fc2d70065) (w 0xca0bfc55d0aca 0x106c5d34189865e 0x16342cb8d5a831f 0xf1c20b801a8353)) (q (w 0x76e2a289bc839b 0xbbc3bf88210bad 0x7f63dd8b0c83f7 0x8be097807505cd) (w 0x37c64d83431d29 0x68c406880b0fe2 0x2e141554275804a 0x2b6412b8d52854f)))) (q (q (q (w 0xb5e4288c0484af 0xbbe2be89230991 0x5e2196c5e71379 0x11ac32e432f8b3a) (w 0x1f6443f880302e6 0x446643319042 0x2c1405d4353919e 0x6ec5b2823c86e3)) (q (w 0xf1e1a582350d0e 0x1a1c0dd8cbb0479 0x26e20ddc34b046a 0x36a211ec0230002) (w 0x1d8c2f58415883a 0x36c25a8e3f207e 0x150c0c68be50db6 0x17ac6d44417850a))) (q (q (w 0x2b045d984bd0052 0xae411990868837 0x2a213c2851472 0x8e2220c7270b3a) (w 0x143407682398ac2 0xb6616c803288a3 0xbf2235c1111455 0x121e0ff835d172a)) (q (w 0x2452250cdf50101 0x8f450744c989da 0xb1e1638032847b 0x2ea144c2891f21) (w 0x362a08dc11b0226 0x1f0c28b44d5879e 0x3ef228bc4f30916 0x7448b4539863a)))))) (q (q (q (q (q (w 0x26b47ad88ce8b93 0x274400e89be8baf 0x18e61cf8eca8c3f 0x18fe467801d1199) (w 0x19766ad801d1559 0x2292332c39707cd 0x13cc0898c1310ea 0x13fc11c41138e5e)) (q (w 0x271400e89b28473 0x2dcc33883fe8cdf 0x2ce418f830b0a3e 0x233218fc54b0e76) (w 0x13a21ffc5430a96 0xb420444e9914a 0x4b6799812c805b 0x270228dc51b1389))) (q (q (w 0x1cbc26446738d8a 0x1a362a38fc28993 0x15f414b8f0b143d 0x1a4e5c988d88d23) (w 0x13d63dc84f50be9 0x2e234cc6dd0675 0x1e8c68540b98082 0x5b60b68d768d47)) (q (w 0x2a52353c64d16b5 0x122c2c446a98dfe 0x1abe2318fc68b13 0x1ac60008ee30bcd) (w 0x30320f7c36103dd 0x13bc26046b38aee 0x95a35bc70b0946 0x1d8c66f864d0ca6)))) (q (q (q (w 0x4ac1f7425784ba 0x48212ec3ed0c4e 0x943ed4121845a 0xa842f08c6b01ee) (w 0x2d9c15c8f07053e 0xae614282af000a 0x68235ec0c902cd 0x2dd415181a18086)) (q (w 0x1b1614283451c7a 0xa1415b81a10569 0x3cc0dc8d788343 0x2ea366ce3d16ea) (w 0xe342a446cf8216 0x158c00a801b003e 0x154455d438d8aca 0x29c458389171672))) (q (q (w 0xc4449287c10492 0x2fe4287871f0e62 0x1b461728b151ffe 0x2492367c6cf15c5) (w 0x1b44019870d0e26 0x1b461728b150a1e 0x335448e832910b1 0xb7c01983110a1e)) (q (w 0x2c547ff86d117f2 0x398c460450f85ca 0xcc142899f122e 0x2c1c14c87ad05be) (w 0x244458a82e50a1e 0x25a287c2e505c6 0x25e2ee870905be 0x3372367cf210d9d))))) (q (q (q (q (w 0x1bac74146d1820e 0xa6415784f9009a 0x2ed40fb86a68dab 0x1b2c05541f78c9a) (w 0x37fc2888e8300ee 0x2e92353c50f0e12 0xb7c05582430436 0xb9438485dd00ee)) (q (w 0x247210dd09706da 0x1a9c10d424385ca 0x14b210dc1770486 0x3a0c16f84450d86) (w 0x37fc2ee87090a22 0x86c48e850f05ca 0x312a10dc75705ca 0x3f40b344459866))) (q (q (w 0x1e343c980c9072e 0x39dc36187c90f22 0xa64157887b0bf6 0x425c1b6800d0b5a) (w 0x3a0c2878dff0bba 0x1c7c28882df0e12 0x340cd829e801b 0xa1418884450f3e)) (q (w 0x1c7c28882df0066 0x17743ab90970532 0x2982006c50f1bfe 0x24740068511076a) (w 0x4262006c2e50436 0x143c6ff87090d92 0x1e4c02986bc8193 0x82c42d87910f1a)))) (q (q (q (w 0xec41ef87c91816 0x144404b8e8305be 0x1c242ee8dff0192 0xabc38f800d0486) (w 0x143c2d682e50532 0x363ab909706da 0xcf41a281c7160d 0x14e84b850f0532)) (q (w 0x143c04bc54320c1 0x3684b800d0c9a 0x2bda064c16f1575 0x520b3d0970622) (w 0x21346bf83b310c6 0x3154597810301fa 0x1cc40648167113e 0xcc84b850f05ca))) (q (q (w 0x326284870b05be 0x1f220b3c3111d75 0x143c2d6899f0192 0x59c3ab909706da) (w 0xa14172800d122e 0x425c16f80330532 0x922006c2e5124a 0xa6475c8b070a22)) (q (w 0x3459990970a1e 0x1bfc65787c8801b 0x13e402683cf0daa 0xb9414c82af0e3e) (w 0x425c1b6850f0b5a 0x132006c00d0eae 0xa6415784f90d52 0x143c76a88c0809b))))))))) (q (q (q (q (q (q (q (q (w 0x14c16f80330622 0x361729097001a 0x5bc1fc405397f2 0xb9428788c10193) (w 0x267c3d18b07068a 0xb7c0198299212e 0x3600682e51252 0x3422381070099)) (q (w 0x58a006c05305ca 0x362a026c08f06d6 0x11cc65c40539f12 0xbdc049416788fe) (w 0xfb2049c47f08e6 0x3f320e3c3d31866 0x3c34494420b802a 0x12c02b825c8437))) (q (q (w 0x15e10d89108097 0x2a405182190111 0x7c00d88328113 0x90e42d84e08433) (w 0x9261ea885b10ad 0x25b2121c54f0485 0x2d4212ec96b0002 0x82a14cc69b0b46)) (q (w 0x13e448c42f78036 0x3fac115842286d7 0x3d3a1eac6050372 0x2f41cb44238b3e) (w 0x13e62608e190a66 0x222459c81450541 0xbca287c317050a 0xca179cc8d073e)))) (q (q (q (w 0x1ee40a842db85b6 0x12ac08884e28a9f 0x1a9e7ad88d08bf7 0x246a354cf5b118d) (w 0xcfc33a46bd8e6e 0x40a400780a08ceb 0x346e682bb05be 0x2861fe83b10a22)) (q (w 0x2840668b831591 0x245c47282d5121e 0x190c49240a1899a 0x1446246848b113e) (w 0x173c23f858b1009 0x1b0e23684f30baa 0x13120bcc72702f1 0x1d2c2af87110076))) (q (q (w 0x1b2e1fd8ade8077 0x14dc0ee8fdd1009 0x130236ac36d0306 0x10941ee46e1876e) (w 0x1096655892887bb 0x168c3bc845916a1 0xedc74c46eb8e4e 0x1824260807f0b3a)) (q (w 0xfec3658a3b04ca 0x246439384a30dd6 0x1ea43a480230e22 0xede171892711ca) (w 0x30f421483d10495 0xeac2518d490982 0x1b2e19e8a388497 0x212a375cb411255))))) (q (q (q (q (w 0x39343ea8f610cb2 0x1b6c39e80cf01aa 0x38fc3b08b2b0ec6 0x16da37ec285063a) (w 0xcc37e84650af6 0x248448989251eae 0x1c161db89290a96 0x1bf43b086db1431)) (q (w 0x33ea389c54b063a 0x66c0d7891d08aa 0xcc19382ad090e 0x131c098839f0e26) (w 0x247c37a86f71a92 0x1ecc3a38e310f36 0x239449089130e0a 0x249c1db89290b5a))) (q (q (w 0x35220d7c0cd05c6 0x3340d786fb0e9e 0x6be1db835d0b5a 0x24a40d7809b05b1) (w 0x1ecc38241af876e 0x6bc37386e90f36 0x10f42d541af86ba 0xc9e18e86fd0ec2)) (q (w 0x6bc2ba85b7159e 0x24a42a586eb1232 0xdb44908913076e 0x3d6c56741af9256) (w 0xdb400083b79252 0x10947ad86ee887b 0x6bc48b843d1232 0x111c1db41af9256)))) (q (q (q (w 0xede27d84b106da 0xede1db8507122d 0x244c2db83270ddd 0x6ba212c54b1242) (w 0x243a0d7c8c1076e 0x6be0d783b785a2 0x24ac0d783c11235 0x246c2cd892a8783)) (q (w 0x13fc2e9443d835e 0x245c49587b5087a 0x246c1e08919003a 0xf061718927035e) (w 0x10a421781411009 0x24641e087b50b86 0x249c0d7891b003a 0x2464361892b05c6))) (q (q (w 0x1ed41718927003a 0x50649581af1236 0x50448b81af14c9 0x3a8415f8a74885f) (w 0x6bc48d87b506ba 0x50448b842f0782 0x246c1b681831256 0x13fc36a4141835e)) (q (w 0x1f0c48c801d122e 0x6be28b82e3124e 0x374c26b83bd1b15 0x244720435d81e6) (w 0x5a4283835d02ca 0xd745f385b886bb 0x245c1e68a1f067a 0x24643bd8beb08ea)))))) (q (q (q (q (q (w 0x249c0d7891b0282 0x1b4127435d85c6 0x93e2a1873b1ff2 0xf0600084971252) (w 0x246c355891906ba 0x5041718927035e 0x362c6f2435d8876 0x13ec1e48e3b09c2)) (q (w 0x16941aec47506ba 0x227c0b688c0885f 0xf3428383ef00ee 0xf041718927122e) (w 0x15d422b842f1232 0x6bc48d86ab06ba 0x10ec0a082e3124e 0x13ec368416d88ea))) (q (q (w 0x20448c835d8792 0x5b60b682e3124e 0x388a1e0c3c90da1 0x1a442ec851f093a) (w 0x19c432d84a715b2 0xa5c770873b16e6 0xcc2217cb391f1e 0xa5c7c7842f1c4e)) (q (w 0x2dcc1088fc70b72 0xc7c04143319672 0x2fac1e68be70662 0x245c28383c11232) (w 0xdb4490891302da 0x6bc48d86ab0ef6 0x10ec0a082e3124e 0x230401e8ace8107)))) (q (q (q (w 0x248448982d1121e 0x6bc48d814106da 0x1f4c06b83a282db 0x126c0cc87f3103a) (w 0x35c7118ace81af 0x419448788c1037a 0x2484489860d05a2 0x15e434284cd06da)) (q (w 0x1df43c081af1236 0x2b3a06bc14102da 0x6661db836d16ce 0x5040b6878101ae) (w 0x16dc231819481af 0x23042a281990f02 0x188c70886ff0372 0x35c48f83cf0e56))) (q (q (w 0x5040d7891b0cf2 0x12545bd8ace81af 0x5b6083836d1dee 0x12cc6b983a11239) (w 0x66c10482ff121e 0xb447e88785073e 0x126425e8ba10542 0x36449486e30db6)) (q (w 0x247c16c8e2716f6 0x504490891302da 0x6bc48d854501ae 0x14ac12740d79182) (w 0x2045e084971252 0x12c406b8919088e 0x249c0d7891b0d56 0x2b6206bc14105c6))))) (q (q (q (q (w 0x2fac14b86711f1e 0x1dec49089131232 0x1cec3ae87610422 0x35cc0ec416d8282) (w 0xc2c4604199943e 0x11542ec845b183a 0x6642ba8d39123e 0x354c40e85df107e)) (q (w 0x249c35589211226 0x1334108814105c6 0x3b5a0ecc0d7122e 0x15d448e8ccf187a) (w 0x13b40ec86710cb2 0x1d8406b891702da 0x1cec0d7891b0eba 0x1ebc68a416d8282))) (q (q (w 0x3e3c11d881710aa 0x2c2454b85b90b6e 0x84435589210af2 0x6bc48d875d0ec2) (w 0x16da0ecc1410e76 0x7640b685310afe 0x2f9c0a081af1236 0x13e20b6c1af1236)) (q (w 0x20143a5859f199e 0x128c2768ebd195a 0xf341fd87111232 0x76648b88e51252) (w 0x249c04180d702da 0xd9448f408385c6 0x244c08382d918a2 0xb8c4938083124a)))) (q (q (q (w 0x24645f5842482db 0x152c0a0877b02da 0x5b61b68a911182 0x247432685391181) (w 0x3dd46418bc30066 0x24940a088e5057e 0x246c61e84ff0106 0x1ff45c9424f82da)) (q (w 0x50439d8033063a 0x23040b6891b09fe 0x246c0c3824f1eae 0x33404d424f82da) (w 0x40c460812f159e 0xdb40c3824f00d2 0x243c0b6891b09fe 0x12c40ec816d85a2))) (q (q (w 0x1f20ecc2e3124e 0x5b41e6891909da 0x30f425882e3124e 0x24644948cad03b2) (w 0xb8c493816d079a 0x44427041d98962 0x93e27683c08223 0xb8c49383cd1232)) (q (w 0x24a40ec83fb0962 0x13ec121416d82da 0x19422e872b079e 0x249c6f48df51822) (w 0x5043bd808305c6 0x13a4255884c83b3 0x362a08dc8e50236 0x2fc08dc11b09f6))))))) (q (q (q (q (q (q (w 0x114c201840b03b2 0x30442ee806508ba 0x37a46fa83cf0e56 0x249c0a080830ef6) (w 0x114c08d41d985c6 0x2fc201840b08ba 0x20c3bd87eb0c46 0x2fe1e7872f0282)) (q (w 0x2fe05f86ff02a5 0x3b541be823114a1 0x150c7f884e48237 0x46e3c0811a82a7) (w 0x8c648f800d124d 0x142c27f85c9124d 0x12c45338e748487 0xa5e48d817b057e))) (q (q (w 0x33461e80b91239 0x17402b80330366 0x1241a384510472 0x201450f81dd1222) (w 0x15d42cd858f1256 0x299c4908913052e 0x5ec08489290962 0x177475a405d9236)) (q (w 0x192c326891d0e2a 0x6ce02b8c188173 0xa5e3ab81dd9182 0x7f2185c75700ad) (w 0x164c0318805090a 0xc7e2d38d6883fb 0xcc6171861d1221 0x24a448b82df099d)))) (q (q (q (w 0x101c2d6824a85bf 0x92e16f84ef0e16 0xe8e188854b17c9 0x1f5416a8649121d) (w 0x248448985b91eda 0x33c06a800d123e 0x3a2424a88c10a96 0x14243858413019a)) (q (w 0x101c1d188c0880f 0x187448c82e31222 0xb8c488892917e2 0x2f92125c2df0496) (w 0xf0440242df8622 0x337217dc4fd05f6 0x23940048805114a 0xbee12582fa8747))) (q (q (w 0xf0673585e91009 0x24aa203c5a51009 0x95c492440b913a 0x1eac80583c084af) (w 0x102c17189110e3a 0xf064608919124a 0x418432680a11239 0x246417189111eb6)) (q (w 0xcc417180570782 0xbec460824b1bc6 0x31b2050cbf11252 0x1f045c6424b8dd2) (w 0x339435f43318e46 0x8c4da43c18d06 0xc54165440b940a 0x28943088b5c8597))))) (q (q (q (q (w 0x80c82c44259e9a 0xc34430837f0676 0x3b607680328677 0x3c2156c2ad0065) (w 0x3a401940f18536 0x10be386803281d3 0xca21ec7190065 0xa3c01944518e2e)) (q (w 0x6ae0d58032851f 0xb9a0d8c1b10065 0xa6c0db42e78536 0xcde14d8336836f) (w 0xca063c29b018d 0xbe4019445797c2 0x117614d8f6685f3 0xca242c29b2029))) (q (q (w 0xa6c43744878d2e 0xc614d8030893b 0xca0c9c29b0325 0xa6c0e240339cba) (w 0x73e14d81ce838b 0x8ba087c29b021d 0x1224055422f8536 0x26ec00689b28157)) (q (w 0x12261428ba28537 0x371a0d7c387035d 0x10ca1c3c17f0f7e 0x2a1c1c344338bba) (w 0x16642e843878b5a 0x143403c44b388e6 0x6043df83870966 0x1e4142810e80f3)))) (q (q (q (w 0x1124294410f92a6 0x60639d8785143e 0x43e48c810f027d 0x4fe06d90670549) (w 0x26b4152cf5b0c7d 0x43c1638079065a 0xb1e1708918821f 0xe1e3128bfb07ad)) (q (w 0x16da1ebc54b0df9 0x19041eb857b064e 0xabc002854b0ec2 0x44e24005863a) (w 0x190c45c429b8536 0xf5e2398838864f 0x5e2259c4f31ac1 0x174c70683d70a5e))) (q (q (w 0x1c5437041798b26 0x3ed2267c4eb0946 0x1bfc69a44d78b4e 0x13be1e7872b09be) (w 0x1e84724833902c5 0x1c0415682231ab2 0x14b412586010de6 0x11440d88433007e)) (q (w 0x13b4658403f876a 0x1aac10c41638946 0x364c6fd41b18822 0x4c1cc422387a2) (w 0x1012125cf7501ca 0x88c7ba80e50026 0xeac25183b90dce 0x88e11c84f308fe)))))) (q (q (q (q (q (w 0x13cc5158c430035 0x47c60442ad87a2 0x73412583971bf6 0x3dd411184a309e6) (w 0xab208fc01301ca 0x1b9c26083970216 0x3dd40728013023e 0x42e11184a309e6)) (q (w 0xecc08fc013072d 0x131437381cd0986 0x13cc11184a30216 0x2c0608532839b) (w 0x10d40e6801f0b16 0x42c26286e70dd2 0x30625184f30446 0x42e3e1827906cd))) (q (q (w 0x15842ad846b003d 0x13c01641cd8182 0x25e2016c4bf07d2 0xecc1b8404f9d8a) (w 0x1644122802d098e 0x4c10c83d7114a 0x15842ad84a309e6 0x1022111c1cd0182)) (q (w 0x914251802d148e 0x42c477402d8792 0x242455288e5068a 0x15842b181f10cee) (w 0x122c2c88b05005a 0x3b2427980c1039a 0xb4475890b0446 0x73406084f3160a)))) (q (q (q (w 0x16440b182230916 0x42e25184350e5e 0x37402880130059 0x734060810b0cf2) (w 0x13cc2c88a2b0916 0x1992016c2230792 0x6c3ac80150732 0x734111848b005a)) (q (w 0x13cc060855b0ac2 0x15742b288a4805b 0x3ef41b0876a80a3 0x30e44a840c19672) (w 0x42e67d89b081bb 0x28c20b1c42f1d45 0x311462683bd1d1e 0x7363d884f30b26))) (q (q (w 0xf8c5fd8b870481 0x1d3c3a884e309d2 0x1c9c3ce87971462 0x88e12487ea83e3) (w 0x1c9c3a7859d0f2d 0x1a8416883348483 0x273a122c4cd0046 0x9264de89df0ae6)) (q (w 0xb444b582ed0669 0x254401689528497 0x2552125c24b055b 0x23ec4e089af0992) (w 0xf34124c2490496 0x9144b1897d059e 0xb3c49442458492 0x92e00085e68493))))) (q (q (q (q (w 0x9264be824912c5 0x11b461381510431 0xe2c13c815189e6 0x23ac175859518be) (w 0x40bc03c82d10f7e 0x914124824b076e 0x186c03981d480f3 0x59c10583cf0e06)) (q (w 0x2c27084e30736 0x13cc5828a2b1eb2 0x25bc2ca872f0232 0x1e4477894b04ba) (w 0xd2c12284b10492 0x1ce19e822b068e 0x1e65d98c990835 0x23bc4528c871971))) (q (q (w 0x12f420e862c82cf 0x1c1c30141d5896e 0x8ae59989cc8417 0x2d5c122c6751e81) (w 0x3852124c0db0342 0x150c16f831101ea 0x8dc11d8b6681eb 0x1cfc326818a8477)) (q (w 0xb3e3b08e3f0ec6 0xb46066809b119d 0xbae201847b0111 0x7ba163c2c712d9) (w 0x15c46085b90af6 0x9ca0f7c9191236 0x9ce1fe80e30576 0xfb4215844f05ed)))) (q (q (q (w 0x141c1d887150bf2 0x38c15d84a50dfe 0x57a139c27307fa 0x86429085270252) (w 0x534227805900aa 0x141c40c83fd0176 0x9cc13484290e2a 0xff405d806907da)) (q (w 0x9cc38a85071032 0x2ec03483f10762 0x1c5440c83b107fa 0xe6202cc2730a0e) (w 0x57e1f883e700d2 0x2cfc0a6812907b9 0x10a400d85270a42 0x1c5440c815f08ea))) (q (q (w 0x9cc13480e307fa 0x141c03483ed07a2 0x1212034c3b100b2 0xe741f6856f00f6) (w 0x122c0348399081e 0x206402c815f0852 0x141c139845704d2 0xec438a80e307fa)) (q (w 0x1a62b1867280b3 0x38e2d486f31abd 0x13420a6c67911e5 0x15ec33e83bf1802) (w 0x244c0f7892882bf 0x246c48888c102de 0x16b4494854b03df 0x9ce0b6891084d3)))))))) (q (q (q (q (q (q (w 0x22215dc24b0799 0x6140758061011a 0x11ec20188e5057a 0x196c32c902480c3) (w 0xddc48e873d09a6 0x22a43b08bb70ec6 0x243c1c4891100ae 0x24842cc81050ba6)) (q (w 0x10ec01185ad1226 0x11ec01689190576 0x14d412980f3030a 0x2f3c01a80610986) (w 0x4bc17580a30152 0xd60c2806108f6 0x24ac39e8e5f04ad 0x15c59c83770ec2))) (q (q (w 0x14d419e83831222 0x16640f2832b0ba6 0x248401a806b1ba6 0xaec21d80231226) (w 0x61423d802d1232 0x1ec467f40358122 0x154c29f8d1e80c3 0xcf4030892b1672)) (q (w 0x21cc1bc892504b6 0x244402b864302d6 0x230421d89131242 0x246415d802302da) (w 0xd601a889f005a 0x17601a85ad00b9 0x166c53e82551181 0x24940b68911057e)))) (q (q (q (w 0x246415d803500ba 0x3f8c48f4061805a 0x3ef42e580b90aea 0x1cc4030892b0f8a) (w 0x249418582bf0046 0xaec0b6803500ba 0x230201ac02d1232 0x5b448880350a22)) (q (w 0x13fc01689190576 0xdb413488c0806b 0x246c01184cd04e6 0x2d0448c405d806a) (w 0x101a030c92b00ba 0x389c460406b8b3e 0x18601a891b00c2 0x1d5c02b8b390dd5))) (q (q (w 0x18421e84f111c6 0x246425180351236 0xd603082d900ba 0x16fc149843f1ea9) (w 0x1862a587610e7a 0xd4494824f07f5 0x30f2044c05d1232 0x224656806b199e)) (q (w 0xd449484ed1966 0xd602e89190946 0x247c16a8fc1121d 0x249c1718911001a) (w 0x1f0477f405d806a 0x39c4035c035124e 0xb8c02b805d124a 0x1763ab8035124e))))) (q (q (q (q (w 0x249c280870b0e6d 0x172a02ec05d006a 0x153c035808987ae 0x1745fc87b90ac6) (w 0x17601a89270a02 0x17448d8a810141 0x249c2828035124e 0xb54493406b806a)) (q (w 0xfe45f8408d806a 0x5bc035808d0092 0x17448d82e31222 0x1764608035124e) (w 0xb8c488800d1ef5 0xd4493805d0aea 0x2fc4493406b921e 0x159c7f440a3806a))) (q (q (w 0x12743a240a980ba 0x2a4105860908ba 0x1ac49587a30146 0x249c35582e3001a) (w 0x3a1a035c08d006a 0x32448d81090252 0x1c8c02488c117e2 0x14141fa8d9d0dea)) (q (w 0x2444385806b124a 0x1ae01a892705c6 0x15d44958049143d 0x249c171891100ba) (w 0x166c0358929006a 0x1ac050891b00ba 0x172046c035124e 0x249c050891b0b36)))) (q (q (q (w 0x2492051c06b006a 0x28c4958fe30662 0x15d4006891f011a 0x28448d892900ba) (w 0xd601a892700d6 0x243a02ecc9b10f9 0xf12035c2d51566 0x1ae479784691082)) (q (w 0x622046c6330cf6 0x23432587771a02 0x1b6c023849f1236 0x276460282d70e72) (w 0x248417189270c66 0x246401a89171226 0x3d24053828e811b 0x1241a28047086e))) (q (q (w 0x6e411986dd067a 0x3464602878905ae 0x1dec490863313b2 0xc0456240478cf6) (w 0x1c843dc8eea8147 0xb540248ae8814f 0x2344888047124e 0x92c49489190e1e)) (q (w 0x1dec01a89171fc6 0x2a63db8470811b 0x2494054806b1251 0x3d64049406b811a) (w 0x5ec2ca8a990b9a 0x124397810d10ea 0x7448c84f7143e 0x1dec01a891711ca)))))) (q (q (q (q (w 0x37843c34093924e 0x24c48d818d0a86 0x24e01a89170e76 0x245c05ccdc11181) (w 0x1bec54c40c9806a 0x246c3dd8dd50be2 0x246438786630192 0x1ac049824b1252)) (q (w 0x2344928035122e 0x198417d891a80d7 0x41606b89108127 0x245c046892500d6) (w 0x41c1d1406b806a 0x324488408d89f6 0x992064c06b0282 0x1c3c3d387270b26))) (q (q (w 0x42601a88e5088e 0x4a62c984f31f89 0x20120b6c5931c8d 0x4a40b6832f0776) (w 0x29f2094c7270c0a 0x2304321889f0b26 0x1ec449289291222 0x32448d81090252)) (q (w 0x426035892b0282 0x4a638e87ad1dd5 0x42448c801d124e 0x1ac49580c91236) (w 0x2d5a035c035122e 0x3a7c69140c98406 0x2fc032845f1b0e 0x111c3958c11079e)))) (q (q (w 0xd448b80d70bba 0x3042084c1410ef6 0x42449481411356 0x2dcc356878282db) (w 0x72400e891b0a86 0x24a439d816d1232 0x35c0a089250212 0xd448b800d124e)) (q (w 0x199c0228b348213 0x7448d826901ea 0x2464223824b092e 0xd448b800d124e) (w 0x459222 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(2,4612122915423690072093),(4,1108005919353659542),(5,9076798003793396162710),(6,2040039),(8,1040455223477985427),(9,163),(10,119860593524869),(12,9445746394417000456352),(13,119860593524871),(14,123703179010133),(15,119860593524883),(16,80273342496796),(17,139102516093015),(21,9335151509363248554045),(22,15101255893),(24,9372085527150213128245),(25,1121513419298078772),(26,1745064),(28,1013428677843779720),(29,5131999341297973902823682334802054),(30,2576128492272010140842450311618589),(31,2843688057319995851567099440524334494183890996),(34,8523427204029111140446),(35,532364996463155325038418968641),(36,1144014372185055295),(37,8523377665533124206727),(38,9408839372927153684625),(39,16107044928),(40,9335065932723656384674),(41,1013429777422925957),(43,138551351377981),(44,1876181),(46,16617114680374698624529917032893136902),(48,37782510828580774923730973),(49,1148557009375387855),(50,9372026984762030350542),(52,9335047914476721348704),(53,1031445272222031966),(54,4612231015561058508885),(57,4686031507602916499503),(60,309518863138878024112683712532),(62,118761685901447),(63,77078356160951919358484642),(64,66527433515093),(65,16174817448),(68,77380107905923624480751832),(70,135254360293544),(73,9298280541963350106280),(74,1008859097451700277),(75,4612172460519162650677),(76,562996686356914205),(77,562980193548083220),(79,67),(80,138555176583265),(81,35738087759892),(83,1139547610292166871),(84,9335174030110769250472),(85,72845344589573133771571336),(88,8855473088856117289024),(89,2150170652589545835751205056823317),(90,8486529200182671515712),(92,756658070021120065),(93,131951194325124),(95,1040449724376080552),(96,21104029996758301994582019126065594396),(97,8523395679932775022742),(98,76473634987712128990503090),(99,100067571884085),(100,270246217769164845),(104,77078282337941328869294242),(107,132504104534101),(110,14227767350),(112,132505782591621),(113,1148548762098589886),(115,69825297080375),(116,10000310324),(118,14295408692),(119,609133602681357481412095959123),(120,954845044417790005),(122,8449171789044414685237),(124,14647106643980540108804),(127,508960089374457885),(130,132502426132544),(132,1040457420957352030),(133,68916593605952107541200932),(135,8301998720050741059670),(136,999917878962077843),(137,8302003219251651166355),(138,3099179117818564100100),(139,8523395679932774629508),(141,4504923411990770345786010889291210364274606109),(143,108311694327940),(144,144296673280162957671179105701973771821095),(146,698236568946338024480699547666),(147,18777455061154226417482989511427604516),(148,140204444524769),(149,1076480171736342663),(150,168797668231356120405593561662920270807068),(152,9002997515050206584980),(153,2474706541639984282934696663859250),(155,9187478468785342161058),(156,4058752127208774164559),(158,119859586490514),(159,46733271146501),(160,12953387134),(163,418865005472260125),(164,1080990362527146012),(165,1085491219751534728),(166,1085497266527920177),(167,8855464081656862548032),(168,77380587588825184741286048),(169,170161456479589615155791724033818619428942),(170,7674638251220450508936),(172,74960116002972966844801046),(175,4169432591650964299855),(177,1121528813467656244),(179,596752993362684115716882366528),(186,1148541614467727558),(188,9445881507353825304736),(190,572024229798092847),(191,9335065932723589333078),(192,2576175536713659888931101622157374),(193,123706333732928),(197,32040223829836485148057604),(199,68727664648261),(200,218259904036963),(201,614083246332722370075753087029),(202,1040449725517136039),(203,1148557009375502524),(204,21104029996757697347177748377106882604),(206,468430992672546863),(208,3173222820734921252885),(209,1315106069726666756),(210,508963938873499696),(212,9408852910117939150934),(213,125905424130100),(215,16175079617),(216,1013429777355882700),(217,76169410942120507250221085),(218,1416251146015577968656245512340924378250756128),(219,1026915284114505781),(221,572013781216280623),(223,38387859393796452441923629),(224,14647097636781151133702),(225,32039153918684608174850087),(226,9298276022413487939634),(227,9076838540038333038727),(228,963886879765110888),(230,631422266118178911165864534114),(231,864759856120029237),(232,2535541388632694783153534759567392),(233,1148550411634614491),(234,172881555277442533867509609379641036210196),(235,1035927981531652230),(236,118210453373033),(237,9298113844446847803421),(238,9298023796645569732693),(240,140203907621080),(244,18611342099260499994968268333807779889),(245,1139543211977121997),(246,1085494519159070935),(247,9298167937126775455836),(248,5192928280801425454348516537417878),(249,1139547059529613432),(250,50583239294995),(251,534854477731978015660810477628),(252,954868682508107837),(253,37481238784529428497416236),(254,631425893485978638799280464040),(255,102266259734690),(256,122105677222655503660146720),(262,572025875844210733),(263,9445881516149313994914),(265,819723857362862133),(266,16912449590),(267,9445818447611515347106),(268,131956026753228),(269,138549739921469),(270,14429618321),(272,1393962651314624350425287640175718814383095873),(273,345767763420913975080864690698404071129256),(275,2292174757820739149429402396712989),(277,14362280022),(279,5030572429837740226421119087943733),(280,11275272294),(282,30239925592079),(284,123709353992340),(285,61026586763311),(286,1080932088410931287),(287,65289927088805083517845558),(288,1153061708313092311),(289,123709622124631),(290,262473513872351470606270898180),(291,1153060607929041064),(292,17614299398061879312117032226465873941),(293,8322211925),(294,680113367083835445),(296,1108007568621101266),(300,1148557009375371469),(302,1139528367697559616),(305,436895897461628957),(306,633902378470275654318923940002),(307,50583239565331),(309,1108004270019067999),(310,414377898989232148),(314,17614299400537457159210365072445767701),(315,9408974517204422500559),(318,117111948607633),(319,9408924968812025708757),(320,549710667369788644338594611334),(321,756683909819277361),(323,1099004218328096973),(324,549493036447866899),(328,125909182636167),(330,563017027993190445),(331,864783495955718229),(332,77380661434359820211380431),(333,9335088446873300566118),(338,68009973514618287365464117),(339,232759024621528839717965176836),(340,38388006918186353922916405),(341,28412966872730374338822148),(342,1013409977488539702),(344,9150598491986426708088),(345,212945636320753039272520499204),(348,262473816915472123455556984870),(352,631425893670518139329705582754),(353,9408924972110560551080),(354,1013430327178862800),(355,14362001472),(356,1085486271211012232),(357,1153060607929065556),(358,1085486271747956872),(359,20771479608895618989079653222183116804),(360,7895877568617414844469),(364,1581108),(365,1384500),(366,314474553374970577862586286109),(367,563000535318700052),(371,1116998272919339061),(375,2576175536713881281387383289954380),(376,1148557008301678808),(377,69215615241797654121193492),(380,118211795779636),(394,17181712591),(399,77380661402831872966623394),(400,139103590695117),(401,307041168638452088749129302044),(402,139104395993301),(403,74958714041416168885461021),(404,1157563659410210881),(406,16913170556),(409,32040223829836485148057621),(411,138551351550005),(413,562985691106353184),(423,76167344708617620161298516),(424,38085074311363111413989420),(425,139102583947292),(426,864791188107345973),(427,38388006931717495716503634),(428,9445872513900143747292),(429,77380587498748243787415740),(430,1761487),(431,1148557008301646014),(432,68725852823612),(433,3837386691972967055367),(434,2535600816101920712779843645120541),(436,436899197472735261),(437,136903761657942),(441,1148552611329007782),(442,819701865049923605),(445,4990022473165680848059291466006631),(448,5172640920948294292569191284785314),(450,1139543212245663908),(451,5192905997880718358037614736834726),(454,76472860120873842840051777),(455,3689691126247949647876),(456,144296839149656702550584573363150118862852),(458,213861857525859),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(466,15101190279),(467,1459212463857246212),(468,1459221259950268437),(475,12953387062),(476,1099002018432434381),(480,4686022496006152257583),(481,69826370822199),(482,1468220762757849094),(483,4685941425712012869679),(490,42207978933214619937091176740145127430),(491,131956496613585),(492,123709823836305),(493,1108004270018969747),(496,9150598488138068787264),(511,116556621946973),(512,15053020595190753755202),(514,923326993851793540),(516,932334193106534532),(517,558512881428783188),(518,631425893449098665299034153170),(519,986377388634980484),(522,4132561619850535206916),(523,37783064370525569775231029),(529,8265145765950108827744),(530,38387195238944507204976679),(531,17614360195764928077464281604348329988),(536,2150187977402165231818591191613446),(540,77380587638373577205080233),(544,1148538315999994006),(546,9076838540038333137031),(547,139102583947432),(549,623994323798500117755466940549),(550,38387453479846891496267846),(552,16443547700),(554,1035953269896061033),(557,98531513050719486512644174),(558,105565801275445),(560,127008962699430),(571,37480722248663321169739820),(579,77078356138427325426712628),(580,382838957366747165),(590,864796144500572213),(591,139103322169537),(592,8855473075661977608277),(595,33854018585804027250196524),(598,9408979024647776305248),(599,9298194966416557285481),(601,1040455223410819208),(604,116004181540884),(613,633901773527669425848832401556),(615,69219305198682468769243342),(618,1040450275608494213),(619,140202229817542),(621,9335137998564702724284),(622,563012082606710829),(624,999917878962077846),(626,309515236361441714717917298764),(627,140202229817479),(628,609133602755144512689226924182),(631,9408879931166081867983),(634,1139547610023682263),(647,4686035980413466746909),(650,9445746394417134674080),(652,1080990369707925609),(653,1139537163924217958),(657,4021840605965778468868),(658,1112515566226948150),(663,127008694296791),(664,69827377635407),(667,9445746396066469290144),(668,572025879400980509),(676,9335034403677772824780),(682,2150173130585465956269840052797468),(683,626466879072902621076550877348),(684,119860794556561),(692,1135030266232471759),(694,138553499295956),(707,77078356138427317708398624),(708,77380144799408471955210376),(730,1000289707807993883234538881053),(747,963886876879142965),(749,1121517267924459668),(752,454899300049502253),(753,4501496501875354517541),(756,1153061708849963198),(758,1248986026960004440160805156375748569702187052),(759,1148557009174143191),(761,1153060608063275196),(762,9445872500154771898583),(763,8523413695980551848104),(765,1108007568621101203),(766,1031439227391869092),(771,88515048603696),(772,9445881522747256512685),(773,140202833797267),(775,1148544913740849359),(779,172881721430971722681350956225606350913580),(780,69521204585168447445450885),(782,92365486825505),(783,9371959417022582866041),(784,1013430876867526816),(787,130857387475110),(788,544994935452770372),(789,563003285440143392),(790,21103644581454906052675932435790618668),(796,129757740572709),(799,1013427578130604060),(802,5132063721736688662495436910100668),(803,136349576364152),(807,21104029996757999467943174895263260718),(808,4686017992406457950253),(814,68010121097625910757654649),(815,13429788193594314104876),(819,563003285574426692),(822,1153054009516753069),(823,8486515701484524347494),(824,563017030140936269),(825,1139533865389334624),(826,14352044306644888641580),(831,4169432591651031146543),(836,18777495598732707710884520402922766365),(837,1010196854899879905402200621122),(838,2576175538225075449395465035399212),(841,557139516642253234128492429366),(844,563009331411722291),(846,38387453493360987906490416),(847,136898996650116),(848,1139528367697477686),(849,1148557009912258743),(850,633902378470275652120437309614),(851,1008875042450874421),(852,864759853636649013),(855,941322147619110999),(856,53332153114644),(857,53332421566486),(859,1121517267924459716),(861,7896071221203576725568),(862,9187577545774966227040),(866,38386567995586860485615652),(867,73752924623129591595573268),(869,105007051874326),(870,571995401465826033167269027893),(871,72544072572557683257000068),(873,15503482966),(929,4686036006802416959543),(946,15101255878),(950,54168272163194087940543309825207550029),(952,9408979020804250853538),(954,1153060608667254972),(965,38387453524891684802445374),(999,1751936540138848260),(1000,436900846605959197),(1001,1769950938648330244),(1002,1787965337157812228),(1003,1121526064957112516),(1004,1751958533056086060),(1005,1823994134176776196),(1006,3318039),(1007,7969723103255637049476),(1011,468430991934283783),(1013,76775866424604137023455430),(1020,139104663568468),(1023,3318043),(1026,119860593524904),(1029,3252517),(1034,623995533130296754883379380420),(1035,1769972931565568044),(1036,1098997070630109317),(1037,1783483730447679532),(1039,1819512527466643500),(1040,1842030525603495980),(1042,117107787350148),(1043,382843356084346909),(1044,1148554259388268664),(1048,3837386693622905561120),(1051,3252549),(1053,3318085),(1057,3318087),(1059,122105418783589787157012497),(1060,14942340130748496445506),(1062,92368775725188),(1063,8191286718314249896081),(1065,9224371956933029675155),(1070,8523409190731657134287),(1071,77380144799408472895103136),(1077,1499188),(1078,562985691240636452),(1081,562985690770677777),(1082,9076811514592278274198),(1083,1026900988382969956),(1086,2028404388097684947838993942331398),(1089,139104932995287),(1090,954843394345042004),(1091,864771401797632064),(1092,4686035980413466574877),(1093,9408924972110761820336),(1094,1134987379439861884),(1095,1143994578694602878),(1097,963850593599782998),(1099,1035908187637710950),(1100,1008886589873487968),(1106,981902929958592674),(1107,1148557009375502556),(1115,122406174444905658178387972),(1117,32040297805993102333558828),(1132,981897982156128310),(1139,9445818456959310536864),(1142,508960089911697440),(1169,572025877991931983),(1177,138542827675701),(1191,9150125528253511147552),(1198,8264789916149140955165),(1211,9335169515514951745656),(1217,1117012568181407864),(1218,1148557009039925461),(1221,292763116058705949),(1222,122060220833975),(1224,4685981958661636407358),(1226,554003234286264358),(1227,572024230469156911),(1229,1148541615004549255),(1233,1116972980930379896),(1236,1416251146015577968656245512340924377781076034),(1268,1153054011127603376),(1279,15033172032),(1283,68726725025851),(1292,463924093772251215),(1293,8855473083358559150134),(1294,1143983578947231797),(1295,69827377741886),(1299,1143983580289343509),(1301,123709488226454),(1302,130857387319462),(1306,8194355953691415560143200380420102),(1308,34088551882774),(1310,4685981960860726730799),(1311,9408839395470833500310),(1312,140202229817554),(1313,116558367064148),(1317,983104),(1321,495453140528439366),(1326,999917878962176183),(1329,79171347292193),(1333,122060220809399),(1334,539061437393782748522743209248337298997254),(1339,9408965510005369061569),(1341,1139536614974398628),(1342,123709958094993),(1343,14563410004),(1346,4464621033075656753200),(1347,14563410006),(1351,12885426230),(1352,524342),(1356,135255031472338),(1358,968383332164452484),(1361,1108018014988288207),(1362,69827377872958),(1368,572024229194113079),(1370,9408979022453115945148),(1371,8486529217774857560160),(1376,30240126828564),(1377,1153054010859290784),(1383,524340),(1387,4686017992406457778224),(1388,262470492037476332793191841836),(1389,9408979020804116955332),(1394,572024230267854903),(1396,572019281996005438),(1398,6715051738727738425397),(1400,442396),(1401,118761014739080),(1402,876598),(1404,14563606614),(1405,144296838723723621971026709771024144056324),(1408,77380661308244735987212496),(1410,15101255815),(1412,69825498669118),(1413,9335052421375286984858),(1416,1148557008301629628),(1417,1153061707440652496),(1419,572025879736934462),(1420,1148554810352132309),(1421,9002984003701568995476),(1423,8523287566048020906046),(1424,292763115857379348),(1426,10134519894),(1427,563017030140600349),(1428,563012082607030332),(1429,32989040254996),(1431,118757323341969),(1435,1008875042450939989),(1436,69827377725500),(1437,571992890495352870),(1438,572025878327337013),(1440,17114521813),(1443,77078356138428423997939765),(1444,2271904730338006202848682145497134),(1446,4058752127208773836847),(1447,9445872500154771898528),(1448,9445881522749001547998),(1451,32989040255012),(1456,309519165997544756919495245870),(1459,34088551882790),(1460,3984965149814021595204),(1464,8522967772538641825847),(1465,69827377856604),(1466,571992890495377446),(1468,140754468741288),(1469,436895898602479645),(1471,9445881521099734106327),(1472,4686035998007666155573),(1473,562985691240636436),(1475,1153054011731607725),(1478,140754200477909),(1479,562985691710398496),(1480,77380550699847784177729740),(1483,562985691106377760),(1484,563017031214440493),(1487,114905475416096),(1488,414377898519330836),(1495,67623992074260),(1500,563000536661000252),(1501,436895897662758932),(1502,1031448573777313925),(1504,572010484829167686),(1507,1148553160883396798),(1509,864759852227338293),(1515,819708464737198134),(1518,30240126844950),(1521,15053034108739421585474),(1522,563000534983155732),(1528,2039860),(1529,1031443075212312709),(1531,563017029335293981),(1533,1153054011731583152),(1534,562996686222671901),(1544,130857387729111),(1545,972895730301067411),(1548,572025877857533981),(1550,314470321470415540720478142508),(1551,10804756496),(1557,77380144799408473029337248),(1558,563017031214735420),(1567,42540427933790804778689814218214670496),(1570,9408852906269715513494),(1572,62870636617056572025143429),(1575,4686017992406793510960),(1576,127008023158934),(1579,9408979020804250935458),(1580,1085491219751551112),(1581,1139534415213011092),(1582,1099010815599329485),(1587,633902378211998707192077582498),(1588,77380661402821421431185430),(1589,14905446628856175190060),(1591,9371981942711529709673),(1594,508942496181780497),(1596,9372026978707803414633),(1597,8855464076159304409142),(1599,3099179116718851145732),(1602,307042076661112988414421516332),(1603,1085486271345246344),(1604,572008833883758630),(1613,47832917008403),(1614,292764215905853460),(1616,572010485097168925),(1618,9445881522747390746814),(1619,73752924623210412411895941),(1621,140204712845505),(1622,1139531666433941652),(1626,1117015317564457080),(1627,572019281996062790),(1628,981897982156210240),(1629,69822679752751),(1631,7674638256168252833925),(1633,51682885427219),(1638,17046683702),(1639,122060287959175),(1640,972891882010476677),(1647,68725651284027),(1649,74961370777932934717407352),(1650,69827176046639),(1651,572024227247915055),(1654,1040453574210543826),(1659,1153061709319749815),(1664,756658069417115701),(1667,544994935452770340),(1670,77379185420048368298098742),(1675,8523702366),(1676,69825297129531),(1677,1157494381789184064),(1682,1148550411634622679),(1683,468430992873545735),(1685,454892702778163205),(1686,1026940575633997924),(1689,5172638446277990141194655717916862),(1690,140203236540623),(1692,127008492937429),(1694,972895727079120967),(1698,69826370846779),(1699,1139543211977179296),(1700,623995532539951399431013286036),(1702,9408979022454189686972),(1703,62871780490838325389951121),(1706,14942159966419147726854),(1708,140200551743650),(1709,981902380337037398),(1710,1116961435118477405),(1717,563017030140698653),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1722,1004420928095387712),(1726,972891882479747205),(1729,8412688191692588777604),(1731,74357461319984127709347974),(1732,1085486270740832391),(1733,118761216065669),(1734,8412688191693260423366),(1735,1080995317645164735),(1741,77380587593330983257678030),(1743,311992929939422362203423604802),(1744,88859885128367218314625030),(1746,139104395993308),(1747,1468220762757849127),(1750,563005484933161020),(1751,68725651497020),(1752,463906499438460975),(1755,7674638256168252850309),(1757,130300517253180),(1758,1148538315999994054),(1759,9408947495606859612358),(1760,436900846606229533),(1761,92367366103125),(1765,1035950524204638342),(1767,92368775749764),(1773,55011511845290072835792916),(1780,1080989266169765993),(1783,118761685311583),(1784,9408979023553500029150),(1786,1080990365681393769),(1798,9445818456959444770976),(1799,52232909922324),(1800,130857387614374),(1801,9445746397715736690881),(1802,563003285440069692),(1803,1139534415481462938),(1804,9003002018649834406021),(1806,633901773896676362166604251298),(1808,170161456337575601869779096912309474443270),(1809,549493036112338997),(1811,572025878662783005),(1812,563017029805056045),(1813,436900847075991581),(1817,14227767360),(1820,954809304853487669),(1822,571992890495377430),(1823,563000534513369133),(1827,9445818456959444811991),(1836,562985691106394148),(1839,1148550411231887568),(1840,292763116192899092),(1841,382841706011574301),(1842,382841706145816605),(1844,454892702778236933),(1845,1153061708514320574),(1848,121504558719036),(1853,14905446628856040955950),(1856,1148557009375518910),(1858,571992890830938144),(1864,562985691710226461),(1865,571992890830938160),(1874,8855464099249048592480),(1876,1153058410315161816),(1879,8892344050210917433480),(1886,139102651064525),(1887,15503909011),(1891,103908211408928),(1898,436884902144081949),(1900,1002768005627685544232784904196),(1901,626473226744648405331644784657),(1903,1004372544080191591),(1904,572025879535558743),(1906,127008090284242),(1907,1067471872701530248),(1910,10805313564),(1911,9003002016997144002708),(1915,127008023134358),(1923,47832447107091),(1930,508963937866604583),(1934,10256777048639016419346),(1937,391843405895991315),(1940,3763487110841554223108),(1942,2576128491667288936085707345477676),(1948,8486529194685113376822),(1951,262463237744553761983627837444),(1959,1008926177124515936),(1960,1153060609002946765),(1964,999917878961954963),(1965,68725181423645),(1966,15053115172981817532478),(1968,247607957346947703477347958790),(1969,572024227046481959),(1970,4686022496006420889679),(1975,562996686692458525),(1978,14765695109),(1979,562985691710398512),(1987,132506520756388),(1993,81917643251765),(1996,139102516822221),(1998,1008928926910283980),(2000,15089914069593136472110),(2001,9408695262138332397718),(2002,17614238568164229386743457245607403566),(2006,118211460251793),(2007,68723436593188),(2014,69827377856572),(2024,572024229798355023),(2025,277331515939669825596911108140),(2027,69826370871355),(2029,68726724976693),(2031,122106193731488467680346156),(2033,572025879736934494),(2034,4169459613797343174701),(2037,32040297616812779986280454),(2038,563009331411722260),(2040,4612235519711716900941),(2041,14905541226988472623148),(2043,1157564208629153856),(2044,563017029469773901),(2048,135256373731543),(2053,860240859504279581),(2054,4686036006804832919605),(2057,9482765964655509372982),(2061,32040223973969267557703684),(2072,391858251249393671),(2074,123615875171906914477318165),(2078,8032114009533835648090066039087132),(2079,563000534983155748),(2084,5172633493308612027649046307143830),(2086,1153061708514443439),(2087,15033172022),(2090,37782953708079374922121269),(2096,563009333223759925),(2098,92365487054933),(2101,1035883995092918293),(2107,9076870067985174896847),(2108,8264573737319713398837),(2109,74962293160180313788874872),(2117,88255274473445787856699396),(2120,34156176262752335741722694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2516497 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd448b80b91235 0x1ac48f81091222 0x361c1d681128173 0x14c22283e7109a) (w 0x14bc27981ed07ae 0xf3c39585dd11ca 0x5c6098d868227 0x17f424940178e56)) (q (w 0x156422980e1005e 0x5b61da8d8b07da 0x21340e3812b0889 0x1cac2ee801702da) (w 0x5e08983cf1822 0x42402281130171 0x17da022c06b123e 0x5a035c3cf0bba))) (q (q (w 0x297200bc06b09f6 0xdec024406b89ee 0x19ec3bd8991067a 0xf0478a89948173) (w 0x2a404941138cf6 0xd46e189168127 0xd1c1a58a908153 0x2b3c1b288c08257)) (q (w 0x205c4158913069a 0x1cbc1bd416d9242 0xcf42ba816d0092 0x207c6b6891b09e6) (w 0x3fc458b82e90256 0x1dec48989210cf6 0x2dcc39d87610422 0x33410e889e82db)))) (q (q (q (w 0x18ac25e81710313 0xfdc20e88670b0a 0x24847e9881707e6 0x20c4888cdf099a) (w 0x5f401a8917124a 0x5b449280831222 0x2a43b08b730422 0x247c02285df0e76)) (q (w 0x317404640a9802e 0x198c3bb86f10df2 0x5b605489290e1e 0x13cc26f83bd0171) (w 0x1ddc32286f10df6 0x265205cc36d124a 0x1e144c8883f1b4e 0x6fc1b7843f102e))) (q (q (w 0x192c62786b9147a 0x15d44908fd70172 0x19ec17f8731099a 0x20fc22d40b9924a) (w 0x35143c288170db2 0x3394116899482e3 0x11bc24f891a82fb 0xba440b882304c2)) (q (w 0x81421f817d02e2 0x13344908c4f0d72 0x636488867b1252 0x12f409581430645) (w 0x32144768541083a 0x246c17485790afe 0x1dd439c87bf0f0a 0x63432582110eee))))) (q (q (q (q (w 0x249433d80b91222 0x244c49082ff02da 0xd448b80450bbe 0x24a43878017123e) (w 0x2f8c3b640b98152 0x205c4108477107e 0x50e1e183b68257 0x246c0b6c1830c41)) (q (w 0x1ae4130846308de 0x205c0958823189e 0x19ec48989110286 0x24842668035122e) (w 0x246c2348d6c8307 0x1cbc1bd86b909e6 0x3f5c0248ff30256 0x24840b8833d0306))) (q (q (w 0x1dec26685751226 0x4ae33d8035122e 0x11dc14181431221 0x69448d86b907b2) (w 0x4ac1f9857f087e 0x3f940d2412b8cf6 0xea425b4143887e 0x26a441b86df096a)) (q (w 0x60e33d85af1ade 0x246c310860702d9 0x81c54284630306 0x133448989210cae) (w 0xd448b867b0286 0x246c2348182834b 0x1ae40df846302da 0x244c4908143034a)))) (q (q (q (w 0x19ec01a8917099a 0x147403987848287 0x313c20c8c850306 0x4ac089817d087e) (w 0x244c490867b0286 0x1ce01a8917099a 0xdea089c7bb1c8d 0x1e04024872f09f6)) (q (w 0x15d42d98379067a 0x249404189110ef6 0x50e83285be8257 0x44c48d812b0c3a) (w 0x1cc49280831222 0x1142ba85df0172 0xd448b8017123e 0x24a2039c0a91252))) (q (q (w 0xd448b811303ba 0x18ac1108b728153 0x1e1205cc73b0a86 0x13a2089c37d029a) (w 0x1be437d874b18ba 0x104c046412b8e1e 0x1ddc17f837f03d2 0xd0439781190256)) (q (w 0x1c3c3bd88e50092 0x187405c89290cc6 0x2a448d85790afe 0x76448880450aea) (w 0x245c2ef891f0c66 0x37d44908913006a 0x44a046c01700e6 0x118c04683790056)))))) (q (q (q (q (q (w 0x2e449486630e1e 0x246c2bc857f0c3a 0x244402285750152 0x177c48f863303b2) (w 0x24844898035122e 0x50c00b80731bea 0x2444054891b0c3a 0x245c0398df503b2)) (q (w 0x5c0228575006a 0x1bfc3908250802f 0x13341b580450aea 0x112015c017124e) (w 0x1c84266836b04d6 0x155a039c017124e 0x1c245f98815005e 0xbc773408d876a))) (q (q (w 0x1f5c04685ff114a 0x12a46f7839b076a 0xdac01580730956 0x5c49387090126) (w 0x1334022857511ca 0xfc414388a4802f 0x1bb42ff802f07da 0x23941da84a90dfe)) (q (w 0xac667839a8057 0x1142ba88e50956 0x13ec00b892b1482 0x150c0a081ee802f) (w 0x11400e891b0afa 0x5c48c824b088e 0x246a015c035122e 0xac49380a10252)))) (q (q (q (w 0xbe01a8017088e 0xb8c01781dd1255 0x111c125802b124e 0xd448b80171232) (w 0x2d9c0218a38802f 0xa1471f82488057 0x38fa017c31105be 0xd1476a40438dba)) (q (w 0xc0c65d85ec808b 0x114113837d0626 0x244c490890f0092 0x1f442bf8ca10ef6) (w 0x1160b78035122e 0x98c039c5bf10d6 0xd448b88c102de 0x15aa046c0170a6a))) (q (q (w 0x297422086ff0642 0x15b422384fb021a 0x1f442ba8035002e 0x16b448b808d1256) (w 0x24e460816f006a 0x89c23781891c1d 0x243c7328487124a 0x1f442df8093087e)) (q (w 0x23042b6816f088e 0x14d448988e51242 0x23449585ad002e 0x3ba046c035122e) (w 0x340433d86db1dbe 0x245c0a080d7124a 0x23448881d9006a 0x2fc111409389f6))))) (q (q (q (q (w 0x35c2ee8c11079e 0x5043bd8035122e 0x247c04982d88153 0x13ec04689110152) (w 0x15fc0ea818c8127 0x364244803d0632 0x247c48782d91182 0x1d5c049872b0e5e)) (q (w 0x5c29a89131242 0x249c0a080d7124a 0x76401a891705c6 0x24e04689111232) (w 0x26a42bc86df02a5 0x247c33d8fe31fa2 0x2dcc03286531822 0x24c49485690e76))) (q (q (w 0x244c490891903b2 0x16b400b85350bbe 0x5043bd80d7124a 0xd448b808d1222) (w 0x15f408484a080cb 0x35c0a0892700ca 0x245c046891105c6 0x3fe42724065806a)) (q (w 0x1af2046c24b092e 0x249c1718709052e 0x245c125801d0486 0x24e032891b006a) (w 0x29c75483291221 0x246427982e30e42 0x29e032891b0126 0xfa054ce71002d)))) (q (q (q (w 0x1ec4426807101d2 0xb9c054892b0c16 0x24c48c829111ca 0x170402b8929014e) (w 0x5c032891b0b8e 0x1bfc653839a807f 0x1ac0868f590dda 0x23942e085c7007e)) (q (w 0x246414884f3002e 0xfe032891b0126 0x2a4495817b02f1 0x2464032891b09e6) (w 0xfc02b89290126 0x21341da8cd0807f 0x20142398a2b0202 0x23942b2855d00a2))) (q (q (w 0x246c14884f3002e 0x5e049891900ca 0x230401f8f5b05b1 0x5c4948035122e) (w 0xf3c27d84d6802f 0xf6c6e78d82807f 0x19627d8017006a 0xc4483090551c29)) (q (w 0x220c050406b8a86 0x5c01a8d8c80e3 0x8c2049c3c90806 0x5c48e8de90c5e) (w 0x3d6c5f840a7924a 0xdb40f7801d124e 0x92c2a88001099a 0x4144608035122e))))))) (q (q (q (q (q (q (w 0x1d8a054c035122e 0x72449382e300ae 0x2a449280a70c9a 0x1334000824b0aa2) (w 0xd448b8017123a 0x15c59440a99182 0xb8c00b891d1252 0x1ee427a82468173)) (q (w 0x2e205fc0a91232 0x245c05f89290aa2 0x2e649288c1006a 0x245c4878e6517e1) (w 0x23041718911006a 0x24ac33d81b4817f 0x246448989210d46 0x3448f85d90152))) (q (q (w 0x29c4928017123a 0x5bc01a89170142 0xb8c48880b91236 0x398a050c0bf1182) (w 0x58a05cc4bb0dc6 0x220c48d89291eb6 0xd448b80a100e2 0x1c605489191182)) (q (w 0x1cac1e784d500c9 0x2a448c801708aa 0x24a2032c071124e 0xd448b8b790366) (w 0x243a050c0831182 0x15c3b0810d18d2 0x2a448c87271252 0x17d40fe405781e6)))) (q (q (q (w 0x14d42ec81cd00ae 0xb0c723891f08aa 0x13cc050892b0b26 0x246400b891d0106) (w 0x15e03889270152 0x13ec52080731255 0x2a448c84b5092a 0x5bc01a89170a8a)) (q (w 0x35b408d40839182 0x294c33c81f11256 0x13841de83cf123e 0x118c27d8065020e) (w 0x24846e085bf0aea 0x5c48e891311ca 0x245c2a280a91232 0x246c460816f006a))) (q (q (w 0x247404183a100ae 0x246c01a8917002e 0x246c460826300ae 0x41401a891700ae) (w 0x245a02bc035122e 0x24aa032c035020a 0x1ec4494821b1832 0x230401a89170f76)) (q (w 0x1ca050c06500ae 0x246c131816f0a8a 0x19401a89170142 0x1cf46cf40739182) (w 0x86c3b08dc10b7e 0x1cc49587a51252 0x5bc13180830742 0x194050891b0a8a))))) (q (q (q (q (w 0x2474489892100ae 0x230401a8917002e 0x42445b440578152 0xfc47d6839f077a) (w 0x247401a8917123e 0x29c2318925002e 0x246427d807700ae 0x43402240658152)) (q (w 0xf3c01f84e11256 0x370427d857500ca 0x5bc2df846f113e 0x230401a89170a8a) (w 0x15c49280a91232 0x19ec2218616807f 0x11c3288831196e 0x5c48e89210bb2))) (q (q (w 0x29c49280a91232 0x116038892700ae 0x247c023c3cf0ec9 0x246401f891b008a) (w 0x1441ec40658152 0x1940b5889f0eca 0x246c054891911ca 0x247416e8929007e)) (q (w 0x249c4908913002e 0x230402b892500e2 0x24a410d8b2880cb 0x15c4928017123a) (w 0x2464229809280e7 0xe342e540778152 0x1e9c178807707ae 0x24ac2c980730bde)))) (q (q (q (w 0x246c279892500ca 0x15c0548919007e 0x1e9c178808880cb 0x247a039c4f30b26) (w 0x227c297816b008a 0x1cc495848d07ae 0xd448b85511252 0x246c03285351182)) (q (w 0x2a448c8057007e 0x31d408c804880ef 0x24940548919113e 0xf3c270818500ae) (w 0x17340b48045123e 0x24a4039892b09e6 0x230401a89170aa2 0xfc48d80650a6a))) (q (q (w 0x1dc054891900ae 0x246c05489190b2a 0x36416c403f807e 0x127c48d8545097a) (w 0x2a448c8035122e 0x5c48e82dd1252 0x24440a089211226 0x24940388927007e)) (q (w 0x265a022c8c100ae 0x3bdc56c891f033a 0x1b6c24a84991eca 0xc1c18c85e50bd6) (w 0x3641368ba116f6 0x246c2a282d9020e 0x24a40548919093e 0x248448980a705ba)))))) (q (q (q (q (q (w 0x249c01f89110282 0x230402b892500e2 0xd402289170742 0x285200bc017123a) (w 0x44df802305c6 0x43a01ac49f13a2 0x411584b10002 0x17545a783d6807f)) (q (w 0x61c28687bf1586 0x127c01f87bf0596 0x1161708016807f 0x12670b80c70189) (w 0x3faa02bc45320ed 0x2bc21840658056 0x1dca003c285000e 0x1c63a486a508ba))) (q (q (w 0x2d9a03bc727063d 0x3cb2041c34b1ec6 0x3f8c7f88fd7068e 0x1cec5cc867b162e) (w 0x1a142c1844c8113 0xccc81f40938a62 0x2861888cdf17ca 0x3f7a053c3450551)) (q (w 0x231a054c34b041a 0xd0c05040bf97fa 0x2861428e3f16ce 0x3161ff81db11bd) (w 0x2742063cbd712a1 0x2542000c9bf0002 0xa140e240d78426 0x254400e895281d3)))) (q (q (q (w 0xf3c0ba40ef92aa 0x1d603a8016820b 0x4261ac84391b35 0x1dba089c263119d) (w 0x2e208cc7490f4e 0x6a413f40b981b2 0x3b1a08dc56304b2 0x4a601f896d068a)) (q (w 0x356c3148aa30a35 0x192c378874b073e 0x136c2f9877306b6 0x13fc0f581690252) (w 0x1c442b189c311ce 0x254c08d89d10f76 0x46c08480168237 0x3692084c7bb0ac6))) (q (q (w 0x1eec18a411b82fe 0x5dc427411b8236 0x19e03380168253 0x5a095c1cb002d) (w 0x1b4c3ef41418356 0x53604589a28287 0x26ba0a9c6670495 0x1644f5416380b2)) (q (w 0x5d6172801682db 0x23820bec6330101 0x1cec5fb417f863a 0x61602c89568307) (w 0x62618e854b0ec5 0x13ec2668ebf0285 0x183c37c8a768287 0x4845b3418d8b46))))) (q (q (q (q (w 0x6762d284228243 0x6963a4872716fd 0x128c75e803b1149 0x9408a403b87a2) (w 0x6ae51c802b022b 0x22b445c801d1155 0x19640c786288367 0x1a1432780c0831f)) (q (w 0x1cec3c28a1f0d0e 0x254c01186a08183 0x16742d18218836b 0x1ec27d87de837f) (w 0x71e3d88b00838b 0x5a0e4c1e3002d 0x224c00981c5838a 0x223417189a30046))) (q (q (w 0xa140668e608397 0x13c411f8b1b0042 0x22343888013023e 0x260a0e5c1cb110e) (w 0x72c449802302ea 0x4c202840f0812 0x8c4d141cb911a 0x72c17c80331126)) (q (w 0x4c1cd888d023e 0xcc0e285488067 0x4c2048405081e 0x92c2054033911a) (w 0x73624583d68397 0xa6a0d4c5930351 0x16540ce41d58a36 0x73e32081ce833b)))) (q (q (q (w 0x7ea0ecc50d03c1 0x13fc00c41db8c82 0x77639282988033 0x20620f0c5a309dd) (w 0x13cc0bc41e38a0e 0x7967fc824a82f3 0x5420f4c0130d9d 0x3469941519c1a)) (q (w 0x1b6036824a801b 0x2ca0f5c7270701 0x18f45a440b38726 0x7be06d8d2a83db) (w 0x24a0f8c73b19cd 0x60c1254093877e 0x7ee13780168307 0x5a0fec271002d))) (q (q (w 0x9e400b41a7834e 0x81e13d8016840b 0x5a0efc1df002d 0x1bc00b407b80f6) (w 0x82e169801680df 0x5a0d6c1ad002d 0x345c0cc401785b6 0x11440a085fe8333)) (q (w 0xcc7ad80208283 0x861ce811f0282 0x8601080591109 0x13ec0a0c07b07d9) (w 0x25c402c896a8423 0x86e34c8e588427 0x50210ec7251b7d 0x20444941418a0e)))))))) (q (q (q (q (q (q (q (w 0x8443b8631038a 0x47c1cc8141110a 0xe741cc821d112e 0x8ec5a640218176) (w 0x22643b2865c8283 0xfac357888e843b 0xe6408f807b0042 0x71444980330a86)) (q (w 0x87441288850026 0xe64202840f0812 0x268a010c8250026 0x188a010c0210d3e) (w 0x2ec34780130732 0x742019c88f073a 0x16e42df843f06c2 0x47e24584b28177))) (q (q (w 0x71604281fb197d 0x1382055c2070155 0x68a0e8c10715f2 0x1f6407d88090006) (w 0x39ec180830d0fba 0xadc0de82a10546 0x3ee14282b50342 0x112a0dec07b025d)) (q (w 0x18620fdc1ad076a 0xfba10ec00f0a0e 0x16544d6422180f6 0x89e01281a28447) (w 0x40e08180fd0041 0x29041ae84a91e9d 0x8b61878f6e8457 0x30b40668baf01d9)))) (q (q (q (w 0x4ac31340ed83ee 0x3f4065423187a6 0x35240f181310066 0xdcc3128a2d0dfe) (w 0x1a3c11887250ef6 0x2cac06681f68067 0x17740d68bbc8197 0x4c61d682c881fb)) (q (w 0x23ec7a788a5190d 0x2ba469e8990835b 0x29410f81b68467 0x81c02a805b0392) (w 0x156007848f1b12 0x304247895d1d21 0x274c166818f1722 0x19e453f816300f6))) (q (q (w 0x82c4aa834515ca 0xdb404487c713b6 0x1cec3bd89d71312 0x19cc4ef8081135e) (w 0x27fc0ba89dd099a 0x24c59b808c80b7 0x18cc318873b00da 0x26bc266867313be)) (q (w 0x277402d8ab700b2 0x388202dc60502ea 0x39c1a483091936 0x2342044c2850e76) (w 0x20840f8808d862e 0x160409984010516 0x25bc1a28ab1052a 0x177c4eb898905b2))))) (q (q (q (q (w 0x248c39d81e500b6 0x82c4aa8163092e 0x5d44ee867313be 0x22445d4093899a) (w 0x83404190311c46 0x58c24b89230126 0x1cec4eb89890bbe 0x277c105895500b6)) (q (w 0x5d44ee84cd0ce6 0x262405389fe8113 0x19cc4ef820b12aa 0x16c266817513ba) (w 0x1d0c32c81ec8127 0x2b940f38305140e 0x7c425340a58e76 0x1cec14a8ae50e86))) (q (q (w 0x160c052808d068a 0xb644b78ab10b02 0x255404489d30126 0x262439d805b0416) (w 0x2774266867313be 0x48443e405b82ea 0xac1bb8c9b1b62 0x413c044c343050a)) (q (w 0x26244b780170622 0x133433989df13ae 0x24e022817513ba 0xa601480271581) (w 0x21b40cd807b0391 0x277c1058955002e 0x5d44ee84cd0ce6 0x2342052c04512de)))) (q (q (q (w 0x28419d80c1828a 0x2f7415c80f71ec2 0x5c18882851706 0x255405281b91e0e) (w 0x25bc4eb89890416 0x277433989df008a 0x2342050c4cd02ea 0x277c022896f10e6)) (q (w 0x13340ba89dd0ce6 0x2841038253115e 0x21b41a88f768143 0x29610d86551f5e) (w 0x5d44ee808102c5 0x275c10d80a50d6a 0x2844ed809300b6 0x25bc266867313be))) (q (q (w 0x16e0ba89dd008a 0x202433a802b00b9 0xa145c180250346 0x275c4c48203209e) (w 0x133433989df0622 0x5d44ee804512de 0xb3a02ec9d300b6 0xa145c180250182)) (q (w 0x16c188809313ae 0x2e5c05089db13a6 0x277433989df00ba 0x1144b784cd02ea) (w 0x3b202dc017209e 0x18d404089af14fe 0x277c05089db00b6 0x5d44ee84cd0ce6)))))) (q (q (q (q (q (w 0x277c022896f011a 0x5d44ee84cd0ce6 0x17602c8ab680b7 0xfc4046c4d907d5) (w 0x1fe393807e8127 0x3e1c0ef808d0261 0x3e74216842913d2 0x36f465c408d80b2)) (q (w 0x85c1d683df07ca 0x1fc0468ca515b6 0x1fe0cb88a700c6 0x167427d8101147d) (w 0x7f403b408d8956 0x19a421480a18dae 0x18c009808d1972 0x1204050408d8042))) (q (q (w 0x167442940a18cd2 0x1d2404680a11972 0x4c01084ab00c6 0x1b2c652408d9956) (w 0x24a050c5a701e6 0x24e07083af00de 0x2c00a80e11af9 0x18c393806f09f6)) (q (w 0x16740498014814b 0x12a4535409380c6 0x1a3c0d240c18b3a 0x2a3c24488c681ef) (w 0x1da080c77505fe 0x40600981010cd6 0xc1c3ea81411035 0x7bc0cf826d03ea)))) (q (q (q (w 0x3642ec82851582 0x40429a88c71a1a 0x2d44ba89670082 0x1fc4b880f712e6) (w 0x1a3c118407f8026 0x15942ae81b081ef 0x48601f896a8203 0x774080900104c9)) (q (w 0x4ce2c980130e4e 0x14427981571889 0x5e41af801300e6 0x15c4091800a80e7) (w 0x1ec54e814b075e 0x13cc39385930442 0x342005c60b0916 0x346347888b170e))) (q (q (w 0x5400f801b0041 0x6e2818e12802b 0x173c23c855b0029 0x140c0c3801b10be) (w 0x14dc61580148037 0x5200fc4eb0a2a 0x217c091c5370b32 0x6e0c385030036)) (q (w 0x174c2e7855b0399 0x163400a414189fe 0x51600c81410b2e 0x19e033806f0041) (w 0x2702037c6bb12d5 0x150c017415780b6 0x73c502402f80d6 0xffc0fc80ba82c7))))) (q (q (q (q (w 0x3b6421340bb9302 0x5e619f8c6b048a 0x21b4188833b06f2 0x2cac0668038831f) (w 0x13dc033820b12a2 0x1bb476d40398c16 0x1ac07a89568347 0x252c57689548363)) (q (w 0x120c0e241b78416 0x4f46ac80f10502 0x110482488a50956 0x169c26b8a41037a) (w 0x237c3a484e7020e 0x4c73288d7005e 0x3c627d8727099a 0xa433f83631e7d))) (q (q (w 0x12f436f8319060e 0x15145bd848903ea 0x25cc4bc88c701b2 0x68a09ec28512ea) (w 0x237c60f8a410e92 0x3c446d88d7005e 0x13ec266813d1cca 0x25ba078c1b7013e)) (q (w 0x6dc078813da0f2 0xa1471f807881e3 0x22940fe866c80f3 0x41c26b80770882) (w 0x237c03bc7a509f6 0x4c73288d7005e 0x24c05241a3899a 0x346c03f808d0142)))) (q (q (q (w 0x68c4638f5b12fa 0x3c435581b70ef6 0x52203fc1b7027a 0x52046c0b11cca) (w 0x13ec1ae81070882 0xbc25781310127 0xbe27d807b099a 0x36c050c0f3084d)) (q (w 0x1e4184844101a6 0x150c20b81671c7e 0x25cc05a897d0262 0x13ec03d8163005e) (w 0x1dc3558285013e 0x6dc03f808d0026 0x2adc098822a805f 0x6dc03f808d005e))) (q (q (w 0x1ca017c07b09f6 0x3d6c57840738f4e 0x231203bc073042a 0x10b441388a50182) (w 0x52c7238221073e 0x4c03b848b0f62 0x1de03d84f30b26 0x1cc03fc9331655)) (q (w 0x29603988de811b 0x63c0b481070325 0x41ac157809f0e62 0x33406980db014a) (w 0x39940398163011a 0x3bb42e9408d80ee 0x3994046848b0f62 0x13cc2c985ad00ee))))))) (q (q (q (q (q (q (w 0x884028800a80ef 0x122c3d88e470ba6 0x1de03b802e811b 0x402052c1cd0c41) (w 0x1aa44be406380c6 0x164c009808d00e6 0xbe03b802f09e6 0x13cc245800b0ba5)) (q (w 0x164c3d88e4700c6 0x18e18889bc8017 0x5e203bce3912d5 0x262c76a80cf0406) (w 0x2d5c01288cd02de 0x82c4a880771656 0x26bc4b58981136a 0xe203bc02f1366))) (q (q (w 0x25ac03b807300c6 0x4c03b800b005e 0xbe04081128017 0x92a01cc0811382) (w 0x18e4ed89cb01ea 0x27540ea80f513f1 0xe428c80630c66 0x286420e901a80c7)) (q (w 0x1b40a98097039e 0x98c467824b092e 0x270a039c13f0d56 0xc44125832d032e) (w 0x1ce318807305fe 0x27e403580f513c5 0xe40ab807303aa 0x18fa01cc00b00c6)))) (q (q (q (w 0x7341f8839f104e 0xcb2031c50d05e2 0x18e03d8063054a 0x1ce17881cd1625) (w 0xe203bc7a70a1a 0xcb201cc00b00c6 0x2c01c825d0d52 0x16d46aa8e608073)) (q (w 0x36c43f388cd02de 0x26e41058951050a 0x18e4d98981136a 0x18c2c3816f1199) (w 0xa22031c9bd1362 0x6ac1558c7f03b6 0x2365958b57004a 0x3e479186b30269))) (q (q (w 0x1ffc1428d2b0fb6 0xfdc01383a68183 0x30414e81270216 0xc0473d881b1076) (w 0x177c4c089b5011a 0x1f9c6d8815f0bb2 0x22da013c2850bc2 0x5bc2da8e611cd2)) (q (w 0xa146d887e7004e 0x26bc4c089b501ba 0x42c32f8d06804f 0x206c43f80c1053a) (w 0x2341808e7b1f42 0x17642ef8981136a 0xa142f087e71b62 0x39a445b8c6a811b))))) (q (q (q (q (w 0x3061878ed51cc2 0xa143f385e1011a 0x18c013820b12a2 0x26bc4d98981136a) (w 0x23340b780ba804f 0x16c471f406392d6 0x1964830408d8676 0x26b403180268177)) (q (w 0xe44d7800b12d6 0x1b0433e8b60804f 0x6cc289825f0d7e 0x173453e8463039a) (w 0xb3c51c8535067e 0x7640de89b901e6 0x94066817b0b36 0xa144368b831b62))) (q (q (w 0x26f4188820b12a2 0x26d4398850d00ee 0xe44b589b31302 0x38aa005c0270016) (w 0x1e9467b88cd0aea 0x3b5419e85e8804f 0xe1437988cd0ad6 0x25445ab819b1f0e)) (q (w 0x229c17f8535004e 0x9e4d787a5032e 0xa1413a808d054d 0x1de5c1886d004a) (w 0x9c031c0631379 0x26c44dc896b135e 0x18cc31889b903b2 0x5c01c89b30016)))) (q (q (q (w 0x9e0b783688017 0x52005c0450015 0x1e9c09940398b42 0x8441da8142811b) (w 0x118409583cf00f6 0x784579821881bb 0xf3c03d84fb1b7a 0x92c46740f18016)) (q (w 0x3c40ab826301ea 0x34c06d852281f3 0x1ac40a980972062 0x4064e1824b092e) (w 0x18d4035823d1395 0x3e40178c7b0202 0xbe10580f102ae 0x8d40b9903d0139))) (q (q (w 0x23b4234841f00be 0x201c3f18309103e 0x1f3c7b087db071e 0xa435880d30382) (w 0x1481884b51c7e 0x259c105894b050a 0x25f42a1849712ea 0x1bc12e896d0c6a)) (q (w 0x3c4017897912de 0x12ac025839a805f 0xf3c0828c4500a6 0x18fa025c4f30a5e) (w 0x82c07782851cc6 0x2c017804b0b5a 0xbc02583e10026 0xbe00580130e62)))))) (q (q (q (q (q (w 0x38202fc7a50349 0x13ec0ca81431b7a 0x1a3c70880f700f6 0xbc69286ff079e) (w 0xf2c01c409d8016 0x3d443b88953168e 0x92c19687a516a2 0x2c34787250026)) (q (w 0x105c10581b08073 0x1aac01c831102ae 0x2a3c01cc09d005e 0x18dc1d08a6c81a7) (w 0x40d40e0884510f2 0x34c81884b500f2 0x25b44be84970a86 0x25d44b7806f04ba))) (q (q (w 0x181404e803912ce 0xe601786ab0016 0x3445c38d590f31 0x1ec434787250916) (w 0x2c017803900df 0x52017c0450026 0x1a3c3d98241031a 0x12e009804a8073)) (q (w 0xe2017c02f002d 0x8143d9868f17f6 0x6ac33a87ec8073 0x16f203cc02501be) (w 0x3fc34484650af6 0x2334013c16f004e 0x26044da820b12a2 0x26bc07889ad1372)))) (q (q (q (w 0x1e204ec02f12d6 0x1e03b819f000e 0x233203cc0450139 0x17c031409d800a) (w 0xe401789af0d1e 0xe1a01cc00b00f2 0x16845b381fd0372 0x2d4419e8d590b52)) (q (w 0x1a3c39287a51d02 0x21b40038b8280bf 0x17c4de8007800a 0x26d400586050026) (w 0xe44d68079135e 0x17e017820b12a2 0x25ac62b809d1379 0x1e44d7801300be))) (q (q (w 0x254401c89ad0016 0x12c01cc02f0416 0x29fc039404b8016 0xbc01c87a70b5a) (w 0x1b6c8188fea80bf 0x137461682b91fb6 0x290a031c3110c9a 0x143403d812f03f6)) (q (w 0x3340bd80631362 0x18141888b830112 0x26f44dc8981136a 0x2c0258e33135a) (w 0x17c10589510072 0x2c01c806f005e 0x12f2017c0170026 0x1b9201cc2a30c72))))) (q (q (q (q (w 0x25a025c28d0936 0x21b202fce3f082a 0x52031cb830356 0xc5c03040738abe) (w 0x1e65a0802e80c3 0x7a2030c16f00c1 0x3ac010408989e2 0x27603d82cc812f)) (q (w 0x422a068c3111795 0x2bd2069c7d5015e 0x37e320863d15ca 0x1fcc25e80290fa5) (w 0x27c0158f1d0342 0x338a078c267050a 0x3af470c8cb50076 0x1fe400984a309da))) (q (q (w 0x18bc0b640f99376 0x151407c410193ee 0x3e60ba853511ba 0x41607c8d5d1425) (w 0x2e341d581bf0f91 0x14d409b86b70e42 0x314009836d0b5a 0x2382085c10501f2)) (q (w 0x42c07c80c51632 0x2312085c1050a96 0x4dc16a85751562 0x42c06280130e76) (w 0x41407c85350a96 0x258c64e88de8217 0x3142ed82d5019a 0x3e4082810b0a6a)))) (q (q (q (w 0xd141268232818b 0x416245862081f3 0x42e079810d02b1 0x33406c8c5b1375) (w 0x21d40bd80a4821b 0xc3c59589610e5e 0x14d4086810b09ee 0x3140ba89dd11ba)) (q (w 0x3142ca89dc8217 0x124445c410d82ea 0x22240b4816b0b9a 0x14d4086898d12c2) (w 0x26ec06289dd09ee 0x23740858a130aa2 0x5a4444410d82ea 0x16544c685cf12c2))) (q (q (w 0x15444dd810d0f8a 0x14d43bd810b1426 0x277427b88dd06da 0x71a085c0c502ea) (w 0x11646c7410d8916 0x37c41af81eb011a 0x13dc08685930e4e 0x2d044dd408d8026)) (q (w 0x28540468a130aa2 0x5d44ee88dd0216 0x25f2046c535018a 0x3164b5896f0a86) (w 0x42e2c58591099d 0x5d4046804512f5 0xc2418d881a811b 0x44e73289ba821b))))))))) (q (q (q (q (q (q (q (q (w 0x2372004c0090029 0x284c01689bb1eb6 0x17141f84127807e 0x4d600981fe8267) (w 0x103a09bc01318cd 0x4c452413d8026 0x50e0098e1c827f 0x45a0a4c0131ddd)) (q (w 0x4c6ac41178026 0x56600982c082a7 0x83a028c01300a1 0x4c01d415f8026) (w 0x4e009806e8077 0x2ce2037cf5b1425 0xc1c0c54167861e 0x122415180830632))) (q (q (w 0x28520b6c28501b2 0x283408080f91682 0x40608989f709f6 0x404089c20b12c1) (w 0x742080c8dd1496 0x133403d8af3196a 0x40608083cf09f6 0xa1406780d50565)) (q (w 0x5bc1878e8481ab 0x28540bcc8dd02e7 0x35f44d1418b8226 0x139c04985fb0902) (w 0x1ec39384fb0b4e 0x2774525818b0202 0x2e2093c1270127 0x23403d814b073e)))) (q (q (q (w 0x26ec46e84fb0202 0x49c4bd8093005a 0x11d41e48220811b 0x158400a409389f6) (w 0x42e2c8810b0203 0x49e5138bbb11c1 0x2fa0c5ce27118d 0x5d404640bf850a)) (q (w 0x6363268538811b 0x59407280eb0299 0x5e452540eb965e 0x39404b414d942a) (w 0x44a045c08b012f 0xbd458540e5829a 0x1bd473581351306 0x35340ac81430c12))) (q (q (w 0x9643a484b10ff2 0x1a22089c7a5209a 0x50e2bd857702de 0x8a2043c0870155) (w 0x21604281a71b76 0x260c047813b0269 0x5dc094816502c2 0x2ae23e8d4e811f)) (q (w 0x4a60ad8b9f1b6d 0x1e843648c490391 0x75c17e86f7026e 0x34094804d026a) (w 0x23c05589830e9e 0x3c043808502a6 0x152c03a81770b5a 0xdfa006c2071426))))) (q (q (q (q (w 0x3e1888b8f108e 0x50a026c8490401 0x273450089a101fe 0x2165258961011a) (w 0x16f429d84650099 0x21418785b901fe 0x292c4b08a011342 0x57a026c8dd141a)) (q (w 0x25dc34a8475170e 0x35aa042c7a50226 0x3a043cad90e7e 0x152c1878dad1092) (w 0x8ba007c57b0aee 0x5dc02a8647012e 0x268400788b9001a 0x25844e6836d1402))) (q (q (w 0xc3c02c89eb011a 0x214509807b1496 0x134283809d1052 0x19640c4400d81ca) (w 0xa1471f8343010e 0xdc323400f8a96 0x123c075815504fa 0xde45c8177040e)) (q (w 0x36ba043c94f1495 0x23e2a58a4b061e 0x23c00784670b75 0x1644f58a011342) (w 0x292c4b08a130a96 0x34043833d006e 0x2744148085066e 0x394525836d00f6)))) (q (q (q (w 0x3646e804d0a0e 0x2372007c3b307e1 0x36525800d02de 0xc445dc806b00bd) (w 0xde2a182df01b6 0x258400681f301d1 0x512006c20b011a 0x644c1404d8f6a)) (q (w 0x14340bd8537062a 0x158c7c9814880bf 0x12c402f87c50ff2 0xdb446e817b061e) (w 0x26ea02fc00d13ba 0x273450a805f0306 0x23744b08a4b011a 0x277453e832680bf))) (q (q (w 0x191a035ca0d001a 0xe9404b81bd001e 0x51403582b10b8a 0x284c03d850d0b36) (w 0x292c46e817b095a 0x3e006805f13ba 0x12b4007806f1375 0x277446e817b00be)) (q (w 0x22c117400f801a 0x140c10380751d5e 0x14dc83d405f82f6 0x140c3d88e5f10be) (w 0xac42e6406b82f6 0x3abc02f815d0122 0x22e4248820700ea 0x1ac50a888902d6)))))) (q (q (q (q (q (w 0x25840bd83251426 0x140c0078a4b06da 0x17e46e800d13ba 0x2374035c5510171) (w 0x1eec509805f1376 0x884525817b0b12 0x1ec24583f1073e 0x344ee850d001e)) (q (w 0x1644f6400d8416 0x33c1c88ed4801f 0x1be09685b880bf 0x3203ac31105e5) (w 0x15fc3c1400d82ea 0x146c4fc40858d02 0x237c01188ce810f 0x23639585248117))) (q (q (w 0x26f201fc03f12d9 0x70c30a408f8242 0xfc4e740918c26 0x187c0118a16807f) (w 0x1e44e240ab899a 0x1e44b240b993f6 0x1e44e740e592a6 0x196c7de40e9942e)) (q (w 0x1e44b640eb8636 0x1e44f040ff92fe 0x6d44b141139382 0x2cac1048ac08243) (w 0x4b61a281a08253 0x32618680c91d25 0x2d5c015812d0229 0xd1471e850f1706)))) (q (q (q (w 0x159c039412d8622 0x2d5c1138b2a80e7 0x4de2f1829e826b 0x26ba01fc03f1381) (w 0xd44f0413b811e 0xd6074803f00f2 0x1961a2806516e9 0x3a64708079119d)) (q (w 0x50e4f780791385 0x28420a2c7bb02a1 0x26e20a4c9cb00f2 0x15d458f414d805a) (w 0xd145ba86cd0372 0x34d434d80e282a7 0x5560e589c681c7 0x3fa0acc02f0001))) (q (q (w 0x1b6409c4035806a 0x37c57281710f12 0x1a141e24139868a 0x207c42180911b42) (w 0x26ba048c817101e 0xb44df405d80ba 0x1c20adc07913c2 0x9641dc86f5093a)) (q (w 0x8940e685cb0352 0x46455a82f10f4e 0x1c4403484ff13a2 0x56c0ac86730046) (w 0x640914071801a 0x26fa00cc4ff0282 0x151c3454119805e 0x10e0218e288247))))) (q (q (q (q (w 0x620a0cf5b01d1 0x156c13f41598f8a 0x238413b859b002a 0x57611c88db00b2) (w 0x9fc13b855b0201 0x43c4b6410180b2 0x1f40888020821f 0x1cc1d9813f0b4a)) (q (w 0x13b465684c70abe 0x1faa010c7110946 0x45c37f8d8b00ae 0x15e1e7872b19da) (w 0xd5a03ec0c90271 0x4461258081092e 0x19340fb80cd1fd9 0x29c4e841178622))) (q (q (w 0x25b41e5801503a6 0x55c4a981af18b2 0x27403d820b013e 0x67469c413f950e) (w 0x42409f89ce82bf 0x3404e815f02ae 0x43a084ca870416 0x254c09fc9d1014e)) (q (w 0x34017809f02ae 0x47c35389ae82bf 0x82c084807b02be 0x55c08d89ce8213) (w 0x12a40ce8cec8237 0xf3c08f8af3035a 0x2a1c03d81090236 0xb40298d828213)))) (q (q (q (w 0x272c4ed83cf0a5e 0x14e03d8a870212 0x2352084c09f014d 0x25cc4d9815f9cca) (w 0x25640d7802d02c3 0x14c4ea89c513ea 0x4fc08d40538416 0xbc0ab89cb12a6)) (q (w 0x27c006805901ba 0x44033812e827f 0x4627b810702f6 0x3f4044858b0215) (w 0x189433c83c28113 0x2dd401581b907aa 0x82c09f40fd8192 0x6bc0b0410b80a6))) (q (q (w 0x27544fa895900b2 0x14e10580530216 0x1aac75280471385 0xfba085c00d0c6a) (w 0x233a09fc3cb08e6 0x1644d6810f1cca 0x34105815712a6 0x42c06e80530216)) (q (w 0x57c4ac410b80a6 0x278c02c89b30416 0x42c00680530c6a 0x57c02280b082bf) (w 0x3402986ab0216 0x74c04e80148217 0x254c05389d1005e 0x143409f896d0416))))))) (q (q (q (q (q (q (w 0x27c006807b035e 0x6a09fc9cb138a 0x4fc08d401b8f86 0x47a09fc1571396) (w 0x354730411f80f6 0xd140158285013e 0x46066801081ab 0x57e4b1849f1295)) (q (w 0x82c4af80d511b5 0x47c027800d0292 0x35446a411f827e 0x3405c820b12b2) (w 0xc7460c89b282c3 0x1f0c4fc88d5003e 0x5844b9849f030e 0x3408f80b913ea))) (q (q (w 0xf3c0a9401f827e 0x4fe0c688ce823f 0x82c4a980d5119d 0x270c09f803f02cb) (w 0x4fe2818116807f 0x4ac08e8fa301c9 0x25c61f8b2b093a 0x1c0c17f8225019a)) (q (w 0x2c4426580690e22 0x26143d38749081a 0x1aac1b6813f139e 0x274401785031386) (w 0xb1c0ab800d007e 0xfe029810b138a 0x1a601f804702c1 0x2352085c047007d)))) (q (q (q (w 0x25cc24f89f9031a 0x14c034810b13c6 0x39940744053807e 0x14c02380b880d3) (w 0x2552023c00d007e 0x275401f820b023e 0x27fc00680470226 0x82c4a9403f808e)) (q (w 0x3402c810e808f 0x274402c802e80a7 0xfc006805302ca 0x1d6008807480a7) (w 0xd541ba86c7104d 0x258c387836d118a 0x1774105895100ea 0xd1407e40758112))) (q (q (w 0x3403c80df00ea 0x57a03ac5dd0e56 0x43409a40d781ae 0x388c1ca81911012) (w 0x8344ba8a99092a 0x1cac022873b0106 0x2172041c20b01ae 0x17fc00a839f0972)) (q (w 0x13dc560819b14f6 0x124008870f0bba 0x1774395897d0e1e 0x20c047820b01ae) (w 0x14c03a80890bbe 0x11401f801f0d56 0x12602289728023 0x392008c01102c2))))) (q (q (q (q (w 0x34105807580d2 0x20c0a080348107 0x4405c8089137e 0x7c355805300f2) (w 0x2752008c03f001a 0xfc008815701ba 0x7e28182c48023 0x316404e83cb002a)) (q (w 0xd6281807b0916 0x257a01fc01100b6 0x20e01f80538416 0x20c044c20b01dd) (w 0x20e0068011099a 0x1dec398836d02b1 0xfc027817b001a 0x34008805b0046))) (q (q (w 0xc6018832c807f 0x1dec008808f8212 0x35c0d783e081af 0x1cc4041803f1372) (w 0x4402d801d099a 0x1cc40ac403f801a 0x5ec00686ab0ef6 0x16c0068023008a)) (q (w 0xc2041c03f0022 0xc6008877b201a 0xc409d818d0c7d 0x133401f80831362) (w 0x34008805b003a 0x122c04e8b908063 0x82c4b287b10d1e 0x14c00681190a06)))) (q (q (q (w 0x7401a8118807f 0x4402d8031001a 0x283c1888f92806b 0x4ca029c00d0046) (w 0x20e2818f750766 0x20c0818053025d 0x464281817b0032 0x4402d800d003a)) (q (w 0x8c01f803500f6 0x16c00e80310232 0x45a01ac00d0022 0x1334090895718f6) (w 0x4ba01fc6ab001a 0x20c08189331f26 0x5ec281807b0032 0x1fe066807e80a7))) (q (q (w 0xd41058053007d 0xc408c80230a06 0x34008805b003a 0x25fa029ca91006b) (w 0x7408c80130036 0x61c0264013801a 0x3463c814f0037 0x2ac0bf80ca809b)) (q (w 0x13428189ef1422 0x16c006801d0232 0x25f406880ca8157 0x16c281802312e2) (w 0x13c00d800d0022 0x134055801100b6 0x46401a80530026 0x4402d801d0062)))))) (q (q (q (q (q (w 0x231a009c059001a 0x3200dc0cd0136 0x3340de40318112 0x23c4df40359706) (w 0x740098031005e 0x44266805b001a 0xc402283e08063 0x16c26687310026)) (q (w 0xd2009c00d0022 0x140c043817b0206 0x2564266800d0cde 0x34009866f043a) (w 0x1ec008805b099a 0x4e00980490416 0x11c018c10718a1 0x228c0bb822e806b))) (q (q (w 0x13603088c48093 0x4c266809f0242 0x82c00680350c0a 0x1e0038012806b) (w 0x13e14f81150541 0x30a029c08b0019 0x15d402984f10946 0xc0403282370f12)) (q (w 0x2cec01580df009e 0x28e407981730192 0xa1425886050026 0x27c0538035068a) (w 0x22b2029c0350c0a 0x2cac12f80cd165e 0x5247ba8b251316 0x340718e8100e6)))) (q (q (q (w 0x402c18789d10a0e 0x1814009830f02de 0x340748031006a 0x18631a80ca80b7) (w 0xcf40718bc70029 0x16b401981b916ce 0x141c04e8725006a 0x4c07b80970d1e)) (q (w 0x1840a489d10c0a 0x16c4e783110a0e 0xd401880591386 0x6e4019405b801a) (w 0x398415c8a0f019a 0x16b404f830f004e 0x285c0078507050a 0x12c41b68163000e))) (q (q (w 0x8c01a86050026 0x1c46f800d00b6 0x181402d802302c6 0xd4006836d0962) (w 0x94153402780a6 0xce14282a1053e 0x8c4be8005118d 0x9c022800d0026)) (q (w 0xd60138a910c0a 0xd4013803112d9 0xdc4bf4027808a 0x34142802f137e) (w 0x1b40f282ee8063 0x29c4b5896d092e 0x73c04f80310e76 0x3d463c4035801a))))) (q (q (q (q (w 0x26fc4bf89d10102 0x3ca201bc00d005e 0x1ac4133903101b6 0x3144b684971782) (w 0x1cec053808512d6 0x1d5c01a86ab006e 0x1a7201ac5ad013e 0x7240328253046e)) (q (w 0x684078819b0146 0x2dc40dc89ad0d8a 0x41a280c91676 0xd4196815504ba) (w 0xbc302801300f6 0x60068285004e 0xe7c0178127137d 0x9c00083cf0422))) (q (q (w 0xd600686050026 0x363407084a91dc9 0x13ec03d8d8315e6 0x9c00083cf01ba) (w 0x54c6ba8056806f 0xf3c27d800d005e 0xf3c5798035006e 0x9c00084fb00f6)) (q (w 0x2e044a84001808a 0x9c000820b1296 0x3332009c6050026 0x340138001005e) (w 0x9c009832c805f 0x82c3504013805e 0x11401380010026 0x41c1ae80088027)))) (q (q (q (w 0x1ec1e78af309f6 0x4009808d09f6 0x48c05d40018c0a 0x15ec2bb88211092) (w 0x18c019833f18d6 0x36c403b85e10622 0x260028285013e 0x27e44b989f1000d)) (q (w 0x2446340078002 0x8c003800502c6 0x25e2002c4b1001a 0x340ec80d100c2) (w 0x12c4109897f0a0e 0x57407688d28013 0x282009c0590a0e 0x51c0de804319be))) (q (q (w 0x2cac067809f02d2 0x80c1c840278622 0x33c013837f171e 0x2d5c0b180250026) (w 0xa1404f807f1656 0x1c00483110a0e 0x26258800d0046 0x27413b858d1a59)) (q (w 0x31bc31885190202 0x400281570012 0x8c00380590a0e 0x17a002c4b1001a) (w 0x237c4998e611cd2 0x25f414285e1013e 0x33c1c88a388013 0x237c59580f31cd2)))))))) (q (q (q (q (q (q (w 0x55c0bd8933037a 0x3c03f85e10012 0x1c002815512fa 0x141c14284b1013e) (w 0x16022800d0046 0xdfc0b48b250379 0x8740dc81c904a6 0x2d5c0cd802515f6)) (q (w 0x27c16883111706 0xd8c4e3807b0a0e 0xa144b685e10bb2 0x2e402c81430c62) (w 0x4e0068001000a 0xa142f0809f0181 0x4c4e780710116 0xd8c4e384b112da))) (q (q (w 0x1640a186310bb2 0x400280b9050a 0x2a44002c045001a 0x9e04f804c8027) (w 0x122c4cd8dcb07dd 0x27401381570202 0x44b2803f12be 0x141c0068023000a)) (q (w 0x82c009807b00b2 0x9e10581208027 0x11c00680050026 0x51c2aa4005800a) (w 0x18ec21085830b02 0x3ef459c8a1f06f2 0x4e1a28311013e 0x1a340cc87ff0249)))) (q (q (q (w 0xcc07380a91fa2 0x27c003820d1986 0x15f439d87871dc2 0x3ac3468b38800f) (w 0x252c0c283111a32 0x3b84338800712b2 0x27c2be8b2702c6 0x1cec01184b10002)) (q (w 0x20c081402f801a 0x5ec00d81bd0032 0x1ec28384b10026 0x140178157005e) (w 0x5ec00f86928033 0x2ce404e848b0a6a 0x252c01f831112be 0x1401781570032))) (q (q (w 0x6602280590a0e 0x3cc0ab817b0379 0x25f403f8e3d0012 0x48400781550a0e) (w 0x21c022800d0046 0x3400280010032 0x112405940098416 0x287c5528659026e)) (q (w 0x1644e18fbd1656 0x271c2588285068a 0x1402383110e76 0x3e00482c70012) (w 0x3c00280d50115 0x24163800d0012 0x16006800f004e 0x5f40ab80450061))))) (q (q (q (q (w 0x187c4fd89650496 0x4002800b137e 0x29c4b94009801a 0x2542007c09f12b2) (w 0x19c40078111000e 0x42be8b27039e 0x1cec3ab800d000a 0x4c1f040078012)) (q (w 0x1c0ab80ef003a 0x3400480050e62 0x15f42128c88800f 0x39841a9400f868a) (w 0x38f407981bd019a 0x19cc0bd8a7f050a 0x48412e800d001e 0x1c19680870496))) (q (q (w 0x24002800d0002 0x602003c20b008a 0x27c3b0854d0a7a 0xd141888b810e76) (w 0x1c00285d68013 0x35b47ae878a801f 0x28d42a08fa1183a 0x3ec0788b2b0146)) (q (w 0x26b404f8b090342 0xa140dd80c9138e 0x27441a2802b138a 0x4002800b000e) (w 0x19ec09c4013801a 0x3c009811b1396 0x271414281bb0192 0x34000800b13a2)))) (q (q (q (w 0x3ea009c005000e 0x26b40dd80130c62 0xd1414289c5138e 0x14005800713a2) (w 0x3c013800d0002 0x11412e4007801a 0x14003800f065a 0x91469387da800b)) (q (w 0xcfc101881f084e 0x5bc76a80cf06fe 0x36c4504809f01d2 0x2cac01289fb050a) (w 0x1e407f8a1d16ae 0x1426680e50002 0x14258815b001a 0x2e0c58007801a))) (q (q (w 0x3e646ba803b09c1 0x1425184f1020e 0x132005c00b12fa 0x1c005809f025a) (w 0x237a007c005099a 0x1c00284cd01aa 0x376c02a8a628027 0x1a143be81e300de)) (q (w 0x177c2ec86e500fa 0x2bc05b806701a6 0x202c78e80ad0006 0x39ec40d88db0fba) (w 0x1c4446a81bb01f2 0x2c2402783010026 0x3540648e3d0056 0x13c42588285068a)))))) (w 0x2c06f809f0946 0x1426680070002 0x3801e 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1892405),(1,64382384263915621317009461),(2,1753141),(3,7859177766592738820149),(4,314474552821446646914072633397),(5,64382384263915621317083189),(6,983093),(7,64382384263927166659207221),(8,56081536172085),(10,14631420108),(11,52),(16,1139528917520580756),(20,37936842579973),(21,34088551882759),(22,15101255893),(28,71335072380426778801750036),(30,2576128492272010140842450311618589),(34,193),(36,5030572429837740181384016993624080),(37,549493036313665555),(39,25389656059914327735590918),(40,1139534415615680711),(44,1876181),(46,8486511146750425432148),(52,38085627817282958275305525),(53,4612068861783472250909),(58,55010773916955041872748597),(60,17114521721),(61,137),(62,2576138397908276654106627203833902),(72,172881056776406533624432470223591431307270),(73,16174997711),(74,1008859097451700277),(75,14295408774),(76,562996686356914205),(79,67),(81,35738087759892),(82,1013430877068910752),(88,8855473088856117289024),(90,8486529200182671515712),(95,7084112720991428730933),(99,954863183070994486),(100,571992890495377453),(106,4685860340027999297565),(111,8523702337),(114,819724409534857270),(116,69277353426972),(120,3394588265863916740661),(122,8449171789044414685237),(125,17614360279953314336466140217632792622),(127,864760405808562240),(130,1085491220020125856),(148,30240126902292),(150,4686035991959009943605),(152,1085493418774864008),(156,2576138397908276654106627203776556),(158,120406322233476),(162,9335137992517187461280),(165,1085491219751534728),(166,1080987620056367188),(168,9445872500154973216928),(179,4686035995257544810525),(182,2576168109073571728066999792934916),(185,4685909879623900373021),(194,117110202990646),(201,614083246332722370075753087029),(208,3173222820734921252885),(221,572013781216280623),(247,454910295165779973),(261,183),(265,105559827841088),(273,1013432525932642388),(278,562996687028002845),(310,414377898989232148),(320,549710667369788644338594611334),(342,1013409977488539702),(423,76167344708617620161298516),(426,864791188107345973),(442,819701865049923605),(483,4685941425712012869679),(580,382838957366747165),(762,9445872500154771898583),(788,544994935452770372),(790,21103644581454906052675932435790618668),(852,864759853636649013),(946,15101255878),(1005,1823994134176776196),(1082,9076811514592278274198),(1132,981897982156128310),(1293,8855473083358559150134),(1342,123709958094993),(1387,4686017992406457778224),(1388,262470492037476332793191841836),(1398,6715051738727738425397),(1410,15101255815),(1424,292763115857379348),(1429,32989040254996),(1438,572025878327337013),(1466,571992890495377446),(1469,436895898602479645),(1591,9371981942711529709673),(1619,73752924623210412411895941),(1627,572019281996062790),(1699,1139543211977179296),(1822,571992890495377430),(1841,382841706011574301),(1842,382841706145816605),(1853,14905446628856040955950),(1898,436884902144081949),(1910,10805313564),(1948,8486529194685113376822),(1996,139102516822221),(2002,17614238568164229386743457245607403566),(2043,1157564208629153856),(2057,9482765964655509372982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2516497 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2c8412d80cd0091 0x242009c00d0e62 0x842ec80970082 0xd0400981851f32) (w 0x5bc76a837f068e 0x258c08388c506aa 0x37c007800312b2 0x13c400084cd0016)) (q (w 0xe00380050946 0x2552005c02d12dd 0xb404a400f855a 0x35471e802b009e) (w 0x13342588285068a 0xc005800f000a 0x1c2588005099a 0x3c47d28b2a8007))) (q (q (w 0x1f434288cd0342 0xa1406f809f0376 0x141a284cd01aa 0x400180d511aa) (w 0x2542003c005099a 0x1e001800715da 0x13340038075137d 0x34001800500f2)) (q (w 0x5b2005c8c7000f 0x1b6c31680290742 0x2dec094857f097a 0x2c06c803d0a8a) (w 0x25fc4ba84cd013e 0x25ac4a5800500f2 0x1e0068003000e 0xe8425d84210c51)))) (q (q (q (w 0x126c025874115b2 0x3ec73d81ef0fb6 0x18344668b2b0146 0x64c09c80cd0d0a) (w 0x37c001809f0e62 0xa141e38b750192 0x3cc1a2802b0022 0x3540038eed1c7a)) (q (w 0x2e00284cd001a 0x404c231825f15ad 0x29f40a885cd1146 0x1d940bd859500a2) (w 0x13dc2668011001a 0x2c4b1800512aa 0x32dc4b8400b800e 0x25e437386f3194e))) (q (q (w 0x351c05e8875027a 0x64c53e8281014a 0x343988b0500a2 0x16540bd810709ee) (w 0x25bc4be8765077a 0x133400380110016 0x1a407f4007800a 0x1c005c9bf01ca)) (q (w 0x1334001800d00f2 0x8b44624007800a 0x14266812d12a2 0x3c354896a801f) (w 0xc00580070006 0x340028079099a 0x1e02c88d28007 0x23340dd80df01f5))))) (q (q (q (q (w 0xa140068631000e 0x142668173068a 0xc000817311aa 0x1d940288104800f) (w 0x18cc46f88d111b6 0x133400680030022 0xd3a005ceed000a 0x4431986310912)) (q (w 0xc3c00284cd001a 0x399402e400f80f6 0x512009c00d0002 0x13340a6822302f6) (w 0x3c0098e65005a 0x1426680110c66 0xc003800b001a 0xdd41aa826c8017))) (q (q (w 0x3ce402c8951018e 0x3e000800d0006 0x3c4aa90130be9 0x1ec098809311b2) (w 0x3ce450d863309f6 0x34005895912c6 0x2e00180050002 0x231c2a280d90071)) (q (w 0x18c41098663050a 0x405880b512e6 0x3fdc2fa400f801a 0x4c400a800f12de) (w 0x2c427d807b0126 0x2c4a5897d016a 0xc00680050002 0x1744eb80088017)))) (q (q (q (w 0x14266800d0002 0x236c08280048013 0x18cc7768b3d0a6a 0x14266800d0022) (w 0x14d40b3400f8012 0x2640a6817b020a 0x443198009001e 0x1c0068005099a)) (q (w 0x2312003c00b0006 0x25540a5839f00d6 0x1ec02c895101ea 0x1c79c8a1b09f6) (w 0xc0068001000a 0x2fc10940078016 0x1c4b9894b0c62 0xc000800d0016))) (q (q (w 0x133473180e8800f 0x26fc142800d000a 0x39407f8c6f00b2 0x13340008003000e) (w 0x114006800500f2 0x170416 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h44 h58 h59 h64 h76 h78 h79 h92 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,Z4156,Z1076,Z1076⟩,(R u37 (R Z1888 u5 5) 37),Z2592⟩,⟨⟨(R Z269 u5 5),Z3820,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1232,(R u100 Z2049 100),Z2814⟩,⟨⟨(R u76 Z542 76),Z4007,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1501,Z2261,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z813 79),Z4081,(R u79 Z813 79),(R u79 Z813 79)⟩,(R u92 Z1637 92),Z2394,Z3231⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3525,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2639⟩,⟨⟨Z400,Z3901,Z400,Z400⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2086,Z2852⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4028 u20 20),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1521,(R u101 Z2304 101),(R u121 Z3028 121)⟩,⟨⟨Z903,Z4097,Z903,Z903⟩,Z1729,(R u79 Z2424 79),Z3263⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),(R (R Z3943 u20 20) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1381,Z2164,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z681,Z4045,Z681,Z681⟩,Z1557,Z2340,(R u57 Z3117 57)⟩,⟨⟨(R Z959 u20 20),Z4124,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1784,Z2464,Z3307⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3746,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1203 u20 20),Z2009,Z2778⟩,⟨⟨(R Z483 u12 12),(R Z3960 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u92 (R u76 Z1437 76) 92),Z2218,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z773 79),Z4062,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1592,Z2366,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u92 Z1029 92),Z4140,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u100 Z1846 100),Z2547,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1081 21),Z4160,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1894 101),Z2604⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3824,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1245 57),Z2053,Z2829⟩,⟨⟨(R u76 Z546 76),Z4014,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1507,(R u76 Z2265 76),(R u121 Z2974 121)⟩,⟨⟨Z823,Z4085,Z823,Z823⟩,(R u92 Z1650 92),(R Z2408 u15 15),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R u101 Z1933 101),(R Z2644 u116 116)⟩,⟨⟨Z404,Z3905,Z404,Z404⟩,(R u92 Z1328 92),(R u121 Z2102 121),Z2858⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4032 u20 20),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1530,(R u101 Z2313 101),(R u121 Z3038 121)⟩,⟨⟨Z922,Z4101,Z922,Z922⟩,(R Z1735 u36 36),(R u79 Z2428 79),Z3294⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),(R Z3947 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1422 92),Z2168,Z2893⟩,⟨⟨Z690,Z4049,Z690,Z690⟩,Z1566,Z2344,(R u121 Z3132 121)⟩,⟨⟨Z971,Z4128,Z971,Z971⟩,(R u100 Z1796 100),Z2478,Z3314⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3753,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1216,Z2025,Z2793⟩,⟨⟨(R u76 Z499 76),Z3984,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1449 21),Z2222,(R u121 Z2931 121)⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,(R u79 Z1598 79),Z2376,Z3198⟩,⟨⟨(R u21 Z1052 21),Z4144,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u100 Z1866 100),Z2557,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1085 21),Z4164,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2613⟩,⟨⟨(R u79 Z335 79),Z3866,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),Z2057,Z2838⟩,⟨⟨(R u79 Z551 79),(R Z4019 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1513,(R u100 (R u76 Z2269 76) 100),(R u121 Z2978 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4089,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2413,Z3245⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3612,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z2649⟩,⟨⟨(R u1 Z414 1),Z3910,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1353,Z2117,Z2863⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,Z1541,(R u101 Z2322 101),Z3052⟩,⟨⟨Z929,Z4116,Z929,Z929⟩,(R u100 Z1752 100),Z2439,Z3298⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2766⟩,⟨⟨Z466,(R Z3952 u78 78),Z466,Z466⟩,(R u92 (R u76 Z1426 76) 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2908 u116 116)⟩,⟨⟨(R u79 Z751 79),Z4054,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z1579 u15 15),Z2348,(R u121 Z3144 121)⟩,⟨⟨Z982,Z4132,Z982,Z982⟩,(R u100 Z1800 100),Z2485,Z3318⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3765,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1221,(R Z2034 u36 36),Z2797⟩,⟨⟨(R Z510 u78 78),Z3989,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u85 Z1475 85),(R u76 Z2253 76),(R u121 Z2935 121)⟩,⟨⟨Z797,Z4071,Z797,Z797⟩,Z1609,(R Z2380 u78 78),Z3206⟩,⟨⟨(R u85 Z1061 85),Z4148,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R (R u100 Z1870 100) u116 116),(R (R Z2565 u58 58) u178 178),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),(R u37 Z1908 37),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z349 u69 69),Z3872,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1282,(R u57 Z2070 57),Z2842⟩,⟨⟨(R u79 Z557 79),(R Z4024 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1517,(R u37 Z2284 37),(R u121 Z2982 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4093,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),(R u79 Z2417 79),Z3259⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),Z1957,Z2700⟩,⟨⟨(R Z429 u137 137),Z3915,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u79 Z657 79),Z4041,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1550 u78 78),Z2332,Z3105⟩,⟨⟨Z936,Z4120,Z936,Z936⟩,Z1758,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3302⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,(R u101 Z1996 101),Z2770⟩,⟨⟨Z478,(R Z3956 u78 78),Z478,Z478⟩,(R u92 (R u76 Z1432 76) 92),Z2201,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z757 79),Z4058,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u79 Z1587 79),Z2354,Z3166⟩,⟨⟨(R u92 Z1017 92),Z4136,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1810,(R u57 Z2490 57),Z3323⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3800,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1226,Z2045,Z2806⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3998,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u85 Z1490 85),(R u100 Z2257 100),(R u121 Z2939 121)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4075,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2385,Z3210⟩,⟨⟨(R u85 Z1066 85),Z4152,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1878 37),(R Z2588 u116 116),Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1077 21),Z4157,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1889 101),(R Z2593 u116 116)⟩,⟨⟨(R Z270 u5 5),Z3821,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,(R u100 Z2050 100),Z2815⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4008,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1503,(R u76 Z2262 76),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z820 76),Z4082,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u92 Z1639 92),Z2399,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,(R u85 Z1110 85),(R u37 Z1914 37),(R Z2641 u116 116)⟩,⟨⟨Z401,Z3902,Z401,Z401⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2093 121),Z2853⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R Z4029 u20 20),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1524,(R u101 Z2307 101),(R u121 Z3029 121)⟩,⟨⟨(R Z906 u20 20),Z4098,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1730,Z2425,Z3291⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1158 85),(R u37 Z1969 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),(R Z3944 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1384,Z2165,Z2887⟩,⟨⟨Z683,Z4046,Z683,Z683⟩,Z1558,Z2341,(R u57 Z3118 57)⟩,⟨⟨Z967,Z4125,Z967,Z967⟩,Z1785,Z2472,Z3310⟩⟩,⟨⟨⟨Z173,Z3747,Z173,Z173⟩,(R Z1205 u20 20),Z2011,Z2790⟩,⟨⟨(R u76 Z488 76),(R Z3981 u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 (R u76 Z1439 76) 92),Z2219,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z774 79),Z4063,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u79 Z1595 79),Z2367,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z1038 u116 116),Z4141,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u100 Z1849 100),Z2548,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1082 21),Z4161,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1895 101),Z2606⟩,⟨⟨(R u79 Z331 79),Z3825,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1248 57),(R u100 Z2054 100),Z2830⟩,⟨⟨(R u76 Z547 76),Z4016,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1510,(R u100 Z2266 100),(R u121 Z2975 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4086,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1656,Z2409,(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,(R u101 Z1934 101),(R Z2645 u116 116)⟩,⟨⟨Z405,Z3907,Z405,Z405⟩,Z1331,(R u121 Z2106 121),Z2859⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4033 u20 20),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1533,(R u101 Z2316 101),(R u121 Z3039 121)⟩,⟨⟨Z924,Z4102,Z924,Z924⟩,(R u100 Z1749 100),Z2429,Z3295⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z2753⟩,⟨⟨Z455,(R Z3948 u78 78),Z455,Z455⟩,(R u92 (R u76 Z1423 76) 92),Z2169,Z2894⟩,⟨⟨(R Z692 u142 142),Z4050,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1571,Z2345,(R u121 Z3137 121)⟩,⟨⟨Z972,Z4129,Z972,Z972⟩,(R u100 Z1797 100),Z2482,Z3315⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3755,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1217,Z2026,Z2794⟩,⟨⟨(R u76 Z500 76),Z3986,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1456 21),Z2250,(R u121 Z2932 121)⟩,⟨⟨Z791,Z4068,Z791,Z791⟩,(R u79 Z1599 79),(R Z2377 u78 78),Z3199⟩,⟨⟨(R u21 Z1057 21),Z4145,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R (R u100 Z1867 100) u116 116),Z2560,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u150 150),Z4165,(R Z1102 u150 150),(R Z1102 u150 150)⟩,Z1905,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z336,Z3868,Z336,Z336⟩,(R u121 Z1274 121),Z2061,Z2839⟩,⟨⟨Z554,(R Z4020 u20 20),Z554,Z554⟩,Z1514,Z2276,(R u121 Z2979 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4090,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2414,Z3246⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R u101 Z1939 101),Z2652⟩,⟨⟨(R u1 Z415 1),Z3911,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1358,Z2135,Z2869⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4037,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1544,Z2325,(R u92 Z3091 92)⟩,⟨⟨Z930,Z4117,Z930,Z930⟩,(R u100 Z1753 100),Z2444,Z3299⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u101 Z1987 101),Z2767⟩,⟨⟨Z469,(R Z3953 u78 78),Z469,Z469⟩,(R u92 (R u76 Z1428 76) 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2909⟩,⟨⟨(R u79 Z753 79),Z4055,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u79 Z1582 79),Z2349,(R u121 Z3150 121)⟩,⟨⟨Z983,Z4133,Z983,Z983⟩,(R u100 Z1801 100),Z2486,Z3319⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3769,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1222,(R u100 Z2042 100),Z2802⟩,⟨⟨Z512,Z3991,Z512,Z512⟩,(R u85 Z1478 85),(R u100 Z2254 100),(R u121 Z2936 121)⟩,⟨⟨(R (R Z798 u12 12) u15 15),Z4072,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,Z1614,(R Z2381 u78 78),Z3207⟩,⟨⟨(R u85 Z1062 85),Z4149,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1873 37),(R (R Z2566 u58 58) u178 178),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z369,(R Z3896 u78 78),Z369,Z369⟩,Z1288,(R u57 Z2074 57),Z2849⟩,⟨⟨Z558,(R Z4025 u20 20),Z558,Z558⟩,Z1518,(R u37 Z2287 37),Z2998⟩,⟨⟨Z883,Z4094,Z883,Z883⟩,(R u101 (R u65 Z1703 65) 101),(R u79 Z2418 79),Z3260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),Z1958,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3916,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2142 u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u79 Z660 79),Z4042,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1552 u78 78),Z2333,(R u57 Z3106 57)⟩,⟨⟨Z954,Z4121,Z954,Z954⟩,Z1763,(R (R Z2459 u64 64) u176 176),Z3304⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R u101 Z1997 101),Z2771⟩,⟨⟨Z479,(R Z3957 u78 78),Z479,Z479⟩,(R u92 (R u76 Z1434 76) 92),Z2207,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z761 79),Z4059,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1588,Z2356,Z3168⟩,⟨⟨(R u92 Z1020 92),Z4137,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1811,Z2511,Z3325⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3810,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1227,Z2046,Z2811⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4000,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u85 Z1493 85),(R u100 (R u76 Z2258 76) 100),(R u121 Z2940 121)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4076,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,(R (R Z1630 u64 64) u160 160),Z2387,Z3211⟩,⟨⟨(R u85 Z1068 85),Z4153,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1879 37),(R Z2589 u116 116),Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1078 21),Z4158,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1890 101),Z2594⟩,⟨⟨Z285,Z3822,Z285,Z285⟩,(R u57 Z1239 57),Z2051,Z2823⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4010,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1504,(R u100 Z2263 100),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z821 76),Z4083,(R u76 Z821 76),(R u76 Z821 76)⟩,(R u92 Z1643 92),(R Z2404 u15 15),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R Z1931 u166 166),(R Z2642 u116 116)⟩,⟨⟨Z402,Z3903,Z402,Z402⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2096 121),Z2855⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4030 u20 20),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1525,(R u101 Z2310 101),(R u121 Z3036 121)⟩,⟨⟨Z920,Z4099,Z920,Z920⟩,Z1732,(R u79 Z2426 79),Z3292⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z447 65),(R Z3945 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1393,Z2166,Z2888⟩,⟨⟨Z684,Z4047,Z684,Z684⟩,Z1560,Z2342,(R u57 Z3124 57)⟩,⟨⟨Z968,Z4126,Z968,Z968⟩,(R Z1787 u36 36),Z2475,Z3312⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3749,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1214,Z2019,Z2791⟩,⟨⟨(R u76 Z489 76),(R Z3982 u20 20),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 (R u76 Z1440 76) 92),Z2220,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z775 79),Z4064,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u79 Z1596 79),Z2369,Z3187⟩,⟨⟨(R u21 Z1046 21),Z4142,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u100 Z1855 100),Z2551,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3495,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1083 21),Z4162,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1896 101),Z2607⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,(R u57 Z1251 57),(R u100 Z2055 100),Z2832⟩,⟨⟨(R u76 Z548 76),(R Z4017 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1511,(R u100 (R u76 Z2267 76) 100),(R u121 Z2976 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4087,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1659,Z2411,Z3239⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z2646⟩,⟨⟨Z406,Z3908,Z406,Z406⟩,Z1339,(R u121 Z2109 121),Z2860⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4034,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,Z1537,(R u101 Z2317 101),(R u121 Z3040 121)⟩,⟨⟨Z925,Z4114,Z925,Z925⟩,(R u100 Z1750 100),Z2435,Z3296⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R Z1983 u167 167),Z2764⟩,⟨⟨Z459,(R Z3950 u78 78),Z459,Z459⟩,(R u92 Z1424 92),Z2170,(R Z2906 u116 116)⟩,⟨⟨(R Z694 u142 142),Z4051,(R Z694 u142 142),(R Z694 u142 142)⟩,(R Z1574 u15 15),Z2346,(R u121 Z3138 121)⟩,⟨⟨Z980,Z4130,Z980,Z980⟩,(R u100 Z1798 100),Z2483,Z3316⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3756,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1218,Z2027,Z2795⟩,⟨⟨(R u76 Z501 76),Z3987,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u21 Z1461 21),(R u100 Z2251 100),(R u121 Z2933 121)⟩,⟨⟨Z792,Z4069,Z792,Z792⟩,Z1606,(R Z2378 u78 78),Z3204⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4146,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R (R u100 Z1868 100) u116 116),(R (R Z2562 u58 58) u178 178),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1103 85),Z4166,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1906 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u79 Z343 79),Z3870,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1277 121),Z2064,Z2840⟩,⟨⟨(R u79 Z555 79),(R Z4021 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1515,(R u37 Z2278 37),(R u121 Z2980 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4091,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),(R u79 Z2415 79),Z3252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),(R u101 Z1940 101),Z2658⟩,⟨⟨(R u1 Z420 1),Z3913,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2872⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4039,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R Z1547 u78 78),Z2329,(R u92 Z3097 92)⟩,⟨⟨Z932,Z4118,Z932,Z932⟩,(R u100 Z1754 100),Z2450,Z3300⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,(R u101 Z1988 101),Z2768⟩,⟨⟨Z476,(R Z3954 u78 78),Z476,Z476⟩,(R u92 (R u76 Z1430 76) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2910 u116 116)⟩,⟨⟨(R u79 Z755 79),Z4056,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1583,Z2351,Z3155⟩,⟨⟨Z985,Z4134,Z985,Z985⟩,Z1808,Z2487,Z3321⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3773,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1223,(R u100 Z2043 100),Z2803⟩,⟨⟨Z528,Z3992,Z528,Z528⟩,(R u85 Z1481 85),Z2255,(R u121 Z2937 121)⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4073,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,Z1620,Z2382,Z3208⟩,⟨⟨(R u85 Z1064 85),Z4150,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1874 37),(R (R Z2567 u58 58) u178 178),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2633⟩,⟨⟨(R Z376 u136 136),Z3899,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1305,(R u57 Z2076 57),Z2850⟩,⟨⟨(R u76 Z592 76),(R Z4026 u20 20),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1519,(R u37 Z2290 37),(R u121 Z3026 121)⟩,⟨⟨Z900,Z4095,Z900,Z900⟩,(R u101 (R u65 Z1704 65) 101),Z2420,Z3261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1154 u151 151),(R u37 Z1959 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),(R Z3941 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1372 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4043,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1553,Z2335,(R u57 Z3111 57)⟩,⟨⟨Z956,Z4122,Z956,Z956⟩,Z1765,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3305⟩⟩,⟨⟨⟨Z139,Z3742,Z139,Z139⟩,Z1197,(R u101 Z1998 101),Z2776⟩,⟨⟨(R Z480 u12 12),(R Z3958 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1435 92),Z2214,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z768 79),Z4060,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u79 Z1589 79),Z2358,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u92 Z1026 92),Z4138,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1817,(R u121 Z2516 121),Z3326⟩⟩,⟨⟨⟨Z261,Z3816,Z261,Z261⟩,Z1228,Z2047,Z2812⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4002,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1496,(R u76 Z2259 76),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z811 79),Z4077,(R u79 Z811 79),(R u79 Z811 79)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2388,Z3225⟩,⟨⟨(R u85 Z1073 85),Z4154,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1882 37),(R Z2590 u116 116),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3471,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1080 21),Z4159,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1891 101),Z2600⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,(R u57 Z1242 57),Z2052,Z2824⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4012,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1506,(R u100 (R u76 Z2264 76) 100),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z822 76),Z4084,(R u76 Z822 76),(R u76 Z822 76)⟩,(R u92 Z1644 92),(R Z2406 u15 15),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R Z2643 u116 116)⟩,⟨⟨Z403,Z3904,Z403,Z403⟩,(R u92 Z1325 92),(R u121 Z2100 121),Z2856⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4031 u20 20),(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,Z1527,(R u101 Z2311 101),(R u121 Z3037 121)⟩,⟨⟨Z921,Z4100,Z921,Z921⟩,(R Z1734 u36 36),(R u79 Z2427 79),Z3293⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z449 65),(R Z3946 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1421 92),Z2167,Z2889⟩,⟨⟨Z687,Z4048,Z687,Z687⟩,Z1562,Z2343,Z3129⟩,⟨⟨Z969,Z4127,Z969,Z969⟩,(R Z1788 u36 36),Z2477,Z3313⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3752,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1215,Z2020,Z2792⟩,⟨⟨Z495,Z3983,Z495,Z495⟩,(R u92 Z1442 92),Z2221,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z776 79),Z4065,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1597,Z2372,Z3193⟩,⟨⟨(R u21 Z1050 21),Z4143,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R (R u100 Z1865 100) u116 116),Z2553,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1084 21),Z4163,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u101 Z1898 101),Z2610⟩,⟨⟨(R u79 Z334 79),Z3865,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1265 121),(R u100 Z2056 100),Z2837⟩,⟨⟨(R u79 Z550 79),(R Z4018 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1512,(R u76 Z2268 76),(R u121 Z2977 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4088,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),(R u79 Z2412 79),Z3240⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2648⟩,⟨⟨(R u1 Z408 1),Z3909,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,Z2112,Z2862⟩,⟨⟨(R u76 Z613 76),Z4035,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1539,(R u101 Z2320 101),(R u121 Z3041 121)⟩,⟨⟨Z927,Z4115,Z927,Z927⟩,(R u100 Z1751 100),Z2437,Z3297⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2765⟩,⟨⟨Z465,(R Z3951 u78 78),Z465,Z465⟩,(R u92 Z1425 92),Z2188,(R Z2907 u116 116)⟩,⟨⟨(R Z695 u142 142),Z4052,(R Z695 u142 142),(R Z695 u142 142)⟩,(R Z1577 u15 15),Z2347,(R u121 Z3143 121)⟩,⟨⟨Z981,Z4131,Z981,Z981⟩,(R u100 Z1799 100),Z2484,Z3317⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3757,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1220,Z2031,Z2796⟩,⟨⟨Z505,Z3988,Z505,Z505⟩,(R u21 Z1462 21),Z2252,(R u121 Z2934 121)⟩,⟨⟨Z793,Z4070,Z793,Z793⟩,Z1608,(R Z2379 u78 78),Z3205⟩,⟨⟨(R u85 Z1060 85),Z4147,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R (R u100 Z1869 100) u116 116),(R (R Z2563 u58 58) u178 178),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1104 85),Z4167,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1907 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u79 Z344 79),Z3871,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1280 121),(R u57 Z2067 57),Z2841⟩,⟨⟨(R u79 Z556 79),(R Z4023 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1516,(R u37 Z2281 37),(R u121 Z2981 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4092,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2416,Z3258⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R (R Z2670 u20 20) u36 36)⟩,⟨⟨(R u1 Z421 1),Z3914,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2875⟩,⟨⟨(R u79 Z656 79),Z4040,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1549 u78 78),Z2330,(R Z3099 u116 116)⟩,⟨⟨Z934,Z4119,Z934,Z934⟩,Z1755,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3301⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3692,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,(R u101 Z1995 101),Z2769⟩,⟨⟨Z477,(R Z3955 u78 78),Z477,Z477⟩,(R u92 Z1431 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2911 u116 116)⟩,⟨⟨(R u79 Z756 79),Z4057,(R u79 Z756 79),(R u79 Z756 79)⟩,Z1586,Z2353,Z3158⟩,⟨⟨Z988,Z4135,Z988,Z988⟩,Z1809,Z2488,Z3322⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3774,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1224,(R u100 Z2044 100),Z2804⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,(R u85 Z1487 85),(R u76 Z2256 76),(R u121 Z2938 121)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4074,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2383,Z3209⟩,⟨⟨(R u85 Z1065 85),Z4151,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1875 37),Z2577,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u37 Z1912 37),Z2636⟩,⟨⟨Z386,(R Z3900 u20 20),Z386,Z386⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2080 57),Z2851⟩,⟨⟨(R u76 Z593 76),(R Z4027 u20 20),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1520,(R Z2299 u173 173),(R u121 Z3027 121)⟩,⟨⟨Z901,Z4096,Z901,Z901⟩,Z1712,(R u79 Z2421 79),Z3262⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z441 65),(R Z3942 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1375 92),Z2161,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z674,Z4044,Z674,Z674⟩,Z1554,Z2339,(R u57 Z3112 57)⟩,⟨⟨(R Z957 u20 20),Z4123,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1782,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3306⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3745,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1202,(R u101 Z2000 101),Z2777⟩,⟨⟨(R Z481 u12 12),(R Z3959 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 (R u76 Z1436 76) 92),Z2217,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z772 79),Z4061,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u79 Z1591 79),Z2361,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z1027,Z4139,Z1027,Z1027⟩,(R u100 Z1845 100),Z2541,Z3327⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3817,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1230,(R u100 Z2048 100),Z2813⟩,⟨⟨(R u76 Z541 76),Z4004,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1500,(R u100 Z2260 100),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z812 79),Z4078,(R u79 Z812 79),(R u79 Z812 79)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2390,Z3227⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z4155,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1885 37),(R Z2591 u116 116),Z3447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
