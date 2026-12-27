import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2714383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458065109076) (lf 57349) (lf 57349)) (lf 12282388647) (lf 17114587355) (lf 3522841)) (node (lf 1543675923) (lf 565315) (lf 68727060930661) (lf 3342667)) (node (lf 6509830173) (lf 6376005711) (lf 1153054011597390000) (lf 3375485)) (node (lf 12685025453) (lf 2040023) (lf 9445872513900345131228) (lf 15033172003))) (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 4228341787) (lf 1859683) (lf 3326247)) (node (lf 46730922074117) (lf 15369543813) (lf 130307497500845) (lf 3539287)) (node (lf 55528894341157) (lf 62128917192781) (lf 2023603) (lf 16644177936)) (node (lf 12819243183) (lf 14967087323) (lf 9445881518900173848766) (lf 15436415078))) (node (node (node (lf 11208351879) (lf 2031723) (lf 11208351879) (lf 11208351879)) (lf 8389107741) (lf 1099004218327990436) (lf 3522869)) (node (lf 47832446984211) (lf 1630405) (lf 140203907735759) (lf 3342691)) (node (lf 10847144907794593103878) (lf 6107603027) (lf 17114800375) (lf 131951596797976)) (node (lf 132503030833321) (lf 68725718556749) (lf 3162371) (lf 15772057652))) (node (node (lf 42333143965709) (lf 140200551866551) (lf 1108016365720846502) (lf 3522881)) (node (lf 119859250946194) (lf 1053962173398220994) (lf 62129722499121) (lf 3285391)) (node (lf 1433773) (lf 1531274456545656852) (lf 8255135803) (lf 1925148)) (node (lf 29140480991253) (lf 1826911) (lf 3326217) (lf 138550679928886)))) (node (node (node (node (lf 1106053) (lf 16644735060) (lf 1106053) (lf 1106053)) (lf 16711606453) (lf 17114587343) (lf 3326235)) (node (lf 12013756563) (lf 1614019) (lf 68727060930605) (lf 3342673)) (node (lf 15100813457) (lf 5302181903) (lf 811091) (lf 3473789)) (node (lf 15906218149) (lf 2040021) (lf 9335178535360133824700) (lf 1925283))) (node (node (node (lf 4630683653) (lf 131956428636256) (lf 4630683653) (lf 4630683653)) (lf 12550824091) (lf 1876069) (lf 3260715)) (node (lf 46732801122309) (lf 56630687948871) (lf 9298226494919463764140) (lf 3342685)) (node (lf 95119098552453) (lf 12396716465226540220432) (lf 1859763) (lf 11275534360)) (node (lf 16040452263) (lf 53332555817045) (lf 141304359002337) (lf 2031784))) (node (node (node (lf 7305658333200028598407) (lf 17046683755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 139100905971885) (lf 61029942616135) (lf 3473719)) (node (lf 12282159239) (lf 114362498449544) (lf 140203773452463) (lf 3457381)) (node (lf 127005875314855) (lf 14698586323) (lf 17114783975) (lf 286748)) (node (lf 3959857203) (lf 105181121531399715726983244) (lf 3252619) (lf 139650057355316))) (node (node (lf 9731956871) (lf 17114325175) (lf 9076870067985174806694) (lf 3260741)) (node (lf 85835946946058649289785356) (lf 7315529805) (lf 13577312605488510795824) (lf 3457393)) (node (lf 1925307) (lf 52232641372183) (lf 16980598971) (lf 17046683676)) (node (lf 1387137825643986964) (lf 69825498701911) (lf 3457297) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 125358687682646) (lf 1335431) (lf 1335431)) (lf 12148088985) (lf 53332690051105) (lf 3522845)) (node (lf 29138736029715) (lf 1613893) (lf 139104396091621) (lf 3473749)) (node (lf 417827) (lf 14966972615) (lf 2023669) (lf 3383707)) (node (lf 4228259887) (lf 1843353) (lf 1720444884832075838) (lf 12080971828))) (node (node (node (lf 1543577607) (lf 16644866148) (lf 1543577607) (lf 1543577607)) (lf 4094124061) (lf 59930162274341) (lf 3178801)) (node (lf 117110136283283) (lf 14430101703) (lf 62129856897071) (lf 3408225)) (node (lf 125906229502117) (lf 15101206733) (lf 16712114405) (lf 13087473688)) (node (lf 3288719377) (lf 51133398294557) (lf 141304224751857) (lf 12080144436))) (node (node (node (lf 1188959098322862084) (lf 139654083887216) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8523341883) (lf 61029808136231) (lf 3277119)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 3408231)) (node (lf 6715398561535624495238) (lf 14698569875) (lf 16577781943) (lf 12214255644)) (node (lf 12148170899) (lf 105181121531399715324264476) (lf 3350935) (lf 117659958689846))) (node (node (lf 927837190414786694) (lf 4228259873) (lf 909419) (lf 3260743)) (node (lf 999887088542466190) (lf 5167947789) (lf 132507192107217) (lf 3391859)) (node (lf 4094042157) (lf 1540282755446259734) (lf 2072701) (lf 12080930868)) (node (lf 12148056213) (lf 12913288357932669026382) (lf 3178773) (lf 15436636262)))) (node (node (node (node (lf 873787397950718084) (lf 131955757547606) (lf 873787397950718084) (lf 873787397950718084)) (lf 100067639099544) (lf 1585320401457250336) (lf 3326245)) (node (lf 15944596496389) (lf 11953868503918561476612) (lf 139104396091565) (lf 3408215)) (node (lf 1466531) (lf 8781650092566125265038) (lf 2007219) (lf 3506559)) (node (lf 4228243471) (lf 6241869907) (lf 9445881521099734106334) (lf 14228455508))) (node (node (node (lf 4764917767) (lf 16644882534) (lf 4764917767) (lf 4764917767)) (lf 4094074909) (lf 13134568224772871192612) (lf 3391797)) (node (lf 47830433718291) (lf 14430036103) (lf 69826438291503) (lf 3514795)) (node (lf 30239724199943) (lf 15101206673) (lf 16980549845) (lf 125354526933016)) (node (lf 7583703057) (lf 53332555767837) (lf 1157564759124410608) (lf 123157382692916))) (node (node (lf 11342520453) (lf 69823216705591) (lf 13208364209916567142438) (lf 3408193)) (node (lf 1270064574820999186) (lf 1695939) (lf 62129856913457) (lf 3539303)) (node (lf 792726454291169416) (lf 1531274456545771588) (lf 8523849851) (lf 15033171996)) (node (lf 6863008549520194945170) (lf 139103322218701) (lf 3547567) (lf 12214689846))) (node (node (lf 44533509398537) (lf 175926021685280) (lf 1958123) (lf 3195211)) (node (lf 999903581216882830) (lf 14832738501) (lf 1153054011731837104) (lf 3449251)) (node (lf 3020201997) (lf 1761493) (lf 14020088513050138345532) (lf 14227767331)) (node (lf 1396149973036711974) (lf 15101321423) (lf 3375385) (lf 16913031292))))) (node (node (node (node (node (lf 155653) (lf 14227955796) (lf 155653) (lf 155653)) (lf 12819292327) (lf 140202699579599) (lf 3162395)) (node (lf 1812127763) (lf 581699) (lf 62129722662989) (lf 3178833)) (node (lf 2214797329) (lf 7449747535) (lf 1007715) (lf 3391869)) (node (lf 15906250925) (lf 1761433) (lf 9445872513900345131196) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 94905178124558541550665754) (lf 6913040483) (lf 3162411)) (node (lf 46732801155093) (lf 125908377247941) (lf 139104127393965) (lf 3195229)) (node (lf 55528894275589) (lf 53331750395921) (lf 2056419) (lf 10200776728)) (node (lf 16040468655) (lf 14698569883) (lf 9408965512754617893054) (lf 1376363))) (node (node (node (lf 13355835527) (lf 2031851) (lf 13355835527) (lf 13355835527)) (lf 68723570810925) (lf 1099008066820014244) (lf 3359031)) (node (lf 47832446984199) (lf 1712327) (lf 140203907735727) (lf 3375461)) (node (lf 10847144912192639614982) (lf 5704933395) (lf 16712130791) (lf 16644243480)) (node (lf 132503030800529) (lf 51132995575837) (lf 3187075) (lf 131953475846196))) (node (node (lf 42333143932933) (lf 17114325179) (lf 1071983720075411622) (lf 3547567)) (node (lf 51129505521685) (lf 1679437) (lf 62129454063665) (lf 3342703)) (node (lf 1925293) (lf 14832803989) (lf 114248139091603012690067514) (lf 16107044892)) (node (lf 11363464594523139899412) (lf 53332690034775) (lf 3326221) (lf 139650191573046)))) (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 12282306713) (lf 9371954918371161194702) (lf 3391773)) (node (lf 14161240211) (lf 1630403) (lf 68726792429645) (lf 3375445)) (node (lf 123156108083344) (lf 7449862223) (lf 811059) (lf 3506557)) (node (lf 15906349229) (lf 1745049) (lf 9445872510601273245884) (lf 2031651))) (node (node (node (lf 4630814725) (lf 16644833376) (lf 4630814725) (lf 4630814725)) (lf 16845856923) (lf 59930162520101) (lf 3309867)) (node (lf 83417800140907063963435012) (lf 47834057990151) (lf 1957999) (lf 3211615)) (node (lf 125905692598437) (lf 15101206735) (lf 1728691) (lf 98966247473176)) (node (lf 16040583343) (lf 68725987057755) (lf 141304358969585) (lf 16912810108))) (node (node (node (lf 1122313) (lf 17047576702) (lf 1122313) (lf 1122313)) (lf 103916332548268) (lf 57731273252903) (lf 3506487)) (node (lf 14429642887) (lf 647245) (lf 131407143362735) (lf 3506533)) (node (lf 127004935774343) (lf 14295916691) (lf 17114783959) (lf 1335324)) (node (lf 3557187603) (lf 105181121531399715726983196) (lf 3260675) (lf 12214362166))) (node (node (lf 13892722831) (lf 17114325167) (lf 62129454243941) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 13577312605488242360368) (lf 3482023)) (node (lf 1053944579064430754) (lf 1540282755446358086) (lf 17114816731) (lf 1376291)) (node (lf 11363464594523139899412) (lf 69825498701903) (lf 3522833) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 126458199326806) (lf 1597575) (lf 1597575)) (lf 16711590057) (lf 1585320401457348688) (lf 3178789)) (node (lf 46730922074131) (lf 55531042086981) (lf 132507057823949) (lf 3490133)) (node (lf 811043) (lf 16040714439) (lf 2056437) (lf 3408255)) (node (lf 7449485359) (lf 2039961) (lf 1720444884831944766) (lf 12215189558))) (node (node (node (lf 2617319431) (lf 138553766936676) (lf 2617319431) (lf 2617319431)) (lf 8389107771) (lf 13134568226422340206660) (lf 3211569)) (node (lf 954846693886673028) (lf 15503843527) (lf 69826572574799) (lf 3440993)) (node (lf 125906229436549) (lf 16174948557) (lf 16712114389) (lf 116558433779736)) (node (lf 7583703087) (lf 68725718605853) (lf 141304224751841) (lf 13087703092))) (node (node (node (lf 9731907719) (lf 16913465468) (lf 9731907719) (lf 9731907719)) (lf 4228309039) (lf 13208364209916567371846) (lf 3326271)) (node (lf 1261025489527685128) (lf 1695949) (lf 1974385) (lf 3424615)) (node (lf 11342766245) (lf 8043744303020015894674) (lf 17249018101) (lf 548892)) (node (lf 12550856883) (lf 139103322218715) (lf 3416479) (lf 123157516910646))) (node (node (lf 1187857) (lf 4094042145) (lf 876643) (lf 3293511)) (node (lf 999903581619568790) (lf 7315628109) (lf 132507191877809) (lf 3424627)) (node (lf 3288702989) (lf 14967038151) (lf 1711436586065690716) (lf 12214255651)) (node (lf 9002857884217955877012) (lf 12913288357382577635406) (lf 3227925) (lf 2031683)))) (node (node (node (node (lf 1089541) (lf 16644751446) (lf 1089541) (lf 1089541)) (lf 136351657132184) (lf 1585320401323032608) (lf 3211559)) (node (lf 29139004497941) (lf 11953940561512599404548) (lf 132507057627309) (lf 3424599)) (node (lf 1859747) (lf 1712209) (lf 2056439) (lf 3539327)) (node (lf 7449600047) (lf 8255152219) (lf 9445881521099734106302) (lf 14362673238))) (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 8389107765) (lf 1099008066820260036) (lf 3424565)) (node (lf 30238247673863) (lf 15503777927) (lf 110620845065368920025317422) (lf 3539297)) (node (lf 56628540203047) (lf 16174948497) (lf 16980549813) (lf 126454038577176)) (node (lf 11216124826914795126800) (lf 68725987057741) (lf 1157564759124345056) (lf 125356405981236))) (node (node (lf 11342585993) (lf 69823216672815) (lf 127008828350631) (lf 3440961)) (node (lf 1270064576834273307) (lf 1794255) (lf 62129856716849) (lf 3211625)) (node (lf 385069) (lf 1531274456545771540) (lf 8389615707) (lf 15301640220)) (node (lf 1482805) (lf 139103053717709) (lf 3383707) (lf 15772074038))) (node (node (lf 82209907429036952849072140) (lf 1441185969645944864) (lf 1925347) (lf 3244363)) (node (lf 1318945) (lf 15906611405) (lf 1085498367919390896) (lf 3187075)) (node (lf 7315234853) (lf 16711868629) (lf 1711436585126035516) (lf 14228414548)) (node (lf 1396149973036711958) (lf 17114603743) (lf 3408153) (lf 117661971955796))))) (node (node (node (node (node (lf 155655) (lf 15772319828) (lf 155655) (lf 155655)) (lf 9076653868811560468630) (lf 14967038159) (lf 3195163)) (node (lf 82814444134824463330082835) (lf 680003) (lf 62129722662957) (lf 3211601)) (node (lf 6509830169) (lf 6375989319) (lf 1007699) (lf 3416479)) (node (lf 12684992677) (lf 1843413) (lf 9445872513900345000124) (lf 15436374118))) (node (node (node (lf 2483134469) (lf 15033262176) (lf 2483134469) (lf 2483134469)) (lf 12819341499) (lf 106993846205060452603936802) (lf 3195179)) (node (lf 46731190509573) (lf 125908377182341) (lf 8855504637150434525356) (lf 3277149)) (node (lf 10773132750418740527108) (lf 62128917192721) (lf 2056371) (lf 10200834072)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 141304359002361) (lf 1925288))) (node (node (node (lf 13355901063) (lf 16912449643) (lf 13355901063) (lf 13355901063)) (lf 68723570810909) (lf 1892455) (lf 3408183)) (node (lf 12282159251) (lf 1630345) (lf 132507191861423) (lf 3391845)) (node (lf 100617059377319) (lf 6107619411) (lf 16712130775) (lf 138548666662936)) (node (lf 1466419) (lf 68725718556701) (lf 3195139) (lf 16644472884))) (node (node (lf 9887797121270329483268) (lf 12819292335) (lf 1108012517094375590) (lf 3178821)) (node (lf 51131384602653) (lf 5436448837) (lf 13577312605488510992464) (lf 3375473)) (node (lf 1532079) (lf 9003002017000365523092) (lf 17114833147) (lf 2031644)) (node (lf 1387141674136125476) (lf 69825498701915) (lf 3293455) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (lf 16711606441) (lf 1843297) (lf 3440925)) (node (lf 1220629) (lf 1728707) (lf 68726792429613) (lf 3391829)) (node (lf 303139) (lf 14027448519) (lf 679987) (lf 3539325)) (node (lf 1433647) (lf 16711852185) (lf 2089087) (lf 2031779))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (lf 1548349) (lf 55531981545509) (lf 3326251)) (node (lf 83418980732527781374738436) (lf 56630687883271) (lf 69826572574823) (lf 3318163)) (node (lf 125906229469349) (lf 16174948559) (lf 9224480056518695862450) (lf 100065759117336)) (node (lf 16040452239) (lf 53332555816989) (lf 141304358969569) (lf 17047027838))) (node (node (node (lf 13745036271623) (lf 16644964464) (lf 13745036271623) (lf 13745036271623)) (lf 1564735) (lf 61029808365639) (lf 3522871)) (node (lf 1253401) (lf 745549) (lf 8855513644349823500462) (lf 3539301)) (node (lf 127005875364007) (lf 14698602707) (lf 17114783927) (lf 1376284)) (node (lf 3959873587) (lf 105181121531399715726917660) (lf 3293443) (lf 13087719478))) (node (node (lf 11745222791) (lf 4228358193) (lf 197919610052710) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 6241755205) (lf 13577312604388730732592) (lf 3506545)) (node (lf 1417261) (lf 1540282755446358038) (lf 17114816699) (lf 1376419)) (node (lf 1387141674136010772) (lf 69825364451415) (lf 3391763) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 14362173526) (lf 1335443) (lf 1335443)) (lf 16711590041) (lf 1585320401457348640) (lf 3227941)) (node (lf 29139004465171) (lf 46734412128261) (lf 132507057823917) (lf 3539285)) (node (lf 1351843) (lf 16040845519) (lf 2007267) (lf 3441023)) (node (lf 4228243495) (lf 1117015867253227672) (lf 1720444884026638398) (lf 1376323))) (node (node (node (lf 4764803079) (lf 139653278580836) (lf 4764803079) (lf 4764803079)) (lf 68723570860085) (lf 13134568226422340206628) (lf 3326257)) (node (lf 1237015) (lf 13893165191) (lf 69826572574767) (lf 3473761)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 16712114357) (lf 117657945423896)) (node (lf 3288702993) (lf 53332555767885) (lf 141304224686305) (lf 116560312827956))) (node (node (node (lf 11342520455) (lf 17047683198) (lf 11342520455) (lf 11342520455)) (lf 8523341879) (lf 13208364209916567371814) (lf 3350935)) (node (lf 1261025489527668744) (lf 1679555) (lf 62129856946257) (lf 3457383)) (node (lf 11879653543) (lf 1744981) (lf 2105593) (lf 14227767324)) (node (lf 12282388627) (lf 139103053766869) (lf 3449251) (lf 125356540198966))) (node (node (lf 26939175837705) (lf 1441185969645944864) (lf 1007723) (lf 3342663)) (node (lf 999903581619568782) (lf 14832771277) (lf 141303419347153) (lf 3539315)) (node (lf 7315267629) (lf 14430036119) (lf 1711436586065690684) (lf 12215148598)) (node (lf 1499191) (lf 15101321435) (lf 3277077) (lf 2031811)))) (node (node (node (node (lf 872488965) (lf 138552827412566) (lf 872488965) (lf 872488965)) (lf 136351657033880) (lf 15101321437) (lf 3227943)) (node (lf 46731190542357) (lf 15369609413) (lf 139104127590605) (lf 3473751)) (node (lf 1351717) (lf 62128917192783) (lf 2023651) (lf 83572547584016)) (node (lf 91277957943850287122137102) (lf 6241869851) (lf 9445881521099733975230) (lf 15033761888))) (node (node (node (lf 10134560903) (lf 139653412798566) (lf 10134560903) (lf 10134560903)) (lf 4094009373) (lf 1099008066820260004) (lf 3473717)) (node (lf 47830433718279) (lf 127008023109831) (lf 140203907735783) (lf 3228003)) (node (lf 56628540137479) (lf 1728595) (lf 16443547861) (lf 10201423896)) (node (lf 132503030849705) (lf 53332555702301) (lf 1157564758855909600) (lf 126455917625396))) (node (node (lf 15944059559941) (lf 11732696719070832541742) (lf 131407143297191) (lf 3473729)) (node (lf 1270064576834265106) (lf 1925327) (lf 62129722695761) (lf 3309933)) (node (lf 876591) (lf 1531270608053633044) (lf 8389615675) (lf 15435874332)) (node (lf 33538661834789) (lf 1008927827197329612) (lf 3178761) (lf 131953610063926))) (node (node (lf 82209907429036952849055752) (lf 175926021586976) (lf 2056427) (lf 3260747)) (node (lf 2214830105) (lf 1695823) (lf 9445818464107209818288) (lf 3219847)) (node (lf 7315365933) (lf 1843415) (lf 141304224768221) (lf 14362001443)) (node (lf 1396146124410372118) (lf 140202699612375) (lf 3424537) (lf 123159530176596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131955623329876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12282405033) (lf 17114587351) (lf 3244315)) (node (lf 14161207443) (lf 811075) (lf 68727060930637) (lf 3293521)) (node (lf 6509830161) (lf 7449731143) (lf 1007667) (lf 3441021)) (node (lf 11611185293) (lf 16711950549) (lf 9445872513899808129212) (lf 1335403))) (node (node (node (lf 2483200005) (lf 15772418144) (lf 2483200005) (lf 2483200005)) (lf 12685107355) (lf 15504023779) (lf 3244331)) (node (lf 46732801187861) (lf 1630279) (lf 9298240007368015970476) (lf 3293533)) (node (lf 10773348923200854310916) (lf 12396644407632502292496) (lf 1859795) (lf 10939990040)) (node (lf 11745419407) (lf 1810525) (lf 141304359002353) (lf 16107503728))) (node (node (node (lf 13356032135) (lf 16913358972) (lf 13356032135) (lf 13356032135)) (lf 139100906021045) (lf 57731273482279) (lf 3424567)) (node (lf 14429642899) (lf 1712325) (lf 140203773452495) (lf 3424613)) (node (lf 127005338443943) (lf 5839151123) (lf 16712130743) (lf 139648178307096)) (node (lf 3691421747) (lf 68725718491165) (lf 3227907) (lf 138550545711156))) (node (node (lf 1216014783430647814) (lf 140200551833775) (lf 1108016365720617126) (lf 3227973)) (node (lf 51131384569877) (lf 6241787981) (lf 13577312605488510992432) (lf 3408241)) (node (lf 1925295) (lf 1761367) (lf 16980599003) (lf 16912449564)) (node (lf 1387141674136125460) (lf 53332690001999) (lf 3326223) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 16711606425) (lf 53332690051153) (lf 3490077)) (node (lf 15944596496403) (lf 1859779) (lf 110016382146554406048989228) (lf 3424597)) (node (lf 319523) (lf 16040730831) (lf 1666398938913718322) (lf 3359103)) (node (lf 3288719399) (lf 2040033) (lf 1720444884832075870) (lf 16912769148))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 4094124085) (lf 57731139018789) (lf 3522863)) (node (lf 83418980840616371454885892) (lf 12027736546106338197510) (lf 62129856897103) (lf 3375457)) (node (lf 125905424130181) (lf 132506252353743) (lf 16980582645) (lf 10201096216)) (node (lf 1450033) (lf 68725718605909) (lf 141304358904033) (lf 100067638165556))) (node (node (node (lf 13745036271621) (lf 138554572243056) (lf 13745036271621) (lf 13745036271621)) (lf 4228341815) (lf 56631493189671) (lf 3391803)) (node (lf 1261025489527685140) (lf 745551) (lf 9372026984762365821102) (lf 3359079)) (node (lf 127005875298439) (lf 14430134419) (lf 16577781975) (lf 12080021532)) (node (lf 3691405331) (lf 105181121517887267174711324) (lf 3326211) (lf 116560447045686))) (node (node (lf 13892968591) (lf 4228358177) (lf 893035) (lf 3227975)) (node (lf 855771900466610318) (lf 7315497029) (lf 141303419363565) (lf 3359091)) (node (lf 3288703013) (lf 1540278906820018198) (lf 9372081034554964132026) (lf 12080021539)) (node (lf 12148170917) (lf 69825364418639) (lf 3522835) (lf 15033983072)))) (node (node (node (node (lf 1597587) (lf 15772336214) (lf 1597587) (lf 1597587)) (lf 16711491737) (lf 12986944728738600452128) (lf 3309861)) (node (lf 46732801122323) (lf 55531042021381) (lf 139104396091597) (lf 3359063)) (node (lf 1368227) (lf 16040714383) (lf 2007251) (lf 3473791)) (node (lf 7449468967) (lf 6376104027) (lf 140203773386943) (lf 1597608))) (node (node (node (lf 2617434119) (lf 15772467302) (lf 2617434119) (lf 2617434119)) (lf 4094074925) (lf 13134550210374361710628) (lf 3375413)) (node (lf 30238247673875) (lf 15503909063) (lf 69826438291535) (lf 3490145)) (node (lf 1368103) (lf 16175079633) (lf 16980549861) (lf 123155503644696)) (node (lf 7583703085) (lf 68725987057749) (lf 141303956250849) (lf 117659824472116))) (node (node (node (lf 92918464454789) (lf 139654889193596) (lf 92918464454789) (lf 92918464454789)) (lf 8523341871) (lf 13208337187768711561254) (lf 3375425)) (node (lf 1269787) (lf 1794253) (lf 62129856946225) (lf 3506535)) (node (lf 11879653513) (lf 51132995510293) (lf 2056315) (lf 14362001436)) (node (lf 12550824083) (lf 139103322218709) (lf 3514795) (lf 126456051843126))) (node (node (lf 44532435656713) (lf 175926021685296) (lf 1941739) (lf 3162443)) (node (lf 999903581619536014) (lf 15906513101) (lf 1153054011731837136) (lf 3252619)) (node (lf 4094009381) (lf 9076798001593970114710) (lf 1711436586065559612) (lf 1597603)) (node (lf 34638307680295) (lf 140202833862871) (lf 3326229) (lf 16912449603)))) (node (node (node (node (lf 1409359877) (lf 139652339056726) (lf 1409359877) (lf 1409359877)) (lf 136351522816152) (lf 9445746397716005126304) (lf 3309863)) (node (lf 29138736029701) (lf 15369674949) (lf 139104127590573) (lf 3490135)) (node (lf 29140078338053) (lf 53331750412305) (lf 2023635) (lf 100065222246416)) (node (lf 11879702695) (lf 6376087635) (lf 9445881521099197104318) (lf 15302197348))) (node (node (node (lf 11208302727) (lf 16108052592) (lf 11208302727) (lf 11208302727)) (lf 8389107757) (lf 1062975421309026468) (lf 3506485)) (node (lf 47832447000599) (lf 8486466157489704943750) (lf 132507192058031) (lf 3309923)) (node (lf 10846928735012479320070) (lf 5839167571) (lf 16443547829) (lf 15771828248)) (node (lf 97318390276241) (lf 68725987057693) (lf 1157563659344281824) (lf 12080472116))) (node (node (lf 24740957921293) (lf 12819325111) (lf 1108016365720846534) (lf 3506497)) (node (lf 14698373275) (lf 1794243) (lf 62129722695729) (lf 3211631)) (node (lf 10994736881380318609442) (lf 12544200348022960848916) (lf 8523833435) (lf 876572)) (node (lf 33538661834773) (lf 1135030266232520908) (lf 3211529) (lf 16644489270))) (node (node (lf 7674638256168252833928) (lf 175925887369248) (lf 1941613) (lf 3293515)) (node (lf 53328528777241) (lf 5436465223) (lf 1153054011731607728) (lf 3309947)) (node (lf 11879686309) (lf 16711950551) (lf 139104127525053) (lf 14362632278)) (node (lf 1396149973036613654) (lf 14967070935) (lf 3490073) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdaa2b1c4750ac5 0x1a42cc2a907ce 0x1d9242dc0c10186 0x1be4359485d8472) (w 0x15642c946b38bfa 0x218619f836c90bf 0x1b12431c5050b25 0x219637386c58e0a)) (q (w 0x17e42ed869706e1 0x161a434c0d310cf 0x79a2c3c58b0a26 0x21ae0e3858b8146) (w 0x190a436c7110d2d 0x21c62fc886f8e22 0x21ce0e380cf03f6 0x1c1438148758146))) (q (q (w 0x15cc43cc6b110ef 0x1454221487b882a 0x184c093443f887e 0x110e00385c10b86) (w 0x1486290852908c1 0x164243ec0bf019d 0x21b42fc487f895a 0x7ea441c36d1103)) (q (w 0x192c442c5930a0e 0x1a7c2ea85d70e2a 0x14341b648878d36 0x222e0e381fa9113) (w 0x14e4446c5650b01 0x224619f835a911f 0x1b9a449c7110e1d 0x2256272857310ee)))) (q (q (q (w 0x8e444bc09b03cd 0x169444648998a1a 0x108c229488d8a5e 0x1f141c487b49137) (w 0xe4c1c58808913b 0x22861c48732913f 0x20aa44fc89f0e86 0x1cda451c3930722)) (q (w 0x228e4518743071e 0x1ac4305c7050c15 0x1a5c388868a914b 0x1832454c36b114f) (w 0x78c076863b0df2 0x176c377850e83c7 0x22ae38286588ddf 0x1612456c6fd0cf1))) (q (q (w 0x1c4435748af8aca 0x1064459c70f1163 0x84410a87a8916b 0x22e637c863a916f) (w 0x105e2e986b1082d 0x106245dc6af0831 0x197c45ec5d70d6e 0x1b54375869c917f)) (q (w 0x230e43786369183 0x1ac4462c7050d19 0x22c64588696918f 0x1a342e986b10835) (w 0x176c34b836a9193 0x2336458836a9197 0x1ada467c2b708c9 0x234e32f88d18d72))))) (q (q (q (q (w 0x1a3246ac8ab0c71 0x15642c74417882e 0x2366385857691af 0x183446dc6f90d1d) (w 0x7a246ec0ed06be 0x237e34985d70c7e 0x1ac2470c5050b1d 0x15642c848e38e0a)) (q (w 0x1e4410b87c491cb 0x197c13e48e7916e 0x15942c148e98bae 0x106c47486b691d7) (w 0x22fe45f827e8d6f 0x1564474c2550b25 0x23be388865691db 0x9f2302c6fd0c09))) (q (q (w 0x1c3c2ed88f18cae 0x1c0247ac59111e7 0x21bc32b48f78e22 0x23ee45c81ec91f3) (w 0x1b9247ec1c703d1 0x12442c348ff8e22 0x240e47c827c9203 0x2022307c5d70c1d)) (q (w 0x19fa482c52f0a72 0x57c168862b0d5a 0x2426261816a920f 0x242e29d852f0f89) (w 0x62486c5350f21 0x23ec306490f8572 0x1744316460d81d2 0x218c1b5462d82be)))) (q (q (q (w 0x2446256859491f7 0x62489c7050c71 0x1f7a3fac78d0fea 0x18fa48ac20b042e) (w 0x246634989178d72 0x237e0e388df06b9 0x1a4248dc3931035 0xd7448ec6c90dd6)) (q (w 0x9840b5491f886e 0x2486240873884c3 0x1652477c8ef0e1d 0x11ac44a48f391e6) (w 0x22562ac8481095a 0x243a491c6b90d25 0x1c44367490f8516 0x249e10b87ac924b))) (q (q (w 0xd72494c55f0b25 0x18ac0af492b8a1a 0x1e7410b882a8c57 0x23fe47f870e925b) (w 0x1652497c5190b01 0x1b3c22949318956 0x70428049338bb6 0x218c1b649358932)) (q (w 0x24e61df80ec926f 0x9e249dc25503fd 0x190c0fe493d91f2 0x24fe0f386370bb6) (w 0x79c45cc8b90e0d 0x250e37c87069283 0x1e6a4a2c3bf0aed 0x25263e889478292)))))) (q (q (q (q (q (w 0x1c024a5c43d0ffd 0x9542bb81f910de 0x824396494d8ab2 0x8543d7494f8e56) (w 0x7e24a7c94f041e 0x24f40fc495184aa 0x10f439c495384aa 0x1c0a4aac47f0902)) (q (w 0x256613c89579156 0x11024adc1490f31 0x14340f3495d853e 0xb4445686de92bf) (w 0x23ea36fc2570976 0x17542eb87150d3e 0xfa40fc86470c96 0x1be434d48fb84aa))) (q (q (w 0x258e1b5871512c3 0x23ec283850d11d2 0x15942cc48fb87d2 0x1c5437c864692cb) (w 0x259e2c981f90c8f 0x189c4b4c6f70b8d 0x10ec490496b800e 0x11040c484a69243)) (q (w 0x9240b5496d8876 0x25a433d496f848e 0x15da4b4c2d1000e 0x25ce20d897190f2) (w 0x1cb44bac1490e51 0x25e60e381e492ef 0xdaa4bdc6f70cf5 0x127421d497d87d2)))) (q (q (q (w 0x260612a827c92ff 0x75e0eb85690a59 0x164a4c1c1c703f1 0x17442e749859166) (w 0x174612087228b9f 0x10ea4c3c8d10825 0x24824c4c3590522 0x1ae434f492188fe)) (q (w 0x15ea4c6c64b1317 0xa4449085d18ba2 0xcfc345870106b2 0x154c19f88cb076e) (w 0x25b439c48cb854e 0x19ec16882e30526 0xdbc42d85c70b92 0xa4401489750e5a))) (q (q (w 0x1a5c347835906b6 0x1c0438385db0baa 0x1c9439f845b054e 0xedc19f872f0e7a) (w 0xf9c1c487330e8a 0x216e15b873507c6 0x14b40f782010431 0xb840a983510ad6)) (q (w 0x1ce4017829d0032 0x17444aa84811242 0x16ec1db88cb10b6 0x45c206828b0e8a) (w 0xacc39f845b008e 0x1cd43a085430aa6 0x8061c48733056e 0x1d1c4bb82a711f5))))) (q (q (q (q (w 0x1cd409b82010b4a 0x9bc42f4201856e 0x1c0438a84150aee 0x1a6c2ed85d50d5e) (w 0xedc10cc36b0d2e 0x1d1c3a283e90ab2 0xcfc10085ab0b62 0x1ccc15382b70e6a)) (q (w 0xcfc10c42018712 0x1cd210cc3b70ab2 0x9544c14351856e 0xee4053835a8aa7) (w 0x176c34587230b77 0xa9c1f4836b0d2e 0x17461c48733067e 0xa9c2e888fb129d))) (q (q (w 0x15642bb45d1826e 0x232e47186388d37 0xd4243cc8790835 0x16621a8c7470ba2) (w 0x15da2e8c513080e 0x1cac2ed823b0e02 0x5440fc82130c86 0x9340d282030e5a)) (q (w 0xcfc39a83730b42 0x4dc08b85050a1a 0xdaa471c3b7008e 0x1c042ed869710b6) (w 0x1ce43a084810af6 0xb04161844109fe 0x1cac11d82b70e6a 0xa9c109815302aa)))) (q (q (q (w 0x238c1db857108b6 0x11741c4873306a2 0x216e39482010a86 0x1a7c2eb864b1305) (w 0x1cd2490c24d06d6 0x52439689210ba2 0x1ccc4718137054e 0xf8429a872b0712)) (q (w 0x216c28985990b36 0x117410083510a86 0x105446982788ba3 0x17462e8872890b7) (w 0xcfc49082130e55 0x69439a872d02a2 0x166c1b9820307c2 0x45c15385650b32))) (q (q (w 0x1d12471c047026e 0x8041a888e30ba2 0x11742a183890e66 0xd4646684148403) (w 0x84c3db8105067e 0xf841db82a706e6 0x233632581fe8ba3 0x45c0d285d102a1)) (q (w 0x231c20a48e3808e 0x1ac408284149243 0xedc346894f8ba6 0x25b611d886a92ab) (w 0x7e432185db0c6e 0xd6c286833f0fa2 0x9341f083b712aa 0x4dc47184070146))))))) (q (q (q (q (q (q (w 0x71c1b587d091c7 0x255411d81e692ab 0x176c2eb86970c7e 0x28c1ad868b0d26) (w 0x105446581e692ab 0x28c1db81050476 0x232e1db89550a1a 0x25563ea84810fb9)) (q (w 0x20624bac33f06d5 0x10ec4ba88110902 0x1a5c381857308fe 0x1abc35885db0ba6) (w 0x67c27f8105082a 0xb0c46585d102a2 0x144c2ab83730582 0xa9c1f088e30b36))) (q (q (w 0x117402381170a86 0x17461db820108b6 0x8ec465c9590aed 0xedc3e188e3820a) (w 0x235646a827892b3 0x41411d897783ce 0x263e3dd80a3038e 0x1c042ed86431305)) (q (w 0x264e15b87b69323 0x10f44c749919322 0x26442b9847f0902 0x238c3d74991876e) (w 0xb82471c3b71322 0x13fc27c830d0936 0x2fc0ff430d8516 0x1a3c1ad80a30f5e)))) (q (q (q (w 0x1c1c2ed85d50c86 0x25524cac33f0e02 0x26542b98481131e 0x256447182c10882) (w 0x84c0a98155061a 0x9340d2815102d6 0x144c2ab856b0ada 0x17442cc85a108fa)) (q (w 0x11c09b81170a86 0xedc100845b08ba 0x10ec11d87ba8ba3 0x15cc2bb847f0902) (w 0x2566051889091c7 0xedc471894f0e05 0x253e24d84f691c7 0x8ec4b8c9710829))) (q (q (w 0x238c4a787c3020a 0xb840b582c10586 0x144c2ab856b0ada 0x166c1f0831108fa) (w 0xa2c10182090b42 0x13da471c3b7022e 0x10524a7c4ff0306 0x534471498f9162)) (q (w 0x116c22e85430ba2 0xdcc2cc45d18402 0x26561b985a091c7 0x15d423f84811295) (w 0x174c28985570e06 0x9e420386590b32 0xdec3da823b020a 0x80c0a8821302a6))))) (q (q (q (q (w 0x45c4ca824d034a 0xe243fd494b808e 0x25524a5c94b132f 0x15d423f843d1306) (w 0x176c2e986430e06 0x8ec13c86570cb2 0x84c0a98105113a 0xf842d081a502a2)) (q (w 0x1a7c1b783710a0a 0x45c0ff864b0bae 0x1e624ccc0bf026e 0x26763da899b8426) (w 0x175c32581fd038e 0x16841f083710d3e 0x1f3c05f8999049a 0xa9c1c4895b026e))) (q (q (w 0x116c4a584d3008e 0xdc24ccc54308ba 0x1f3c05f8983131a 0x1ed41f0824d04d2) (w 0x14d429985990b36 0x4dc15389990a26 0x150c22e845b1296 0x252e4ad87ce8a67)) (q (w 0x253e27b894f0951 0xe2416184ff100d 0x67c0aa81509333 0x11c08b8999133f) (w 0xb0c27b88069343 0x5ac4cc81830712 0x80c2cd847d0ada 0x45c2a189a1029a)))) (q (q (q (w 0x8042e8853308ba 0x17462b6816a8a67 0x9fc4ccc9570ae9 0x8ec4a949a18476) (w 0x1edc4d1c1c7020a 0x45c3e881510426 0x1e6a4d2c947026e 0x11c40f89a5028e)) (q (w 0x269e4c681fc934b 0x26a605f81c706e2 0xe243cc49ab87d2 0x26be2448574935b) (w 0x1f3a4d8c4d70ae9 0x26d647d89b38712 0x26d44dbc3891019 0xa9c4d289ad0292))) (q (q (w 0x268c3da49a5826e 0x4dc0a482130f9e 0x18062ec86009347 0xdec40689a30f31) (w 0x268e2998201134a 0xd6c19f82b70fa1 0xd6c19f8992934b 0x26d608289809327)) (q (w 0x11fc24084f90f85 0x26e40d789b49373 0x156432d87070ae6 0x26ee04e874e936b) (w 0x26d42ea868f1326 0x117429a87af0f92 0x106a4c9c149076e 0x174c27f86b10636)))))) (q (q (q (q (q (w 0x15cc4c887030f86 0x41447d82551323 0x1ebc3e489b90ab2 0x264c109815302aa) (w 0x116c22e8137054e 0x26424c9c149076e 0x41447d825508fe 0x14c40a98155087a)) (q (w 0x1ebc3e487bb0ab2 0x116c22e8137054e 0x5564c98149076e 0xd844c8c8db0e0d) (w 0x110423f82910ae6 0x14141ad4993887a 0x1c1c34989b58aee 0x18ec31f85d50bae))) (q (q (w 0xedc11d886b0c77 0x1a4e10981550146 0x15dc38589231349 0x1a4c3f185590476) (w 0x5540518149076e 0x171c00341558426 0x21aa349c5c90b8f 0x1a3c1ad49a5845a)) (q (w 0x79c383850d0baa 0x10ea4dcc63b0aee 0x5543d649bd8a62 0x26fe4d182010a66) (w 0x11fc24089bd1021 0xd6c453897c9383 0xadc3cd49c3867e 0xa9c05189bf1386)))) (q (q (q (w 0x14cc4d18155076e 0xbdc25449bf8402 0x270a17bc4f909fe 0xa9c15b87b71376) (w 0x270440c44a9876e 0xadc15382c111f6 0xbdc22d813712aa 0x5440b08167033e)) (q (w 0x5544df84a90412 0x45c10085331346 0x270622e8571008e 0x1f444e1c8fb0f35) (w 0xadc082841507d2 0x15cc38185d30d62 0x156425482091382 0x26fc1db8137054e))) (q (q (w 0x80429989a302aa 0x15cc28381fc9383 0x176c2eb87010c96 0x214434b869f0902) (w 0xcfc05f82f706de 0x1f8c40f8161033e 0x20d410482b702a2 0xa9c4e0884b0f92)) (q (w 0x11740238137022e 0x5544df83b70ae2 0xbde10085331346 0x14b4043808b01f1) (w 0x6416b840b0ade 0x13fc0f78133094e 0xb04161843b0882 0x15c4206828b0566))))) (q (q (q (q (w 0x69c0d2819f056e 0x5440b0816502ce 0xbdc3d684a90412 0x268c0aa89bf121a) (w 0x11c08b85430a66 0x21e100845b08ba 0x556051823b1371 0x15ca0b3c47f09f5)) (q (w 0x4b43c9419f85de 0xb5e046836083df 0x5aa17bc5d90c99 0x28c47e440b828e) (w 0x14ce2ec86408953 0x15ca2b7c96b02bd 0x18ec0f345d988fe 0x28c47ec5070c9b))) (q (q (w 0x1e440aac1550476 0x25ae313815e921b 0x1f8a4d1c99106b5 0x10ca4dfc7ad0292) (w 0x19ec16849c18a06 0x255e4ab857a8cf7 0xd644e2c5050aed 0x271e2e9868d0e06)) (q (w 0x1ad4374c6eb0dd1 0x272e20d84ed1393 0x10f2471c56511c5 0x54c170816b0942) (w 0x16640a8856b0ada 0x26541b981a50406 0x14c402381170516 0x18e438285fa86e7)))) (q (q (q (w 0x265605181e88943 0x240e12a890312a1 0x7624ddc0a31375 0x196c13e40898112) (w 0x273624f843c83b3 0x28c4c1887101a9 0x27462838592939f 0x1a4e9c8c50bf5)) (q (w 0x1eaa2e0c5c30b82 0x1a341ad49d58292 0x3fc3b349d78ba6 0x33c04e876693b3) (w 0x1a5c2ed85f913b2 0xa9c3f080bf06de 0x207410089d5067e 0x21b431b49d5856e))) (q (q (w 0x21f4440836e93b3 0x1052440c33f017e 0x3fc20a49db8772 0x277e4d3836e93bb) (w 0x24324f0c0bf038e 0x8624f1c535076e 0x2d41b8421987d2 0x278e0a489e293cb)) (q (w 0x14d41db81550f6d 0x27a61db815493cf 0x23ec3e185ab0f91 0x7f428385730902) (w 0x176c2eb87010c96 0x2fc1b786970d3e 0xcfc4f487af0f76 0x14d429889e313ce)))))))) (q (q (q (q (q (q (q (w 0x14d61db8137054e 0x15dc237817d120d 0x141c0e682530ae6 0xf9c1f182e50222) (w 0x106c0fe81ff0502 0x1c043258359082a 0x176c2eb868b0d5e 0x2fc1b786970d3e)) (q (w 0x5f6082833f076e 0x11fc4aa81ef0879 0xd6c04e875083df 0xcfc38385d50d1e) (w 0x15ec12087508bab 0x116c3d781ef0baa 0xa9c09b817d076e 0x11f42e841ef8b56))) (q (q (w 0x52410487908ba3 0x1f8a0f7c53503de 0x5f40f787c90412 0x33a0bec137054e) (w 0x5f20f7c35b13a6 0x168a0bec2a70432 0x17562b585358802 0x8020bec9e902f9)) (q (w 0x84c3db468f93d2 0x21c0be868f12ab 0x1e6c10082b713aa 0xadc4ea808702fa) (w 0x1a5c1b7417d8402 0x1774028468f8bb6 0x842e345c38b86 0x18dc31384a90b92)))) (q (q (q (w 0x8dc0d985db02be 0x190c05b80bb045e 0x273c43a89531206 0x171e12a81c712a2) (w 0x196c2e4c6f90bf9 0x1d32313c0cf0bfb 0x23ec3b449038292 0xa9c48189cf8ea2)) (q (w 0x240e0be85a5026e 0x27561f4898f12f9 0x26fa4f1c33f03dd 0xee404e888113aa) (w 0x414153833f1206 0x240e100817d0b4a 0x106a4dfc2b7128e 0x1964358827d09b6))) (q (q (w 0xd6c2c8868d0ba6 0x1f4412a89510a0e 0x207c0828137137e 0xadc48188190b4a) (w 0x2741dc817d0b62 0x1c3e38786430402 0x1c3c28689511291 0x240c2d2881f026e)) (q (w 0x1c3e321817d056e 0x170e16885c30ced 0xfac1f28321064a 0x105420d80310046) (w 0x1abc06780d506c2 0x1c3c2ed85f90d16 0x80408283b9013a 0x169440f88150fd2))))) (q (q (q (q (w 0x16c415b89031032 0xadc481875702fa 0x240e2b2859a8e1f 0x5440d289c3103e) (w 0x4dc08b82a70426 0x93446a4949808e 0x159411c859b10d6 0x1edc2e3881f0eae)) (q (w 0x1fa43be88151292 0x1c3c22e8137017e 0x41415b854302fa 0x24842dd49498402) (w 0x84c3a887af0772 0x16640d283e102a2 0x25f43f185650b36 0xa9c4a487d1067e))) (q (q (w 0x1c3c22e8047022e 0x41415b854302fa 0x267a0a8c6970402 0x2fc3ee41a5822e) (w 0x5440d284ff1032 0xb0c100845d008e 0x25f20a8c2b70e1e 0x22ac3464949867e)) (q (w 0x1e6c4a487ac8d1b 0x5241018903054e 0x5f4387845d02a2 0x54634b82b70a86) (w 0x25244a3893b0fa1 0x7fa455c137054e 0x240c3e8893b849a 0x4dc2a1881f128e)))) (q (q (q (w 0x251c19f836e928f 0x190c34b81511156 0x5f4387845d054e 0x16ec3b44151856e) (w 0x240c40f87c9067e 0x22ae2a182090406 0xf8420a83b90ea1 0x150c45587e312ca)) (q (w 0x27541dc89ce9157 0x4dc15387d1067e 0x163a4a3c58d020a 0x22642dd499f8a0e) (w 0xee420a83e90f6e 0x251c0a482090e9a 0x5f4387845d1156 0x18dc1008105056e))) (q (q (w 0x5442ed86af0d16 0x171c4aa89c29157 0x1fa43be88151032 0x1d5a2e3c10511f6) (w 0x25941f084150772 0x240c4e74947903e 0x175c32581ff049a 0x21f41b7809d0d3e)) (q (w 0x4144a3833f017e 0x13fc2e386af0bf2 0xb0c02381f5034a 0x5442ed88ab08ba) (w 0xadc0be85430e1e 0x54615381370402 0x2594406417d935a 0x1f3c4d488fb07c2)))))) (q (q (q (q (q (w 0x5241098389113a 0x117409b82a702fa 0x5f62a181510402 0x5440be82b7132d) (w 0xb0e15b87fa82fb 0x4dc15387cf11f6 0x5440be85a5101a 0x10620bec15112b6)) (q (w 0xe240be44ff89b6 0x174c31c81e682fb 0x175e10987ac8b8f 0x1a7e1b7850d03f9) (w 0x1a7a387c50d06dd 0x34a34bc6430d2e 0x232a2fec27f0bfa 0x266a34fc55904aa))) (q (q (w 0x10f2455c1510712 0x120408e87ff0a62 0x201c2ba81e508fe 0x16ac11d86370e02) (w 0x141434b880d0bb6 0x71c4f080bf1356 0x1ffe13485a28bb7 0x252a47dc09f01a9)) (q (w 0x116c09b82a70bb6 0x21c45587b50402 0xb0c0be81511016 0x141c2bb408782a2) (w 0x18e4381815183ce 0x806358817d8ba6 0x21a161c6fb0c05 0x245c0f340878712)))) (q (q (q (w 0x1d9a2e9c0cf0bfe 0x22c420c45db9132 0xfa43d6460386e2 0x98c2d146398f36) (w 0x1c2c31f81508e07 0x22ae469841a82a3 0x16ea043c393010d 0x232619f83b91192)) (q (w 0x193612280a70c99 0x14b246ac8d503c9 0x15d2115c22b0452 0x9fa48bc4890486) (w 0x22b4355494789c2 0x1c0a1f9c3f305a2 0x69c03847038ada 0x69e4c6836e80e3))) (q (q (w 0x2082456c38f0f39 0x15d423f8481087a 0x8ec34b87110e02 0x1f4c40787b9017e) (w 0x1a5e153838f0e6e 0xe1c4f0833f100d 0x20a43e187dd1032 0xcfc40548078e82)) (q (w 0x1f8440e838713c2 0x1a5c3a2882d0f8e 0x15942e8830d100e 0x11f428985570ad6) (w 0x144e1538117026e 0x7fa34bc8c303cd 0x1662403c27d11f2 0x54c28988f987f6))))) (q (q (q (q (w 0x6944568213028e 0x11742a1845b010e 0x26a43dc494b808e 0x252c39b87d3101e) (w 0x4dc289859907c2 0x84c02381a5054e 0x21c4568153028e 0x144e2a1845b08ba)) (q (w 0x8ec4a0c9410ae9 0x208424081c70146 0x1f4c3dc87fd105a 0xdcc186837f1052) (w 0x11f42ab856b0ba2 0xdec08b84070b32 0xdfc39b437391c6 0x51c28982bd06e6))) (q (q (w 0x150c0d288ad0426 0x21c22e845b008e 0x6940a488ac834b 0xe3c41741a5810e) (w 0x6960438393034a 0x18dc0f3809b0ed1 0x2fc0fe86430e22 0x8ec09b82b7103e)) (q (w 0x21c41785b310ae 0x5243f181c7034a 0x249c3a342bd8f5a 0x175c3e442bd857a) (w 0x26c3ac42bd857a 0x9fa22dc08706e7 0x3f413f445d8c4e 0x116c49f45138482)))) (q (q (q (w 0x20b409b823b038e 0x1e740a487d30b4a 0x69415e85ad010e 0x116c10987b888b7) (w 0x1e740a487d3017e 0x69415e85ad010e 0x175e496873688b7 0xaf42d6808708b6)) (q (w 0xf14326445b834a 0x16b422d880e8c4f 0xadc04381a5057a 0x9141e289b8834b) (w 0x116e2858434857b 0x1be432086c703d2 0x190638687070cc6 0xdbc321c50908a5))) (q (q (w 0x2741e288908c9b 0x20a6256858e8e23 0x13aa448c3c506b5 0x1be438a48e391fe) (w 0x150c213846491ff 0x24fe4a186c6924f 0x229e43088a706b5 0x1b3a4a1c3fb0b39)) (q (w 0x120422a857511ee 0x268c2bb46cf8846 0x133a4a5c3c511ef 0x12e448349558626) (w 0x142422b44b7896e 0x263643284e692b7 0x15e24cdc50308a5 0xa4c245835f1322))))))) (q (q (q (q (q (q (w 0x15e637c86c686bf 0x1b4a363c91d0865 0x1bac36a48ff91fe 0x247624085748dab) (w 0x11a625582a708d1 0x1192364c6eb0d91 0xdba4d1c137054e 0x256c1b7433d867a)) (q (w 0x26ae248858292b7 0x1a03fc18700fd 0x99c13041878b9e 0x99e19b850084c3) (w 0x19822e7c42308a9 0x2405946618cc6 0x23fc2ca40b3801e 0x1b4e37c86d2937f))) (q (q (w 0x270e249829d0875 0x229a4e7c0a71121 0x130c2e848a7867e 0x16724eac5a10b3a) (w 0x141c2ab81fb049a 0xb444bd866693c3 0x1204243897b8536 0x5ac131859c93cf)) (q (w 0x146c2d049eb8ba2 0x104038459f8b3e 0x1c623c84d08083 0x133215fc28b057d) (w 0xa341a944cd88f2 0x133e23c84ce86a7 0x129a252c4770949 0x45409a44a788ee)))) (q (q (q (w 0x2261148088826b 0x123a114c47912a9 0x43c0a1448f88de 0x4fe087813e8287) (w 0xa6a0a0c10f0281 0xa0c157429b8502 0x4960868124855f 0x12ea14cc2810531)) (q (w 0x11cc21244bb88e2 0x49e0868126884b 0x2732268c53d12b9 0x58c18645a18a6e) (w 0xaf605382bc861b 0x279a1afc3c106bd 0x11c425b495588de 0x1b3e23586ce896f))) (q (q (w 0x1a221c10d0885 0x171400345cd8b9a 0x1e2e580068b8b 0x2122e5c5ed0109) (w 0x188c0af40858bde 0x17be312815e8bdb 0x6720afc62902bd 0x193c111419d8c5e)) (q (w 0x188e33b82d08447 0xb42312c67905a1 0x19fc16846298cfa 0xb4634082d08c5f) (w 0x1092327c6bd0849 0x1afc21246778d82 0x19e6378850e884b 0x143a33ec6f30a1d))))) (q (q (q (q (w 0x1bfc2b1450f8dea 0x172e38285ca8ac7 0x19e2111c7050445 0x1bac2f446798e0a) (w 0x19f637c867c8bd3 0x18422ffc6b90bfd 0x198c2f546118cc6 0x21633180848bd7)) (q (w 0x17b20cec6630339 0x1bec31145ed8df6 0x198e37e86a28c47 0x17ba2e2c6fd0b89) (w 0x1bf431245ef8dfa 0x17ce37b85f28c4b 0x187230ac6f70c29 0x1bdc333461d8dee))) (q (q (w 0x19be37b866e8ccf 0x19a2327c6f70c9d 0x1b8433846698dc2 0x1e37080068ce3) (w 0x18a20afc6e102bd 0x1ab42f246298dc2 0x19ce35686728bcb 0x1a9a33fc6ad0d0d)) (q (w 0x1ab42e646818d5a 0x18be356862e8b9b 0x179a329c6550ca5 0x195430c45e78caa) (w 0x182632a86088c33 0x1782310c6550c41 0x19542fb45e18caa 0x178e32a85e28bef)))) (q (q (q (w 0x6231ac6550c69 0xa3400c42d985b2 0xa261448018851b 0x62145c28b0031) (w 0xb5400c428f851e 0xb7e16f801885ab 0x6232ac7970031 0x1fe400c46878fce)) (q (w 0x1a9e3f580188d47 0x62356c7cd0031 0x1cc400c46b98fe2 0x1afe3f780188d7b) (w 0xb8200cc7b30031 0x1ddc1704017802e 0x3600682e08d83 0x1b02009c01305c1))) (q (q (w 0x46404442e18f12 0x46608d828e8113 0x1092147c1130ced 0x44c32744258226) (w 0x193e3b686548227 0x1a8a32ac77b0d0d 0x1dfc35346778f1e 0x1a8e3ba86ac8d0f)) (q (w 0x1af2353c7850d71 0x1e0c35f46ad8e4e 0x663b880188d73 0x15ba35ec28112a9) (w 0x1fd22b7c1cb0392 0x210c0068013002e 0x5242a884648d7f 0x1b8617b81fa8d83)))))) (q (q (q (q (q (w 0x70412546eb8e36 0x161c2c085010ad2 0x1612378c5370922 0x12962c084a50316) (w 0x17614b805d11b9 0x1182379c88710c1 0x1bde25e86f58292 0x1be631e86c90869)) (q (w 0x15ca37dc6650531 0x1b1443b84350a06 0xd0c1a089688dfb 0x1bfe4e983608687) (w 0x244c462892b03cd 0x1cc647e89b88e0b 0x1a4a3bbc5650b39 0xf944944785816e))) (q (q (w 0xc7419082d08f13 0x1e5e24184e48f1f 0x1e243d9c8b30829 0x7ea3c4c3a907ca) (w 0x1f9e05b87cd839e 0x10523f5c3a906b1 0x152c3bb47ef87ca 0x224c431835a8fe3)) (q (w 0x105435886af118a 0x1e00385f48ff3 0x16122fac3ad0fdd 0xffc35f47ef85f6) (w 0x23c2e643ff880a 0x108c2568452880b 0x24a621884ec91fb 0x106a495c50703f1)))) (q (q (q (w 0x2ec3c249558642 0x221644988848f0b 0x257635d86af05ee 0x21124dcc3b70835) (w 0x273623784750aea 0x15ca4f3c5591239 0x138420d49ed88ea 0x27be2ae857689c3)) (q (w 0x27c606380cb0fe9 0x27ce0c881930b21 0x27d6142828106b1 0x6440c7892b13e5) (w 0xca431186829257 0x27de2d389648d07 0xb424fcc2690eed 0x11bc4f646358c6a))) (q (q (w 0x27ee0b8857a93db 0x2ba4f7c23313dd 0x63c2e74007800e 0xa4c1a149fd8326) (w 0x27d64fa835b06c2 0xf3a4ffc4230865 0x1a4c3528093011e 0x163a500c67b0c52)) (q (w 0x10ca501c47508e2 0xadc22f4a0585e6 0x11fc2c04a07897a 0x1064181858e9413) (w 0x27042ba4a0b87d6 0x283601782889383 0x16fa4fdc17513f5 0x283e2ce85a3097a))))) (q (q (q (q (w 0x2832508c5ff019d 0x178c3444a0d822a 0x284e17580650652 0x14ec124849911d5) (w 0x14ec2d388ae942b 0x286600b828a942f 0x123e31786dd091d 0x34a25dc6e30975)) (q (w 0x169c50a46dd8d66 0x3400986868dc7 0x97250dc817002e 0xefc3b246518ca2) (w 0x287e29185a2943b 0x28862e4865b04f1 0x34a442c86f1109 0x224c2c94a238c02))) (q (q (w 0x24fe49f8432944b 0x289e24582e50ae6 0x28a619683330d7d 0x217a515c5690b05) (w 0xc0420a47b38f66 0x25940d589ea945b 0x25c23f8ca150fe2 0x4c5064a158ab2)) (q (w 0x16642918460941b 0x117a517c5ab097a 0x12f404385990a46 0x1b62517c5ab145e) (w 0x9044654a3185ee 0x266413c48cb877e 0x34c43881fe9333 0xfac1f2867a90e3)))) (q (q (q (w 0xee404e87f887cb 0x1fae1a087ea9467 0x23aa469c8d30829 0xedc20a4a358b4a) (w 0x28e6191841a946f 0xefc20a4a3b876a 0x3543598418947b 0xddc2938464947f)) (q (w 0xac415c8a189483 0x195c43781fa9433 0x12244ab827e9487 0x9544424a45847e) (w 0x7662e481d8910b 0x23c612a888511e1 0x1054463c8c706b5 0x29260d584cc948f))) (q (q (w 0x163a525c7ef1469 0x253a459c4151166 0xf6c447494f8982 0x9ac2cd488f892e) (w 0x27f413e4a4d8986 0x28b6516841a93fb 0x293e129813b03f1 0x17343c2813d03f9)) (q (w 0x9fa528c62b12d6 0x152c5034a53836a 0xa5c0508360940f 0x117c0d2846094ab) (w 0x15d20d2c5410b1a 0x4044ed4a578476 0x296618882be93b7 0x160252dc54d1205))))))))) (q (q (q (q (q (q (q (q (w 0x1ba42724a5d8922 0x29c3a64a5f8d3a 0x1abc436836c94c3 0x1d341df87aa94c7) (w 0x299e282836c94cb 0x8ec240893f0af5 0x298e5318414927f 0x13b2534c86d10c1)) (q (w 0x178c0324a6b864a 0x6e419289ca80cb 0x272e4e4841a8bc7 0x29b64b8850514c5) (w 0x19962e086650535 0x118243cc8790af5 0x10f2043c45f010e 0x109c4de4a6f884e))) (q (q (w 0x1052539c47f14e3 0x109c0434985930a 0x12cc2c74a758a86 0x29e6460845294ef) (w 0x230422b4a7b86e2 0x29f62a087769183 0x193253fc0d701d5 0x17e2326c86d124a)) (q (w 0x1b1c1ae4a6994d2 0x108c23584349503 0x2a161a28a629507 0x2a261d58a8787c6) (w 0x27ee11f89fb04fd 0xe7e1cb839f06b5 0x1e52545c0bf06dd 0x71c0f34a8d842e)))) (q (q (q (w 0x2846508863e951f 0xee437fc6ff019d 0x106a548c09d01fe 0x4140674a9381fe) (w 0x1a3e3478656952b 0xd8254bc09d1101 0x221a54cc09d0772 0x1d4a54dc3e904aa)) (q (w 0x23141c487e51532 0xe3c3f68a8b0d32 0x1fa414082850506 0x1d4c546872e8ea7) (w 0x9dc4d885908ea7 0x26c61f489da8fcb 0x167a4edc91903cd 0x6b407b4a8d8986))) (q (q (w 0x117a54fc59f153b 0x2a862a484c70566 0x2a8e2a484bd0b31 0x167a552c0a703cd) (w 0x49a553c4c10812 0x1b8435046158c2a 0x2aa621384d08dc3 0x79a555c5330d99)) (q (w 0x1a62556c6ef0c6e 0x169453e4aaf8cf2 0x19644628a9894fb 0x2ace38286989563) (w 0x8ec55aca4304f1 0x2ae60658376956f 0x139255dc4910879 0xd72432c43310ca))))) (q (q (q (q (w 0x2af614082850146 0x1d4e3e583810ea5 0x15042cc8a490b39 0x29261f488ec8f97) (w 0x79a55fc2550b29 0x1d4c3f94ac1811a 0x297629b8a5c8ea7 0x9e2561c1c70cf1)) (q (w 0x2b1e1208ac581fa 0x13f2515c4911455 0x109c22044fd8342 0x26ae29b89aa9593) (w 0x26ba4edc9db06b9 0x9540fd49af847e 0x2b3605f8acb838e 0x1652253c18b094d))) (q (q (w 0x169c3f84acf916a 0x2b4608e843e8fe3 0x9e2262c4c509f1 0x82c3ca4ad38202) (w 0x2b5e11c827895ab 0x160256cc5b51201 0x14dc2b284910b4e 0x1ffe2a687fe95b7)) (q (w 0x282621983a71411 0x1d4a56ec1c503cd 0x9a41024ad595aa 0x8ec13c4adf8a9a) (w 0x2b8e051887c95c3 0x16bc169832f129d 0x253e44481fc85a7 0x4c00680170ca9)))) (q (q (q (w 0x10444b34ae5900a 0x9542ac8953129a 0x2b9e2a4845e929b 0x2ba6179839705a1) (w 0x96612c825b120d 0x1b02017c02f0269 0x1564459425b884e 0x2a40c348b3876e)) (q (w 0xedc4e34aeb812e 0x296e1308a5a938f 0x21bc05f888903f5 0x8940b54aed90da) (w 0x2bbe2c285810316 0x25122b7c56f03cd 0x5624a2c559048a 0x15e02b8129037e))) (q (q (w 0x15ea094c61512d5 0xc5c2664af182f6 0x2bc40f24af3835a 0x2bc643b89130486) (w 0x24da57ac2ff055d 0x1daa57bc25507d2 0x18bc2b14af98426 0x2bee10b876a8ac7)) (q (w 0x2bf633e87150b25 0x25c61df824112e1 0x1bba510ca21019d 0x23841b64aff8ab6) (w 0x281e2138a0691c3 0xdb2580c0bf03f9 0x152448149a7934e 0x26fc22a4b03897a)))))) (q (q (q (q (q (w 0x9543238590937f 0x4440878b00960b 0x44657c878a821f 0x2be629e829f06c9) (w 0x1daa3a4c09b0e91 0x2bec3c5476b841a 0x12f40d24b018e4a 0x12a4461810e834b)) (q (w 0x436088876f021a 0x2c024aac3b512a9 0x1dac3b9410d821a 0x4363c5810d0ed7) (w 0x1de2392cafb0e49 0x2a52086c10d070e 0x2fc32585ff0e92 0x1dac088876f021e))) (q (q (w 0x1e2c392810d0f02 0x43e17383ce821b 0x282c17f850512f9 0xdc423488e08223) (w 0x1c9648c835a88d3 0x1df23a4c3b70e61 0x1402086c10d0702 0x1e2a3b5c497066a)) (q (w 0x23fc414410d821a 0x1cbe56a872e8edf 0x44a212c2870849 0xa1c1474113850e) (w 0xa3e2978a34850f 0x2c0a3b9cabd0e5d 0x152451747798b4e 0x21e2a180868efb)))) (q (q (q (w 0x28aa37bc5490ded 0x11bc57447818a6e 0x238623588fc8f17 0xb4a47ec5651495) (w 0x40446542d385ba 0x232e1738a2685bb 0x291202ec0a500b9 0x152450740a5836e)) (q (w 0x283e07f8a3291ff 0x118e231851d08cd 0x1fc2233c5a511f9 0x16c39047f18a96) (w 0x1543fa405b8f52 0xed416848fd8f52 0x2642024a278752 0x5c5064405821a))) (q (q (w 0x28ae09181e8941b 0x2592332c10d0cc9 0x24640f64a2f8b52 0x160c1d3822d06b6) (w 0x21b44a74a338b02 0x2aac21b494f90de 0xcdc20f4a3583d2 0x27e62a689f8948b)) (q (w 0x2242525ca69019d 0x141c28685771322 0x2af605c836c94d3 0xdac05c82a912d1) (w 0xfc24b4c10d10c2 0xd621f8c6250d56 0x61c33282d1075e 0x73c0fe46ab821a))))) (q (q (q (q (w 0x67c1ac4ad58182 0x67e43b88c50782 0x4342e085f10155 0x2ba626485a28157) (w 0x25360e3823b1299 0x218257dc5a512c9 0x22c61db84131162 0x2fc06080c30155)) (q (w 0x63c0cb84ea8157 0x29de2828a769603 0x9da529c10314a5 0x290e12a81c71486) (w 0x241a471c8e30b29 0x10dc21a82ef090a 0xfb42c742ef821a 0x4240784b038abe))) (q (q (w 0x2c1e33a82ae81e3 0x4341f683ef120d 0x162e0e4858a9613 0x1602585c5a913f1) (w 0xd92252c4a5093e 0x10521b2c5150a4e 0x12da586c41905ce 0x4342e044b7821a)) (q (w 0x171608685c48b83 0x61a1a1c10d0685 0x4343494187821a 0x173608685cc8d27) (w 0x18b2315c10d0c55 0x4344b5462d821a 0x17b608685ec92d7 0x57a2f7c10d0bdd)))) (q (q (q (w 0x4344fa415f821a 0x241e086890693eb 0x1a500c10d1401 0x4343c24007821a) (w 0x29460868a508f0b 0x15ba12cc10d04b1 0x434575456f821a 0x436086812895d7)) (q (w 0x4a62e6861f0281 0x43c587c6290d49 0x1a0c0da8906821f 0x2c4e05189769623) (w 0x9e237ac4270de9 0x26fa58ac71b0cc2 0x26fe21184ad08d6 0x2c5e02885c10bb9))) (q (q (w 0x2c664b5861d027d 0x165258dc54115f5 0xe6c2b14b1d87de 0x158e462867913ea) (w 0x2c7e1f183a9148d 0x2c862a085431079 0x274591c0bf1495 0x3400986b8964b)) (q (w 0x13da35cc827002e 0xb42593c4970666 0x40451e4b29830e 0xcdc2488500947b) (w 0x24be292892e9657 0x2cb6051809b0ea9 0x38208bc1170815 0x110a070c08b0746))))))) (q (q (q (q (q (q (w 0x102e0f281e7004e 0x2cbe0b081650495 0x2cc61f383e30cf5 0x7ea552c2391549) (w 0x1bd2599c1c7017e 0x19bc1574b358aa2 0x65c0a0466f8cf6 0x2ce62978582966f)) (q (w 0x2ce243fc55910fd 0x1bb259cc47708fa 0x15042cd46ed930e 0x267c0f349879096) (w 0x2cee05f894e933f 0x2792583c187160d 0x2a2a4f2c205054e 0x10ea59ec1fd0a1a))) (q (q (w 0x2b02017c43d005e 0x2fc4784ac18a1a 0xdc2478c3e9020a 0x1d8259fc3e91536) (w 0x3f43b04b418202 0x4925a2c73f1687 0x40c1934125804e 0xa3c109824a968f)) (q (w 0x58e23b816902c6 0xedc0aa82130f81 0x58c4238389100a 0x85c39f41639086) (w 0x23e20b1c84302c6 0x11f40b188270b5a 0x58e421854108f2 0x205a0b4c38f1085)))) (q (q (q (w 0x1cfc47888f98702 0x2d2641381af0726 0x2d2e11782370c59 0x5a45a4820d0fb5) (w 0x58e42181631096 0x5a612680b50409 0x256e15680c312b5 0x9f20b1c1630f49)) (q (w 0x8343d24b49820a 0x209c5a0885a969b 0x166c1f0841d049a 0x8b423c854115f6) (w 0x11dc2c083a71672 0x1e9220ec52f08fa 0xfa447c4b41842e 0x21c41b84ad0b2a))) (q (q (w 0x58c27c883f08f6 0x205a043c47708f2 0x1d8404e887d06fe 0x21c41383d7100a) (w 0x224c2e48b410e7e 0x8b413c86570cb6 0x11f423b85811672 0x2d343ed82550a5e)) (q (w 0x21e423841d1096 0x21e0438b411689 0x261a0b1c93d1665 0x11e423e824d04aa) (w 0x20141bd8816883b 0x1cfc20e8b1302c6 0x8ec3ed81c7042e 0x2d3404382130f82))))) (q (q (q (q (w 0x1e9410b873f1686 0x22243758594810f 0xfa405f82551536 0x21e2aa8086883b) (w 0x79c0fd80810815 0x26bc48e813d038e 0xbdc2ac823b0aa6 0x1c4c43b871b0a66)) (q (w 0x259a040c25510fe 0x2a6c59f888908a2 0x2fc12a841d07d2 0x11e6469827e88ef) (w 0x23b444388890dd5 0x20a223dc255017e 0x23bc13b447d92c6 0x244528455590fe))) (q (q (w 0x1cfe11681e68dd7 0x1d8617f8a7706d5 0x105420c83ab0f1d 0x2e405e81868f4b) (w 0x157411a85748f83 0x20162ac88288fb7 0x205e11f81b704ed 0x241a413c78f0831)) (q (w 0x4145704837876a 0x211e1df89dc907f 0x2cf2425c1b30c55 0x21fe05f80350066) (w 0x186a469c339083d 0xb9c27648f98bde 0x23e647c8140927b 0x258e3c7848709c9)))) (q (q (q (w 0x259e12b82510c55 0x11520cfc33f033d 0x261e25688290a06 0x1a4a4d7c3bb1471) (w 0x4f44ad49dd8186 0x6540cd845492b7 0x2a9428685ba8337 0x210a51cc533118a)) (q (w 0xc042754087810e 0xd458b48438616 0x2b861fd8b0a94ef 0x1f040c382ad06dd) (w 0x2ce64b38b1c9617 0x28161498a0506b1 0xb2259ec10300a1 0x1a941e64b3f8672))) (q (q (w 0x15244b246298c52 0x2bd41b54b41897a 0x2d1604e874c9687 0x15d25a6c7c1144d) (w 0x9542c84b4f8aba 0x2d4e176866496a3 0x25ea5aac0230cc9 0xdbc06883050046)) (q (w 0x2d6601180d496af 0xbb4430839f16ad 0x2d5e19f835b06ba 0xb425adc23903d9) (w 0xfb41f78559033e 0x2f405c866496bb 0x4840f64b5f8506 0xd459e4b61846e)))))) (q (q (q (q (q (w 0xabc22686ee967b 0x224c167839b1606 0x2d3e1198b4e889b 0x2d8e23a84730ddd) (w 0xbfe17f830709c9 0x164c183855f05a1 0x1a402443078b2a 0x1a94334829a8093)) (q (w 0x19ea034c2ed079a 0x10fa334c3c1075e 0x15843774b658922 0x1144272456192d6) (w 0xd6c5a9835c96cf 0x19e0cc806696a7 0x27544b282251211 0x10ec08a81850a3a))) (q (q (w 0x26ac248853716ca 0x24f20ccc0870aca 0x210c1cb862905e6 0x24260ee86ee9087) (w 0x28ba49ec5230875 0x1f32517c5490992 0x38c13c47cd8182 0x21c0b540e381ce)) (q (w 0x5ae043826081cf 0x27aa130c08712dd 0x21c006496f810e 0x4e0438012801b) (w 0x1fc200bc087002d 0x21c50c47f1810e 0x28660438aee93d7 0x283252dc08714b5)))) (q (q (q (w 0x21c08b4a0d810e 0x45e0068018810f 0x18aa577c30507e1 0x9641f84b6984a6) (w 0x3400b86a296d7 0x5c00986a696db 0x29c39146a7801a 0x26ee4dd872b16df)) (q (w 0x45e00b8013022d 0x2dba5b8caf10815 0x5c3274b6f8146 0x29344b74b73801a) (w 0x2a361358a8c96eb 0x9ac0734b7784c2 0x1ebc051872c96f3 0x2df611d857a96f7))) (q (q (w 0xb225bfc03506dd 0x141c0f24b81854e 0x1cac11d85769707 0x5bc13b4b858e8a) (w 0x502205c1e50816 0x7ec0fe8253089e 0x8dc3154b8786d2 0x9043a64b89845e)) (q (w 0x2e0e5c185769717 0x2a7a5c6c423086d 0x169c0cc4a9f84d6 0x1d0405187c28333) (w 0x15241358ae8971f 0x169c5bb8a1695d3 0xedc1e083f0942f 0xee43a74b77872e))))) (q (q (q (q (w 0x2e4602680d28e9f 0x2e4e0de81c101cd 0x210a5cac1b7024d 0x8bc2b1427384e6) (w 0x108c34981cb03ce 0x158e462835d052e 0x97e132825f01cd 0xafc18883130b31)) (q (w 0x14040d182608623 0x125c1998b270b06 0x262c1b5453b8a76 0x210e0158b528b07) (w 0x2e5e11b812103c9 0x13e25ccc1b304ed 0x2dca5cdc4bd0382 0x4c5b64b738026))) (q (q (w 0xac11b844296db 0x2e7e14b8b28973b 0x1f340a0c1950281 0x2840c34ad595aa) (w 0x3f45ac4ba18126 0x2e8e25a859096b3 0x1b1446284231409 0x96c11486f4974b)) (q (w 0x5ec0f246f58aa2 0x16d4197841e82f7 0x2ea64f98276974f 0x2a72273c4b509cd) (w 0x1b04230822904ca 0x124429b893c953b 0xbfc5834bab94ba 0x2ebe0ca813e975b)))) (q (q (q (w 0x2cde4c18b370b29 0xbb4015842d0cc9 0x1fd2216c35d03d2 0x1d0a062c0c9018a) (w 0x18a2064c765013a 0xee44634bb185da 0x252a463c33f1362 0x23724a5c5590482)) (q (w 0x1861e1829300c2 0x166c18884f30591 0x169445743118b56 0x22be0b6890689e7) (w 0x1f124d8c12b0b41 0x11825d9c20d040e 0x274c43e44bf897e 0x2ed619f835d13a7))) (q (q (w 0xc041858a5f1515 0x2a2a52fc3f1060a 0x3f44e948c19182 0xcfc06487431122) (w 0x6c413d48918eca 0x274e149862884f7 0x7ba5d3c3f9174d 0x1d0c3b280c901fa)) (q (w 0x2ee620086be976f 0x2eee1f48a9b10c1 0x2ef65db83b90ec9 0x1d0c11680c91441) (w 0x17fc4c58b56977f 0x2f06322864b118a 0x29725e1c3c50ec9 0x12b44cd4bc58b6a)))))))) (q (q (q (q (q (q (q (w 0x2f1e4ad81869337 0x2cc25e4c85905a2 0x19f43834bcb8d26 0x2f3601d8b068cfb) (w 0x2a2a5e7c64503f5 0x262c06780d1167a 0x21259ec0bf0bfe 0x3f45da408581b6)) (q (w 0x76443e4bd1813a 0x7ec283859083b3 0x192c3f34bd39126 0x34a5eac187167a) (w 0x1a645854bd790fe 0x2f6e154860297b3 0x7ba5eec3e7063a 0x2fc5dd4bdf876e))) (q (q (w 0x2f8e07e875897c3 0xd625f2c48d1611 0x28241ac46c78d8e 0x2f9e5e887649413) (w 0x2cf45ea803b1199 0x18a42f080fd152e 0xa4c14b835705a2 0x2f9c2f0c0bf067e)) (q (w 0xfb41f787531122 0x1f7c05f82550de6 0x20c447387431766 0x21fc06848cd8426) (w 0xcfc4668bb6967b 0x1f7c4738743017e 0x2c5a466c2131766 0x3440ff87e70066)))) (q (q (q (w 0x1a842fc810305ee 0x2fc4308aed1646 0x2a5c5778b2497ab 0x2edc07e83b10786) (w 0x1d4c19f88cd0eca 0x1f7c4738743017e 0x15ca466c2131766 0x1b1c49185030e16)) (q (w 0x1b1e245829306b2 0x2fc19f8bbd1199 0x84c3ef88e70e86 0x16c0ac48cd9766) (w 0x9e413b8103035e 0x344011835c95df 0x7cc0468bd5177b 0x4dc0e28aef045a))) (q (q (w 0x198419f81ff03f6 0x2314350860105ee 0x2bbe05f88610d32 0x224610988910fbd) (w 0x21345eac1b304f9 0x8f456c865f0c5a 0xc1416885ff0462 0xf0c0678a21177e)) (q (w 0xe5c3b280fd152e 0x20ac0648743017e 0x2bbc5db83a710a6 0x14fc3a180bf067e) (w 0xf0c52f4ad9825a 0x11fc59286ff072e 0x10f407e884d0522 0x1d940648abb0882))))) (q (q (q (q (w 0x16a41fd859d0a3a 0x93412a88550aca 0x2fc19f882b15b2 0x214c096853f0e86) (w 0x297e20683948dff 0x1f7c46688910dfe 0x1d4c1b383550426 0x1f1237fc8e71766)) (q (w 0x224637f87b9071e 0x250a466c38f0f71 0x1d3c44849438aca 0x26ec0f7474f8dfe) (w 0x2244082833f0e9e 0x1ebc473872b017e 0x178237fc6ff1766 0x2c945e883b107de))) (q (q (w 0x7d43a9876501fa 0xcfc5db82550e86 0x10fa2f0c743017e 0x2ee2249c493053a) (w 0x78421b474f8812 0x2314362867906ba 0x2b6609188de9123 0xdbc1f780350cdd)) (q (w 0x17ec34c80d110c2 0x95c5d44aef867e 0x2d84091856f164b 0x1c4c34a853303da) (w 0x2ea61ae87050cb2 0x21542ac82bd0ec9 0x2df25dcc6ff0b5e 0xf145dfc9230e16)))) (q (q (q (w 0x1bfc19f8765139e 0x2eb25e8c84d0902 0x108c01d80970152 0x1ba40fe81e706de) (w 0xbdc299886d0dde 0x247438687010e12 0x1bbe0e38481067e 0xdbc43082ff16d5)) (q (w 0x1b9c5b5c1fb172e 0x1b1417b853310da 0x10cc1e086cd0d86 0x71c240833f127e) (w 0x8ec377855b0a06 0x21b43748b6a8a07 0x1c0438482f70a66 0x1b0e0e3833f0e1a))) (q (q (w 0xdbc43082ff07e1 0x18dc31e886d0dd2 0x1b0c5be835703ce 0x1bbc2ad85030526) (w 0x71c240823b067e 0x20c45dc8bd085ff 0x6cc273435790a6 0x241c155836a89cf)) (q (w 0x724273856f1612 0x30c09442ab83ce 0x2cca281c9510102 0x18f612a886b1186) (w 0x1b0e42887410fba 0x2dec0e385030ddd 0x1d4c0ed80970152 0x1ba4273870d05ee)))))) (q (q (q (q (q (w 0x8ec2ac891d0e12 0xaaa281c4810dfe 0x19045b083af0246 0x1ba4281873106be) (w 0x1c04384853310da 0xcfc2ac891d0e1a 0x12043a986ff0476 0x1d1c05f82fe8557)) (q (w 0x1d4c36182ab0fc6 0x1bfc11d820d042e 0xaae2db85ad081a 0x1a2a17fc4ab08c5) (w 0xd7e1ae891f1212 0x140e1f782a914f5 0x1ba4435827306b5 0x192407e8913118a))) (q (q (w 0x2ccc43a86f30c8a 0x1d1412a80bf0146 0x213c10682170fc2 0xcfc15587f710ae) (w 0x16dc2d6840d0dfe 0xaf43ad427386ae 0x16b441a85590dfe 0x2fc5e08b328557)) (q (w 0xaac41942bd84aa 0x168a139c35704e6 0x10fa155c0f715e6 0x5521abc12f0542) (w 0x79a320c7431786 0x82c32046ef9112 0x2dc23adc6ff10a6 0x94c08648339226)))) (q (q (q (w 0x2bc40fd81e513de 0x1a6417b853310ee 0x4360e3823b0d42 0x102e33085330815) (w 0x1a8434c853316e1 0x10944ad8aea909f 0x1b544c5862f03ce 0x244c5ae8679033e)) (q (w 0x192432583ef07da 0x9540fd86f30c8a 0x71c11d833f0ab2 0x109630b8126833f) (w 0x21b42ff892316ad 0x21ac30bc6370c7e 0x214631387648c93 0x1d6c461c7df038e))) (q (q (w 0x295a3adc6ff10a6 0xa4423f835d1322 0x342484c441087a 0xac01087050bf6) (w 0x2c2c4bd8ab2927f 0x12b428182d1127e 0x47448484270fae 0x79c0f6850b0396)) (q (w 0x55430b83c1075e 0x1da2281c72d16f6 0x24263f181c70c4e 0x140a4c8c93f1651) (w 0x10a40ed833f033e 0x140e2ac87530476 0x102c57582870a1d 0x71c12a80810186))))) (q (q (q (q (w 0x76c19f809716f6 0x2062ac87530476 0x1c3438d86590fc9 0x3040f3840b1226) (w 0x8ec0e382550186 0x2044a587510ab2 0xcfc10b86c30a06 0x1bfc11d85310852)) (q (w 0x2fc32440818ea6 0x20448442878146 0x16b413986ff041a 0x2c62040c75b0b6e) (w 0xaf43f0450384ae 0x85c3a280a3041a 0x16b404087f710ae 0x9cc21486ff0eb6))) (q (q (w 0x9ce05387648103 0xaf6288851d0881 0x271c0f2843116f9 0xedc11d891310ee) (w 0x41c19445ad838e 0x2bac20a84130d12 0x2f244ad885907c6 0x19260548097067e)) (q (w 0x21840fe83051799 0x104a361c33f06de 0x1f96598897515ea 0xb941748bbf06b1) (w 0x1d0c10588c290af 0x1bfc429882b13d2 0x71c36148c38102 0x79421585748d87)))) (q (q (q (w 0x10ae48988770cf2 0x230a2f1c1070bc5 0x8344614909842e 0x25d61828b7692b7) (w 0x2ccc4308a8b04aa 0x21ac31b886f10da 0x5544ad87d3017e 0x20419f87ed0e6e)) (q (w 0x242648486ff0476 0x2a9253dc0a7118d 0x71c2dd89199232 0x2d763f087671567) (w 0x94c4898b61120d 0x185c0f34b6b849e 0x7f42438b6696e3 0x1914373878f05a2))) (q (q (w 0xedc156883315d6 0x2d9e37f8097038e 0x21dc4e386bd16f9 0x2a404b86c30c8a) (w 0xf9c1db823b0e62 0x1c6a35ec86107c6 0x95452480370816 0x25c0e3894d1776)) (q (w 0x25361db823b0e62 0x2d9a4e3c13703f9 0x4341b7886107c6 0x8ec39880a9067e) (w 0x2362524c6ff076e 0x1aac3c789230ab6 0xc7452480c315d6 0x2a404b833f0642))))))) (q (q (q (q (q (q (w 0x1bfc1db823b0e62 0x22c41f38a488d57 0x1c34138840a9163 0x2cc42438b7d09da) (w 0x1ac4373841b0826 0x22c406188330d26 0x1cc40548097038e 0x1aac37f83b70476)) (q (w 0x1aae55987228817 0x24244f482170e5a 0x230c37f833f12b6 0x20b44ad8b5c9163) (w 0x22c419f86ff0102 0x96612c85908103 0x2482458c29114e5 0x230e2dd83b901fe))) (q (q (w 0x67c0fd842b0c89 0x71c2ac823b067e 0x24644e7419f84aa 0x19b43f2442b838e) (w 0x1b0c06185c50d26 0x1a6435886d10c92 0xcfc2d686c70c8a 0xedc39880a9012e)) (q (w 0x2acc3b246c38476 0x2a408686bc8fcb 0x236611d83b70e62 0x812484cb430825) (w 0x52437a826584ca 0x248619985009233 0x1c8a4adc20d0eb5 0x67a4e7c72d0856)))) (q (q (q (w 0xe3c3ad419f817e 0x21844ba835a9493 0x18fc43689231516 0x256c4e749758c6e) (w 0x1d6c10b86ff067e 0x29ce05f81ee939f 0x2bae32283a713ad 0x273c5a1c2170e89)) (q (w 0xcfc4ba49cf8eb6 0x2bfc3804975817e 0x25c054857b1792 0x1cc424086990da2) (w 0x1b0c2d684230d8e 0x1cb439d83b7038e 0x1d6c19f82170e6e 0x2bfe37f823b0ea6))) (q (q (w 0x1a4c33a8b311211 0x2a435e80c3030e 0x1cc434c86b1012e 0xedc36185ad0d8e) (w 0x111410b87370e5a 0x1d4c3ad833f15fe 0x1cda2d6c6ff0476 0x85c39646bd842e)) (q (w 0x278433e8b848d87 0x20cc30d8645170e 0x218415683e10b8a 0x76c19f810d06de) (w 0x1cc40548097038e 0x1254280410d8476 0x1c744b7833b0386 0x3ec08383e1153e))))) (q (q (q (q (w 0x192442b841b0826 0x213c41986b10da2 0x2e3c08680b50186 0x1cec3a3840b0a82) (w 0x25c10b87270e72 0x1b0c0e3894d0e62 0x76c19f86bd076e 0x8ec3a9875b0102)) (q (w 0x2cc2040c5ad0dfe 0x1b9c48483e312c6 0x1a4c41986750d62 0x2364061884f030e) (w 0x109c0d284ab0e82 0x85c39c874714ea 0x253439880970152 0x1af41db86c3038e))) (q (q (w 0xcfc2d68081088a 0x1bfc11d87530eb6 0x67c4ba886a8103 0x20405189e90fa6) (w 0x1d4c52486ff0476 0xf8c5b5408192b6 0x21d42fd8293060a 0x2b8c5da88811646)) (q (w 0x1fdc4ad87e1017e 0x273c08286ff0146 0x25e5248081105a 0x8dc1178253106d) (w 0x21d40f7830507c6 0x2fc4408b23050e 0x41404b820d0fc2 0x20b43fb89cf0146)))) (q (q (q (w 0x1bfc19f8a490102 0x85c3a340818eb6 0xab41548b28812f 0x43615382fe8153) (w 0x7a45a9802b06b9 0x2cc20cfc913118a 0xcfc4898ba50ac6 0xf9c04085710dfe)) (q (w 0x41c0dc827c834b 0x36c1618612850f 0x8dc11781270752 0xd6c00180c10b96) (w 0x23140cf81e703d2 0xcfc55981c71226 0xd744e9835a81b7 0x49e48988c5154a))) (q (q (w 0x1a2161c293173d 0x7a41ae835b0056 0x191448988c5154a 0x1a60e3833f03f6) (w 0x2b6217fc85d13b5 0x1f94451440b852e 0xcfc37f8743122a 0x158e37088608827)) (q (w 0x2424211813b0ac1 0x21b435881f9172e 0x1a2c46282f70a66 0x2cda0fcc1c70d2a) (w 0x224c4a4859508a2 0x17142a9861b10da 0x1a54345812305ee 0x95419f835d11be)))))) (q (q (q (q (q (w 0x11465dd80c10186 0x209a0fcc1f906b5 0x8dc137862d163e 0x2142e24553867e) (w 0x28ac02885df0c0a 0x276c34a822f0a66 0xa5c2e1408586ba 0x3f408180850526)) (q (w 0x49c2fd80cf01a2 0xd7c5d440858146 0xb0c1afc50b0a0e 0x120c27345618396) (w 0x61c34982d112d6 0x8dc11785331456 0xb0c1ae89db0d2a 0x21437380b90587))) (q (q (w 0x15c419f8561024e 0x21637f80a30102 0x17ec34c8b7f01a1 0x259c51044e7817a) (w 0x18a4317823901fa 0x2d841ae835b0526 0x2f42738913118a 0x1fcc2b8833f010a)) (q (w 0x213437f84130146 0x21541f683ef0b6a 0x216040882b0b52 0x7b40e583c31321) (w 0x1fcc11c8aa5176e 0xd6a2d6c0a3019a 0x1d922e1c35d1762 0x1fcc19f86170b5a)))) (q (q (q (w 0xfbc37f84130146 0x20ac2d4885507da 0x259a2d6c0850102 0x28c17f45df8b9a) (w 0x79c5ce899485ff 0x2d645d846298146 0x18fc491835b16a6 0x67c2fd82ff0c52)) (q (w 0x28c3f98571067e 0x21541f683ef0dfe 0x214040882b0b52 0xbfe20985ad0172) (w 0x2d6a324c5511231 0xd6c5a98bb10056 0x1b4429988c506ba 0x20e425684530db2))) (q (q (w 0xbfc0e2850b0c92 0x2fc05c83690fbe 0x15c419f85ad016a 0x1bfc20980a30fe6) (w 0xfb41f785b5109a 0x20441585a910aa 0x117217fc0851062 0x3f430c81ed172a)) (q (w 0xbb45d882d10472 0x185c462835d06b6 0xbfc00080bd09ce 0x21341f783ed010a) (w 0x20ac2d485b510aa 0x28c3f98571067e 0x21637f84130102 0x1ac451589551795))))) (q (q (q (q (w 0xbfe34a88c50a66 0xd741ad82971699 0x6cc27645ad867e 0xd5452f808489db) (w 0x21620980cd06ce 0xf3425986811671 0xc9c49446199762 0x9bc138867f03da)) (q (w 0xb3c2af859312ce 0x2d841ae82930c32 0x14cc46286e90e32 0x1a744c580fd0206) (w 0x229c52586a10d32 0x2042b8833f10c2 0xb0a138c6ff0146 0xb0e2b081270dce))) (q (q (w 0x259c32c81b704fd 0x3f455289771226 0x173435483cd0472 0xd741ad82970f82) (w 0x2f405c80a3067e 0x2c7413684ea879b 0x224c37481e70ec2 0x1a2c348853310da)) (q (w 0x12cc16583cd0d2a 0x9c405c80bd0586 0x1bfc04085710146 0x6cc0ce43cd867e) (w 0x18ac4b383090286 0x186c5b0836b12d2 0x17142e6853312c2 0x163c14b871b0e2a)))) (q (q (q (w 0xf3428381c906be 0xcfc16182cb0966 0x1bfc05180810ae2 0x9c405e80b9017e) (w 0x10b44b38afc8287 0xa5c2e6835b16c2 0x11341b5419d86ba 0x19d40ce863710da)) (q (w 0xd741ad82970f82 0x2f405c80a3067e 0x177c2c9419d8abe 0x14cc4498b611456) (w 0x28c0ce86950d16 0x6762af80bd0172 0x12d44798b4711c5 0xb0e31589670366))) (q (w 0x2d8409084850df1 0x1f042e686890586 0x142c0e4835f052e 0x50c16782cd033a) (w 0xcfc13880b9017a 0xa1c6ff0146 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(23,73753182891143742128226472),(32,113260906021007),(36,7305658333200229924999),(43,779215655408902277),(45,16644120592),(46,2048751176628746425861783922286597),(48,2048733844561317598386226358026257),(50,15089778950056423038980),(51,1216014784571498502),(52,168796671290066966781149634386960700325908),(56,1144045712428351662),(63,62870636653088118829883528),(64,9297920179767735935061),(66,636376139828978503962292052053),(67,1040433780048076967),(68,100067639189659),(75,1144051205892194328),(82,563012082002665504),(84,2150190460839210870385628521054212),(85,215421516141055859897210675204),(89,116558434312327),(98,136351724003460),(100,136349643087893),(109,69288037761435769936337489603378446342),(112,14161494171),(113,1441203012210237461),(115,102266259734690),(120,8302034716959037333646),(134,127004733988935),(135,20605184100368234344513846969725632540),(136,7748752081750438496603893685411872),(137,218259904036963),(139,981897982156111924),(140,124804368744580),(146,1315079681447600149),(147,38091769213435473229577181088898287817836544278548),(148,30830043577577798159613956),(154,810742502202318980),(159,1324087980348203014),(160,1324114369768120326),(161,1884585851495729125601188460673189937949458457),(168,15790975927630359339028),(170,563000536660877337),(175,1806001728584532012),(177,26296424243129542303285273),(179,1085498366040080493),(180,9076622340864583655447),(181,1148522920622260386),(189,11363685274753373192237),(190,15385147558008749203476),(195,1842008532686258180),(204,9408979020804116955332),(205,13208337187768711503919),(207,69288037731723697135179020372218626054),(210,312051884092832648823290072256851939427275725747683334),(211,1400667318371532822),(235,76473634987712128386293907),(236,26296424220607694466392084),(241,1866130252360779871084523250941964),(247,27808430166941764950343700),(252,19887856751218137450925598265332196665541274809666216579465222),(256,13023964316573926596628),(268,4686035998007800537158),(273,126035017979635242799349786),(276,1144046262788087982),(277,9076897086833086128283),(300,519972560624353408205520308518363897192492),(301,1040457421293019305),(303,105015642783906),(304,1139514621721690274),(306,9076622340865188479126),(307,1153054011597529264),(313,136345146531861),(317,11806195463339513217041),(323,1441214009675595793),(324,887298196832829572),(325,896305396087570564),(326,950348591616016516),(327,1148557009912430780),(332,1459212463857246212),(333,1459221259950268420),(341,5172633493308612027649046307143830),(343,1468229558850871302),(350,135805055565988),(351,1035945575865442438),(360,15053020595190753755202),(361,9408974517204422500559),(362,923326993851793540),(363,1531305793096949828),(364,932334193106534532),(366,563017030140674077),(367,986377388634980484),(368,119860593524899),(375,3969686470582679748221268326546125840978395172),(379,3547447),(383,2090408484063376486515123279544937903630014757048345051142),(387,8276168942867201469388755357417534),(390,77380144857956366622785709),(392,2843685336556786827333892375695790854326255750),(414,1540347076876484630),(417,262468981064678267941168398340),(424,29319919527919614859722784),(425,981902380739747986),(427,129757741392005),(434,1022438075987951764),(441,1008859096646098965),(463,1531276106215890964),(498,119688342092277903713206338),(504,311992929976338370547801489474),(505,311992929939422362203222278210),(511,136354408882380),(514,14942159953224739758086),(517,30528513261087326856183813),(521,74959636293042663605313560),(523,12581116359116990316576),(526,4685968444013389733913),(530,1819509227992162308),(533,4612068869479382556701),(543,129757741613220),(545,30225580658762184805892100),(552,172880225866910014581160223145816110833684),(557,13134568226422339821604),(558,2213825479221123923988),(561,130857387475110),(563,9408979025203169960124),(564,63477573991950504935607605853692813334),(571,38387896242242555199545369),(572,3579091739246187642912),(573,4686035996358532849689),(574,314473646385412919117069566022),(583,2271899778577775274351287710793772),(585,132506520756388),(592,2531609),(594,633901773896676373163666931885),(595,1135039063399170237),(596,11363577185613537116185),(603,314470321470415540720478142508),(605,15053047628335000698926),(607,9076883578784056729766),(610,9445818463005751771311),(614,1080995317645164718),(615,1144046262788145326),(616,125909249728676),(624,106389641581193717604556832),(627,15348082927575582801927),(630,13577312604388730732591),(633,9408979025203170083004),(638,77380144857966262831538351),(639,106389641590200916993515552),(641,314468808837257369253065318406),(647,1945622115810689074),(649,1441220603456757785),(656,130857387319462),(665,3547445),(666,9408965512754617868478),(669,77380587633869975966884002),(681,263407994123709837732882790018842788530753029989056532),(682,38388006967746290587762736),(688,11601851327383812004452774037599338331528522530822),(689,28412966877252667945926678),(695,51177427936563469212387987540404125700),(700,3449189),(705,1932095923027591238),(707,1153060608667254972),(709,11363577188362718978073),(719,1153061708313116862),(720,1139536614974136484),(726,462801633332184017079218392570527962292244),(733,12544222866021097578525),(736,1751936540138848260),(737,462804624196584106184806590227570263031828),(738,1769950938648330244),(739,1878034033519509524),(740,3449113),(741,126033542186047456325828627),(742,1823994134176776196),(743,13208364209916567396390),(744,1148555905367113890),(745,18135842874288826065534996),(746,1148553160883396798),(747,15033171992),(748,1711498158918287452),(749,11364329324686472552473),(752,41209151110066397703981762150866264119),(753,4169450606599229636625),(754,3318031),(755,3350799),(756,3481873),(757,3547409),(758,1751958533056086060),(759,1769972931565568044),(761,3252501),(762,12987079838376621506589),(763,3350805),(766,2213825479221123923976),(767,3514649),(768,3547417),(769,29319919505397767626555414),(770,3219739),(772,3350811),(773,3416349),(774,148568824309665231264286933004),(775,3514653),(776,3547421),(778,1787984030600568836),(779,6267527041043050268294787979460628),(780,285857938287773657948827920787178386273595109281202204),(782,3252519),(784,3350823),(785,14352044320389790793794),(786,14499618272979467206722),(787,562996686222671901),(788,51177306289150289357950901631416680454),(789,1819512527466643500),(790,1842030525603495980),(791,14942340130748496445506),(794,11252991316006586122306),(796,1144031964371361887),(797,11400650838089163833364),(798,38386604889072259125649433),(800,1116976278860898357),(801,13208364209916567248966),(803,3137847),(804,628946084029577244384978870422),(806,124825649627337670324174870),(807,92368775725188),(808,14757962747159199006766),(809,3350847),(810,954843394345042004),(816,3547457),(817,3219805),(818,30225949706249592599789572),(819,3252549),(820,119688268305299409180672066),(823,262474119257666047147430658054),(824,3285319),(825,3318087),(827,1134987379439861884),(828,1878068121400131634),(829,14610298737421724516418),(833,277330608654923736974124138512),(835,963850593599782998),(838,2793793),(839,1445703314645237782),(841,1787965337157812228),(843,1400652473018236948),(845,1711437685778513980),(847,4686035995257209282592),(849,819735405523927094),(851,1035947774888738918),(853,45942760196557260286500888),(854,684627416702812184),(857,2892057),(859,3579082725449997352992),(860,1008926177124515936),(862,1121519463859748888),(863,136354073264332),(864,1040455772025577641),(865,1121496374115221528),(866,3416421),(868,3481957),(871,309521886228302928163606331430),(873,3449191),(874,3481959),(878,1589788262325731336),(879,21103766337815877488550785764095967295),(881,1148557009375109293),(884,3481969),(885,28317776302989068642130713966038496449290116964356),(886,1661881595122647120),(887,846844077627690166491336065044),(888,633901773564567414846562664617),(889,38386863152510234679238678),(890,76775645023141753464930473),(891,9408924972110828724393),(893,1747442840008957956),(894,126035128867289459990429732),(895,6235476935654773530676),(897,1148553160883421371),(898,15384967400829514850324),(903,1540278906014556182),(904,12544348967910376710169),(914,1391662868097286164),(919,548888),(927,1387212592636117012),(932,4612122914324513988628),(935,140204377366732),(937,1491011),(949,9445872508951267483824),(951,13245334269153927553118),(953,186922681524277),(955,9445881522749001416894),(956,1148557009375518910),(958,9408961006405741690977),(960,9445872508951535780027),(962,14647012062339038109700),(964,4685909893919564873760),(965,15053034108739421585474),(967,123314603042287727034376258),(971,111225344864159682825683021),(978,8276094665860639745236720700375072),(985,38388006895683750760792096),(992,15089828501747556081668),(997,633902378359608698477062373582),(998,1396163717401862163),(1005,1711436585125765173),(1010,9150021956458540097589),(1011,1396149973036507155),(1013,1531277205727518788),(1015,77380587633871627382005948),(1016,77078356138423477337497762),(1018,136349240836228),(1020,314466089898014508338383159316),(1023,1148555359906676919),(1026,14093884498193834369118),(1027,2287643989510319243286),(1035,1441220607819104301),(1044,14093884496544566927454),(1055,11806479210458009477145),(1057,56494218272293881969218881507607855110),(1059,12987070831177568067609),(1061,14905478176593219559468),(1064,1116961432769306674),(1068,12618036870511105556559),(1069,3579091739246321958944),(1070,16643498037),(1071,1720444885033271358),(1072,1540282755446382614),(1073,1720444882952806462),(1074,279807698323500494243930701892),(1075,1265563178176659478),(1076,28412966809682178847457288),(1077,11363577188362450542617),(1078,3383639),(1079,3383607),(1080,18740379517029239962648584),(1081,18740379584583234373206036),(1082,25691961310803128658108438),(1083,3416445),(1084,37782916796576829731733536),(1085,37783433354953239219109920),(1086,10330568524683647590420),(1087,103374594950219900188172295),(1088,26297272838392927807021076),(1089,1265563178176757782),(1090,1860056471401062422),(1091,12655038443398636167190),(1092,1540282755446104086),(1093,1396149973036736534),(1094,1148557009912430812),(1095,9445881522748665798861),(1096,8458066893528130193255825274339381),(1097,3383679),(1098,38388006967746293205270608),(1099,11363464594523139842073),(1100,1387154318519672857),(1101,13208364209916567396422),(1102,12080283700),(1103,688152),(1104,136899398893592),(1105,786456),(1106,2892061),(1107,3468402264857574031380),(1108,1535779155818987590),(1109,1445708812874547232),(1110,16711483488),(1111,428359293447726618612752400430),(1112,1121523316177084485),(1113,38388006954232195318456352),(1114,1724931989905735712),(1115,1482905),(1116,3121461),(1117,1855536379099480096),(1118,1932097572764778528),(1119,3579091732649117876256),(1120,2109625644049759195788039638269977),(1121,29319919496391666742566937),(1122,3416405),(1123,4685909891720541347860),(1124,29319661241973535297241117),(1125,37783433336941040001228877),(1126,136901278040116),(1127,1108012517094514854),(1128,3514721),(1129,9445746397716004733073),(1130,2287666510258040504352),(1131,1720444885033402462),(1133,3449173),(1134,1866192158128120523177374324523020),(1136,13208440776058035019846),(1138,1720444885033402430),(1139,1253428),(1140,1720444884831944759),(1141,9445881522748867313852),(1142,1720444885033271351),(1143,3137857),(1144,4685909891718528237593),(1145,4685968442362444513312),(1146,4686022494354065981472),(1147,37783433282889047305846804),(1148,32040297616812779986280454),(1149,10330415389651463372805),(1150,136349240860804),(1151,631425591586668718407550746814),(1152,9445872508951536042172),(1153,9445881522749001547966),(1154,16980549716),(1155,262470492037476332793191841836),(1157,16980549684),(1158,6641584539998488272921),(1159,968383332164452484),(1160,14093884491596093440062),(1161,3416373),(1163,14020088513050473570349),(1165,14362550358),(1166,14020088513050473963580),(1167,257522057164249056065618214932),(1168,1153054011597365424),(1169,3514709),(1170,3383655),(1171,1121523316177813670),(1173,14094708658021262041135),(1174,15033639008),(1175,1153060608667254963),(1176,1720506457818644542),(1177,15237506058024618049606),(1178,9445872508950126370985),(1179,115465033918152339079282710),(1180,703187724824897537175839735820),(1181,1396220891536605206),(1182,1130537662728151236),(1183,210467942521330384915268796421),(1184,37783433354932895502188564),(1185,9445881522749001441470),(1186,14020097521897922011165),(1187,11806425173860825923616),(1188,12618144956902162473030),(1189,4686035991410394767380),(1191,15237433991081509568534),(1192,1396185707164614694),(1193,4685743240939793858592),(1194,12987016787981436035104),(1195,1445724207111176252),(1196,12544200349122673680409),(1198,13023973324872827199510),(1199,1387154318989631508),(1200,3449175),(1202,9445881522749001547998),(1203,1819524075560099884),(1204,31240779577655527425639675988981227375052806209540),(1205,1783483730447679532),(1206,11363757346091440709657),(1207,77380661402821424854696098),(1208,4612235510914549547037),(1209,37783433305410893599178784),(1211,2287666510258040471572),(1212,1387141674270367780),(1213,262473514794756239832709087236),(1214,12618144956902162448454),(1215,9335151505515361181892),(1216,1441221703438303264),(1217,1396149973036736550),(1218,38387896215219308503482400),(1219,945894393560867997995703713830),(1220,841872979896949730667626405970),(1221,3514711),(1222,13171484235866900856880),(1223,1544788004811014176),(1225,4949474988139360190908788021829652),(1226,11363577184513824161817),(1227,136903559659604),(1228,4612235516959716245536),(1229,108203546882508916916019270),(1230,136903425425460),(1231,945879281988109298831693619220),(1232,4612235516959112167456),(1233,1108012517093335079),(1234,11364045576467592421401),(1235,28412966863738020437475350),(1236,28412966809694825110355993),(1237,9445872513900143747260),(1238,16711483476),(1239,12987070831176427241489),(1240,1139536614974136489),(1241,136901412159542),(1242,114860497212360430753120276),(1243,139654687866964),(1244,12987070831176964505632),(1245,98966247743509),(1246,1121526064957112516),(1247,38387564200851427920691238),(1248,940942028867007175288410374204),(1249,1099010815599329485),(1250,1711436584052219964),(1251,1396207697397170198),(1252,3023201),(1253,1661881594988331040),(1254,208924121587772),(1256,1720444882952634419),(1258,633902378211998707192077582498),(1259,1878051627853299732),(1260,2810165),(1262,119989097627488584571437060),(1263,26297162157928486757777430),(1264,767600205018338591858888204310),(1265,27808503967428858670661652),(1266,6937193211099269804917620864696407),(1267,14020097521898996146236),(1268,563003285439946777),(1269,8043748802220791185540),(1270,208915598762076),(1271,208915598639163),(1272,136353871487108),(1273,1720444884831576111),(1274,6896281739058667973788143892611076),(1275,9408979023553701462238),(1276,1153061709319749815),(1277,14020966716625668907040),(1278,886461786031288140784453672992),(1279,13134568226422474448964),(1280,168797668150216573936684183442075429158916),(1281,210015244607582),(1282,881516070503235683983752314957),(1283,1148550411634647255),(1284,3969995471897891329294467802600914741323513924),(1285,115465402853049207104331808),(1286,981897982156251301),(1287,38386973864499874327928857),(1288,1391629878721429524),(1289,33852911673054519103692804),(1290,38388006895683750760775712),(1291,77078356138423477673042082),(1292,633901773896676362166604251298),(1293,981902380337037398),(1294,136347831246941),(1295,9408947493957323702462),(1296,2287666498711490576404),(1297,1950076232515371016),(1298,1860056473280430142),(1299,123314344747336099095494722),(1300,136355616866513),(1301,11363649242107861958661),(1302,1585320401323024416),(1303,9408979015306290380975),(1304,2941239),(1305,42540427933790804630471768255534235668),(1306,257522057164172478927826354196),(1307,12987070831177568526368),(1308,15976758422209103831069),(1309,12986944723789791100945),(1310,1585335794821480477),(1311,29319919473846178935898120),(1312,74357461301979076122427542),(1313,4685743240939995267094),(1314,9445818456959444811936),(1315,29319919527918515347783700),(1317,28412966877236173258014740),(1318,9445881521099734130863),(1319,1396172513025081391),(1320,3456759802610970293228846808983953707041439748),(1321,1441184869127495697),(1322,12544240884268098854917),(1323,1711436586065690677),(1324,1035950524204638342),(1325,77380661434355418943291554),(1326,9445872513900143747292),(1327,1117010369560379489),(1328,92364681420821),(1329,29319919527919614859411478),(1330,138549740183645),(1331,1540298698834763798),(1332,37782326446705681365180436),(1333,111225344855152483302244369),(1334,309514329740872988338164072470),(1335,1099008066954502308),(1336,1121526065091354820),(1337,227807264501402406704774324244),(1338,1121527164602982497),(1339,2619734905938841247748),(1340,12654961887705280823366),(1341,4685909891720541544477),(1342,1148557009912316094),(1343,85839452097665674579779604),(1344,267426484283635822124312592404),(1345,13134590746619634556964),(1346,29319919527921814218211350),(1347,3579082731498988896278),(1348,4612122917624860639254),(1349,12617964804669589348377),(1350,1153061708514443439),(1351,1387141674270367764),(1352,3579051193653321211926),(1353,12986944727638283100185),(1354,1261061223655587860),(1355,26297272838392927807053849),(1356,12544222866020157857817),(1357,12655038445049581330454),(1358,345767763420894166528931127499050922016918),(1360,140203236540623),(1361,9445881521099398504670),(1362,1387155418031472669),(1363,1153061708514320574),(1364,127008962683044),(1365,2924853),(1366,36875853429412795251048468),(1367,1544801748974714930),(1368,11843246591219194896409),(1369,3579051201351647666205),(1370,2287666511357552099350),(1371,37781219506949421613187094),(1372,9076798001593970114695),(1373,9335151512112632447140),(1374,12617996332616565071891),(1375,1720444884026638391),(1376,1387190604416909365),(1377,15385134050509878386741),(1378,1441185969645789209),(1379,1441220604396281881),(1380,1099005318040944804),(1381,1396185707164639254),(1382,11437553330685045284889),(1383,38387453493361538668937248),(1384,129757741613093),(1385,1441205211233746973),(1386,93702598165064096694820870),(1387,1441185969176051741),(1389,1148557009375502556),(1390,1387207095547764756),(1391,1148518522240155798),(1392,140204712927415),(1393,84628017489329076144701465),(1394,981901280825409620),(1395,1148548762367180998),(1396,1148555359436914863),(1397,1400740985852018708),(1398,15237433991081979469849),(1399,4638727882351105422964080925603990754098855956),(1400,15385147558008279416877),(1401,131957436235919),(1402,1468229559052197894),(1403,115465033918153988346667030),(1404,1031445275242807444),(1405,9408979025203304448222),(1408,13577312602188096593959),(1409,1720444884026613847),(1410,1400689311288770615),(1411,30830486412040401280090116),(1412,2576128491667288936085707345477676),(1413,8296352310013454361379438493581316),(1414,1585320401457225760),(1415,12876304794493026664514),(1416,18611342099260499994968268333337944110),(1417,25691961333321128002977817),(1418,210560637960224),(1419,2435051291319650533380),(1420,32038674285319895036256262),(1421,1148557009912447198),(1423,29319808824936074953621524),(1424,136905774579814),(1425,28412966877248818111520788),(1426,14094753694022032130095),(1427,1153060609002946765),(1428,262470492037476332790507159556),(1429,9445872508951536083120),(1430,116551789518869),(1431,12685050031),(1432,119687567288493311217205314),(1433,11437373172956055117849),(1434,1071983720276615337),(1437,15237433991081509568537),(1438,6937351691901245574964989965533191),(1439,1013418780964036744),(1440,9445881522748665946334),(1441,1135044006637436952),(1442,92364681191445),(1444,1441205211233648665),(1445,1842030525804879918),(1446,17614238568164834107961725334996574212),(1447,208915598770235),(1448,1720444884832075831),(1449,6896266878942124250284575321800708),(1450,30225949706249592599814150),(1451,465562775817001839479646700767038520082452),(1453,1387137824704405524),(1455,247614304797877565876598923268),(1456,1387164214124453908),(1457,227056332455986),(1458,1139543212245418148),(1460,14905446627756328017964),(1462,981897982156128310),(1463,83568588398613),(1464,144296340689205325230745844317963187044372),(1465,119860593524904),(1466,633902378359595188227398795426),(1468,1148522920823586978),(1470,1711436585126035509),(1472,114362363740231),(1473,114859316620739711664037924),(1476,1819512527668027438),(1477,11275313213),(1478,13134550211474074664996),(1480,10330320810210796642311),(1481,1085469776657326242),(1484,1441214007326769199),(1485,77380661380311127124451497),(1488,15089819494548301324294),(1489,14093884496544566591535),(1491,9335137992517053178016),(1493,9445872508951536042180),(1495,1324092928687398918),(1496,2515281263158786803703399991230492),(1497,12282306612),(1498,26297272829385728552280084),(1499,9150269658286537719830),(1501,4685909891720541560854),(1502,841883854657747412419073966085),(1506,9335178533710396661980),(1507,67964043233924354043150126101660057604),(1508,267918644895784199447479418080907264428498130846236676),(1509,2150175607069896720337864199553028),(1511,1873531533537984534),(1513,124833028428553792187195414),(1514,1441214007326662688),(1515,6937351691901245574968838457573383),(1516,8438495061204280295303905735229444),(1517,255044968012293734397450125334),(1518,34155954870289456265691158),(1519,309514329408786528776199782420),(1520,4685909891720541560857),(1521,123151745032217),(1522,172884213794315999365151217887529065201710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714383,get4 s2714383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18642598237133d 0x1c641ae82ed1762 0x1a644c580fd118a 0x21844538a4b0c2e) (w 0x261a0cec0a3067e 0x96c41c89110a06 0x2494449836b054e 0x8dc117868b10da)) (q (w 0xcfc31481e706ba 0x50c41886ff0146 0x16a442a85b5109a 0x1fcc04280811056) (w 0x2fc3ef80bd0172 0x3f447d42718826 0xb0e1768bb112f6 0x2d5416182a91071))) (q (q (w 0xd6c15382ed04b6 0x17fc491836b06ba 0xcfc31b863f10da 0xb3e41880a30fe6) (w 0xd6c5a980230585 0x1c4c30088c506ba 0x11f441482a90e36 0x71428386491072)) (q (w 0x2f43ef82cf04e2 0x67405a80bf0172 0x1bfc0518571067e 0x16d442681431062) (w 0x20441585a910aa 0x9c63f98413010a 0x12ac41c8b350fbd 0x157c581882911d2)))) (q (q (q (w 0x1c8402d8b3e8587 0xa9c5aa80d50206 0xdac14880b9017a 0x23144b0835d16ae) (w 0x1c6c38987150c02 0x20c413882cd0586 0x16d442a884d0286 0x20419f882b0b52)) (q (w 0x1bfc20980a30fe6 0x2d3420a4271810a 0x231429986b11456 0x41405185ad0d2a) (w 0x10c4276862a8613 0x26541ae85cd045e 0x1ba45b08a2b03ce 0x1ac435a8533118a))) (q (q (w 0xc2418e84190d76 0x2e408280a3067e 0x120c4b44309817a 0x247c54086990246) (w 0xd7e051833f1122 0x297a1e6c8c30ec9 0x10b61aa80cd06ce 0x104c04283cd04e1)) (q (w 0x2f3a042c6ff067e 0xfbc1f68255024e 0x29aa093c1c7067e 0x29e442c42718372) (w 0xea451380a9095e 0x2da21d4c33f076a 0x9ac48143cd849e 0x1a2218c5490992))))) (q (q (q (q (w 0x2aea034c3ed04aa 0x113629b8bc50a46 0x1d9405387251549 0x127c475447d874e) (w 0x259c13d862c89d7 0x244c32f8b610b16 0x8e405185fb0bfe 0x13c3e0427b81fa)) (q (w 0x18bc13d80cf01aa 0x28c19f806105a2 0xfb41f780fd0472 0x184453f80f089db) (w 0x1afc05a869500d6 0xf4c1ec8bb706b6 0x1c8408488d3074e 0x1fcc19f83e109da))) (q (q (w 0x3f411c80a3019a 0x524102406b8eca 0x1c412f80f18aa2 0x24bc5978b27126a) (w 0x1afc19a84970b0e 0x1e345228ba707ea 0x24d412f450395c2 0x184407580d701e6)) (q (w 0x1afc34a83f9065e 0xe9c1e983d906b6 0x1d943c6833f0a06 0x9ec02788fa81e7) (w 0x184168862f0f82 0xcfc05180fd0472 0x147c020820484f7 0x74c11383a501f2)))) (q (q (q (w 0x37c07340418496 0x146410283a5028a 0x1042c285110a2e 0x1c2020c25f0ace) (w 0x1dac49781bd01e2 0x102038c497164e 0x2b8403886bf07ea 0x1e3419b893504be)) (q (w 0x1d44b3827480e3 0x184406a8b6101da 0x173433086010a66 0x28c1ad805d0d2a) (w 0x9ea02ec0fd0472 0xe9c1d8807105fa 0x3cc084872100ba 0x2d405c80bd109a))) (q (q (w 0x21540358a4b0286 0x2040ed833f15c2 0x20ac05180850fe6 0x1d9407e86ff0472) (w 0x22d42c740718826 0x141c2b084b3063a 0x2f419f8b1f0612 0x28c08283e91496)) (q (w 0x74c25f80e681bf 0x154412f82050a52 0x27e41f088c281e3 0xcfc3b28a7b10aa) (w 0x1c437f80850102 0xa6a038c4130fbe 0x19ec382893f0cce 0x185c1e185fb03da)))))) (q (q (q (q (q (w 0x1fcc19f8bb7019e 0x3f411c80a3019a 0xcd450641438eca 0x1bc45d58567065e) (w 0x1020a2cbc5089a 0xcc435f8567094a 0x1e34469841f0656 0x1c1442181ec8083)) (q (w 0x196414dc913118a 0x1c840dc832b84fe 0x51442680410212 0x2143f981db067e) (w 0x8e441885370146 0x2d41f0876501fa 0xfb40a180bd0172 0x204570885507de))) (q (q (w 0x104c3ef80711056 0x1a4c30340418dfe 0x3b4075801d01ba 0x1a54300861101aa) (w 0xe9c23e835b0392 0x50c05c80bd0082 0x1fcc19f83ef07da 0x1bfc11c80710146)) (q (w 0x2154209876501fa 0x1f7c415808115c2 0xa7449e85808083 0x7b2197c537093a) (w 0x6dc167856f0042 0x9fc06a82c304ae 0x19642fd871304f2 0xcfc0a2884d0536)))) (q (q (q (w 0x20c43f9857103b6 0x2f405c88550472 0x3f44158ae11496 0x110a198c0a30eca) (w 0x7b4076802102f2 0x1804299861101aa 0xcc41d3835b0d2a 0x10452580b9017a)) (q (w 0x2143f98081067e 0x8e403887df0146 0x104c3b280fd0dfe 0xfa44fc88548083) (w 0x10b4020407187c2 0xc145d840418826 0x1a84299886a810b 0x2c8c430856304de))) (q (q (w 0xcc605f81c70146 0x3f455284a115c5 0xe963b28335838e 0x244c316823710d5) (w 0x17ec513824f04a6 0x2a541f3887503de 0xe9402043f5820a 0x7ba020c6ff0826)) (q (w 0x1021fcc3b901fe 0x49c0344413841a 0x2042d986bc80d3 0x2fc03441278082) (w 0x1f4c09380a3083f 0x1fb42b886ff0826 0x2042d985a5105e 0xcc435e41278082))))) (q (q (q (q (w 0x1bfc09384130fa6 0x49e04080410b66 0xfa42d2820d0fc5 0x104e0408041024e) (w 0x1bfc2098ab30ed1 0x169409383e9067e 0x1d8a209c0410102 0x10b604080410b62)) (q (w 0x110e39182170081 0x25c37f812714f6 0x25e02080810b4a 0x24c2226c9d70c89) (w 0x1ce40cf8a750e26 0x230c216447d8e5e 0x25c0938413067e 0x2ebc488442d8dfe))) (q (q (w 0xc74310866f130e 0x252420c8b0d0f1e 0x21b449288930d62 0x154a252c68b118a) (w 0x1aec11789d104ae 0x180414d819f1126 0x8c06a85fb0bf2 0x37c252835d16a6)) (q (w 0x10b419f8b1f0662 0x41452580b9017a 0x49c20980970146 0x22a43b940df8dfe) (w 0x1bfc19f80df0506 0x2042d287690826 0x104c04b88c30082 0x25e19f86ff024e)))) (q (q (q (w 0x110a06fc2170e45 0x49e37f80a70146 0x1d4a0cfc20d0fad 0xe3c3e94413841a) (w 0xcc2221c20d085b 0x1bfc4518443083e 0x10420981270ae2 0x8343a841278102)) (q (w 0x49c0208a7b0827 0x29ec06f441f8dfe 0xb42252c3e90662 0xa4c3368a2703f2) (w 0x11442e281870d26 0x9541f4833f0816 0x7e65dd80c10186 0x1bfc09384a5083d))) (q (q (w 0x83436141278082 0x19342fc80ce883f 0x2c0a252c0bd055a 0x21840ce898b0e32) (w 0x145e20f80408a07 0x8343f18b410fb9 0x10245b6419f833e 0x12f4593851f8802)) (q (w 0x1f5c3f1819f0fba 0x774177419f841a 0x9e428581c90366 0x198436482ff1692) (w 0x1a5434880b9017a 0x28641d3835b03de 0xf841f38777049a 0x15943ba87531642))))))) (q (q (q (q (q (q (w 0x8340cf8b1f0fc6 0x110c082833f0a5e 0x25c09385170146 0x77637f80810082) (w 0x774177c8c30ea1 0x145c221820d067e 0x1f8c21886ff0082 0x25c093820d0fae)) (q (w 0xcba0eec0810082 0xf8428f8a47074e 0x13244d8877512de 0x7743ea8a75084e) (w 0x2c8410687e30fae 0x28c2218105067e 0x2040208097024e 0x226a0eec5170dfe))) (q (q (w 0x7bc0d283690da2 0x286425583a7094a 0xcfc1f0877715f6 0x1d4c22181050a5e) (w 0x1f8c2b285410eea 0x145c05181dd041a 0x49c37f8041012e 0x105c1ad41a58102)) (q (w 0x286449a83a70636 0x1594526877716ea 0xb2402180ee85ff 0xbe418882270216) (w 0x165c12581c302ae 0x2c9c49a85010b02 0x147c2338333092e 0x69452580b505fe)))) (q (q (q (w 0x76c19f8367149a 0x1114082840d019a 0x15942a087750886 0x28c0ee820d0fc6) (w 0x14bc04b86ff0a2e 0x10e09380810082 0x6943bb81ab15f5 0x8343f1854107c2)) (q (w 0x1040938081012e 0xa5c3e083a881df 0x2f4184850706be 0x3bc5258a470172) (w 0x108c02187dd163e 0x1d4c2218105067e 0x145c05181dd041a 0x24ca021c6ff0082))) (q (q (w 0xd6c0f7868b06d2 0x28644d883a70842 0x98c13584ab01ce 0xcfc1f0877715f6) (w 0xbbc2b285410a5e 0x1f8c3ba80430faa 0x110c08281dd041a 0x1bfc19f85170146)) (q (w 0x49c04b80810082 0x13944e484188087 0x228c55980de81df 0x1bfc0218041067e) (w 0x69619a876881bf 0x7d43a9833f07e9 0x70e05f83310146 0xd6c1cf80851515))))) (q (q (q (q (w 0x192c462898b06ba 0x1ddc1268b330c8a 0xf840e181a50a82 0x37c0518331066a) (w 0x49c02181f50ea6 0x2042b886ff067e 0x2692021c0970082 0xe9c35085850a66)) (q (w 0x28c19f88a706da 0x2ccc208844c8103 0xf842ce824d10ea 0xcfc2b285410102) (w 0x2862040c0a30a5e 0x9340d58b3315d6 0x2161f085990b3a 0x15942cd83150eed))) (q (q (w 0x37e19d8500812f 0x25ba093c22d03d9 0x1ddc135826109d6 0xbbe1c9872883bb) (w 0x110209ac1850269 0x2aea099c2a10266 0x132423043098a6e 0xa840978ac88623)) (q (w 0xe9c291898886bf 0x14dc24889011356 0xfd656187be8753 0x7b2208c4a103d9) (w 0x1a642998705085e 0x2d407c44178d42 0x113624c8b9a8843 0x152407380870621)))) (q (q (q (w 0xc4614e897e810f 0x296a183c30712f9 0x98c07344a5897a 0x21b4449830689cb) (w 0x102c0f481870c6e 0x1bcc06081c7067e 0x2742183c3e904aa 0x1d3c4fc440b91de)) (q (w 0xb1c0bf850089d7 0xbe4de802f087a 0x1d32086c1370219 0x2de20bfc7ad14f6) (w 0x2e041b5426384c6 0x154e26689028a2f 0x27e22b0c98d1505 0x291c3d6879307c2))) (q (q (w 0xee408088c71566 0x2984456833f0e9a 0x16940bf879c8ac7 0x28ca0bfc5630b66) (w 0xcbc24e82f915a2 0xa043828658865f 0x1a62195c32b04fe 0x6741b6839d0b96)) (q (w 0x6760e580b9114e 0x158e0e580b916e1 0x6722cbc6471221 0x2c8a0cec571067e) (w 0x5fc3c845ad820a 0x172e20086a682ff 0x92a2a9c0970aa5 0x5341324225844a)))))) (q (q (q (q (q (w 0x9960d98b88829b 0x228c57083a50fbd 0x41c45f45df9056 0x102e20589768c0f) (w 0x53230bc17f0f51 0xe8c1a9414d8aa2 0x14bc233408b8116 0x4ce29f813286a7)) (q (w 0xd0a1d1c5b51655 0x101c3f84343850a 0x1886140866488cf 0x2c1a314c54f1481) (w 0xf1453446498506 0x19d6140897a8ccb 0x2a2337c2830cdd 0xd1458f40a98506))) (q (q (w 0x19f60028ad48507 0xba2b0c46b0ac1 0x8240bf402f8a62 0x1a061d381ee8cff) (w 0x1a263bb8a2f1431 0x1ddc21886811431 0x4142d680bf07c2 0x15942d2879d0e52)) (q (w 0x1eb43b6838f042a 0x150c297833f0f26 0x24ea218c17f0cfe 0xf842fc877710de) (w 0x1a0605f85ad152a 0x28143e682971791 0x2494126879f1412 0x2314362886f10da)))) (q (q (q (w 0x17ec2fc877703ba 0xf8c440844f0896 0x4143408a9507c2 0x1e8c2b2833f0b5a) (w 0x1ca445680bf0eda 0x1d4c29787a10f26 0x19fc3d685a50a82 0x5fc10a817f0862)) (q (w 0x2fc5dd88ac83bb 0x2f4a218c2090f26 0x854394444f90de 0x7740bf84310cff) (w 0xcfc461841282ff 0x2d24271841a83bb 0x1a5446286610d62 0x93450c83a706b6))) (q (q (w 0xf8458d87770992 0x10c082819f03ba 0x1cb43e985650b4a 0x1ebc3f187750fb2) (w 0x14bc19f8217041a 0x145a0cfc543088a 0x160420b815705f2 0xccc24b822d0a02)) (q (w 0xcfc17f851f06a6 0x15942a087750a5e 0x4143ec80430b4a 0x55e10682170e5a) (w 0x1d443e0806105a1 0x7bc11681230e3e 0xe9c1478a3301be 0x25bc50c81c10932))))) (q (q (q (q (w 0xf841f383e30eee 0x11ac3ee8a4d02ae 0x1dd43a9852f067e 0x10c2d285650a82) (w 0x1cb43e981050fb2 0x1f2a030c20d042e 0xb1c1ee893505b6 0x25bc095849f087e)) (q (w 0x147c3bb826b1432 0x169403087d5065e 0x1dd43eb85410aca 0xd5410687af0fc6) (w 0x1860cf852f067e 0x5fc030840d0885 0x12a43df862480c3 0x1d4c236842f0db6))) (q (q (w 0x10a06fc29303ea 0xfe45da80df0ebe 0xf8c1f38445067e 0x17ec48981050b5a) (w 0x1eea06fc0bf152a 0x20605f88350102 0x1efc340803b0cdd 0xf9c08288810f92)) (q (w 0x70a0abc5ad07c6 0x55c0cfc1c716c6 0x1aec04080df12aa 0x41454a85f90c02) (w 0x150c222817f067e 0x1d62040c061017e 0x1f2206fc7b9066a 0x119409b8681034a)))) (q (q (q (w 0x2044408427054e 0x150c03080df020a 0x1f240e1882e8103 0x20406fc5a51092) (w 0x1aac39b408180c2 0xcfc04081578e56 0x2060bf821700c2 0x1bfa0cfc33f033d)) (q (w 0x1ef42a086810896 0x17e40cf87c90f7e 0x2fc0828a951102 0x15042b28084833f) (w 0x1ee441787830662 0x37c297833f033e 0xcfc10b808102ae 0x1861c7806102fe))) (q (q (w 0x1ebc2168a7b0ea1 0x206030817f041a 0xbdc23a84730a1d 0x71c1988b3300d2) (w 0x7d43a98255067e 0x2334034c0bf1776 0x2162b880bf1776 0x114421782cb060d)) (q (w 0xfa40fa875303f2 0x1cea06fcbbb0186 0x11f44c1897d0896 0x37c06d86450d32) (w 0x95419f873d0086 0xfa40e381f50ea6 0x85c5dd80c10186 0x18404080851146)))))))) (q (q (q (q (q (q (q (w 0x85c395404382fe 0x18404080850086 0xad4164404382fe 0x5fc109804280c3) (w 0xe52040c85d0087 0x10c042c36706aa 0xd7c035883081b7 0x2d406280fd1496)) (q (w 0x1e3442a80f10eca 0x1f7c0a48337126a 0x1d0c42085b5074a 0x1e34252804301b6) (w 0xe943ef8337126a 0x10c06d87430b6a 0x1741d8827a81bf 0xaa407981090e42))) (q (q (w 0xdac05a80b9017a 0xcfc03584171496 0xe943ef80410fe6 0x8e407e88391082) (w 0x1d0c30b85b50eca 0x3e202ec0430f8a 0xc5c18a8781044e 0x13dc5c986bf018a)) (q (w 0xe8c1e983d906ae 0x17441881450922 0xcdc49a878d04be 0x36c2da83a50fbe) (w 0x10c3e287430c2e 0x1742ef885480bb 0x36c20680df00bb 0x37e02187c50c2e)))) (q (q (q (w 0x1d9405a80fd1495 0x1bdc42a80f100d6 0xe943ef878d0292 0x10c3a188410b6a) (w 0x145429b883100ba 0xcdc2da893501be 0x1f1430b80db081a 0x154454e405d8086)) (q (w 0x157c30c406b8292 0x1c641ae85930526 0x9bc34c898b118a 0xcfc5258861114e) (w 0x3c60e5864881bf 0x3ce021885d0f89 0x192438982970e09 0x133c12682fd0b2a))) (q (q (w 0x14a4255814d040a 0x2f415386c108c6 0x21841b580b50172 0x5242a88445067e) (w 0x6fc03f8158828b 0x1ac294820504be 0x16c39083390212 0x1e343f9876509da)) (q (w 0x215442087430f8a 0x1ae1f081490aa2 0x14cc27380f103cd 0x7b203fc695118a) (w 0xf0c2178aef1226 0x1fc1ad835d0b86 0x2d4062836f0036 0x5141f683ef00d6))))) (q (q (q (q (w 0x1fcc19f80f3082e 0x36c20688410082 0x1f7c02e84450c2e 0x1f1442a857100d2) (w 0xa2a035c0430e86 0xaec062814d03aa 0x20c412d835f0dea 0x215403487df00d6)) (q (w 0x1d0c30b878d0ae2 0x177c02e80430f8a 0x10c3e280db081a 0x146c292820480d7) (w 0x141c16781e680ff 0xa6c38988290586 0x140c0ce80bd10ba 0x20c420687f3067e))) (q (q (w 0x12b4420804108d6 0x10c2b880690fbe 0xa5403188dc81e3 0x259c58485cd0786) (w 0x9e40db81b304a2 0x19643b280fd0656 0x1fcc19f80bd0536 0x158c0a180431082)) (q (w 0x3c41f683ef0102 0x10423587f310aa 0x177c021884d1082 0x36c206806b1072) (w 0x1743e287430c2e 0xbb458440638086 0x8bc1ad835d01be 0x105c4628239046e)))) (q (q (q (w 0x53405a836f0d32 0x11841538229031a 0x1a43ef81490d82 0xcfc2b885df10aa) (w 0x10423588390fe6 0x20c4021884d1082 0x144428a85190a6e 0x36c206805d00c6)) (q (w 0x10c3a186170f8a 0x174105861680bb 0x1f143f2882a80c7 0xcfc02180630fbe) (w 0x18c1c8805c80c7 0x18e02187a880bb 0x1d0c034c0fd0ec9 0x1f7c103806280d7))) (q (q (w 0x1782040c05d0086 0x2fc5dd88410ae2 0x10c42a80810e86 0x231413083a881b7) (w 0x21f427b85fb0346 0xcdc1d1806b0922 0x1743c6833f0b6a 0x215405f8bbb1056)) (q (w 0x36c41880810e86 0x136422740db8086 0x95443e81d90bf2 0x18c0208069017e) (w 0x21043a180db109a 0x10602188550102 0x10402e821100c5 0x1a651884568083)))))) (q (q (q (q (q (w 0x1f7c05f88b70e85 0x36e3f788ea8103 0xfc206fc0fd019d 0x2ed45db839f05da) (w 0x3343f98841067e 0x231407e8a97060a 0x3c63b280df0bf6 0x10c02e82070101)) (q (w 0x22dc20680848103 0x228a042c04300ba 0xdb4350860101be 0x1d940318081067e) (w 0x228a079c043010a 0x81c3ef858d01e2 0x10404280630102 0x106079804300ba))) (q (q (w 0x1c8a021c40b04f1 0x277a02ec101020a 0x18e05f88c10a16 0x8540208b450e51) (w 0x22ac14340818c2e 0x167a042c107064a 0x13e41ee81a10742 0x130c52e84910a76)) (q (w 0x169c2b289ab04c2 0x20604087a881e3 0x2f5a079c4b511e5 0x41e437886d0b92) (w 0x1020a1c6570cb6 0x84c04082171376 0x9cc3e240818102 0x3220a2c0810082)))) (q (q (q (w 0x5140408041116e 0x6dc0d9862c8083 0x98426184f68103 0x169c07889ab066e) (w 0x5aa078c4910aca 0x5162d38779089a 0x5365c9830d010d 0x5160a2811b0ded)) (q (w 0x12ac102824d0b29 0x2d423284630a52 0x224c4be836d054e 0x55e1f4855110da) (w 0x4c00b800d0231 0x148c28a85848233 0x6364db885482ff 0x67602089ad0f51))) (q (q (w 0x218c2c78a0b0dbd 0x1aec38d8b0d1406 0x33a0cfc2850a0a 0x22f20d0c0b51106) (w 0x28440f441a58f1e 0x18aa0dfc1cb0172 0x8bc11b896701e6 0x76643380ce81e7)) (q (w 0x2d840f681230add 0x2bd41cc836a83bb 0x3ca0fcc6730c5e 0x2f41b640f384ca) (w 0x7e631781f90732 0xba103c9670085 0xbe21385b10922 0x33a024c0530091))))) (q (q (q (q (w 0x131c2d140538d66 0x1f22113c2690423 0x8a6126826915ae 0x122088c1110831) (w 0x812024c14f0576 0x99413e414f838a 0x202212dc96704f2 0x53a132c041041a)) (q (w 0x216c0f3814f849a 0x8343b280710472 0x9e2137c1490aa2 0x83442e81e7029e) (w 0x53e0a485510cc2 0x83435f822710a9 0x1aec20a83e107d2 0x2d4137857d029e))) (q (q (w 0xf6c1ea83a70aa2 0x834038414f820a 0x2154114821080e3 0x8343b286bf0423) (w 0xf841f480710afa 0x180432f86bb082a 0x4140a780cf0bfe 0x15441d383d507b6)) (q (w 0x2c340fc8418829f 0x234417e80f3082a 0x1c6435f884d12c2 0x10c25184990e2a) (w 0x2154082825f0b26 0x83442087f30f1a 0x111405a807f049a 0x15942b385570292)))) (q (q (q (w 0x21b4449846881e7 0x215408280cf0bf2 0x1c42b280f3041a 0x24140bf85870b0a) (w 0x3ce0a485510082 0x8140e2885d03cd 0x2174021417f8aa2 0x934134885507d2)) (q (w 0x4140a480b502fe 0x67e1a2819e82ff 0x16f41f4836d09a6 0x57c32841f990aa) (w 0x89e0b781b302bf 0x7b422e8a210392 0x21043b2823903ce 0x514426858d020a))) (q (q (w 0x17e4300886d03f2 0x834082817f019e 0x994222814f01e6 0xf6c35f414f833a) (w 0x10c42a417f87aa 0x6841028adf049a 0x6860f381c50a1a 0x2d422e82271441)) (q (w 0x21540a28adf109a 0x6840e281c907d2 0x7b40a4855103ce 0x8b410681051082) (w 0x92a0a7c19d029e 0x8140e9892f0316 0x3cc1168279049a 0x33c20a80b5074e))))))) (q (q (q (q (q (q (w 0x5242a88071020a 0xf841f4821080e3 0x15f40bf84150eca 0x55a079c551074e) (w 0x21542de84d3033e 0x1fd20c5c149088a 0x1c84024808700ae 0x14a40e981d5064a)) (q (w 0x62c0a28adf109a 0x1263c681490832 0x5240c4818302b1 0x6040c2815880af) (w 0x74c07380570b12 0x21542b28adf15d2 0x3cc02483e107d2 0x354067804b016a))) (q (q (w 0x1c4106878d020a 0x14cc2ff88d10cb2 0x53c31b863f1226 0x9940a48041120a) (w 0x8344154049833a 0x1f12024c19d0092 0x1260ce8049041a 0x1243ef80411365)) (q (w 0x15e1c288088093 0x1f3a038c041041a 0x12403887df070e 0x9e2024c19d0082) (w 0x1c607e80df02d2 0x1c2043c1b712cd 0x2792038c23915ba 0x93425584630a42)))) (q (q (q (w 0x55c28288630b1e 0x224c436855107d2 0x5161eb875481e7 0x18aa0a7cb8903b9) (w 0x9fa0abc231047a 0x10da043c279010e 0xfec34441698046 0x6062b285490b52)) (q (w 0x96c043815b1711 0x12420f8742810f 0x7d410d4049833a 0x2a5406f875882b7) (w 0x21520c2c0bf0307 0x20320c5c78d0302 0x62c1c3877b0302 0x10448280df028a))) (q (q (w 0xf5c1c3818a828b 0x150c2d989428303 0x9340c08809101a 0x5142fc886f1666) (w 0x5160208905017e 0x100435c873f06a5 0x20bc2d28a7d012e 0x7b40b7827e8303)) (q (w 0xe3c02b418b846e 0x6160248041030a 0x6320adc15b0091 0x63605f8acb0082) (w 0xf3c57a86710d49 0x10641a288990076 0xdb41b88415161a 0x4140c68a7d07c2))))) (q (q (q (q (w 0x5140ad85430302 0x2ccc0fe8acb049a 0x244c437886d0d76 0x6142fd85f90c02) (w 0x2fc22280410ae2 0x1d92024c049038e 0x12444e414581fe 0xb8c48340498082)) (q (w 0x173430e867c8303 0x104450418592d6 0x1d92024c04902b6 0x636024815b8136) (w 0xb8400980170511 0x1f120cec2a50546 0x2fc57b419f831a 0x2a6c32389368343))) (q (q (w 0x7161f482551596 0x2c6a0e9c2a70679 0xe240c641d58812 0x12404d80410eaa) (w 0x63625587fe8093 0x1243da8389033d 0xd141b6419f8082 0x2b2108c3ed03f3)) (q (w 0x2b639785c10be2 0x1ccc1c4819f0e85 0x12ea0cfc19f0082 0x14dc537421b8c5a) (w 0x33c2508a8e844f 0x3fc04d85d28453 0x9960e380bf04b7 0x17e4489886d0ddd)))) (q (q (q (w 0x26c137c0cf0bf6 0x75626081d484e7 0x26c13dc41101a9 0x8e412d42858472) (w 0x1424034425b838e 0x1192034c9df03fa 0x14340344287938e 0x1024546406380c6)) (q (w 0xa2605f822880d3 0x26c45c984c501cd 0xa2e24885230ad2 0xa62031c0bf00c5) (w 0x1a5c599428f8cd6 0xa6e170828c852b 0x1a6553806909c9 0x106a151c4090b95))) (q (q (w 0x4043a642a5877a 0xaee04c8a00856b 0x10ea161c0ff10f9 0x6dc1e642c788fe) (w 0x87a167c27f04f2 0xc84152421f83b6 0xb6e58783ce854b 0x446449886d0221)) (q (w 0x1f040c3834706dd 0xdb401c866e85c3 0xeb43c7403986d6 0x2c0a17cc419082a) (w 0x94c5ea42ff895a 0x18bc183c2cf02ae 0xcae06089dc861b 0xb3a197c0330d25)))))) (q (q (q (q (q (w 0xda4143433182ae 0xa941864287854e 0x27c04881868667 0xcf6339861e8673) (w 0x5a21abc29f0591 0xdc20b4c8fb0246 0xd7e436894f0896 0x812038c09b00e1)) (q (w 0xe46294851d02a6 0xd942c4808d024d 0x1342093c5230a72 0x23aa08ac1150236) (w 0xab41b8411b845a 0xd1c55e4395817a 0x37c20283308747 0x2a4326433181fa))) (q (q (w 0x2f4156864c874b 0xcc65eb83308753 0xec60dd85ed0c61 0x299a1e1c65f0619) (w 0xfa405f84771536 0xf4e4af835a879f 0x2b21ebc0a3019d 0x1a4c33d86690766)) (q (w 0x42446940ad8e5e 0x11e02382048213 0xece3da80410f6d 0xf663cc80410f35) (w 0xf7650d804115c9 0x28406a802306c1 0x1ac446286bb0c02 0x102e122826487f3)))) (q (q (q (w 0x7e069801f019d 0x18e09e82ad00c5 0x17243f3801f030d 0x104632b865b10de) (w 0x1abc06980790831 0x104e05f8aed0bf2 0x7fc00f832f01a5 0x1aec17b86010fce)) (q (w 0x104c1f382d1135e 0x8cc0d8896b0c5a 0x2a2413c827d047e 0xcc594432f817e) (w 0xf9c00f80d3135e 0x172446887e703fe 0x196c32f886f15da 0x2fc544832f0cae))) (q (q (w 0x35401889f4865f 0xb42209ca55019e 0x8c1a144178756 0x3541b0835b0062) (w 0x6cc3414343819e 0x85c327442f8362 0x1f4402087ce8863 0x113619087968887)) (q (w 0xa52227ca250cad 0xf144f14295838e 0x44218878c88a3 0x9da218c0150016) (w 0x16942a944618476 0x10c439344638a82 0x89e24882268863 0x4400580150c9d))))) (q (q (q (q (w 0x11b645c894488d3 0x4400580150fe9 0x11f61c0868688ef 0x244c362845b1455) (w 0xe2423b445b8246 0x1dec0e1847c8933 0x84c35180190932 0x440058015041a)) (q (w 0x193c23b84310f0e 0x70e008800b002a 0x1e0a23bc9d91515 0x1d2a23ec1c306fe) (w 0x643bd86a3066a 0x11a41098387041a 0x1e0c23e877f0862 0x4400580150386))) (q (q (w 0x4400a800b0fea 0x6e4081827e8017 0x5601980d08023 0x1afa0e1c1c7156d) (w 0xb5416f82d90702 0x2842e643878016 0x6a426744318126 0x1fd222fc46508be)) (q (w 0x2e458b44658712 0x1ae44f486ac88d3 0x19543fa838f0726 0xe1c23283dd0cee) (w 0x2c16c82d505be 0xb54109801885ab 0x2b9a00cc64f0fea 0x148c2b5856d029a)))) (q (q (q (w 0x5362d78aa3097a 0x171216ac50506dd 0x66c4fe42df8122 0x3400c419b8846) (w 0xcfc23b886a870f 0x141c28688f687bb 0x2e0a0f5c63b03d6 0x106a232c91310ee)) (q (w 0x3f414244778776 0x11f623286b0850b 0x2fc4bc84a101a5 0x128611d88d48933) (w 0x1c240f285071239 0x2a0c36686c90a66 0x9140f644a58902 0xc1433744b58136))) (q (q (w 0x2f45c881ba8977 0x18ac2f785cd0c66 0x131613f82790322 0x9fc13c819102bd) (w 0x13962988ac889b3 0x139e35d8a390d61 0x25da276c2f10c41 0x13e60e380fd0136)) (q (w 0x2b4476830b0b21 0x9c04a80371126 0x25dc55a83c70cae 0x254c34f82790942) (w 0x95427c8559038e 0x126c49040378482 0x2b61f48a14812b 0x140e4f582b10019))))))))) (q (q (q (q (q (q (q (q (w 0x21b459d89a306e1 0x141c55a4509817e 0x143e1aa889c8a17 0x143c3e383810765) (w 0x120423589fe8767 0x8ae045822a8a1f 0x106a1f9c31d07e5 0xb542bb405380a6)) (q (w 0x2fc13487ae8a2b 0xcbe082832e8a2f 0x19d228cc859120d 0x146e1ac835b0052) (w 0x1304201854b13ed 0xcfc1f1851a8a3f 0x14862d3888e8a37 0x167450c81ab12c9))) (q (q (w 0x257c2dd45258aca 0x231435d8533014e 0x21dc4e045398d62 0x6ac267453b8d8a) (w 0x15465a187aa8357 0xfbc4b382f30c5d 0x235c2c885750aee 0x14cc449870d1606)) (q (w 0xb7a2b1c5590c6e 0xfa408842df813e 0x15a608089708223 0xf2a2b6c0230531) (w 0x57a1e5c3d1059a 0x1cd21e8c1b3036e 0x19922bec7330082 0x10ea2c3c627014e)))) (q (q (q (w 0x2144429419d833a 0x6722c7c8090f8a 0x10440d419d8a7a 0xba448345939012) (w 0x9fc13c857b0322 0x502174c9fb13de 0x7fa19ec2af067a 0x1e1434980af002a)) (q (w 0x5040fe40158be6 0x5d42ba414183f6 0x7fa0bac23f04ee 0x69e19f80bf034e) (w 0xa2a188c5370621 0x9142c3428b8016 0xcf601d833c8b0f 0x6fa10dc4710435))) (q (q (w 0xb9c08741bf8122 0x5760ae842e821f 0x2c42217c09d08a1 0x404199415d82ba) (w 0xba64f682e88667 0x1f62228c5870e99 0xfd623a847307ea 0x1da2228c4510f21)) (q (w 0x2752238c7c90856 0x8fc529416b82d6 0x5ae2a6816a88e7 0x11d62ad83970aed) (w 0x165608280bf14c5 0x71c57883cd10b5 0xa405585cd0476 0x30c06088c506b2))))) (q (q (q (q (w 0x28dc5238a630d62 0x225a055c3b7067e 0xa8422040c1848a 0x153c21388ce8187) (w 0x95458a8b5086b3 0x12ec1b6454f81fa 0x1d9a25dc0bf1516 0x154410687e1066a)) (q (w 0x15ac200859c866b 0x1eac19a88528aa3 0x214c10983b2866b 0xbe219ac7ab066a) (w 0x1a4c0c385a99662 0x1e3c23b4007800e 0x1e941f383e305a2 0x16b631186fa88ef))) (q (q (w 0x11ea2d9c1051371 0x29dc0d345b587d2 0x45a2ddc0bf10e2 0x27542a881c1012a) (w 0x15043b885ab154e 0x18044368bd6822f 0x11dc35d86af05ee 0x2941e6862d0862)) (q (w 0x93c12981170f86 0x1e442da87c9049a 0xf8419f83b703de 0x2fc082842f0156) (w 0x1ec43df87af0766 0x11dc01986dc8b7b 0x170e4b5862d0d26 0x171611981cd1569)))) (q (q (q (w 0x4e45a486490d1d 0x16ec2e181b30276 0x2941f380930142 0xcfc21780ab03de) (w 0x4142e2832f076e 0x104423b40ab817e 0x197c09c841191a2 0x2fc0d98b49100e)) (q (w 0x104432f4139820a 0x2ac00a4411817e 0xbdc30087cd003e 0x18b412084770d76) (w 0x171440b827912d6 0x1ebc09c80bf020a 0x563df87b10766 0x195c32d81070821))) (q (q (w 0x1ec43df8105002a 0x563d780bf0766 0x7ea055c0bf0285 0x41e437886d0e1e) (w 0x18ac34984311779 0x7340fb817512d6 0x4ec2238679039e 0x4ee43b88c5027a)) (q (w 0x2a2c0a1c20d0f5d 0x22c044852c82eb 0x22e24d84fa8113 0x15043d78be10f91) (w 0x22741c787b90a8e 0xe4c39583810f6e 0x86422488b2839f 0x16540a141f787d2)))))) (q (q (q (q (q (w 0x1cac3c8833f076e 0xe3c3dc83b30726 0x50e1c087b7113a 0xd6c27484311095) (w 0x1ad411f88c50dd2 0x121c4aa88790d62 0x7ee08283b70642 0x7ec1688ba117bd)) (q (w 0x7ee1f18105067e 0x1c1c19088db0a35 0x157411989ef12e6 0x4141db846b03f6) (w 0x28404985ba83f7 0x9a43d781ef065e 0x7ec3e18117049a 0x11240a183e106d2))) (q (q (w 0x1ec415682a90896 0x7dc3e4833f076e 0x4143df87910dfe 0xe043db83930e56) (w 0xecc1c787b9113a 0x18044f0813a8287 0x1a640d3866105ee 0x9a41b787af0d42)) (q (w 0x16ac08b824d0a2e 0x7dc3e481cf0f62 0xf843df87910dfe 0x41419f814306a2) (w 0xe043db83930e56 0x1ee41d9889d076e 0x255428d4117871e 0x1a6443688c50d5e)))) (q (q (q (w 0x11ac0ba813b87ce 0x50c1a881170f86 0x1bfc082833f076e 0xecc1c9872b0f22) (w 0x1edc44e838f0f72 0x5208bc7bf0702 0x22741c787b90b7a 0xe4c39583810f6e)) (q (w 0x1f241f0877c802b 0x542da85950f86 0xedc1c9872b0f5e 0xcfc1c787b90766) (w 0x1ef41c087b7113a 0x563c8820d022e 0x2a4a03fc07f0b45 0x15942df4117877e))) (q (q (w 0x904174841a8287 0x27ec26c4175877e 0x4dc03f41a793de 0x153422984570956) (w 0xdc400f80a880ff 0x5600a87c4839f 0x5d20fbc2530bd9 0xa42d641758202)) (q (w 0xfa44448ab48053 0x7120fdc1051536 0x2e8c24741c5817e 0x217c2c8830b120e) (w 0xc2e4cd88288433 0xe4e40e83351015 0x1d221d9c3b706b5 0x1e141f244118146))))) (q (q (q (q (w 0x86e25b821a87cb 0x111e3ab80410ea9 0xfa453185051309 0x112e23684b48893) (w 0x241a209ca2d0825 0xe9c57c44538fb6 0xe241c0844288af 0x107c4f480148887)) (q (w 0x10b422187e10426 0x1e4c20fc3890f9e 0x11b6117858a8887 0x10521c6c38d0e51) (w 0x141c2e3447d88fa 0x295a247c9a10cb2 0xe3c416449b8a0e 0x13664c78370896f))) (q (q (w 0x107a274c2130029 0xf8c43d441f841a 0x8fc31644fb8ab6 0x143428289408a2f) (w 0x126c0f3451b8476 0x1eac4f489ac8937 0x107c394879b0092 0x110c1048015041e)) (q (w 0x110e0c38476841f 0xf5a107c381041d 0x1e722a3c0b501f6 0x83e20f838f041e) (w 0x107e3e9820d0f39 0x156e02089e90669 0x21b42ff8b3d0975 0x18fc1e083af10de)))) (q (q (q (w 0x28c43581550c6e 0xcd411d833f017e 0x11c4107458b8082 0x207c19f8041066a) (w 0x26dc1c087ad0426 0x74405881f288e3 0x7461f181f88163 0x13120fcc0350975)) (q (w 0x9fc0b7862d08ee 0x234432b81e5139a 0x21bc48988770bfe 0x24408286450c96) (w 0x15da25dc23b013e 0xb543168a570f16 0xf9c43b886d139a 0x21a42fd85f902de))) (q (q (w 0xec06984990bfa 0x12ec0fe81290066 0x8ec0b18253049e 0x41405f81f50ea6) (w 0x1d9c04f8091038e 0x12404d8445041e 0x2a2a0b1c0cd03b6 0x186c0a0803b0bb6)) (q (w 0x12422288450bde 0x17ec48980cd03b6 0x94c0e381fd10da 0x17e44378b33049e) (w 0x12ee10780bf152a 0x12ec262c23b151d 0x17fc489865f0316 0x2fc0b18a950bf6))))))) (q (q (q (q (q (q (w 0x4e20b1c105041e 0x1d4c23b862d04a6 0x171209cc10503ea 0x1f3458b44bb849e) (w 0x7c0fa8753065e 0xbdc30080d310fe 0x4e4357886d0d76 0x15de05f81050976)) (q (w 0x15dc12981850799 0x21b4069801f10fe 0x1aec35782f70c02 0x12ec0fa87530272) (w 0x13a209cc0bf020a 0x6e4303416382c6 0x25dc013832a830b 0x7d43a984a1156a))) (q (q (w 0x114a195c23b038e 0x10ac2744453922e 0x1cd43a2833f0e46 0xd5410782170afa) (w 0x12861778381113e 0x1e6a292c5a50a49 0x19fc00a45778702 0x13fe4ae84fe8afb)) (q (w 0x10ba2c8c2130f35 0x3414d442f81fa 0xa6e12a8448801b 0x1e9a224cb8b0f55) (w 0x1eaa2ddc7a3059e 0x1e8c3cd87a70272 0xe1e00983868273 0xa6e05f81050535)))) (q (q (q (w 0x2b3a00bc017070d 0x13a43ce43878966 0x4c00645bd871e 0xf8c1d68a84801b) (w 0x17e407180ce8b87 0xe244ce40e38cae 0x171e1c088188b8b 0x172e02082130aed)) (q (w 0xe4a2edc5c5002a 0x164400a43938702 0x1df43d345918702 0x1654238816307c2) (w 0x83c1db833f17c2 0xd542ed83930942 0x17162c885bd0b8a 0xedc08280a50271))) (q (q (w 0x17142b884d3088a 0x83c25083670b7a 0x5410983890f32 0xe0440a41398b22) (w 0xe241c087fa8427 0xd542e583928b23 0x26b209cc139002a 0x4e42c885bd02c6)) (q (w 0xe241c941398942 0x2c4c11c84468727 0x71c2508a7d049a 0x5a2dec20f0272) (w 0x14bc1a985850742 0x10521a9c5650b4a 0xf8422383b909ce 0x128408281390b7a))))) (q (q (q (q (w 0x1242c883890702 0x1284066813903b6 0xe3c407447188e2 0x33409c81db0092) (w 0x11c41c084e78942 0x3fc1dc841288e3 0x18dc4498abe8b7b 0xb04272811d0952)) (q (w 0x1644107854308be 0xf8425584710b1a 0x1242738a75062a 0x12840668381084e) (w 0x29722e2c13903b6 0x159c1d085c50b62 0x29d402483151436 0xe04213831109ce))) (q (q (w 0x4e40ed84a1019a 0x54c16089268743 0xbc248822714e2 0x3d2017c13903b6) (w 0x18fc2ff80f90a8e 0x6b4272811d0952 0x117c26781ab0582 0x150c50d85670112)) (q (w 0xe24297820f03ea 0x11c42c680490b22 0x109c18884e714ea 0x3341c0802f0742) (w 0x22609c81db0942 0x1d5c4aa83b90685 0x93405a80f701f6 0x248c468898303fa)))) (q (q (q (w 0x18dc31f886f0bfe 0x108207ac0a3038e 0x71c4c181fd049a 0xed4282825881ef) (w 0x1c6c3f5836106ba 0x3dc32282f7118a 0x168414880e70456 0x26540bb811d09ca)) (q (w 0x249c09b80f510d6 0xbf415983170996 0xe8401785c70112 0x150c2138a750956) (w 0x14bc0e381f50ea6 0x164405182130712 0x1243bf820f08e2 0x1284066838109ce))) (q (q (w 0x25aa017c13903b6 0x2ec3c28b170362 0x260411780d5016e 0x28ac0bb8105152a) (w 0x17fc32b886b132a 0x1914325886f1226 0x83c0e381f50ea6 0x76c02488110146)) (q (w 0x22625080cd0272 0x17244688a270825 0x196c32f83eb118a 0x65c4c088f30cb2) (w 0x2ec0948187031e 0x95456589510fce 0x1d4c2228a2b020a 0x83c05181c703ea)))))) (q (q (q (q (q (w 0x4e40ed80491022 0x23e207ac4a1019a 0x8bc4c082371256 0x41412a895104f2) (w 0x83c22280bb038e 0x244c32c86371126 0x139c017808901ea 0x84c2c884710702)) (q (w 0x33409c81db0092 0x3fc22340f78942 0x18fc2ff80f707ae 0x139c017808901ea) (w 0x84c2c884710702 0x4e40ed80490712 0x13e2017c4a1019a 0x1d5c12a80898472))) (q (q (w 0x3de4f487fa81eb 0x3440ca803311f1 0x1a8417b86011116 0xdbc4ef8243046a) (w 0x2fc051833f07ba 0x71c40788250ffa 0x3de07b880e81f7 0x4a62ac8b051595)) (q (w 0x18dc43782870a11 0x4de0e383dd10d6 0x19b416f823b0529 0xdb4182833d055e) (w 0x7d43a9844506de 0x2fc09c802f0726 0x23e20bbc20f0942 0x7a45478121046a)))) (q (q (q (w 0x5040ca861b05be 0x1a8417b85331666 0x7d43a9844502ee 0x4e40178393038e) (w 0x50610784a1017e 0x27a40b1c1630f31 0xe3c250844501f6 0xbc1c983810712)) (q (w 0x1a6207dc20f0272 0xec0bb814107ea 0x76c10781f501f6 0x3dc250403b8272) (w 0xe4c1c08389071e 0x7e20a0c139005e 0xe7c1fa80d10782 0x76c0fa80a306b6))) (q (q (w 0x1ff20bbc8c5017e 0x262c0bb816382c6 0x269c322864b0bfe 0x2fc07d803b03fa) (w 0x4e40e384450282 0xe241c784a1041e 0x58a01dc02f0726 0x128401d8141067e)) (q (w 0x58a01dc389071e 0x3ee2508389071e 0x2084213823b026d 0x83c2a180fb13d2) (w 0xbc1c9838f0942 0x1d5c07dc03b0272 0x22c42b941378702 0x14cc491870d06c2))))) (q (q (q (q (w 0x264c08e81e90c7e 0x28c1db820f038e 0xec40884270a62 0x4e425083890ff6) (w 0xe4c1c0838f101e 0x14141d9403b805e 0x3ec40787fb0076 0x26c060863f1246)) (q (w 0xe241c08393026e 0x83c09c81c7071e 0x15d2017c02f0942 0x2b3201dc24302f6) (w 0x70a060c2550b2e 0x2243ab40fb84aa 0x71c12a89768113 0x12140908560826f))) (q (q (w 0x93c0fb4139836e 0x58e23380148283 0x5de14b81231469 0xba20bdc8470e99) (w 0xea43d0418f88ea 0x15cc01784dd09aa 0xb541b8840f0f52 0x17ec2fc887710da)) (q (w 0x2c2c19f89ac832f 0x6ae3ca87a30f1e 0x13545a48b4f04b9 0x116425884ad09b6) (w 0x1a7433088770daa 0x1e3c32986a10d32 0x6b40d587a8835b 0xd4019800500c6)))) (q (q (q (w 0x1ea2019c7950f46 0x6b63d081ab805e 0x4ec2ca40338066 0xcfc1db879306de) (w 0x1e8c12080af0412 0x5405e8005020a 0x21dc16a8574815f 0x9fc32b865910da)) (q (w 0x4ec11d80ae8277 0x1e3c2fb8197019e 0x1e5408280bd1512 0x1e8423587a90f46) (w 0x1e9c26e84e30356 0xcc0694035806a 0x4141568a89032e 0xce0d680bd0002))) (q (q (w 0x34c0cb82ad0359 0x405e8033006a 0x166a000c10509a6 0x25aa019c4c309fa) (w 0xd9c2bb4035949e 0xc400e8b16815f 0x3ac06780d50106 0x20e30086111272)) (q (w 0x1eac3cc821508a1 0x2fc10487928277 0x21b41d181ce832f 0x5ec35d86af0c02) (w 0xb8c0cb8a890f46 0x41401787a1002a 0x5b44ea417b8f36 0x16ec12683cd0b56)))))))) (q (q (q (q (q (q (w 0x1e4c3a68449158a 0xf9c2a0862f0412 0x2a240bd83e10c72 0x1e8c3ca8105032e) (w 0x2bc00a879b0eda 0x5433f87ab05c6 0x23c054851482f7 0x1e8c3a68449077e)) (q (w 0xbc3d08a8905c6 0x2bc3cd87ab020a 0x4140cb80cf003e 0x21b443b85c90afa) (w 0x5ec32b86590cb6 0x5ee057879b002a 0x2e4598801d0d25 0x3544238939017a))) (q (q (w 0x17ec358860f019e 0xefc04d817d02a2 0x7240c885188357 0xeac41f827f0a1a) (w 0x21b432f81e70316 0x17e42ff891302fa 0x6b6082823b0bf6 0x1e5408281ab0e99)) (q (w 0xe3411d82e30f46 0x2bc3d5817b0f36 0xca209dc13b02f7 0x34c2d9804d0002) (w 0x21b434286010d5e 0x1a4c1b786250d42 0x24c05483e71662 0x7bc5448a630142)))) (q (q (q (w 0x1ca4082890d032e 0xb8c3d187950276 0xedc19f802f0f42 0x1e6c0bd87990f56) (w 0x20c3864093815e 0x19643588175135e 0xefc0d5817d059a 0xeec0be4083820a)) (q (w 0x21e2050c5fb035a 0x2dca057c321090e 0x1eb209dcaa70aa2 0x6b406a4175815a) (w 0xc8c43c417b820a 0x16ac55341ad8916 0x65c21789ac8363 0x239c39441cf8f36))) (q (q (w 0xd20e7c015039e 0x141c2ae832b10de 0xb743c9816d0cae 0x934134826315a6) (w 0x1e8c2a085ab0276 0x5d401787a10eda 0x1d343cd87a7039e 0x5f404d82ee806b)) (q (w 0x4ec3588a3c8277 0x1eac3a68a650892 0xe3404d80828277 0x4ec1f385870f32) (w 0x1d343cd87a30f2a 0x20e3d583810892 0x21dc35d84e10af5 0x117406785fb0c02))))) (q (q (q (q (w 0xa9400080068277 0x2643d187950836 0x135c1d24001811e 0x9fc2bd848709be) (w 0x1ac4357866110ee 0x26404780010d76 0x65c2178a890276 0x20c00a88e70e52)) (q (w 0xad43a68449006a 0x24c1c0879b14ca 0xbc3d087ab0f46 0x2dc00e85cc8003) (w 0x33c06a80ed0176 0x19843008611059e 0x1c344da403581fa 0x8840af40838d2a))) (q (q (w 0xd428982790366 0x18440758661014a 0x3b201ac24101fa 0x24e1e280830c22) (w 0x5209dc1f30029 0x14fc00a415f83e2 0x65e0ed824a82eb 0x520e7c2470029)) (q (w 0x4c400a412d825a 0x7be12480148263 0x520f8c2610029 0x76c59741f38dc6) (w 0x7e650b801483ef 0x122099c1330029 0x3c400a404983b6 0x7f60ed822481e3)))) (q (q (q (w 0x4d20cfc1db033d 0x76c2c7413583b6 0x56058801483b7 0x2c6404802f1001) (w 0x1092061c4270185 0x50c2cf42098c5e 0x204a0a1c5490b46 0x42107c0b10082)) (q (w 0x8ec08181b9091e 0x85611985168427 0x48612181210949 0x15a2112c3bb015d) (w 0x21dc24d42278a0a 0xff42cc422b9226 0xf2a117c54b0ad6 0x10419a40e581ca))) (q (q (w 0x244c46283d28083 0x8de29784f2846b 0x90e0e382391569 0x10fa123c2390ead) (w 0x1b245c64249825a 0x9662008a1a8497 0x97612283bf02f9 0xf7c08c84910339)) (q (w 0x119404684568233 0xf5408c419d83da 0xd2c1a4800c8233 0xb6402a8060801b) (w 0x1544277853480ab 0xfc01e820480c3 0x1bc073403d8592 0x130420483190e06)))))) (q (q (q (q (w 0x1160228046807f 0x11e24a8131087d 0x1be5ba84ef0b45 0x2b6c27b83150231) (w 0x124429081990b4e 0x287a08cc385053e 0x66620481318a3a 0x81652c84c10261)) (q (w 0xafa01ec0450079 0x97c01e4045840a 0xa7c15e8047022a 0x215201ec4d10a52) (w 0x454102c5b504c6 0xa7c02383851056 0xde41c4881b0fbe 0x4a12fc355113e))) (q (q (w 0x215410e805500c2 0xf43ef825f0b6a 0xe2c08a800f0012 0xe144158355113e) (w 0xaf41bc83891036 0x148c14f843f0926 0xfc35f401389a2 0x81442a804500c2)) (q (w 0xf6291881b0b6a 0x1f7c01fcbb30f51 0xd5444f8115007a 0x2aa415e804706f2) (w 0x20ac009843f0926 0x134414f83850712 0x166c2da88548027 0x206c15e87df04be)))) (q (q (w 0x13d4278852306f2 0x20ac1aa889f087e 0x134400983850712 0x4e1c4803f053e) (w 0xe24009812d0f51 0x124412487a88027 0xe2414f801310a6 0x14cc04d8b5a8027)) (q (w 0x21541f484150d76 0xcb43b2811901fe 0xa7c5b2817f023a 0xe144158355113e) (w 0x4c1bc83891036 0x3d874e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138555176583265),(3,263407994123709836569747424195309331632810708187529220),(5,163),(6,117112150016204),(8,1441214007192264721),(9,132506520821812),(10,9002970478055991173172),(11,14631420108),(12,9798992004),(15,1261025489527685125),(20,262470492258846274375257702421),(23,2040039),(25,633902378359595188228338614447),(26,71947021164987797618265267568275300372),(27,38388006936194704312893469),(28,6936846558568276579038940627583052),(29,114859316620756203868667949),(30,1139543212245622997),(31,16644497460),(32,8322211925),(33,38386863039906499495460884),(36,9335092916379678318617),(41,29319845686869884097708052),(43,16644841556),(45,16644120592),(46,10201341985),(49,3837386685925652897799),(50,15089778950056423038980),(51,1216014784571498502),(52,9445881516149313994914),(53,16644243489),(55,5172633493308648952662391117938850),(56,6491133728866618325270760431788057),(63,59488125375526724659727937540952178758),(64,1842034377115516977),(65,15938549880221713530900),(66,508960090381336593),(67,122113314269304002955354144),(68,7895593807204193837081),(69,8892402614602286104749),(73,37782068079683264107937804),(74,1153054009516753069),(75,9445881522749001294014),(80,382498151756759435198178190407809466834964),(82,563012082002665504),(84,262474421489161483201370275844),(85,11843201538727830822919),(86,38388006895682650913603616),(87,37783101264017566625923104),(88,14227914836),(89,116558434312327),(96,314470925933343368480150691865),(97,1099005318040682629),(98,136351724003460),(100,136349643087893),(109,77380661434362020106969276),(111,1261023840260243476),(112,14161494171),(113,124522790793945286000713750),(114,105181121531399715324141601),(115,102266259734690),(119,279807698323500492044639010848),(120,77078356138427325426712628),(121,124830114095222515898785879),(122,7895778467983055560729),(123,67707742059714627722715161),(125,4686035974915774218262),(131,15237402456538739040278),(132,1153045214564941969),(134,127001042673703),(135,2515281262251981731508037960089628),(136,124834577955048838641868832),(137,218259904036963),(138,15369674915),(139,12987070831176628543513),(141,9445881522748867313725),(144,4612194981816908029997),(146,1315079681447600149),(147,6247608626919592062976466960687140),(148,4686036005152478371862),(150,125905424130100),(152,1148548762098712766),(153,125909249073204),(154,851272699623800885),(155,4685743240939995136020),(156,4169459613248996679725),(157,9002857882567748780084),(159,1324087980348203014),(160,1751958533391704108),(161,631424382291869186307911303358),(162,136345951674393),(166,77077913371531361771659426),(167,8194856082979735404881305390972934),(168,15790975927630359339028),(170,563000536660877337),(171,1819512527667970077),(173,136342998818837),(174,2271892346101135253292024943034417),(175,11074183220),(177,9408979020803176939572),(179,1085498366040080493),(180,7221231096757792477544315527307269),(181,77380661380303427321823394),(186,16443547700),(187,257522057164249040121491521541),(189,170158797820741757707687475583432677031944),(190,15385147558008749203476),(191,1139547059999383758),(192,507587455961990950708201242668),(193,1261131042643951636),(194,4169401061504629309457),(195,1842008532686258180),(197,11807303344999421444116),(198,1148555358832615535),(199,63144820480370397701593158669165887520),(203,103916332482613),(204,1148548762098589886),(205,108210667240147478122979360),(206,8458527445005808792772907419213860),(207,1139537709519003701),(208,115465033918153988346667033),(210,8702163913194689032935436039241760),(211,7708107969098552885787279382462496),(213,170158797699022537960076779590949470969881),(214,309515538777373061912037949457),(216,1148554810352066750),(223,3209972179399069605907),(225,4611965271844411670550),(226,4685909891718528278553),(231,139100906020916),(232,1540284404982276118),(233,1540347084392816662),(234,1148557009912471759),(235,76473634987712128386293907),(236,28412966809682178847457300),(237,1135043459766722610),(238,6247244631740855176926266120110086),(241,1866130252360779871084523250941964),(245,37782326446705681499455508),(247,139100905906228),(248,1139514621251829812),(249,1148557009375043636),(251,12685008949),(252,77078356138423477672886324),(253,314466089639624969573263155222),(254,105016045436981),(256,13023964316573926596628),(259,8194407948685255815783162075938836),(260,2150183033198643116707902099070980),(263,1139537163924963430),(264,1540300897656692758),(265,37783101313535718560268305),(266,1842040974185308206),(268,34894767858756870265132534910787480476180216758316),(269,21103766337811040899765554716277588012),(271,136350717378613),(273,126035017979635242799349786),(274,4612194978516762591264),(275,563003286044172317),(276,18135916674775919785852948),(277,15385147566804842225684),(279,1153061708313092311),(282,15384998935372755279892),(283,1148557009912299708),(289,2287643992258695634966),(291,117653516034101),(292,1062975419295539252),(293,15680200893645992788004),(300,9408843897970345214038),(301,3578916077418162888726),(302,15385147560757058314260),(305,140200551743650),(306,29319661129369800717606937),(307,1153054011597529264),(311,232759023736076107084845989908),(312,13577312604388730871825),(313,232759023736076107085114449942),(317,18135842811238431282331656),(321,3579078225700204052500),(322,238710573406298120),(324,26296350433634148407255060),(325,77380587638373577205080233),(326,950348591616016516),(327,1837514832556367876),(330,26296424243129542303227924),(332,1459212463857246212),(333,4685909894469454848025),(337,1148544363783618662),(338,12987016787980898795549),(341,5172633493308612027649046307143830),(349,168797668150216573936684183444274720972806),(350,135805055565988),(353,84628386433217747979804692),(355,1099004218327990381),(360,15053020595190753755202),(361,9408974517204422500559),(363,1531305793096949828),(365,2515281262251981731506388558430236),(366,563017030140674077),(368,1012738318503066872746860396548),(372,63144820480369490933441471402446651424),(379,3547447),(380,8276094662233603991441753449431069),(383,14093884491596093415511),(387,122113314206249756458745885),(388,1139543212245663908),(389,945894393560867997995703713862),(390,53171412006152339592386521243599503389),(392,139103590695117),(407,2535563673064448460006931931799569),(408,255944016192933683448195731963161582215098778448502806),(409,58492522465415955934092620724577951773),(412,15089733919008555704326),(417,56497869158019043824780075127055523860),(424,29319919527919614859722784),(425,9408979025201760682172),(427,1031441426616467592),(428,127008962699430),(431,124825465155388385798840342),(434,1022438075987951764),(441,1008859096646098965),(451,314470925711982435748956061728),(456,8375677594009993519254),(458,12618036868861837647879),(465,1540282755445891091),(468,124825649627337670323806215),(472,33853833920188962826453008),(473,12544348973407935283220),(481,71115989949248703876587916557384155165),(486,1819512527802261548),(487,4685936918815998140441),(488,38085332759437676372213809),(491,10330559516384881221654),(492,139102583947432),(494,26297272838395678129823769),(498,21103644608692608973194863281422131204),(504,311992929976338370547801489474),(505,20937633108370245921905885530626293826),(508,13023815693936053395461),(511,136354408882380),(514,14942159953224739758086),(517,37782510923150869070585881),(520,4612122914324513988633),(523,1010196854899879905402200621122),(526,4685968444013389733913),(527,136904230830134),(533,4612068869479382556701),(534,136901412257846),(536,14942245541958624911366),(543,129757741613220),(545,479138344104290253687573984152316280881156),(549,38388006895661207014055961),(550,111225344864159682825822285),(551,1445725307562344510),(553,4237311749177297981555786200275051154778791982),(557,126034501659974902866935813),(558,2213825479221123923988),(560,1441220604396478512),(561,77078356174462170967818414),(562,15385147558008749203492),(564,215421515034120604487434420228),(566,1387155418434150425),(569,1441220603255398417),(571,8276094665860639745236720230613024),(572,3579091739246187642912),(573,4686035996358532849689),(574,309514329740872973494287368224),(588,215419702752330945951726510088),(594,37783101291044111051563044),(595,1135039063399170237),(602,11363757328497979400217),(603,138555176222816),(605,562982392705581078),(607,9076883578784056729766),(610,1387177408398270484),(614,1080995317645164718),(616,125909249728676),(620,29319919527919614054105110),(628,16711491636),(629,9445881522749135487159),(630,3689659573012676001796),(637,37782916796576830470152224),(639,21103786620222760761853058180589027350),(641,981902929958592674),(645,4538178298298486751254),(647,13134644792563942072388),(649,1441220603456757785),(653,563009332619681812),(655,1148557009375387855),(656,1148557009375371469),(658,631425893781221133864861925538),(665,3547445),(668,13023838211936069525533),(669,126035128867289459990233148),(679,38387896273747409478328345),(680,1153061708849963198),(681,633902378470275652120437309614),(682,38388006967746290587762736),(685,436896998315434009),(689,6267579042081335271672296522612780),(694,1459212463857246217),(695,51177427936563469212387987540404125700),(700,3449189),(705,1932095923027591238),(707,68725181423645),(709,32040297747438610395078681),(712,16710811732),(713,139104865665236),(719,1153061708313116862),(724,555406626740450912682315862942615488167965),(726,262470492258846274375257702404),(729,12987070831176964505625),(734,58492928527080002236423593118786592788),(736,1751936540138848260),(737,3579078225696647258134),(740,3449113),(742,1823994134176776196),(743,13208364209916567396390),(744,1148555905367113890),(745,18135842874288826065534996),(746,1148553160883396798),(747,15033171992),(748,1711498158918287452),(753,4169450606599229636625),(754,3318031),(755,3350799),(756,3481873),(757,3547409),(758,1751958533056086060),(759,1769972931565568044),(762,12987079838376621506589),(766,2213825479221123923976),(767,3514649),(768,3547417),(769,29319919505397767626555414),(770,3219739),(772,3350811),(773,3416349),(774,148568824309665231264286933004),(775,3514653),(778,1787984030600568836),(782,3252519),(786,14499618272979467206722),(788,8523395679381877997718),(790,1842030525603495980),(791,14942340130748496445506),(794,11252991316006586122306),(798,38386604889072259125649433),(800,1116976278860898357),(801,13208364209916567248966),(816,3547457),(817,3219805),(818,4612068857384486019092),(819,3252549),(820,119688268305299409180672066),(823,32040297760945562395926534),(826,32040223973969267557703684),(828,1878068121400131634),(829,14610298737421724516418),(833,277330608654923736974124138512),(838,2793793),(841,1787965337157812228),(845,1711437685778513980),(847,4686035995257209282592),(859,3579082725449997352992),(863,136354073264332),(866,3416421),(871,309521886228302928163606331430),(873,3449191),(884,3481969),(885,28317776302989068642130713966038496449290116964356),(886,1661881595122647120),(894,126035128867289459990429732),(897,1148553160883421371),(898,15384967400829514850324),(904,12544348967910376710169),(935,140204377366732),(937,1491011),(951,13245334269153927553118),(955,9445881522749001416894),(962,14647012062339038109700),(964,4685909893919564873760),(967,123314603042287727034376258),(985,38388006895683750760792096),(992,15089828501747556081668),(1011,1396149973036507155),(1020,314466089898014508338383159316),(1023,1148555359906676919),(1026,14093884498193834369118),(1055,11806479210458009477145),(1068,12618036870511105556559),(1070,16643498037),(1072,1540282755446382614),(1074,279807698323500494243930701892),(1076,28412966809682178847457288),(1077,11363577188362450542617),(1078,3383639),(1079,3383607),(1081,18740379584583234373206036),(1083,3416445),(1084,37782916796576829731733536),(1090,1860056471401062422),(1091,12655038443398636167190),(1094,1148557009912430812),(1097,3383679),(1098,38388006967746293205270608),(1100,1387154318519672857),(1103,688152),(1106,2892061),(1110,16711483488),(1111,428359293447726618612752400430),(1117,1855536379099480096),(1122,3416405),(1124,29319661241973535297241117),(1125,37783433336941040001228877),(1128,3514721),(1131,1720444885033402462),(1133,3449173),(1134,1866192158128120523177374324523020),(1136,13208440776058035019846),(1138,1720444885033402430),(1139,1253428),(1143,3137857),(1144,4685909891718528237593),(1146,4686022494354065981472),(1150,136349240860804),(1151,631425591586668718407550746814),(1155,262470492037476332793191841836),(1157,16980549684),(1159,968383332164452484),(1160,14093884491596093440062),(1161,3416373),(1163,14020088513050473570349),(1165,14362550358),(1166,14020088513050473963580),(1169,3514709),(1170,3383655),(1173,14094708658021262041135),(1174,15033639008),(1180,703187724824897537175839735820),(1187,11806425173860825923616),(1189,4686035991410394767380),(1194,12987016787981436035104),(1195,1445724207111176252),(1196,12544200349122673680409),(1198,13023973324872827199510),(1200,3449175),(1203,1819524075560099884),(1205,1783483730447679532),(1206,11363757346091440709657),(1207,77380661402821424854696098),(1211,2287666510258040471572),(1212,1387141674270367780),(1216,1441221703438303264),(1221,3514711),(1227,136903559659604),(1228,4612235516959716245536),(1236,28412966809694825110355993),(1239,12987070831176427241489),(1241,136901412159542),(1246,1121526064957112516),(1247,38387564200851427920691238),(1249,1099010815599329485),(1250,1711436584052219964),(1253,1661881594988331040),(1258,633902378211998707192077582498),(1267,14020097521898996146236),(1268,563003285439946777),(1272,136353871487108),(1273,1720444884831576111),(1276,1153061709319749815),(1279,13134568226422474448964),(1283,1148550411634647255),(1286,981897982156251301),(1287,38386973864499874327928857),(1289,33852911673054519103692804),(1294,136347831246941),(1296,2287666498711490576404),(1297,1950076232515371016),(1300,136355616866513),(1309,12986944723789791100945),(1310,1585335794821480477),(1311,29319919473846178935898120),(1313,4685743240939995267094),(1319,1396172513025081391),(1320,3456759802610970293228846808983953707041439748),(1322,12544240884268098854917),(1323,1711436586065690677),(1326,9445872513900143747292),(1329,29319919527919614859411478),(1334,309514329740872988338164072470),(1337,227807264501402406704774324244),(1342,1148557009912316094),(1345,13134590746619634556964),(1347,3579082731498988896278),(1348,4612122917624860639254),(1352,3579051193653321211926),(1354,1261061223655587860),(1356,12544222866020157857817),(1360,140203236540623),(1364,127008962683044),(1365,2924853),(1366,36875853429412795251048468),(1367,1544801748974714930),(1368,11843246591219194896409),(1372,9076798001593970114695),(1376,1387190604416909365),(1379,1441220604396281881),(1382,11437553330685045284889),(1385,1441205211233746973),(1389,1148557009375502556),(1391,1148518522240155798),(1398,15237433991081979469849),(1401,131957436235919),(1404,1031445275242807444),(1408,13577312602188096593959),(1409,1720444884026613847),(1414,1585320401457225760),(1415,12876304794493026664514),(1417,25691961333321128002977817),(1419,2435051291319650533380),(1420,32038674285319895036256262),(1424,136905774579814),(1426,14094753694022032130095),(1430,116551789518869),(1432,119687567288493311217205314),(1444,1441205211233648665),(1445,1842030525804879918),(1448,1720444884832075831),(1455,247614304797877565876598923268),(1456,1387164214124453908),(1457,227056332455986),(1458,1139543212245418148),(1463,83568588398613),(1470,1711436585126035509),(1476,1819512527668027438),(1484,1441214007326769199),(1497,12282306612),(1507,67964043233924354043150126101660057604),(1509,2150175607069896720337864199553028),(1516,8438495061204280295303905735229444),(1517,255044968012293734397450125334),(1518,34155954870289456265691158),(1521,123151745032217),(1522,172884213794315999365151217887529065201710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105412683e100dd 0x215433088d1107e 0x2df4056870d0e16 0x11623f823b020a) (w 0x134421f8523092a 0x227c14f8115057a 0x206c1c2882b06aa 0xf442983a706f2)) (q (w 0x1d92023c0130712 0xba43868533096a 0x1ac41f383e30836 0x414232847d0cb2) (w 0x214c023811d0476 0xd5444f83a7007a 0x206c1c2882b0fe6 0xf600983790712))) (q (q (w 0x32023c15d04fd 0x14f457c83651386 0x2cc2006c03d053e 0x23443498419135e) (w 0x9ec31f804d009e 0x1c84006808d03da 0x1fcc18d833b065a 0x4140df823b1082)) (q (w 0xe144158355113e 0x4c1bc83891036 0xb2443681d2801b 0x234025863715f2) (w 0x2fc114849912f2 0xde440d829f0fbe 0x20ac44f8105007a 0x4c11d83850712)))) (q (q (q (w 0x15d2006c00d06aa 0x6742838527058e 0x14f4489887703ca 0x69a027c013053e) (w 0x112c25a85330e1a 0x13c32c8765077e 0x210411d800d03ea 0xd5444f81050026)) (q (w 0x361c283891056 0x31413c824d0721 0xb432c87df026a 0x244c1e7858910ba) (w 0x20e442a852306ca 0x12456d843b024e 0x41400688530922 0x227c1c5829f0a7a))) (q (q (w 0x206c1c2882b06aa 0xf400983790712 0x51444f402d823a 0xe141c4882b06aa) (w 0xb4401087c0809f 0x1a6442c817b019e 0x146c1d583bb0142 0x34022823b0456)) (q (w 0x1fcc1aa889f022a 0x206c1c2882b1082 0x20e415e801306f2 0xe245b288531552) (w 0x10fc24a847f0a46 0xb42688365011a 0x36027803d053e 0x16a009c38b00d5))))) (q (q (q (q (w 0x17fc32f82390022 0x12c009809b01aa 0x21341c587430eca 0x2fc2fe402d801a) (w 0x23f400a87df045a 0x1640968bb30372 0x213429e87a900b6 0x4c1c58743001a)) (q (w 0x206a00ac02d0096 0x5600a802d86f2 0xf632f86bb0665 0x129c022c3630275) (w 0x15fc022404f85f6 0x9242688529009e 0x3414f853d025a 0x180401e40458f52))) (q (q (w 0x2f742e1803d8bfe 0x1fcc3ef80bf0586 0x20e401f87431082 0x2340af87651552) (w 0xde440d838b0026 0x134201fc00d109a 0xfc1b287a9025a 0x20aa01fc045053e)) (q (w 0xfe01f8045870a 0xd5a027c0af0355 0x13a02ac313061e 0x1d0c3f98765048a) (w 0x2874429884d1082 0xfc429800d0026 0xe2c02283791036 0x2494321836a809f)))) (q (q (q (w 0xf9c25782a910da 0x234400f844280b7 0x262c1ca80618bfe 0xa9c44c836a80df) (w 0x1aec20c831b06ae 0x17e4300891310da 0x11400a80130bf6 0x2be1c58743007e)) (q (w 0x182406e822115a5 0x3a407682f9073a 0x244c30788d10cb2 0x7411c81ed0c7e) (w 0x1fcc05780d50042 0x1d9404f80031082 0x4c01f80450e86 0xe1c5800d109a))) (q (q (w 0x1054057c8a501d5 0xf601e82c281bb 0x244c074802503d9 0x7430640e98c16) (w 0x3a42fd80d50042 0x9a457980f901ae 0xf43ef80c50ffe 0x6c42087f30472)) (q (w 0x4c006884d013e 0xe2c3a1803f0092 0x15941f183e707c2 0x11400183e910aa) (w 0xe0168765009e 0x8e433d861503d9 0x10a40c58765054a 0x2f7400188410fe6)))))) (q (q (q (q (q (w 0x244c41c800d109a 0x1aec2ff865f0bf6 0x17e443681d10c02 0x2d40228013019e) (w 0x1d0c027803f0092 0x56c1bc881b0716 0xf61c58743007e 0x35400880bd08d1)) (q (w 0x1d9404d8239019e 0xc01f80130fe6 0xde440d838b0e86 0x17e432b800d109a) (w 0xbe43e080ce818b 0x7b4152820881d3 0x18040db89130d76 0x8e406f845d0bf6))) (q (q (w 0x744075c7650136 0x20e45ee80c510da 0xde440d804f0092 0x4c01f80450006) (w 0x1fcc1c587431082 0x456214800d109a 0x2be1de80af0549 0x1e3c028c051147d)) (q (w 0x2bc59880dd075a 0x1d94085823900e6 0x103442087f3011a 0x1342039c0d70e86) (w 0x14ac56f821f02a6 0xe2c14f8af906ca 0x2bc02a817e815f 0x2bcc15580f900e6)))) (q (q (q (w 0x15942a687ff04d2 0x54009800d109a 0x13c01f8049008a 0x1f7c34987c1007a) (w 0x2e42e085dd017e 0x45405e87f30006 0xe2c3a183791036 0x2c0c0d2865e807b)) (q (w 0xfa402ac4ad010e 0x1f042e6803d10aa 0x224c08a80bd0172 0x4c42087f3018a) (w 0x3442680450006 0xde440d80491072 0xe2c3a1804f007e 0x21745608858807b))) (q (q (w 0xb8c1ed82d1015e 0x2d405f87df0e9e 0x1e3c20c86bb0a66 0xe5400183a3030e) (w 0x13c01f80491072 0xe2c3a188410fe6 0x3442683791036 0xf41f080450026)) (q (w 0x1cc5ee80ea80e7 0x213400988410852 0x20e43f98003001a 0xde440d804f0092) (w 0xe2c3a1803f008a 0x1460c2805080e7 0x234028831b06ad 0x1d3c1ed80af10ba))))) (q (q (q (q (w 0x2d405f82a70fbe 0x1cc1a281d106d6 0x4c420805510aa 0x224c006884d002a) (w 0x17042ee85cd030e 0xe543f980030746 0xfc024883910da 0x206c01e83e1009e)) (q (w 0xe2c3a1804506f2 0x1d9404d80e8802b 0xc01f88410fe6 0x213400a86af0bf2) (w 0x1d0c1bc881b001a 0x11401e83e10716 0xe043d440038026 0x158c38689168027))) (q (q (w 0x1ea200ac5590a66 0x1504292403d8712 0x1ea400088ac807f 0x601e801307b2) (w 0x2b4a009c0350105 0xf6558803584aa 0x1261b082e50685 0x146180823b031d)) (q (w 0x9fa02ac2d70275 0x29ca039c07700f2 0xf1419f809d01fa 0x7dc2c240778082) (w 0xa3a041c5650aa6 0x10d40118483030e 0x1dbc4704087886e 0x2be1258690811b)))) (q (q (q (w 0x2062cbb30001 0x52400040d78256 0xfdc0a6800081bb 0x3ae2c3872281d3) (w 0x2085c1c703b5 0x466123811589d2 0x207a08ec3550b21 0x244c32c81d5006a)) (q (w 0x8343e8838f101e 0xa7450640358002 0x159c1458309137a 0x49e24885b10a46) (w 0x3b454c801d09d9 0x2dc307892301aa 0x96c31f85fb0176 0x414274886b046a))) (q (q (w 0x246c39a880f013a 0xe9c3ab84290ff6 0xe3c2d8812714ba 0x474000820d0fa2) (w 0xa5c1f241278232 0x1fe4095ca210526 0x2740828255007a 0x17c1e68274826b)) (q (w 0x29542e68b1700ea 0x183c49180d501da 0x19642fd80bb016e 0x21ac11a825b0c7e) (w 0xe9c3ab809d09d2 0x1f4408287e9102a 0x246c39a8001041a 0x204408c838f101e))))))) (q (q (q (q (q (q (w 0x17e08e87fb024e 0x21ac24b803504b1 0x207c274888d007e 0x1fa440a83b9026a) (w 0x8343e8852f0efe 0x1cd408e87fb0002 0x4641c7880f1236 0x1d5c02f81271022)) (q (w 0x5940cb8352806b 0x118c04b8a7d02c2 0x17e2d28541005e 0x98c589849f0235) (w 0x1694297805f049a 0x83404487d080bf 0x448d873509d2 0x25ac3c285d28113))) (q (q (w 0x12ac1a98139045a 0x94c04b859b14fa 0x5dc044824d049e 0x17c408842308d6) (w 0x1f4405181c7020a 0x13a410687fb101e 0x1fa440a8389071e 0x1cd401788130efe)) (q (w 0x401a88191236 0xd62d285410aca 0x45448d80f50e69 0x1f4201ac035103e) (w 0xd60008035041a 0x202fcb4b0f1d 0x4b400040898296 0x3b60a38000812f)))) (q (q (q (w 0x207ac0031061 0x8340004119842e 0x1745f187368237 0x36e2b280da80bb) (w 0x4761fe8403002d 0x102093c1590001 0x14bc01f412d8e22 0x3c600680f0807f)) (q (w 0x16b209ac02f11fd 0x9540fd41458502 0xa61408028828f 0x8aa0a1c02f0285) (w 0xeac27d41498476 0x5362ac8b248297 0x20a9c1c10001 0x82c0004159837a))) (q (q (w 0x4be097800082bb 0x16f2000c0590001 0x8ec0504059813a 0x57e23782188143) (w 0x7a20b0c9f30761 0x34604f80d10042 0x1d94035809b0451 0x4a0b2c23b0e86)) (q (w 0x1d9406480138482 0x50a0bbc7431082 0xdda0a1c26b0992 0x14741ff817b8582) (w 0x5fe21f843d053a 0x5fc1ff851102f5 0x10fc14e82a113e2 0x78c28688dc82ff))))) (q (q (q (q (w 0x6160108023003a 0x5660a9815901cd 0x61e38c86d70615 0x1d943f983c502ed) (w 0x63e256801482ef 0x1600280910add 0xca0cbc3e90729 0x36c2c081f105ea)) (q (w 0xce4858565092e 0x140206dc0ed097d 0x10f20cec49502a6 0x35e29b849f01ae) (w 0x4ea040c08105a1 0x125c00b413b8a56 0x15740e68222834b 0x18cc30285ef01b2))) (q (q (w 0x14a402a40d98376 0x5d421f843d0522 0x21dc4e283b280ab 0xdda0d3c3b7118a) (w 0xae406580b30276 0x32e07f82a48167 0x75c00c812f0185 0x35c00b80e7069a)) (q (w 0x22421383110a6e 0x109c550835901da 0x8bc00b40c38a92 0xce28f85a70066) (w 0x35e00c890f1571 0xc843c7866f05c1 0x2dc54a40e7863a 0x7d43a985cd0862)))) (q (q (q (w 0x4be1ea801681db 0x4d409880db0ba1 0x3a206dc00b097a 0xfac1c340e98016) (w 0x4d601586748263 0x4ee33085330315 0x1c140f68b610269 0x14cc03841359226)) (q (w 0x2022038c6610c02 0x11ac07a41ab86f2 0xee40d540f59072 0xff40d241bd8eca) (w 0x2c28f888d007e 0x20c25181fc834b 0xfc11b85a5023a 0x14bc2a2802f111a))) (q (q (w 0xe040de403f8016 0xfe0d2803e8107 0x1baa08eca1d10a5 0x131412781b7004e) (w 0x20fc13f8a4f12f2 0x8ec33082f70a66 0x113c13c4027838e 0xdec1bf87fc834b)) (q (w 0x20bc09b841e836f 0xf1411c84b7007e 0x2dbc1d3875900ba 0x46404181b706fe) (w 0x4de1be882a807f 0xdda01fc03f0106 0xfca041c34f018e 0x255420a841b0682)))))) (q (q (q (q (q (w 0x180446286bb06b6 0x14420d40c78bf6 0x21dc32f86bb082a 0x1462fd85ff0c02) (w 0x614299813b0add 0x35434a81910062 0x124569827f07ae 0x106c32c85fb0602)) (q (w 0x202429c8235082a 0x1fcc420803f06f2 0x1d9404d8239020a 0x7c2018c82b0e86) (w 0x2c4b7403f8016 0x61600589d48277 0x58a0c8c00b0519 0x2c28141638016))) (q (q (w 0x6f600581f8836f 0x98a078c00b01e1 0x2c0b541bf8016 0x1a6005806882d7) (w 0x30a0acc00b02b1 0x2c01940c38016 0x2e00580d68067 0xe041c1837d0061)) (q (w 0x35e1a781908063 0x43c17982ed10c9 0x4fc22a410f85b6 0x114c38089250752) (w 0x21920c8c67b0c3a 0xf220e0c2ed05ce 0xbcc0e041cd961e 0xe5c1f481cc8383)))) (q (q (q (w 0x26c10341d38082 0x18bc0e681010472 0x1a120e6c1c1021e 0x40c19380e50cc6) (w 0x66c5808b4904ee 0x173c58c82570366 0x19e436986e90392 0x1c5438b82ad0cc2)) (q (w 0xbfc046871b0e26 0x3040e6855f0732 0x70409c804103a6 0x160a072c4ad0846) (w 0xfbc04681870a0a 0x20c407281878552 0x164c41c80f50006 0x21043f98853033e))) (q (q (w 0x21543a180311036 0xbfc0e0819081cb 0x20e407a84ad0846 0xc440d88410fe6) (w 0x1c0444984810ab2 0x1120c8c85513ce 0x644079c0dd01e6 0x224c566814d0fbe)) (q (w 0x1c34380866105ee 0x15c4027883113ce 0xc440d88550476 0x4d408f8bd8829b) (w 0x2040e5855512ce 0x63c23681e703da 0x18bc19f80a30476 0xf8401c411f85a2))))) (q (q (q (q (w 0x52439086990212 0xcfc05188410426 0x27a441580311036 0x118201cc7431012) (w 0x724040815f11de 0x12240898967155a 0x18bc08f80390902 0xcfc1e083af0cd2)) (q (w 0x1fcc0a688090146 0x16e42ac83a71082 0x206c42a823b0ae2 0x213407287430062) (w 0xdac0158b5e8073 0xcfc430870503da 0x20c402788090146 0x1c5443b8961123a))) (q (q (w 0xfbc00a88d70e26 0x156401c82cb0966 0x1fcc07285710476 0x215442687431082) (w 0x7b200ac0311036 0xe8c19c86930246 0x1c542998961032e 0x113201cc3e90e36)) (q (w 0x25da072c3210dda 0x195c28383a90672 0x40c0dc801111ea 0xfa40224011895a) (w 0x2c0419c814e8213 0x25843748327072a 0x1c5438b80390a66 0x42448889bf0e36)))) (q (q (q (w 0xb4434289670022 0x1fcc33d86250c5e 0xc41881391082 0x206c42a84ad0b26) (w 0x20c40c3885d0062 0x206c42a85930006 0x39402240118062 0x4400188310212)) (q (w 0x12b42c9874301ea 0x206c0cf883910aa 0x213442980150062 0x2c6412b8b988023) (w 0x19e415681c910ba 0x108c09c808d0b9e 0x198436980031062 0x30438d87130e2a))) (q (q (w 0x157c1f6834505fe 0x20e407a84ad0022 0x2104429819f0b26 0x206c42a884d0e86) (w 0x256440440118062 0x232c01581448073 0x108c44a850f1506 0x13c07a88310902)) (q (w 0x15642b8884106aa 0x20141f78039088a 0x1c1c44988db0af2 0xae018881b0e02) (w 0xe601880f31035 0xe441c82ff0055 0x2b343ef81551012 0x1c3438082f71126)))))))) (q (q (q (q (q (q (q (w 0x54008823b0d36 0x1d0c018881b10aa 0x5142874011909a 0x33c2fd86c508b6) (w 0x27fa00acbdd0902 0x244014806f0d96 0x565ee8481002a 0x50c483816d0275)) (q (w 0x152420683e107ce 0x67c0b288528057 0x206c3a187df017e 0x24458b40398062) (w 0x2a5406880d304e2 0x1b1430085330dce 0xbcc17689ff0d9a 0x742027c1c7020a))) (q (q (w 0xb6c1cd8399155e 0x18c02081c7009e 0x13e05f825b0846 0x174c029825300bd) (w 0x17e0e3810510e6 0x178c35d8b171445 0xb443c784830836 0x17c04f80910672)) (q (w 0x20c40278a87020a 0x164c07a80630006 0x2f7442087f310a6 0x1f7c05f80391072) (w 0x206c3a1884d020a 0x2f1c23b404f8062 0x1b6404f809101ea 0x8a440486a10d76)))) (q (q (q (w 0x13c11d89e9004e 0x1f7c05f80391072 0x206c42688410fe6 0x9e3a181050062) (w 0xc440d819f0239 0x1c43b240399072 0x37401c857b0e1a 0x202400188310902)) (q (w 0x67c429823b13d2 0xc440d884d1072 0x44013854d0e86 0x13e05080ce8073) (w 0x174c22e81c90101 0x70408782390136 0x197c0cd814e80bf 0x17fc48989250752))) (q (q (w 0x56c06785fb0bf2 0x206c42087f30c5e 0x111442680f50062 0x1132037c0031062) (w 0x17c03783211396 0xf841f187ff0956 0x108c07a88410fe6 0xd5442985651062)) (q (w 0x4145ee84450006 0x17e018881b109a 0x1be082823904e5 0x77c20c89471505) (w 0x19e435780cf03c2 0x21b433086010d8a 0xe640e886a10d32 0x2f7421182db0736))))) (q (q (q (q (w 0x342038c06f020a 0x1aec05486010a66 0x10542868345068e 0x41403884d914c6) (w 0xe8c1388b1680e3 0x21b437480d3003e 0x1abc35a82ad0c02 0xc8458686030d76)) (q (w 0x1fcc02f80710906 0xc440d81051082 0x111442680f506aa 0x2f2a02fc0031062) (w 0x1b143728169089a 0x1b6436889250c02 0xda43ff807f0956 0x2f405a842307c2))) (q (q (w 0x21a038c2690172 0x48c14281ed1556 0xb6c16882390f82 0x22ea03fc0b9017a) (w 0x1fa043c05b063a 0x1d9203fc2db0136 0x21043f9807f075a 0xc418842306aa)) (q (w 0x41422280f5010e 0x1fe018881b109a 0x10cc09f84d70b9d 0x187c5c4829908f2) (w 0x5a43e085cd0cd6 0x180436289250336 0x1aec35886af0cc2 0x21043f9807f082a)))) (q (q (q (w 0x213407a8355020a 0xc4188423088a 0xc440d80b9017a 0x1d3c0c680ee80ff) (w 0x1fc17184830642 0x214c2b2805f00e2 0xc440d88410fe6 0x213407a81f5020a)) (q (w 0x17e22280031062 0x14cc1d4800500c1 0x1c34380870b032a 0x12ac52b86cf1332) (w 0x9a42ce859f0aae 0x41442087f307c2 0x1204018881b0a9a 0x8ec25281230242))) (q (q (w 0x29b41dd8014800b 0x8ec42087f3000a 0xc440d84810296 0xeec0144005820a) (w 0x21e429d814900b6 0x11dc3c786b10d5e 0x52c09180050f82 0x8ec24084a50b7e)) (q (w 0xc418805f0ae2 0x21043f9835501ea 0xc440d840d109a 0x2022002c445020a) (w 0x9c01c80050ab6 0x443a180311036 0x7241e84005808a 0x462e98a2108ba)))))) (q (q (q (q (q (w 0xaa443683f110c1 0x8ec4b683dd0c6e 0x190402040158082 0xc440d80051012) (w 0x169c29084ea800b 0x414027402790aa 0xefc02880d48053 0x36201cc1050136)) (q (w 0x244c43b80910076 0x4a432282950326 0x2fc56682551486 0xee2ac823b038e) (w 0x15a027c3850b25 0x20ac02788530b0e 0xc440d876507d2 0x1f7c05f825a80a3))) (q (q (w 0x13c2d3882b13f2 0x143a180311036 0x14442a876507c2 0x1cc175868280b7) (w 0x234432c8939022e 0xe40a8817d0c1e 0x8e41f183e7077e 0x4b402b405f8136)) (q (w 0x206c06a85fb118a 0x15e3a1809b0062 0x49c2b582030b39 0x25416981890d7e) (w 0xcdc0a9819d04ce 0x12c2d7816b0a9a 0x206c14487df00ae 0x1d0c04d82390062)))) (q (q (q (w 0x17c415804b800a 0x14442a805b10a6 0x21043f9876500d6 0x1426980311036) (w 0x6b2028c3e10e86 0x17d402340578776 0x196420c8b0d0222 0x18dc31f891311a2)) (q (w 0x10c12b825103ba 0x3441880270472 0x134c42087f30b26 0x2f404d806b000a) (w 0x1bc11c82650fbe 0xc440d876500a2 0x80451e40278e86 0x1440138853077e))) (q (q (w 0x1d0c3b2809b0472 0x20ac018804e804f 0x6bc0b34047804e 0x235c2898a570956) (w 0x14cc44986590e1a 0x20c40ee86371226 0x95c2c38809001a 0x1fcc42a85590086)) (q (w 0x9c41583371082 0x2f40238853000a 0x144035809b04de 0xc440d87650472) (w 0xfec02540058e86 0x20ac0358765000a 0x1ca002c047004e 0x169c3bb400d8cc2))))) (q (q (q (q (w 0xefc1138350804f 0xe2c00240438202 0xf342ae82dc808f 0x42a025c62f120e) (w 0xc43ef80470b26 0x11c0ae8004808f 0x1cd42088590800b 0xd440e82451236)) (q (w 0x12023c0050062 0x9944d940518236 0x227c02080050472 0x16a202dc0470082) (w 0x2f405c87c10d26 0x14402d405f854a 0x102c05687e280b7 0x192030c3bf048a))) (q (q (w 0xc843c7802502f2 0xa0c04981eb064a 0xefc12280a71192 0x1cb439e8036804b) (w 0xde03081190e8e 0x4449c801d00bd 0x1ac430787d90fba 0x9740a8840b0072)) (q (w 0x1d4c1df82450136 0x9421587d88023 0x963a9889f067e 0x1401281190e81) (w 0x16c01b858d0022 0x1440808005008e 0x156c1c487548023 0x1408c8722804b)))) (q (q (q (w 0xc43ab8005004a 0xa2420f40118022 0x175c407809b0472 0x1d6402e80050062) (w 0x1cd2008c011125a 0xe3c00240259236 0x2072008c011006f 0x40c01d4035806a)) (q (w 0x2fc23d80fb07da 0x18dc5b180148073 0x71c4b680bf0ea6 0xebc1e0833f03ea) (w 0xc44cb401582aa 0xe3c07b403b800a 0xd540188005006a 0x2fc43940358076))) (q (q (w 0x6841b981828077 0xbdc2ff898b0e36 0xd405f8acd0c96 0x9341518026808f) (w 0x144121875c80a3 0x20f459081050a42 0xc4411883b041e 0x2fc0088005005e)) (q (w 0x60400b4051806a 0x13040b688450ad6 0x167c0c28a7d0b3a 0x94c1f083e307ce) (w 0xec0ec824d049e 0x143a98011020a 0x1da202dc035017e 0x17605f882f04b6))))))) (q (q (q (q (q (q (w 0x241a02fc3890009 0x7440c583e1161a 0x21b432f86bb004e 0x93412782531226) (w 0x17e42ff86010552 0x2a5402d803b0bf6 0xd405f87530022 0x2cb40028541020a)) (q (w 0x202c40187fd101a 0x9e023805100be 0xf841f388af0309 0x1a840068b168077) (w 0xdc44348603027a 0xb8c054803b1352 0x94c0d88551002e 0x2a2404f8091049a))) (q (q (w 0xa42a081c30976 0x200c3fe880d020a 0x9c11d805f1002 0x11c05f87530022) (w 0x26cc002802f006a 0x1408d8037000a 0x10411d863c801b 0x28c19f894b0ea2)) (q (w 0x9e00680350082 0x18dc5b180150b15 0x27a419f81c712da 0x27a421640158082) (w 0x3400280150082 0x1408d8027006a 0x1f840e284b6801b 0x9e05f80fa802b)))) (q (q (q (w 0x9c3e980610ea1 0x16c42db80150b56 0x1401a8011001a 0x209401c87d2804f) (w 0x54013810501fa 0x342db85b109a6 0x5600280350022 0x16ac00a805d0fc5)) (q (w 0x44002800d0b6e 0x36002811b006a 0x227a008c01b0031 0x3ac0204015801a) (w 0x340188025002a 0x3408c8004801b 0x361ed812e800b 0x5655084c70331))) (q (q (w 0x31200cc3bb082d 0x1408a401b800a 0x17fc1de83c2804b 0x41405f82c300a6) (w 0xe0128002804f 0xa600288e70e85 0x152017c00511cd 0x1446288770bb2)) (q (w 0x584191821a8063 0x26042d98b511256 0x196432286b10e26 0x1ecc3c483eb0062) (w 0x9541168233047e 0x156404b81050d3e 0x149c0bf4031800a 0xc442984910612))))) (q (q (q (q (w 0x21040018809012e 0x14426829b1036 0xc600188090772 0x5cc05b801d14a1) (w 0x35441c8253049e 0x281c5698513019e 0x206c32c86450bf6 0x1dc0d380930cca)) (q (w 0x202407888530482 0x1407f88410006 0x1f7c426803110aa 0x33406487650ea6) (w 0xc600188090052 0x255454c868d0619 0x2ec58b83f90046 0x41406f80d5016e))) (q (q (w 0x255418640238772 0x17fc300865f0d76 0x4c2011c1050046 0xee40428023063a) (w 0x9543c487650192 0xc40480cd020a 0x5ec22040359082 0x25c0ba85290a56)) (q (w 0x35c2964037800a 0xe600281750266 0x6a40d182c5024d 0x6dc0df85d5099a) (w 0xddc24f849d0562 0xdc01c852702fe 0x214c0618565012e 0x10440d84070a96)))) (q (q (q (w 0xde00280031012 0xa8418d83750591 0x2d44f880530002 0x6fc03680f88003) (w 0x7bc01f81cf01c2 0x3c00480b30016 0x152c2038001006e 0x5d402088531036)) (q (w 0xee406680c9012e 0x1400188090eca 0x1d9406483b90026 0x1d4c01a810510aa) (w 0xc4048029019a 0xc426987df1082 0x140f94001804a 0x2e00281628013))) (q (q (w 0x1a007c0050379 0x140924007800a 0x1600280328027 0xbe01780250e85) (w 0x4018c0251055 0x1dc3b2400186fa 0x94404881b0067 0x601780010006)) (q (w 0x600080250fbd 0x2001c0330051 0x12420d40018036 0xd62fc868b0d5e) (w 0x19a01bc1ab1035 0xe603e807b009a 0x106413e807901a5 0x22144ae86570bf2)))))) (q (q (q (q (q (w 0x28ea01dc10504aa 0x55c48385cd07f2 0xfe1dc81050462 0x283c082812b0079) (w 0xa4c548403d84aa 0x8c401f89070176 0x234402c403f847a 0x196c32f88c50b92)) (q (w 0x8c0dd40478cb2 0x24ac2f6803f0c62 0x8c411e804704fa 0x21bc44987e7007a) (w 0xee450783eb006a 0x4143c487650192 0x20ac12a8029019a 0xdc3ef88411062))) (q (q (w 0x9400d80010ea6 0xd600088308047 0x2c3410883030c69 0x257444384190376) (w 0x51c01d81710326 0x23c420e8255020a 0x7d43a983e91082 0xde0118029017e)) (q (w 0xdc01dc01b0fbd 0x13fc20e4037804a 0xfa408280bf11e2 0xa412a80370046) (w 0x8e01880250076 0x20c2018c3c717c9 0x8a01bc001004a 0x9440d403b86fa)))) (q (q (q (w 0xc40d2403b8076 0x90425d869f1332 0x210401d876500d6 0xdc2ac82550fe6) (w 0x7fc08688e48063 0xde4378893020e 0xdc32b8ac70ec9 0x12e42a740379072)) (q (w 0x3343b280310482 0xdc2ac803b017e 0x13c4298255017e 0x1f7c011803b06ce) (w 0x8e01280290036 0x3a018c66f020d 0x1a400680170802 0x2629085a70012))) (q (q (w 0xa5c52a8021015d 0x37c06a80bb01da 0x2741dc8307018e 0x1f7c42087530eca) (w 0x20ac082880908d6 0xb4005884d06fa 0x21544298035005e 0x1d92005c0231036)) (q (w 0xdf4415800b008e 0x206c420802f006a 0x2152005c02d1012 0x8c1b385930012) (w 0x10141908026801b 0x3e0828307061a 0x7c152808f000d 0x197c2e488d101be))))) (q (q (q (q (w 0x1d942e1800f0cb6 0x1d4c0828bdd00c6 0x11ac05f80411082 0x1f7c429800d109a) (w 0x11401a800b005e 0x214c00583670b26 0x741808a12800f 0x45c20a817300ea)) (q (w 0x17ec358851301aa 0x69c049804702ee 0x334064806b1082 0x20243b283c50482) (w 0xb409b800b8046 0x206c0148035000e 0xf9c1548042801b 0x14c00986fc801f))) (q (q (w 0x122c4d783230d62 0x50448380190c26 0x94c082823f042a 0xf9c18f8bda803b) (w 0x17f42b6853a803f 0x11cc0da86670cb2 0x15c483867b091a 0x761298105003a)) (q (w 0x4c01c82f10871 0x1ac402985eb0d8a 0x122c4d783230d76 0x241c00c85e50c26) (w 0x9b410a83cd0282 0x4e1298105047e 0x103c01c81790871 0xd7c36285e90ada)))) (q (q (q (w 0x195c32c865d0bfa 0x123423981b50cce 0x64483867b0bce 0xcbc12984230776) (w 0x6605f8105003e 0x241c246895708e5 0x740098019035a 0x108c1978253003e)) (q (w 0xb72009c105017e 0x21e200cc2410a16 0x9040258683091a 0x5bc1d8401d877e) (w 0x19842bc827f0872 0x15ec172870d0e0e 0x90400e848b10f2 0x294025401d877e))) (q (q (w 0x64129801d044a 0x3c54484bb0026 0x90405f8423077e 0xd543b2806b008a) (w 0x210400380350ea6 0x343ef8029019a 0x1c0198808800f 0x6c00687df0052)) (q (w 0x1d0c1c1881a800f 0x214c016800a801b 0x3a425e882b000a 0x1c41c85491062) (w 0x8c006881b10aa 0x22400840058002 0x2d405d862901da 0x31c203808301be))))))))) (q (q (q (q (w 0x3241dc8047060e 0xde41be80b11056 0x20c44208753056e 0x1c41c85490fbe) (w 0x14426881b10aa 0x34066806b0eca 0x22a000c0010046 0x36c514801702b2)) (q (w 0xf842ea80150e06 0xefc00c8a6d049a 0x10342a487650482 0x244298105017e) (w 0x20e40008029097a 0x8c42a87df000e 0x29b4129802a800b 0x9041df8019044a))) (q (q (w 0x210442985bf0976 0x170c426840d10aa 0x2bb407140098046 0x21b4198400b817e) (w 0x1abc33082f70c02 0xaea006c0bf0d76 0x8f422e800f8156 0xc743168081061a)) (q (w 0x93c006841905f2 0x2fc2e1800b04a6 0x9a005c3bd020a 0x103c1f3830d001e) (w 0x2fc2e183bd0016 0x94c576400b820a 0x41420a86af001a 0x1adc0d9800c801f)))) (q (q (q (w 0xc2008c1050836 0xc8418686570156 0x41405f85c30022 0x39a008c00f07ce) (w 0x2ac22e886d0132 0xc3404081570cae 0x34065841b0c5e 0xf9c0088253049e)) (q (w 0x242b8800b001e 0x20e442087650b86 0x213408280bf000e 0x1f7c0008029000a) (w 0xcc05840058ea6 0x1f7c0008029000a 0x1f7a002c045000e 0x1c00280b10006))) (w 0x12801b0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h108 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4117,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1369 92),(R u79 Z2424 79),Z3439⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1666 1) 37),Z2764,Z3670⟩,⟨(R u32 Z793 32),(R u37 Z1960 37),(R Z2911 u116 116),Z3873⟩,⟨(R u85 Z1104 85),(R u108 (R u100 Z2257 100) 108),Z3205,Z3999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1461 21),Z2488,Z3506⟩,⟨Z474,(R u100 Z1754 100),Z2798,Z3724⟩,⟨Z901,Z2025,(R u121 Z2938 121),(R Z3915 u60 60)⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3262,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1516 32),(R Z2591 u116 116),Z3570⟩,⟨Z528,(R u108 (R u100 Z1846 100) 108),Z2840,Z3774⟩,⟨(R Z959 u20 20),(R u57 Z2070 57),(R u121 Z3026 121),Z3936⟩,⟨Z1221,Z2346,Z3317,Z4045⟩⟩,⟨⟨Z262,Z1592,(R Z2642 u116 116),Z3619⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 (R Z1904 u69 69) 101),Z2875,Z3823⟩,⟨(R u85 Z1060 85),(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57),(R Z3956 u78 78)⟩,⟨Z1296,Z2382,Z3359,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4121 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1424 92),(R u79 Z2428 79),Z3449⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1692 65) 101),Z2768,Z3696⟩,⟨(R u79 Z812 79),(R u37 Z1971 37),(R u57 Z2926 57),Z3877⟩,⟨(R u85 Z1109 85),(R u108 (R u100 Z2263 100) 108),Z3209,Z4008⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4137,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1490 85),Z2541,Z3522⟩,⟨Z479,Z1782,Z2804,Z3749⟩,⟨Z921,(R Z2034 u36 36),(R u121 Z2943 121),(R Z3922 u20 20)⟩,⟨(R u85 Z1168 85),Z2330,Z3293,(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,Z1544,Z2600,Z3577⟩,⟨(R u79 Z555 79),(R (R u100 Z1867 100) u116 116),Z2850,Z3780⟩,⟨Z971,(R u121 Z2096 121),(R u121 Z3036 121),(R Z3941 u78 78)⟩,⟨(R u57 Z1242 57),Z2350,Z3322,Z4049⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1598 79),Z2646,Z3637⟩,⟨Z692,(R u37 Z1908 37),(R Z2883 u64 64),Z3829⟩,⟨(R u85 Z1073 85),Z2188,(R u121 Z3138 121),(R Z3960 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2388,Z3395,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1434 92),Z2439,Z3458⟩,⟨Z462,Z1712,Z2790,Z3712⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R u121 Z2930 121),Z3881⟩,⟨(R u21 Z1131 21),(R u108 (R u100 Z2267 100) 108),(R (R Z3233 u59 59) u64 64),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4145 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1503 32),Z2560,Z3545⟩,⟨Z495,(R u100 Z1796 100),Z2813,Z3759⟩,⟨Z927,(R u100 Z2048 100),(R u121 Z2974 121),Z3927⟩,⟨(R u32 Z1190 32),Z2336,Z3301,Z4036⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4164,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u32 Z1557 32),Z2613,Z3610⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z2858,Z3786⟩,⟨Z983,(R u121 Z2109 121),(R u121 Z3040 121),(R Z3945 u78 78)⟩,⟨(R u121 Z1271 121),Z2355,Z3328,Z4055⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1614 32),(R u37 (R u21 Z2716 21) 37),Z3647⟩,⟨(R u79 Z772 79),(R u37 Z1912 37),Z2888,Z3835⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3158,Z3984⟩,⟨(R u92 Z1328 92),(R Z2406 u15 15),Z3412,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u92 Z1441 92) u96 96),(R (R Z2460 u44 44) u64 64),Z3496⟩,⟨Z470,(R Z1734 u36 36),Z2794,Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),Z2009,(R u121 Z2934 121),Z3885⟩,⟨(R u21 Z1143 21),(R u37 Z2281 37),Z3258,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4151 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1512 32),(R Z2566 u58 58),Z3564⟩,⟨Z516,(R u100 Z1800 100),Z2824,Z3763⟩,⟨Z953,(R u100 Z2055 100),(R u121 Z2978 121),Z3932⟩,⟨(R u32 Z1202 32),Z2342,(R Z3312 u96 96),Z4041⟩⟩,⟨⟨(R u100 Z183 100),Z1566,(R Z2619 u59 59),Z3615⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1894 101),Z2866,Z3792⟩,⟨(R Z1038 u116 116),(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57),(R Z3952 u78 78)⟩,⟨Z1282,Z2369,Z3339,Z4059⟩⟩,⟨⟨Z372,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3663⟩,⟨(R u79 Z776 79),(R u101 Z1936 101),(R Z2907 u116 116),Z3861⟩,⟨(R u21 Z1082 21),(R u108 (R u100 Z2251 100) 108),(R Z3183 u58 58),Z3995⟩,⟨(R (R Z1363 u28 28) u59 59),(R u79 Z2417 79),Z3432,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4118,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1372 92),Z2425,Z3441⟩,⟨(R u1 Z417 1),(R u37 (R u1 Z1672 1) 37),Z2765,Z3689⟩,⟨(R u32 Z794 32),(R u37 Z1961 37),(R u57 Z2923 57),Z3874⟩,⟨(R u85 Z1106 85),(R u108 (R u100 Z2258 100) 108),Z3206,Z4000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1470,(R u57 Z2490 57),Z3517⟩,⟨Z475,Z1755,Z2799,Z3743⟩,⟨Z903,Z2026,(R u121 Z2939 121),(R Z3918 u78 78)⟩,⟨(R u85 Z1159 85),(R u101 Z2320 101),Z3263,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4157 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1518,(R Z2593 u116 116),Z3572⟩,⟨Z532,(R u108 (R u100 Z1849 100) 108),Z2841,Z3775⟩,⟨(R Z960 u20 20),(R u57 Z2074 57),(R u121 Z3027 121),(R Z3937 u60 60)⟩,⟨Z1227,Z2347,Z3318,Z4046⟩⟩,⟨⟨Z265,(R u79 Z1595 79),(R Z2643 u116 116),Z3620⟩,⟨Z684,Z1905,Z2878,Z3825⟩,⟨(R u85 Z1064 85),(R u108 Z2156 108),Z3129,(R Z3957 u78 78)⟩,⟨(R Z1309 u28 28),Z2383,Z3380,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1428 92),Z2429,Z3452⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1698 65) 101),Z2770,Z3707⟩,⟨(R (R Z829 u78 78) u96 96),(R u37 Z1972 37),(R u57 Z2927 57),Z3878⟩,⟨(R u85 Z1111 85),(R u108 (R u100 Z2264 100) 108),Z3210,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4138 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1493 85),Z2548,Z3524⟩,⟨Z480,Z1783,Z2806,Z3752⟩,⟨Z922,(R u100 Z2042 100),(R u121 Z2944 121),Z3923⟩,⟨(R u85 Z1170 85),Z2332,Z3295,(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R (R Z1547 u78 78) u96 96),Z2604,Z3578⟩,⟨(R u79 Z556 79),(R u37 Z1873 37),Z2851,Z3782⟩,⟨Z972,(R u121 Z2100 121),(R u121 Z3037 121),(R Z3942 u78 78)⟩,⟨(R u57 Z1245 57),Z2352,Z3323,Z4051⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1599 79),Z2648,Z3641⟩,⟨Z694,(R u37 Z1909 37),(R Z2884 u64 64),Z3830⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121),(R Z3981 u20 20)⟩,⟨(R Z1313 u58 58),Z2390,Z3399,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1435 92),(R (R Z2456 u44 44) u64 64),Z3488⟩,⟨Z463,Z1729,Z2791,Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R u121 Z2931 121),Z3882⟩,⟨(R u21 Z1133 21),(R u108 (R u100 Z2269 100) 108),(R (R Z3234 u59 59) u64 64),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1504 32),(R Z2562 u58 58),Z3546⟩,⟨(R Z507 u78 78),(R u100 Z1797 100),Z2814,Z3760⟩,⟨Z929,(R u100 Z2049 100),(R u121 Z2975 121),Z3929⟩,⟨(R u32 Z1191 32),Z2339,Z3302,Z4037⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4165 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u32 Z1558 32),(R Z2615 u59 59),Z3612⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1889 101),Z2859,Z3787⟩,⟨(R u92 Z1017 92),Z2112,(R u92 Z3091 92),(R Z3947 u78 78)⟩,⟨(R u121 Z1274 121),Z2358,Z3331,Z4056⟩⟩,⟨⟨Z353,(R u32 Z1620 32),(R u37 (R u21 Z2719 21) 37),Z3649⟩,⟨(R u79 Z773 79),(R u37 Z1913 37),Z2895,Z3837⟩,⟨(R u21 Z1079 21),(R u108 Z2201 108),(R (R Z3179 u58 58) u64 64),Z3985⟩,⟨Z1339,(R Z2408 u15 15),Z3415,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4130 u60 60),Z35,Z35⟩,(R (R u92 Z1443 92) u96 96),(R (R Z2461 u44 44) u64 64),Z3500⟩,⟨Z471,(R Z1735 u36 36),Z2795,Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),Z2011,(R u121 Z2935 121),Z3886⟩,⟨(R u21 Z1144 21),(R u37 Z2284 37),Z3259,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1513 32),(R Z2588 u116 116),Z3566⟩,⟨Z520,(R u100 Z1801 100),Z2829,Z3764⟩,⟨Z954,(R u100 Z2056 100),(R u121 Z2979 121),Z3933⟩,⟨(R Z1205 u20 20),Z2343,(R Z3314 u96 96),Z4042⟩⟩,⟨⟨(R u100 Z186 100),Z1571,Z2636,Z3616⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1895 101),Z2869,Z3794⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57),(R Z3953 u78 78)⟩,⟨Z1288,Z2372,Z3341,Z4060⟩⟩,⟨⟨Z377,(R (R u32 Z1630 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3665⟩,⟨Z777,(R u101 Z1939 101),(R Z2908 u116 116),Z3866⟩,⟨(R u21 Z1083 21),(R u108 Z2252 108),(R (R Z3184 u58 58) u64 64),Z3996⟩,⟨(R (R Z1364 u28 28) u59 59),(R u79 Z2418 79),Z3433,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4119,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1393,(R u79 Z2426 79),Z3443⟩,⟨Z429,(R u37 (R u1 Z1677 1) 37),Z2766,Z3690⟩,⟨(R u32 Z796 32),(R u37 Z1969 37),(R u57 Z2924 57),Z3875⟩,⟨(R u85 Z1107 85),(R u108 (R u100 Z2260 100) 108),Z3207,Z4004⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4135,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1475 85),Z2511,Z3519⟩,⟨Z477,Z1758,Z2802,Z3746⟩,⟨(R Z904 u20 20),Z2031,(R u121 Z2941 121),Z3920⟩,⟨(R u85 Z1166 85),Z2325,Z3291,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1519,Z2594,Z3574⟩,⟨(R u79 Z550 79),(R u108 (R u100 Z1853 100) 108),Z2842,Z3776⟩,⟨Z967,(R u57 Z2076 57),(R u121 Z3028 121),Z3938⟩,⟨Z1235,Z2348,Z3319,(R Z4047 u60 60)⟩⟩,⟨⟨(R Z270 u5 5),(R u79 Z1596 79),(R Z2644 u116 116),Z3632⟩,⟨Z687,(R u37 Z1906 37),(R Z2880 u64 64),Z3826⟩,⟨(R u85 Z1066 85),Z2168,(R u121 Z3132 121),(R (R Z3958 u60 60) u78 78)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2385,Z3388,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1429 92),Z2435,Z3454⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),Z2771,Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R u57 Z2928 57),Z3879⟩,⟨Z1129,(R u108 Z2265 108),Z3211,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1500,Z2551,Z3525⟩,⟨Z481,Z1785,Z2811,Z3756⟩,⟨Z924,(R u100 Z2043 100),(R u121 Z2945 121),Z3924⟩,⟨(R u85 Z1171 85),Z2333,Z3296,(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z146,(R Z4162 u60 60),Z146,Z146⟩,Z1553,Z2606,Z3579⟩,⟨Z565,(R u37 Z1875 37),Z2855,Z3783⟩,⟨Z980,(R u121 Z2102 121),(R u121 Z3038 121),(R (R Z3943 u20 20) u78 78)⟩,⟨(R u57 Z1248 57),Z2353,Z3325,Z4052⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1608 32),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3644⟩,⟨Z697,(R u37 Z1910 37),(R Z2885 u64 64),Z3831⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121),(R Z3982 u20 20)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2394,Z3403,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4127,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1436 92),(R (R Z2458 u44 44) u64 64),Z3491⟩,⟨Z465,Z1730,Z2792,Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1998 101),(R u121 Z2932 121),Z3883⟩,⟨(R u21 Z1140 21),(R u108 Z2272 108),(R (R Z3236 u59 59) u64 64),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1507,(R Z2563 u58 58),Z3551⟩,⟨Z512,(R u100 Z1798 100),Z2815,Z3761⟩,⟨Z930,Z2051,(R u121 Z2976 121),Z3930⟩,⟨(R u32 Z1196 32),Z2340,Z3304,Z4039⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4166 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u32 Z1560 32),(R Z2616 u59 59),Z3613⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1890 101),Z2862,Z3789⟩,⟨(R u92 Z1020 92),Z2117,(R u108 (R u92 Z3097 92) 108),(R Z3950 u78 78)⟩,⟨(R u121 Z1277 121),Z2361,Z3333,Z4057⟩⟩,⟨⟨Z365,(R u32 (R Z1627 u28 28) 32),(R u37 (R u21 Z2720 21) 37),Z3651⟩,⟨(R u79 Z774 79),(R u101 Z1933 101),Z2899,Z3841⟩,⟨(R u21 Z1080 21),(R u108 Z2205 108),(R (R Z3180 u58 58) u64 64),Z3986⟩,⟨Z1341,(R u79 Z2412 79),Z3417,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4131,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u92 Z1445 92) u96 96),(R u108 Z2462 108),Z3501⟩,⟨Z472,(R u100 Z1750 100),Z2796,Z3721⟩,⟨Z883,Z2019,(R u121 Z2936 121),Z3895⟩,⟨Z1154,(R u37 Z2285 37),Z3260,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1514 32),(R Z2589 u116 116),Z3568⟩,⟨Z521,Z1808,Z2837,Z3769⟩,⟨Z956,Z2064,(R u121 Z2980 121),Z3934⟩,⟨Z1215,Z2344,(R Z3315 u96 96),Z4043⟩⟩,⟨⟨Z258,(R Z1579 u15 15),Z2639,Z3617⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1896 101),Z2871,Z3816⟩,⟨(R u21 Z1052 21),(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57),(R Z3954 u78 78)⟩,⟨Z1293,(R Z2377 u78 78),Z3351,Z4061⟩⟩,⟨⟨Z379,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3666⟩,⟨(R u32 Z789 32),Z1958,Z2909,Z3868⟩,⟨(R u21 Z1085 21),(R u108 (R u100 Z2254 100) 108),Z3187,Z3997⟩,⟨(R (R Z1365 u28 28) u59 59),Z2420,Z3434,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4120,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1422 92),(R u79 Z2427 79),Z3445⟩,⟨(R u65 Z447 65),(R u37 (R u1 Z1678 1) 37),Z2767,Z3694⟩,⟨(R u32 Z797 32),(R u37 Z1970 37),(R u57 Z2925 57),Z3876⟩,⟨(R u85 Z1108 85),(R u108 Z2261 108),Z3208,Z4007⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1481 85),(R u121 Z2516 121),Z3521⟩,⟨Z478,Z1765,Z2803,Z3747⟩,⟨(R Z906 u20 20),(R Z2033 u36 36),(R u121 Z2942 121),Z3921⟩,⟨(R u85 Z1167 85),Z2329,Z3292,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1533,Z2598,Z3575⟩,⟨(R u79 Z551 79),(R u108 (R u100 Z1855 100) 108),Z2849,Z3778⟩,⟨Z969,(R u57 Z2080 57),(R u121 Z3029 121),Z3939⟩,⟨(R u57 Z1239 57),Z2349,Z3321,Z4048⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1597,(R Z2645 u116 116),Z3635⟩,⟨Z690,(R u37 Z1907 37),(R Z2881 u64 64),Z3827⟩,⟨(R u85 Z1068 85),Z2170,(R u121 Z3137 121),(R Z3959 u78 78)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2387,Z3390,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1430 92),Z2437,Z3456⟩,⟨Z460,(R u101 (R u65 Z1704 65) 101),Z2776,Z3710⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3880⟩,⟨(R u21 Z1130 21),(R u108 (R u100 Z2266 100) 108),(R (R Z3232 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1501 32),Z2557,Z3543⟩,⟨Z484,(R Z1788 u36 36),Z2812,Z3758⟩,⟨Z925,Z2045,(R u121 Z2973 121),Z3926⟩,⟨Z1182,Z2335,Z3298,Z4034⟩⟩,⟨⟨⟨Z152,Z4163,Z152,Z152⟩,(R u32 Z1554 32),Z2610,Z3591⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1879 37),Z2856,Z3784⟩,⟨Z982,(R u121 Z2106 121),(R u121 Z3039 121),(R Z3944 u78 78)⟩,⟨(R u57 Z1251 57),Z2354,Z3327,Z4054⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1609 32),(R u37 (R u21 Z2710 21) 37),Z3645⟩,⟨(R u79 Z771 79),(R u37 Z1911 37),Z2887,Z3833⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3155,Z3983⟩,⟨(R u92 Z1316 92),Z2399,Z3410,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1440 92),(R Z2459 u64 64),Z3495⟩,⟨Z469,Z1732,Z2793,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),(R u121 Z2933 121),Z3884⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3257,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1511 32),(R Z2565 u58 58),Z3563⟩,⟨Z515,(R u100 Z1799 100),Z2823,Z3762⟩,⟨Z936,(R u100 Z2054 100),(R u121 Z2977 121),Z3931⟩,⟨(R u32 Z1197 32),Z2341,Z3307,Z4040⟩⟩,⟨⟨⟨Z179,Z4167,Z179,Z179⟩,(R u32 Z1562 32),(R Z2618 u59 59),Z3614⟩,⟨Z618,(R u101 Z1891 101),Z2863,Z3791⟩,⟨(R u92 Z1032 92),Z2135,Z3105,(R Z3951 u78 78)⟩,⟨(R u121 Z1280 121),Z2367,Z3337,Z4058⟩⟩,⟨⟨Z371,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3661⟩,⟨(R u79 Z775 79),(R u101 Z1934 101),(R Z2906 u116 116),Z3854⟩,⟨(R u21 Z1081 21),Z2222,(R (R Z3181 u58 58) u64 64),Z3992⟩,⟨Z1352,Z2414,Z3420,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u92 Z1446 92) u96 96),Z2485,Z3505⟩,⟨Z473,(R u100 Z1752 100),Z2797,Z3722⟩,⟨Z900,Z2020,(R u121 Z2937 121),Z3902⟩,⟨(R u85 Z1156 85),(R u37 Z2287 37),Z3261,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1515 32),(R Z2590 u116 116),Z3569⟩,⟨Z522,Z1817,Z2839,Z3773⟩,⟨(R Z957 u20 20),(R u57 Z2067 57),(R u121 Z2981 121),Z3935⟩,⟨Z1220,Z2345,(R Z3316 u96 96),Z4044⟩⟩,⟨⟨Z261,(R u79 Z1591 79),(R Z2641 u116 116),Z3618⟩,⟨(R u79 Z660 79),(R u101 Z1898 101),Z2872,Z3820⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2142 u58 58),(R u57 Z3117 57),(R Z3955 u78 78)⟩,⟨Z1294,(R Z2379 u78 78),Z3352,(R Z4062 u60 60)⟩⟩,⟨⟨Z405,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2753,Z3668⟩,⟨Z790,(R u37 Z1959 37),(R Z2910 u116 116),Z3871⟩,⟨(R u85 Z1103 85),(R u108 Z2255 108),Z3204,Z3998⟩,⟨(R (R Z1366 u28 28) u59 59),(R u79 Z2421 79),Z3437,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
