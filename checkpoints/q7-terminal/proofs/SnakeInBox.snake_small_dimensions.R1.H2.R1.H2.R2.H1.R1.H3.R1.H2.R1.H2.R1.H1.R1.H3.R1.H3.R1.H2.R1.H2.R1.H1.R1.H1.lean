import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 18 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 18) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 18 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 18, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 18, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 18 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012456
namespace Q7.Orbit012456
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
    (ports : Ports p a b c d e len = [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012456
namespace Cert012456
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
end Cert012456
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert012456
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9866092675) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))))
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)))))
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198828687) (leaf 6420178585566483398790)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 26939175854093) (leaf 44531361898509))) (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 44533509398543)))) (.fork (.fork (.fork (leaf 26939175837705) (leaf 44531361882121)) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (.fork (leaf 44533509398537) (leaf 44533509529617)) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 97317584773263)) (.fork (leaf 114910844559503) (leaf 97316510998665))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (.fork (leaf 114910844690577) (leaf 6493974569610265067656))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039090167811)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459)))))
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 29138736029715)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136283269)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 47830433718291))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371475) (leaf 47832447049751))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)))))
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 31337759301653) (leaf 18143619768329)))) (.fork (.fork (.fork (leaf 31338296188951) (leaf 48930482233367)) (.fork (leaf 31337759301641) (leaf 48932092846103))) (.fork (.fork (leaf 18143619751945) (leaf 31338296188949)) (.fork (leaf 31337759285257) (.fork (leaf 48932092846101) (leaf 31338296188937))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 88520954929289)) (.fork (leaf 101715631349911) (leaf 119307817394327))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 101715631349909) (leaf 119307817394325))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119309428007061)) (.fork (leaf 101715631349897) (leaf 119307817394313))) (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50029859659795))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755)))))
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 33537319477269) (.fork (leaf 51129505521685) (leaf 33537319477261))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 51131384602653)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 103914386186381) (leaf 121506572230797)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 88521223348365)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837)))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022454295))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 18144022421519) (leaf 34636831121431))) (.fork (.fork (leaf 34636831121423) (leaf 52229017165839)) (.fork (leaf 52231030448159) (leaf 17044242358287)))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431767)))))
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431759) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014166282391) (leaf 122606352326807))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 105014031999119))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)) (.fork (leaf 87046200935750735069642768) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201)))))
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 7084274890716363292816)))) (.fork (.fork (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 38) (leaf 166)) (.fork (leaf 3154452519) (leaf 3691323431))) (.fork (.fork (leaf 3691372583) (leaf 6912598055)) (.fork (leaf 6912663591) (.fork (leaf 727939572700659322220980748294) (leaf 11745435815))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12282306727) (leaf 15503532199)) (.fork (leaf 12282355879) (leaf 15503581351))) (.fork (.fork (leaf 15503646887) (leaf 69519950026402713170100358)) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 31339370061863))) (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 31338833174537) (leaf 57728185999399)))))
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 58827831877675))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 129205167038635) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 24741897609229))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 33538393350181) (leaf 26941055082509))) (.fork (.fork (leaf 59926672416805) (leaf 59926672416781)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (.fork (leaf 97318390292621) (leaf 130304007577771))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (leaf 130304007577741))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 130304812884109)))))
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (.fork (leaf 34637904994343) (leaf 26941189316623)) (.fork (leaf 61026184060967) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155303) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 8781505959783715651726))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 91880723694654925561987088)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 91882494649641645491159056) (leaf 106114751783085))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 7084346957107568115856)))))
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)) (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824))) (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225878437907) (leaf 92484965266054652776169490))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163411))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 1482805) (leaf 33538930286643))) (.fork (.fork (leaf 31339638579237) (leaf 31339638579221)) (.fork (leaf 33538661834789) (leaf 29140480991253)))) (.fork (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 64325524332597) (leaf 31339638464533))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (.fork (leaf 101716973740197) (leaf 103915996995749)) (.fork (leaf 99517816152213) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 134702591025317))) (.fork (.fork (leaf 134702591025301) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 31339772796967) (leaf 34638441930791)) (.fork (leaf 31339772698647) (leaf 65424767508519)))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855638)) (.fork (leaf 101717107957927) (leaf 105015777091751)))))
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669479)) (.fork (leaf 105015642841255) (leaf 100617327796375))) (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135801968320663) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641405253634983526424)) (.fork (leaf 94300641436780481776779288) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))) (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 9150418326558640242840) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 34638710399019)) (.fork (leaf 33539064487963) (leaf 33539064422427))) (.fork (.fork (leaf 34638576115755) (leaf 34638576115739)) (.fork (leaf 34638576050203) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 95509714830349899919687724))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95509714830349899919622172) (leaf 106115557187765)) (.fork (leaf 106115557187757) (leaf 106115557187741))) (.fork (.fork (leaf 139101174472891) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211743)))))
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 96114251527134608856891438) (leaf 96114251527134608588390430)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691405495) (leaf 106115691405487))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646))) (.fork (.fork (leaf 1581121) (leaf 35738356260921)) (.fork (leaf 35738356260913) (leaf 35738356228145)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 70922862583865)) (.fork (leaf 35738356162593) (leaf 70922862583857))) (.fork (.fork (leaf 70922862583841) (leaf 70922862567473)) (.fork (leaf 35737953509409) (.fork (leaf 70922862534705) (leaf 70922862534689))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 106115691421881)))) (.fork (.fork (.fork (leaf 106115691421873) (leaf 106115691421857)) (.fork (leaf 141300197744829) (leaf 106115691389105))) (.fork (.fork (leaf 106115691389089) (leaf 141300197744825)) (.fork (leaf 106115691323553) (leaf 141300197744817)))))
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744801) (leaf 106115557171377)) (.fork (leaf 106115557171361) (leaf 141300197728441))) (.fork (.fork (leaf 106115557105825) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 106115288670369)))) (.fork (.fork (.fork (leaf 141300197695665) (leaf 141300197695649)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 1630279)))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630687899719)) (.fork (leaf 56630687948871) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 7896134315035445444742)) (.fork (leaf 8486430125394151096454) (leaf 8486466154191170060422))) (.fork (.fork (leaf 8486466157489704943750) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 48933703852101)))))
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874309) (leaf 44535120437257)) (.fork (leaf 57729259970569) (leaf 57729796874249))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 119311039013061) (leaf 128107132035269))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 128107132035209)) (.fork (leaf 128107668906121) (leaf 8560262142083443769540))) (.fork (.fork (leaf 7969930299079227113608) (leaf 8560226109437932765320)) (.fork (leaf 8560262138234951729288) (leaf 8560262142083443769480)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 5302231115))) (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 6107553867) (leaf 7181295691)))) (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 70730204155725631133859978))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541)))))
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232238784587) (leaf 61028331806795)) (.fork (leaf 44535523139599) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858300615)) (.fork (leaf 122609573945547) (leaf 131405666967755))) (.fork (.fork (leaf 114912858300559) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 8781650092566125265038))) (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 44535523123217) (leaf 62128917192783))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 101553901350691461298487312) (.fork (leaf 123709085573321) (leaf 132505178595529))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))))
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 8855446076609772716176))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 63228026216531) (leaf 63227757748243)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 51133264076869)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510599237843) (leaf 119311307530437)) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232775720983)) (.fork (leaf 52232641470535) (leaf 47834326425623)))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))))
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 135804250415255)) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (.fork (leaf 9076798001593970114710) (leaf 1777753))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882121)))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398278219)) (.fork (leaf 51133398212635) (leaf 67626341195851))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 53332690034775)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855)))))
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825364451415) (leaf 52232909938719)) (.fork (leaf 69825364451359) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579599)) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 70925010329681) (leaf 53332689952801))) (.fork (.fork (leaf 70925010329633) (leaf 70925010313305)) (.fork (leaf 70925010313297) (leaf 70925010313249)))) (.fork (.fork (.fork (leaf 70925010214945) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212121) (leaf 123710025212113))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (.fork (leaf 123710025179297) (leaf 141302345490641)) (.fork (leaf 123710025113761) (leaf 141302345490593)))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (.fork (leaf 123709890896033) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 123709622460577)))))
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63229100089443))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606435250403) (leaf 8634112179769926238370))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 55531981545509)) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 59930162274341)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 61029942616103) (leaf 65427989127207))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 65428391780391)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798918)) (.fork (leaf 128108608643239) (leaf 131407277777063))) (.fork (.fork (leaf 135805324288167) (leaf 128108608413863)) (.fork (leaf 131407143526567) (leaf 127008828350631)))))
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394310) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498697) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659657)) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (leaf 67627280851019))) (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 58830516477995))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))))
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291535) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485287)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773255855) (leaf 9372026984762366017742))) (.fork (.fork (leaf 9372026984762366017710) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))))
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 62129856716849)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 70926084186193) (leaf 62129722499121))) (.fork (.fork (leaf 70926084153425) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 132507192107185) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 141303419363537) (leaf 141303419363505))) (.fork (.fork (leaf 132507191877809) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 141303419347153))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347121) (leaf 132507057660081)) (.fork (leaf 141303419314353) (leaf 132506789224625))) (.fork (.fork (leaf 141303419117745) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))))
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 139104933028053)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215895)) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376855)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621139001) (leaf 66528440295513)) (.fork (leaf 66528440295481) (leaf 70926621024313)))) (.fork (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 136905775456473)) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (.fork (leaf 141303956283625) (leaf 141303956283609)) (.fork (leaf 141303956283577) (leaf 136905641238745)))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 70926889492573))) (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (.fork (leaf 141304224719085) (leaf 141304224719069)) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104664527069) (leaf 139104664527037)))))
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 69826975227967) (leaf 69826438225983))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647)))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140204310257855)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 2105473)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585)))))
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358904001))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3318163)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3375365))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3522821) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3293449) (.fork (leaf 3178765) (leaf 3195149))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3162383) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3522833) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3195157)))))
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162391) (leaf 3211543)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3293463) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3244321) (leaf 3178789)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3309861)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3260711)) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3162411) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3260715)) (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (.fork (leaf 3178801) (leaf 3211569)) (.fork (leaf 3244337) (leaf 3309873))) (.fork (.fork (leaf 3326257) (leaf 3195187)) (.fork (leaf 3277107) (leaf 3309875)))))
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (leaf 3211577))) (.fork (.fork (leaf 3277113) (leaf 3309881)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3244349))) (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3293509))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3375433)))) (.fork (.fork (.fork (leaf 3408201) (leaf 3424585)) (.fork (leaf 3457353) (leaf 3490121))) (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3457357))) (.fork (.fork (leaf 3457359) (leaf 3539279)) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3277139) (leaf 3342675))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749)))))
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3391835) (leaf 3440987))) (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3178845) (.fork (leaf 3244381) (leaf 3277149))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3195235) (leaf 3228003)) (.fork (leaf 3309923) (leaf 3342691)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3359079) (leaf 3408231)))) (.fork (.fork (.fork (leaf 3424615) (leaf 3506535)) (.fork (leaf 3539303) (leaf 3178857))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3441003) (.fork (leaf 3178861) (leaf 3162479))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3424627)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473779) (leaf 3506547)) (.fork (leaf 3539315) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559)))) (.fork (.fork (.fork (leaf 3539327) (leaf 7)) (.fork (leaf 135) (leaf 11))) (.fork (.fork (leaf 139) (leaf 1179664)) (.fork (leaf 1245208) (.fork (leaf 1277980) (leaf 1294366))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35) (leaf 163)) (.fork (leaf 1409068) (leaf 1474612))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1638472) (leaf 1736788)) (.fork (leaf 1753174) (leaf 1835104))) (.fork (.fork (leaf 1867876) (leaf 1966192)) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012456
namespace Cert012456
open Q7.Orbit012456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 18, 36, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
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
end Q7.Orbit012456
namespace Q7.Orbit012456
open Cert012456
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 18 36 56 = [0, 1, 2, 4, 5, 6] := by decide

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
end Q7.Orbit012456
namespace Cert012456
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 11] (by decide)), ⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 23] (by decide)), (m.upC 7 0 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 3, 23] (by decide)), (m.upC 7 0 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.upC 7 0 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.upC 7 1 [15, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [10, 0, 24] (by decide))⟩, ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), (m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)), (m.upC 9 0 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 41] (by decide)), (m.upC 9 0 [8, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)), (m.upC 9 1 [8, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 41] (by decide)), (m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 26] (by decide)), (m.upC 10 0 [11, 8, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)), (m.upC 10 1 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 26] (by decide)), (m.upC 10 1 [8, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 15, 27] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 27] (by decide)), (m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 27] (by decide)), (m.upC 11 1 [15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 8, 28] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 28] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 29] (by decide)), ⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 5] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 6, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 10] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 14 1 [10, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 7] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)), (m.upC 15 0 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 7, 31] (by decide)), ⟨(m.upC 15 0 [11, 7, 47] (by decide)), (m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 7] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.upC 17 0 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 18 0 (by decide)), (m.pinC 18 1 (by decide))⟩, ⟨(m.upC 18 0 [19, 22] (by decide)), (m.upC 18 0 [19, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26] (by decide)), (m.upC 18 0 [22, 50] (by decide))⟩, ⟨(m.upC 18 0 [26, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26] (by decide)), (m.upC 18 1 [19, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26] (by decide)), (m.upC 18 1 [22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), (m.upC 19 0 [18, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 27, 51] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), ⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 29] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), (m.upC 21 1 [23, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)), (m.upC 22 0 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 18, 54] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [18, 30, 6] (by decide)), ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)), (m.upC 22 1 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)), (m.upC 23 0 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [22, 7, 55] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 0 [19, 31, 55] (by decide)), (m.upC 23 0 [19, 7, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)), (m.upC 23 1 [22, 21, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩, ⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 8, 56] (by decide)), (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 8, 56] (by decide)), ⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 57] (by decide)), (m.upC 25 0 [27, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 30, 18] (by decide))⟩, ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [25, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 20] (by decide))⟩, ⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [29, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩, ⟨(m.upC 28 0 [30, 20, 12] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 21] (by decide)), ⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 13, 61] (by decide)), ⟨(m.upC 29 0 [21, 13, 61] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.upC 29 1 [28, 31, 25] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 21] (by decide)), (m.upC 29 1 [28, 31, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)), (m.upC 29 1 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), (m.upC 29 1 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 22, 14] (by decide)), (m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)), (m.upC 30 1 [31, 28, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.upC 30 1 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 23] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 15] (by decide)), ⟨(m.upC 31 0 [27, 23, 63] (by decide)), (m.upC 31 0 [27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)), (m.upC 31 1 [30, 29, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 23, 15] (by decide)), (m.upC 31 1 [29, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 15, 63] (by decide)), (m.upC 31 1 [27, 23, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), (m.upC 33 0 [35, 41, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩, ⟨(m.upC 35 1 [34, 39, 51] (by decide)), ⟨(m.upC 35 1 [34, 39, 3] (by decide)), (m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 39, 43] (by decide)), (m.upC 35 1 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.upC 35 1 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [39, 43, 51] (by decide)), (m.upC 35 1 [39, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.pinC 36 0 (by decide))⟩, ⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩⟩, ⟨⟨(m.upC 36 0 [37, 44] (by decide)), (m.upC 36 0 [37, 52] (by decide))⟩, ⟨(m.upC 36 0 [38, 44] (by decide)), (m.upC 36 0 [38, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 52] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩, ⟨(m.upC 36 1 [38, 52] (by decide)), ⟨(m.upC 36 1 [44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 37 1 [36, 39, 33] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 5] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 54] (by decide)), ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.upC 38 0 [36, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), ⟨(m.upC 39 0 [38, 35, 7] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)), (m.upC 39 0 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 35, 47] (by decide)), (m.upC 39 1 [38, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [38, 35, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 7] (by decide)), (m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), (m.upC 40 1 [41, 42, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩, ⟨(m.upC 40 1 [42, 44, 56] (by decide)), ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [43, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 43, 33] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), (m.upC 43 0 [41, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)), (m.upC 44 0 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 0 [45, 36, 12] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), ⟨(m.upC 45 1 [41, 37, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 62, 14] (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 42] (by decide)), (m.upC 46 1 [47, 44, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), ⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)), (m.upC 47 0 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 52, 56] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 52, 56] (by decide)), ⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 18] (by decide)), (m.upC 50 0 [51, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 0 [54, 58, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 58, 18] (by decide)), (m.upC 50 1 [51, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.upC 50 1 [58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 54, 58, 34] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 55, 35] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [54, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.upC 52 1 [53, 54, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)), (m.upC 52 1 [54, 48, 36] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 49] (by decide)), (m.upC 53 0 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)), (m.upC 53 0 [52, 49, 61] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 21] (by decide)), ⟨(m.upC 53 1 [52, 49, 61] (by decide)), (m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)), (m.upC 53 1 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 38] (by decide)), (m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), (m.upC 54 1 [55, 52, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [62, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 63] (by decide)), (m.upC 55 0 [54, 53, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [51, 63, 39] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 23] (by decide)), (m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), (m.upC 55 1 [54, 63, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), ⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩, ⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 60] (by decide)), (m.upC 56 1 [57, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)), (m.upC 56 1 [58, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 40] (by decide)), (m.upC 56 1 [58, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)), (m.upC 56 1 [40, 24] (by decide))⟩, ⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 62] (by decide)), (m.upC 58 0 [59, 56, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 50] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.upC 58 1 [59, 56, 62] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)), (m.upC 58 1 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 26] (by decide)), ⟨(m.upC 58 1 [56, 62, 50] (by decide)), (m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.upC 58 1 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [58, 63, 27] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 27] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), (m.upC 59 0 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)), (m.upC 59 1 [57, 63, 43] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [62, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 29] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 45] (by decide)), (m.upC 61 1 [57, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 0 [58, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)), (m.upC 63 0 [62, 61, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)), (m.upC 63 0 [62, 59, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 0 5 (by decide)), ⟨(m.conC 5 (by decide)), (m.bitC 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 1 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 3 0 (by decide))⟩⟩, ⟨⟨(m.bitC 3 1 (by decide)), (m.bitC 3 2 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 2 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 7 4 (by decide))⟩⟩, ⟨⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩, ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩, ⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 4 (by decide)), (m.bitC 10 5 (by decide))⟩, ⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩, ⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 (by decide)), (m.bitC 12 1 (by decide))⟩, ⟨(m.bitC 12 2 (by decide)), ⟨(m.bitC 12 3 (by decide)), (m.bitC 12 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 3 (by decide)), (m.bitC 13 4 (by decide))⟩, ⟨(m.bitC 13 5 (by decide)), (m.bitC 14 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 (by decide)), (m.bitC 14 2 (by decide))⟩, ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 15 2 (by decide)), (m.bitC 17 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 (by decide)), (m.bitC 17 4 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩, ⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 3 (by decide))⟩, ⟨(m.bitC 18 4 (by decide)), (m.bitC 18 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩, ⟨(m.bitC 20 0 (by decide)), (m.bitC 20 1 (by decide))⟩⟩, ⟨⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩, ⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩, ⟨(m.bitC 21 3 (by decide)), (m.bitC 21 4 (by decide))⟩⟩, ⟨⟨(m.bitC 21 5 (by decide)), (m.bitC 22 0 (by decide))⟩, ⟨(m.bitC 22 3 (by decide)), (m.bitC 22 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 23 0 (by decide)), (m.bitC 23 1 (by decide))⟩, ⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩⟩, ⟨⟨(m.bitC 23 5 (by decide)), (m.bitC 24 1 (by decide))⟩, ⟨(m.bitC 24 3 (by decide)), (m.bitC 24 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩, ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩, ⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨⟨(m.bitC 27 3 (by decide)), (m.bitC 27 4 (by decide))⟩, ⟨(m.bitC 28 0 (by decide)), ⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩, ⟨(m.bitC 28 5 (by decide)), (m.bitC 29 2 (by decide))⟩⟩, ⟨⟨(m.bitC 30 1 (by decide)), (m.bitC 30 2 (by decide))⟩, ⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩, ⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 33 0 (by decide)), ⟨(m.bitC 33 1 (by decide)), (m.bitC 33 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩⟩, ⟨⟨(m.bitC 34 3 (by decide)), (m.bitC 34 4 (by decide))⟩, ⟨(m.bitC 34 5 (by decide)), (m.bitC 35 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 (by decide)), (m.bitC 35 2 (by decide))⟩, ⟨(m.bitC 35 3 (by decide)), (m.bitC 35 4 (by decide))⟩⟩, ⟨⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩, ⟨(m.bitC 36 1 (by decide)), ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 3 (by decide))⟩⟩, ⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 38 5 (by decide))⟩, ⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 2 (by decide)), (m.bitC 39 5 (by decide))⟩, ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 44 0 (by decide))⟩, ⟨(m.bitC 44 1 (by decide)), (m.bitC 44 2 (by decide))⟩⟩, ⟨⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.bitC 45 0 (by decide)), ⟨(m.bitC 45 2 (by decide)), (m.bitC 45 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩, ⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩, ⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 2 (by decide)), (m.bitC 50 4 (by decide))⟩, ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), ⟨(m.bitC 53 0 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩, ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 2 (by decide)), (m.bitC 55 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 55 4 (by decide))⟩⟩, ⟨⟨(m.bitC 55 5 (by decide)), (m.bitC 56 0 (by decide))⟩, ⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 56 3 (by decide)), (m.bitC 56 4 (by decide))⟩, ⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩, ⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩, ⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩, ⟨(m.bitC 62 2 (by decide)), (m.bitC 62 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 62 5 (by decide)), (m.unitC 2 0 (by decide))⟩, ⟨(m.unitC 2 1 (by decide)), (m.unitC 4 0 (by decide))⟩⟩, ⟨⟨(m.unitC 4 1 (by decide)), (m.unitC 7 0 (by decide))⟩, ⟨(m.unitC 11 0 (by decide)), ⟨(m.unitC 13 0 (by decide)), (m.unitC 14 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 16 0 (by decide)), (m.unitC 16 1 (by decide))⟩, ⟨(m.unitC 21 0 (by decide)), (m.unitC 25 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 35 0 (by decide)), (m.unitC 41 0 (by decide))⟩, ⟨(m.unitC 42 0 (by decide)), (m.unitC 47 0 (by decide))⟩⟩, ⟨⟨(m.unitC 49 0 (by decide)), (m.unitC 55 0 (by decide))⟩, ⟨(m.unitC 59 0 (by decide)), ⟨(m.unitC 61 0 (by decide)), (m.unitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert012456
namespace Q7.Orbit012456
open Cert012456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 18, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012456
namespace Packed012456
open Replay
def s0 := Cert012456.trie
theorem start {f : Nat → Bool} (c : Cert012456.Roots f) : Good f s0 := init c
end Packed012456
namespace Packed012456
open Replay
def a0 : List Nat := [39464374272,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,59379802542092,332092513292301,340888606314510,464033908625423,340889143185424,393665701318673,464035519238162,46981746707,49129230356,62014132245,49129426966,62014328855,62014591000,107763145674778,230912744001563,230908447985692,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,389272486318114,512419937161251,406864672362532,512422084644901,512417788629030,389274098044967,420060960624680,389274097127465,525614076891178,420060423622699,384874976874540,525613539889197,420060422705198,525617834987567,525613538971696,406868431835185,420063108370482,406868430917683,543208410681396,420062570450997,55572860983,58794086456,63089053753,58794151994,63089119291,63089512508,486040249208894,521224621297727,486039175204928,521223547293761,521227842523202,486039173369923,521223545458756,459651433074757,490438295785542,525622667874375,459651431239752,490437758652489,525622130741322,455251237245003,525626425970764,490437756817485,525622128906318,490441517404239,486042933760080,552014168559697,486042931925074,490440978436179,512434434576468,525629111111765,543221297156182,512434433658967,525628573192280,525630184984665,521231599505498,525629647851611,525629646016604,33021464669,31947067486,31946543199,31945494624,33020809313,33020285026,33019236451,26577834084,26576785509,22281818214,66311589991,67385331816,65774129257,65773604970,65772556395,67385397356,66311000173,66310475886,66309427311,67384742000,67384217713,67383169138,60941766771,60940718196,56645750901,302267762492004626020765814,556419732115575,547622564827256,547622563254393,556418657849466,556418656276603,538822175264892,279308438048893,266113760596094,279307900129407,560817778692224,547623101763713,547623101239426,547623100190851,560817241297028,560817240772741,560817239724166,543220759761031,279309511921800,560818852565129,556420268658826,556420268134539,556420267085964,560818315169933,560818314645646,560818313597071,552017925607568,30506011840789780536712618436202641,295011697808224143180173466,398064284766368,398065358508198,19797929666750622442888318721101994,25962752079892577376412472009822379,30506011840789485172599462931763373,2069153403848387370242970064074006318682287,28883389355891336869634975299932336,345287726633142,111413072055,102286266552,36750057930947762262204,113023029437,102285611198,99063206084,111950074053,102285480134,111412809928,3773395998924552176819246731465,696981374102783361978077160749058582122698,101212262604,3733781917667420008022474756301,295005647095979992025796814,3525793483219698919142050631887,277153449228916991009379161167478526163,250568889313218673551303019961871634644,297431763849446150641553621,3723878398533872666546276143318,3723878398533872686337485443287,101210689752,3733781910583005487027845075161,2828570663971066074,101211738332,3733781915305948501027127824605,28558900489821163078034899139006697,28558900489821163059899554081837290,3763492480381300689685441286379,110875087084,94768959725,696976719776319439693567222224401157886193,27747505070471363116819264557584627,3050483746679072898637832458484,111412285685,3773395996563080669823899799798,696982703574168056091517481936670884892922,91354959443790588062777232545555583598230285127931,4110115687248704104596461588732,4179440331810156906986159476989,309521907741522755330183422,309521907741311623594217728,3763492480381354750475570647297,85080571636512317136627024050283909379,2466237714718169757560147808516,2972668251002507526,2468265072334999816,3855294611787321609,3098725050708693258,114097164555,2828570663970148620,295012731510465797989470477,2179001770368223919152820293903,20528215269236653302680787537269011,4107722697297137941,295005647204097169408266518,39195906330,29517817253581004345627,29517817271173190390044,29517817271175069602077,30108185121534821667102,30108185147923100733727,3134852824983638305,3711348765417247011,26861305980577678692644,31583672463447323906341,31584104822205959606566,31584104822205691007271,27451601799733551108392,32173968282603196322089,26566410312165588341035,33650104160455031427372,33649960036470056161581,33650104151658132017454,4143711926126645552,4215751927441756466,4215778315720823092,4215778316257694006,116561923379511,402469848453432,411265941475641,398071264022842,411266478346555,402469310533948,411265403556157,33650680691584670011710,31289353326164871090495,33650536567599693697344,33650680691583862575425,48110946202019418050883,3855534333513404741,4143764709665116487,4143782301851160905,4143782303461773643,48701314078768254816589,4215848693592887631,191337842970960,186939257491793,481643813507411,472846644646228,481642737668437,32174977212080062009686,508035851194711,516831944216920,516832481087833,4215875087778287963,2047375332365407694500056957029581749096797,2436561010782828160068721873251,2069153403604909313644324564816465576989029,295012731618618168333963622,2416739460830457272853517996392,2535609505025602480425011155306,19554154459806832385871187774607726,101211410799,111411237232,102284431729,3773395991840137655824617050482,5709469936918560072515004448829761915332366708,25962752021863400093065536457970037,37635699906033354150263,92082573689,20203696715578226576055978371223932,2416692306082340262381890441597,2466271571725911845520245133694,2466271564641623431916009689473,301058541002038669656854916,30830530399283615123786943664918917,3763492480381300654490598871430,3169357424292756897252252848520,85080896432399607344496919866110644620,393640733708686,547623098323343,4060598090105047969224826229136,3773395996563116707417011786129,275160580959274943604685319674409390483,295005647258146966304592276,251482546378110312668205461,113023685027,3496097431305398786334775841188,26615735857470217368373908220725567459778474271611784911420824641648693670,2416686261453242209024809800103,36750256177291491479976,102821302698,3793203032468739777818262507947,23762234893601007636911,102823268785,696982703574227489305465317472948042207667,3405101791461773754,309522645683396082896179643,4233764126655844796,4630230433353634237,297428516934245611226206654,3733781915305984529824146788799,166173703189637101787670385428721013188,309521907705489559727772101,110339330502,4110115682525797128192438309319,2535609509748563508814213517768,114634297801,309522350427347328759075274,115168022987,101209379276,114632462797,309517775202462680950510030,37783526058004213338576,114095854033,696978715159865378626698897816232640385493,112486945238,3733781919438559667069225144792,115169595865,169494257635361510844028435956245074394,2069153403604909313643881680776333404279259,26612432974071876165585884099514850,3535711512562530955135843832292,2416692303573204730794384953830,20771693319789193640304440762831337,2535592584787088904005767172586,261155133526665655663464939,95841587693,237277583079404843588110059891242177011,113021456884,102284038645,309522350427347328489656822,2047375331797450693488095628601432407675384,111949287929,167502200840368185860295686196086313468,2900663432448315902,167502200840368185860295666398431416831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 240075668603692136622442331182064090963232834029765929123804388422844258830805708721578450587503827304524920138256474230225233818479542028207976202065671793482607087120325534628442058796381346487774989568972392682166359191495328192472502835595134206773204885198276417029162297713002263311258284500324605280484321014262879805288152261376517711533897115320191420045575641792617531055183603006449200857908231777563959534217906954261928894761934141418161886192006328164571273612121608681953335604526048063657504669863665596486105058080207791746752363494434884335350254582974000234514148417550888560096869798078538977969005309005286686558348663400631273546092465736410859177428352059065893186334897803310050046540572804207619967597240764838903745844923804651266058362981693659689094818326343249602119072830639628553700737166987110066843706640756968212272239324884521242315440050989980714622802087887922386167308127053414523396188945977890846613930257880144644095162076451927352540610597002157498653787636330583878894243040934524915215593455326375022552531871689466001586474013384078708984542190863187936128596258758659774540147100060251287778419569234383509350614849961707887120310029480951208399164503692692091316734617200432659252466594235876879474277460768178963318522137445570073938538953778637135292469349365950625369887539092801477335038735691832429342379304978483198174793293102125935631379187216133117110690599431297993453403975194487068951794098157969209572261964319332031037012173887432247320070624557859620835992530979513311430998317138090823665712956583956736405262483268797636936309745667053181239662371598200882501439195651177706042349908219932898758384552816986073544189990514188582549122799853770310080048582813791689197157035888206655957059945143791532362176267138462694083368245967476520483440267207307653355875361638170518830594363505629324500631931003690660298847588205043172456948401079086608500232009875520171028628377819732666405928652243392411908911453469831775565941950442549618280149109749512480255772976390820838842229744275060594237862215293814778766740619940060192528693031634413104602062858928735337562128454803399319634715005348399185582740251308457568369316930219746139328500572158213513408791154007092649760435381360178234167137120107181455222374521298098749455518837698265324286281382172586432535509697912661900071771279919821634570604995615366207829793849322225830438221846993093175878654370571530851034935720565577634708600180740488815529832804618447502620353866520736891938401506019287181126703088901887307545325966936818768701871332216672765454051315618720871408057600010377761213312396431629378305341674076682233496628002113300930799848921444161674473641045219369754586298697476712811341016236027857641220640550277213397866810697092823225993511411495427636098739995487836777888571215653735992343128561405176234470469480332395433934212981650605156715663135452184391294264474426266605371311268432086846297494872696162124410063550003626495605771532083797483057452967494396629537677654647876873857745762276905192044567326444531680400536537108732233800953440863307729332673272850401073439239538832166900874357326015623229160642338649835463682197704068595103534317283242148783257783751840503532270797239933364238861015734297316305331399380910815621470037326117428819212696209499520309497476001407088934992538075581180573865755746752955677500582633079885777439745225843212345003418305479876344365148412230737378807604627315152133396428255831802437049514630004993714751901003004636581450967594557994975659990572460249333313509475413938177945572340391312884958696386732133587342160550094948711424236780807906709933538644545360785523287866233692082071219142512040821315301925723039837792680904045980183784929330657722086553274560773115940150871074727153994444442640393567361400081775654420445216821831812173067009988720824577495111737977552136551003460860172141157039852833357960255264866409193448066168092149924272696931068817271570155776996288992701650242253065257853137292470008399669816166700108053068662750854755268987705110727987888430852940911281112382511692364222828546)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [167502200840368185860079440819627004418,302259202013680962824376835,1911588588438081488895001268741,2139403405146746744934171709959,301051014243997462827766280,3621230590160048649,2139420336602033732033748537868,3496097432190896545068362273298,36750112053307322602004,295011697808224134318658069,1056677749787535419146003630500098787502599768512270882,2179001774795568617424694120995,308312834257920928134238757,30506001942105612290022095569293862,30830500685095895032009041818554920,301051014243997454774669865,110876398122,82955899435,92084539949,113022505518,91545834031,3909566521305731634,4149686241715012907255869084212,3909566521306518069,94768894518,309522350517476503427224119,3333000191993844281,4558164037853516346,20528274693979708235415442967007805,115169989183,91546620480,111948763715,101211345476,309521021829358088429113925,111946928710,279293744178296237845058126,111947715152,116243075665,631625224389899330441326747595227770786386,543216461877843,268413411711560621195203157,413470488450011326327755352,4169536812676609585301170164314,309522645665377284733538908,538809288495709,3367343204000553657863777161823,4053725690921357920,525612734583394,2139419128709628192471013134950,3733769825604958437173826884199,2828601454055199337,393664624464490,3367337155829644656380692009579,3477168178373071468,3477168178370843245,4630195248981480046,94767059567,115170382449,3723869935314923325417062142578,116241896051,4053699299419361908,305885389230775280165589622,3733781915305984538622387294839,309521760131528172884660856,2386991418316611182935186608765,30505942512520507894589773817057924,547622561387141,305894982708713084797325961,696975390548343466654173791035206272684682,30505942512520507606339600282030731,4053730104537191058,3179170265135377921180229571219,2525703575124884535462131929748,36601799413621196591766,102285087383,3377255188124370147898277368472,5709671416650001142848737455092506658691748506,309521021829358072054551197,116241765022,3377206820907361338047855202976,37340551996459176792738,4269795122701570724,308309292032646041167401638,393664624661159,696975387951878086045910720626117986357930,4228957934562307853889759351467,5709649634590590866137211279969364507026789038,327668424643250,111409926837,91545703094,309522350427347328490181303,305885979526554850129711800,5174252060130572374919735821926356673981190842,24989127097901136677703773338604219,2535602258555117275268959965884,30830530399283615339979525578429117,30830500677841897176270915827012286,3723874771756413820453822173890,2535602259293131199588933604036,2228519375481486008107172139723,301054408372735064688071373,309522350427347330101252814,658863765453128986948294088357766152983259,3525793482629349026009961337568,116242682593,113020539620,212792345033652725940261608,20528274693979708235415436524557034,30830530399283615339959725778703083,301058836167914263832040172,301051014117890070554481389,20284875799048671740443613452079868,308313424553731295431004926,2505891698054791874441326793471,115168154368,2535602259293131225977212670721,2466273990020489103136084235010,308313423688925805147919109,3733733552221550857218802979590,696978715159736631650144885105955707687687,35569466286038946714383,2188929472002876404135522210577,114094936850,102283776787,5397411964598190984354390587927331351781053207,24989127097901874673604897635177240,25963187852927376764293770183185177,28558900526089675608296515823440666,28558890615315806407566541582209819,4323598591941186332,15254194488525728526929091183088414,37783417958417406104352,301056917436033109177439009,301054408534926234663260964,2505862676308218940559023149862,25962752096817538851017276966015783,3855518929074492203,3367337155091774904431989625644,4125695326173926189,30992789678530974949919636929090353,3723878398533872664338930373426,22717170371062338806881139238245171,3260977809439724342,5397422868256251734110376840413778372941452088,3733767407458171298334319973177,309521760131561166825886523,2505891698054629703074910245696,115708171073,2060181287704392399250813883205,3763492480381354750471275680582,2535573240645719407059767661383,305894982168248144163705672,229723652836803212342006601,111947453258,86177649483,696981374102783336584288512231770889917261,3724005336778040008708385936206,128620753196453763107427412763645526889897198064464,2060143812922481758209747194705,76513317714,696978715159736629234064511634332235469651,205375867702510263550828125266090529625,4630261234711532378,3405119383649784667,3050432971794649077610860647260,696978715159736631649702163248186678448989,696978715159825763332973432498943389471582,3387150241382492785279350117215,4486062470865818464,551988664079202,3387186512698874105117072888677,305886717450398385488663399,3405132584231768936,281805747016070815818368521879325119339,1377628528437742151896590535685921410192245,4630248025539613559,301054408372735060392055672,3367340786149004507199608329081,2047364698541441415170712255066095569474426,205376111140952779020607747143664014208,2466237714718043650172706362242,35274390528624593081219,85080409565408419409273415886410093447,3723878398533872664343494792072,3723869935315049426208776000394,111411499916,3773395996563116707419159270285,16815404409903687393688016553646282997443990420,3405119387944752022,3367343204000643734258934485912,2466237714718043645774659851161,301058541290275644221690779,33945288105427861017501,1938453072505084509250413354152988680786847,3783299521305050677263940031392,461828554846755164491027361,305894982708768070848746402,631625222361400860410559277021735380718499,464033369756581,261150115777978264850502567,227301668694507496554763176,301058098532389076026004394,11285532917590704403114189287047228752921433010,2069121502376488532259658396724028643087283,253902021276796855387788212,1851340786573205404646491160347910930568118,25962742186043669650287302724785079,2228553227175755047148752343993,2505885651211994240328923124671,2047288275071379202564536148503400390857668,2828601454055199685,276872497293144161027920843,213350911158652800849216742856032130004,92083491798,631625224633317973171051116414000811086808,4630248007016649689,3377240671420984715371491234779,4485992089236018140,2466271568036058467073384289246,301058098586432271553434592,165507141783267514213567019254441710565,30992789678532008598214867998970855,29517763210385475900392,301050276302176912354677738,80427705743796209186721612236208444395,3179184782133857213492353766380,4120019211105230444888230466541,4630230441943569390,83563917214549372840470090788968896525115799857244948486427642,3763492480381300654496773182459,152379832999790798111974988447354466287096301294591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 85631149664286696779804711014208697824608167543886127518276581908831831514841096984332739183674993394080603562419190032079688575690034732852111877411366273420408966459877286987374579205740275302599954221596075197369275740856472135010816643225965490502802028972758459831466259049182777639819503758556570401974627233943271197936501458536548745879589280776812799396780037579311975787071025087135382196820024864423359605479785189844266854143893636327578504267329373200826167042190188872034527571888577369104779275878560650667044088683947616638011528893519433320973869263049487854796627212768026099299152648240468811762989785667599323499174131644885471988237235778331737891842035135949727010583152244072366035259316788242203918977919741466504297499851586054872554228408583529762991616607457875950246074681016789417381408391667550573201396109233437520842134785575237906882570497169036279510670422505840836349282474157809025029773229228528382797508003397563322399223373068928539250078175006865930895357416371684673183474668812605752806671301437042569848364266816146428781891464620382192098614548700642478097617685143087526658988710444353827823724726029096388699364608074105503148830095106161246990896048939351721825851011027541136101963401219228468267901901276081066734369547408135090018514893621247247064603005937423766252853768317222304884668594087666645682096089718174931277626365095998632847771346327470763754145678555580977540732737779605467305695020133852817033058983103949273588019969006848377238775452637366623696821857043375447428357269180852041237067180044368368333487958425197965863690535397888398399293906787099153305526435521792842246488964236834760958050400445130515002492023098061595819826870619306965403676096876284550052323898318953743177746701958658364145634412714800614443531906816365557292043157418240217513160533618530999905214858767888389344276398266427018833861856742780876820865006112749955514905683813391749661746458009109288093312814797946354811801622530722837035435878908783276472647500599723907337089506654218406264338120080245856219893875816487749852779441712550371099542767978279438257643503633386774580190474553074045453898032931750780553746026923983316849202156209354646745378961961156457702124863803121079186693811096972487042880307030855458704298480917021630398076380225455347938257567245335824019343920298942671381655016897955377994283033729081379198431665780934857865764887400117776205284700955196216955705559408535313976611616316849517432077860074311693553040759475091019975855093218192087993992119613164899961564648589478599781954578485707161659250077047737389040722768922815446711751554739845305162314077274945290909140670942514878727537048734039860235287521253459884999319734211936424563678245702408357925965961370460062100895589652690795824291719566369274533553790644334006197185436088718403864339784980792501718716177812656031591121876920562986771260349742832149182669145536776081274146933386687759328968473125461198914437197026518242281937369495439028455777985778164605650301269116930283341847033302264304250021339171252832577475424535513993647951332172032027094856625684504999443615001148854388986026761013512821982863679308342850246054407873196745209961254189185504491999228535147576099311731528708687958352842592850187837263607833985754833761692583384221489399558691272844575891044162293437465706639672077632919900706625942999745401901880276351789702028385308139410215790619606288684927730788717629253928574295721214923836098220681665592373934265798224095169715325430940448906876739873386381839709167195824503228316218200249249212117696507214394787847191884762045280698086784922859285133601414262359411675933331884308345307003576645671089964670978255465564939708538248)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15745023091536398202709564798879574753651921922,2525669720921750189614031705091,3981527350535787524,94768239621,696962762638974782829834699979537490383879,102823138312,168167706273830821572112055185643934734,696981374102783336587683127520880899265552,295012731600610368238523410,277818063068330149456789276096889230357,4238846938763663436497638003734,5174273838200919420804549104320636114019161111,2069121502376488532259658396730630276256792,189425375231147869802389764286326641694,2900654636356604960,23762162853617411593250,5709649634590590935470316698503629279748199461,308313424697861878548534310,2535607095586705494855033197608,4594091676042859561,309521317409670403855225898,2069142770024421090913625362110526580724779,275160580959274943605189786606227821613,277154422952952317414545497196648338478,643586502375149107664714944455693763168367679946495029,27586166850049729907854410634630199,85080734133502650473727616095751115834,226643759113131562415362009980934689857,3169357432705607112966095770691,3369037809536078916,9817835178638213564422841539630152,20528235079903912113953252200715340,309518217924320462598313038,37340479921228655137873,696978715159895089185427939478009283613779,24989127097901136677734559664182356,37783490024808610927702,4053593749522486359,2535607091159018465829089350747,4486128434318414941,30830500685096632955806388292818014,10884026937243248534600095947478644943449494633,10884026937243248534613395312752691284942165099,30992789678531565876357098164425836,2387020436816935488611519829102,291385068013400438760281199,199393368086580535796344335724540630130,16770857370669050256147540917158155107238024308,10304702164991478401066422056653943,11374420037250576941037591464713836182847362176,8519565311665265495043615846745258745616405635,2535573241531163122596215526532,2535609509748473419240485950597,3367337155829698741366789117062,2535609509748473419229479867528,37635573774458804376714,3437809561731836837351891351119843889290369177073027599529904867775659,162184477164676966329528653120705008819,3437809560928662090289953378805291076148335257228572731063110153671919,281708053610262798514525427,1393966072005891313583303992896390014178550,251480184870609704674923767,37635663831053085709560,20771713134087215055784415351215355,27747505066844585657975377033467132,27748544965491805048157392490763517,302259497341747723753035006,51227354412164778196979895966896824076275057123386992886420857,37340551996411657491837,169496609632190817485284704506316723597,1393966072005891313579614427823081800897947,51428270743479997838819843187676236007865879743506146632537513,35274444571820121527722,631622563905409290578813469398817653265837,51227354412164047446161230515437722233858698981877164920149484,28162535918187871241135444373030687625297471628500333602685131508100503039]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 263321868976271861347580450021402470053542955274083248712607200340449215365484693623752602485737284501018637764702897027670271421376799891686796902925424824888153912727864934948898356910655677218646913746170557622808198222752326503434926058077370541284698326971388412965985245527951094096282923334619418916776332065385574632730088823358953561195021815156151109372228351816102727636426355063403581425446728999009076878895291385773830907881019760397077920321198241990853153594573175901276227934433137507259657267687752972324916780700332048040526816706828060445638685295740099086158690131590764322085529835637232340099997122719554055535406634277452543984948831303273338105371341248261048536439684637979799673947423707486642112108911022478010632354361341261473866829822465928801651522047785462342086847797555511512610216936920930448859533569040267505612643291888154639632109832835960650898467355755129908367575362669288738391952780376590779940567260134095481977040825020230908414616291917741411583157012296288335357734097842525338270919817308147374454549461072126957016837867713816573121722786668444220868798648670692448709614372612803984028969934327519523888957444404715912632584473336635128707037865972928489442585819655829053035288158341156944422278980042883737007020507085684172339414180631588969179325490536467167925806568246958008226741083986674495632461445454579043853127736222233772576544172754466362614234837903004520401345487049372810203769888000762743411726219748914539050468036104834254801760229530099130197048219130773573689531845343554789896450817898245079527504179730893630911808945481166800518846712116368596912419089270285558739671663582009003550479380943805188256838409930962513178500207687852321574974647444956243661457493779111855226489271473675277843003152545226871114697910956418746110622824465393219337821637817469514882690933557529567256250198918452487460120399174853324533037651080231495499233155514722550282605621440843921391104719529678774123397817558147545915862957500472217452536222437743214786191874757360907549501799050099262387190832137114125604742994634916042736157868752995964671494024795013924109834156406362394292748352395270618923366321356028817932428873940128182018389434126808385471284544145007407114902870390208018256523722094065389267148123428626121977827820726596945194084807714732122804596730432947590421705547605390032350502880851207978639460888251815219368415372523880705829025118883895190138544499360514395038307914832066051170680409406938781090567157873865061254534660054679974546909183855580030115279225374911001910710306208063889728501931169381097996828022505219934179476476395268704689943500266224012947984262274361915056801763673252777774847064824010925617921028279992811863205723433350906039013686539365664822027948285562069026218008759224241266346038950010873049067639984673973824989881031813120939210542553617354088357068431647688398520987733960525770607618336239735439884831286074010760487942310749454545635013973576521383492090140794737969806104464364)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3367345621852282965716307154437,170161873984538946456008863840242537991,30505942510102213317329964324623890,6253339161641029494341273080090583719023333356946502325873,3477198972749944434,696982703330798934589699265315005591983734,15165884363526664913933218418854405305583408766,114096772805,5174360963117194696409208404110017364249679559,2436534410725430145578361460424,28558890615315806407443396011267813,50825227534338657466871473540231092983383431598451683702216445,50825227534324406443261294927879972281049914934811624989136652,34075715938278207020596177480423182,25070326074256865352363597909432100,416360263961305275123964364930749594866414474602302580026918967086,83569115822570895631692962755480368595217316228641057275516740,1851340786573205404646491160354512563738441,4269801720039970635,28558900526089675608296515823441740,2535602258996902140193845057359,4558164054496515920,20771653705711036570010122649638740,23041728506159402222755218484402005,124239058510516860380880824730073782410013447952232,302259497341730127272023913,850147472785503137542518769440851415170800779661023085,1875130786903619841716957401295599910609913593872699323413815197719792401638889471]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 118583575450409182676843985772493117773921402178424193366436600356379722981287005150399897237835650803038363809057660758391914203400801461410157182872560197760184635480749689120681145890248848606343641904547867957563441415138342219860468951618200194506968415842014833285897671222337352253574068754855285961047723523493996183977157201276283578169789106854846607103463924282747195613982377453323017147164138620476563993776636125965365763063337223824376083963957794059875953607897880031817904739713711828047716938479244819323930464086214345680227372585486910108911512685791923405219900820390063141061176724591288550391231803924163117214996022871616009970039502886824291062559615131569971184025719876897974829170166608628785051358471936256476350176151853577158235433622436083575152952687981709990748699767615067570049111822980470071996901502477793223925193844045574829093486992654532850213067150848139057313106250138806416909026109371837508993906395424409405334003169980109948500953836772959420200131715917896738424110650530068248050850490384092461269474178375727209062168119119182718591036346111186773077800632705209917396729477688767150407647476043665314432581822067335089615351059425741534432923173931879851303563691435714564269918877946654821021075034240839152768091012012869797029943699332918963123106722907163373808146953515719577721677392680074830197756069962014039751752157637699374362002014284466975488746591982125078034514158938790942995355868866180431523467415880528575858633006162520420868129854799239983023874361530530980820798402041212046230280261806681931106123590171544872138430444780518323329959697042608832988613396533701680330001538971761628969290852873019031226163823500731117842209443787339022941645283397622885420846557630829584197159544834096916581773089559591657050385799646386304894030271059743394092104269197569681724381789583376905623068119615932785167748947250632243209057451035882665973728847500799125184359132785977217091676774272071964004838933925056444980384665637446364008874667345788142412849806498265485653787756498941819724426195237997052550716279038615575874376279840018612783906006467691622659440103456733820140474251642650467692928147454517461895194652527088353198101769531129907871460661144860948067214338089366643860133623817917702089961582035458449231719423300412739897009720993033763918372251109644440182044781066491572052282774534114928325150500843890360593000439971935786264532948641806230110476929941586315493598485720949594751385998412581284016878540839204682796048400795750238250270809698445500100953505508377977530525510336237742765465704631940642843289099410365354007924918854393994499826800765140778607605431118771922226238238110084338929502269883441914081147040541100579371351921224706045283572145268546827904950717941802129496661529587781079574889555227326689183405783510486513273504229036011892668258444686468608649035564081708114662721255641388)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [50825227534324406220150393779391631051181490495060609986074736,20771653708129330787032541903132787,302259497341730101501991034,37659379352686461693562124018261484955255136977994015668384643718020995208,3410823282572517779086989105881762406823430384668066346465530875615393,42387651298886783945400084295674830009436861929640,11419337388782780924555013006094598384135018672,2436534410725430138979679410353,3410823282371037447497227717538920787279437194878756376750134399736118,22717170354137377332263135310551357,186110175648617515027247293419416590657,30505942512520507894598569910081864,1897341153707236865446816319980554603721779836603788122828005241348038368418208120,275159607076763946997197699888351680890,309521760131528181208062331,22717170371062338806881139238246780,27666325922917665504982516741216641,301058983327531287866415491,27747594227541633876106269963360645,36750364263684964391313,1393964741804221002479084519859043618003352,5709649635920062161694806778472223415649048987,115706861980,3050424506805154581182138685853,3387157494051966750919270111646,3152895787706751392,112546777481662147083346864021991273999884108831140,70000468010999192146854243734015462195794688594559699009387229494980925015649591518326385215927884240,6204251409462985537779738508935343993124159796177594358271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 573481716167692262464170103207662368563847256166240922465147127679829864582490541594253597081208005964601212687129290587829640126274134478246451224735877187712113670879696800834165317981269365366342522611693667011709370425428523204686037131825008856842148938500472802377609387022370842972196976721090318010622922525650842246966152049660371392769823443433194931732787614522824570250932341782074274439680430350165822675826653548064555216462209176775911509980111277153353236722929447853071088357700593915796208807074221966961970718355210974086572541115497666760740632149347984246196064805656022881268402904327083946711819608345459180264567351196151697799857323088258238810677055381204815072995839902115191178336882868021363607164500531781614116405648652199179570152265491884060678474846423779770668935938371313532401900689212061795229731535586815798524278612695840823499721400444806196759004099785123116697686067893956500157256122531103555377110077483686203093472084998101586922902888188743991542997717394011988517152296781645124467683970558189554135543880369279852225022109594422790364129997240987649277456145956630769005249809405122272271186460050984412526008285531968304986050033246020114416860360009258124490331780901134977109266103632276258621937829140018468198141660619570290926654953631259553639202588553706327198829519261913943012849799022872679520422552964507484857709364992739481366409406395913450572780597521676293654667085096457461806485035759662363660609069428427432835489700522026518283323259613057952423749830389149449108526463403734836703789351312346421643408914446745659517949938579027502442604748365523398290311337277883294906557850591102709761582684027742264301218992782012353639202549389661744332900492639182430372517096240654837483413573727474002486050069106638608158238159565935824288529598098582879059111053196613251695406860942337818059851304460980655490548148501607834370998610690873407236028133464422382589092220457436811629720582964295175219017672123215293004045773124865962112198416567612957867635766059917791938365941094914503372264970023108535452816769731890044489559149607220844321963432114869534760134769182989220467585922350285466571413107443808912423397270651542586001371116857920297576105263273586865766600151171532929667129560880596765014406821022720250537220903874444872200382691690422000951864971417666748229957157248513728612673015343294347198313655157989178533507434841657114108749082828583964055911863623764752357417465169818594825335767827261754403859477421842436061486834487087053345659940898730056212494913855108212681419574111332452984643623535455649006311560841283078471880186977032378014529492485114471554939953775804077940350072242249791923170642505471885047504800521621070149116706068925093419213089136483817597277541721905300728225284652078533684199130641870866047418529557716950781586400688183924244477)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [691534197289041227899465054364624648542861,302259497341747719458069134,6204251407998584743667378727503870843926595411013943302942,3603101826064489248,512428528081699,5040556489931438519799631004124939291076369213,17526121502389274152722544131087166,5709682301696516845443603174216382146270600013,163513948826715592325604758328233827154,28162535937937140540760133886061621099216365500268281791477251678281538398,2535609513438380744113234320224,35274372424054317783905,35274372443847674567522,416362674760777310421704367291289872940280904407790385273707797473,691534197288773802626062529976902833773541,5709606073129982836107936554338610412018768873,27941464335771583777163457910055163641444218806580419843612933788625673215]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 88165166859559570435120811712797184257890243252725079962329908589229172362190622154975717842207268811970348273924601790613929096172723480048822692946662664179651683675948229703685023433538014009573793556581439862094422621120213309966759711232768948615543834112027945713479208582648684807229177149370904381762922610635726271332410996052963905040957820413286909504218329046583498695707498086564473666414894971146996719424565128215266530901281109373818350382275008589972176028071598062637993960454874698705874539018323551124893780246898293776529014420030714642771610867999317512067065630786151804257455215491175947933599520726583831719353712983105401350327199770303560819291958447388372757630034567910679295887958593553328093612099539141482503843407261455984451665546029310791019994180004837258029455975240445129160817417044304582671061104400912237496956488171789348889847077196275541163804049289665210165356251939977057844159806404654262770995547971060525169994017154421184231082315709200020819513925877632811096319800294558254571746833543802884538595589308429488221494140973427128610472483446489178965830599050345226876182614184689686484521907405865889680789399831997914896337003558665589767396499157287845673715680068098167338236921685878861421287249429661874311231193523845639477423132440945088275446600815157748762347158725974701099306337386881051859805813127519219845952610159038703393309437701963367249458190304253135116817674220319108999823392544754757790333916706779183574997930482380205224595126814691738431459432367228919419161512013514836944582276190366775846521121618757605618019291575341965740642196350950229141756428659972334521433258977816715311965952571803556698955428092514359791856955127815590782511226429726180492963114549158982294720788842353627801106667782263884584021674979237249525742649684697093896361993135295373736089632995612825611663984379172366071618646160453259514404805754158122916454928995483653756297479266346936022857390175810355891691020199570567486468251507113642880714080457233303570033948696191039090812226285712850346842518002786568842895148074620349100176369200306781628230426680638619666626913347334447547563374082498341195296287084216520927146099354246645205284464792964775113318780154390469398001280896392920087005343610888196074774865042419652366887775565056342399335037089909967808195148803809472204631711435672907185388312798848006171135304772468284877042139620246185505095289796385970529618886173711694696157280858426490993539174963790361559116423094790511434434287489978678196248337817175814916811808216344655241280812053282242297854706735244476586863468354687203379078193613427175765013072745438247645526506485761660316609867738111356739664113488742955208425400640520192038201045267790246438073509845810790199284660433169637941494687622977)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [115707780101,82218789905788782762706350968488053650607573998602,50825227534311251634935085326365760949991503991571242927365234,11285489356786677784007641040092790576164510840,151276838801137227755618041673912165045427537321087,28558900526089675608296530587425920,44215688136765848354544851253781921725171383278724,30992789678531565876357098969734277,696973397598874832533676277728827463965831,696978715159895100070040429053114183589000,4594223630059445386,4269832506096917643,4288379048182891878979671694476,3451289536271081566087060105209072125546715675082456302978625906023565,28558890615315806407566541582212239,27747218134252147842193,3387150244924393752633693904019,265991427100954327112653973,308311653612226236653706390,3723877190198438995841274092695,261155133526670056931204248,2139353838155034741221621406874,2535609513438380717723344641180,29856974738307892383735692444310685,3477168185889266846,296222099457449857416764579,3773381483992360453131809201316,696981374102783347463882910898697907346599,2179007819424666690570567654568,658863766020897815031130392120733727235252,4110191854149645906175587261621,3050424501049698372586425654454,3050428136091370625695794994359,85080409565396324099464226353736981689,696978715159895089184099233395771970297018,2525689064472805861821340196028,696981374021653717518251031100181190548680,2535609509748563508813944888521,1039987993719953361225076880866102844857546,11374605215990840502853075196988386215732059340,696978715159776246944607985985818578263246,2525703573353618755830309887183,2535609513880561791650951240915,2535609513438380735317409570019,28162535937938546709628544056644097621984699555490814717934775570128280953,6253339165294962369305176718471130856747024397060794883501,28162535929707207347087684128547952614294427031776357406057338300650855910,3451289535065706390377161158540606733977283530471642735354062054235635,419654487589710020944448390276372217281438759159075757457620475391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2809845043594076582457636228867288973572826627259285302435315831190694053637734187508512602238826246094816983459177320003820316810916220526384354208708275317684622636721391928920436753268739203527812039344762480544094938158768275661251065130602698564067190868804118934016369957620260328381061128707916399521075334965013501078323514260452953142556273298893467217876210015359902999316359014967378316078870378974084538640042867428552498033462182273713320627650211379790130120124049710099069636308294654173894506547196602505076421313284179540781921627802685579561851418606951113415157889422617946002039666163033825696927827657126895090431118881490479093417279809145491693910733017116978550996379060962160086032354908358304520033081806771579182355305175729857504634695777358467023089578477420843805937922767497547072124721762086566030505791634832306218945695696052883662204625004627277443334415630134956403616955150370417170307461263555982349138577430161059608072916682046599187961741007284435764763673491071966740573412510269189729808537167043113903554029799431902042192639460801230245852064273367192133117431903047251669391663587254889893349113554245848681271618713092763756118195518049774334506388944580982776719358874067025827205204221705447242963877726503745088535029797579567364836578787208488551306166314554626290912220108786846118228797000343417964259240155704590146101040806397312993404495124926928197905190748138607435372973194733068129061935117074175944506760805124213062156457916391611487130913238811749304641147495884113504712928780956032928935346724207801560595746350343884063167125306670840538707868271309443115306632007201600272905849200860209203117722223044624822360151433541385647002362355962512142426979104683479772281168026295344961460999134150176045176695905071029542402080439926292512616740073619098295925404314783314324544217801534927404454120167114444931779133851110225537769253062995414017226686434853636033180465460980112249890690934975515373888158541252828206178713099782594402181498846584645066697001103371064104817766838214758009867679502694893092307869689935145599235964865939823233767603987836715244821085930515976876741458786241699679788242467580486062227110656091567202724894304932120323062614646524480414606543398955412245910339788793943234795257152630966325023814139340184400341522469673876470268331480197846512457161830793413080689690863334677950092380295050969526191320156860298822143388685234643772067621906639072191760707883209304368537872759499327087749660396653320080018431876380540483111460603487780393995856399825003249134708176105643954770914898504354452366640153245297569745546639869613292145740031943419150239075736330912617349357357079588038548219418679103904261969162798891606438714988696354505079112024275708330646809694878853931083712084300268436498497242627065632927170265723894732377280570513849073437183118723697072223815136307833429033636190839062314467082504)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20690563683795981453724519863492181,658863764641565207753741629260497890713180,82218076064157726863472108824597029732729647406691,308313424697795897379823217,295012731618618159744032370,24340010744287881665600222415855255,51227354376243620895768447948251796190163477778023095005192097,3377255186353266526451082469283,278086736225526344729141156,2535609513881156660471224082344,51227354376243624151807920016946661245004261303814654240858027,35274444560822589333421,6253339157255989560509648282890065299234940814102459195346,28272990841074948186891397234208152070624967980970185729959282422101614557,573444381059212727131340229855318375741715409902863218509484559343045855725706830359165166245291009613823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 137760839308462803340459566538303009393308119520958529886729361965245775045631479894608434273898091138888566304379232843500495478443591130013656651950407339101824368301156916791380829690307737054883340715761003527665806686812700681296702064702566370454669492688470463079205834562283082885358203406767603496995292252964396505645852207974705126049729066328663851261197471406161205026781522447436656670090193884779143265371480449152069522244427703136565469816435437538223743544784525892255862643778856017445434811764648788094288675972409095016267672412162222213390831634591076541133979993558792104803030978910070483155665275468608407001365132444221257209612628950707851804761331761569360689204506920217168079597536230300039340755671638829234450625971343897382974268807827059133825833094217125903066077783142615965775784610878375363272840499974135829132913073402534507485681391773422691859205387651909358437107848247235900067657442147201118122618667766057393004711307127124277648983151403535434254105111968969742643396597392898372347924001775774627227254735702921354430356352600674680105285532873495537008608051401957588797119467153815622684214445347550152976645757689231327756883943839182525758327350622509398263378112105675347534229375075684562739913030366815230369685016968482016700937570500866291217591559917678268512790297052734950980510131823981963263461911794849017478615308042335101789673358932689232877885147938651143401442085650995690929149366551878053268045409291643201269283604082557256911261788117069816934388167523018278131500493258673369216024806042680404437998598669738512511768219047798731941611074036113093458051128223062401845777542385480274812997053812665405471074627900934405903055094205272218610368544753584642851366467686739213672576411943048019219861224002271561284590590830495607160486021163123412561062730955902867052995245233681118914315797925946994418032510341325090259141807260545342325604499630932260026964726578943693093529102882543458828623398998355772804898159348989202449100745053123012407684507188027152572414437981153796559335045908687715958549692828191431097123874467942199634409285415240476290326532169343410457206589231765635943263796705965465429764919416916864483957222867268785212031994752558194638929563229368930313124920566099665088081762626763125543438185874819911694773451493013546735039298050383744767639722743633161301177581512761353919779789028605936408493331820261053545458511137143374916890187512375107635590274478494803574415636576524756587337383753149598349550244670192514567957486810185234704226264754839632195834652019256689674069113235158931159821015200502336815216551143128160110556061071768622509127458696838949309974868054066729089988064755968681556694452549588581471895396519668740074456053243756529048656400601421831655380468137971651304462307486205576759313141207469)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [302259497341747693687250983,631625224633337783838457141342288332070953,3723878398533872664346716020858,27610274890678597869023881858986129705432307082266115184637226603051098238,309520579431803472500269184,37635916076618324091165,37635916048028336595232,143573987109859426783292477270082625827,6253339157256301378877984368683080587848515595585406476583,3260969004756771112,37635663806857926156586,37635807867068273140011,6277865081356184566142751337950961747344009166211897368885,1393966071762452872272037522319671197081918,20771713134083672740419935598289216,1393966071762383533127007692584784856621380,2228553225847157128276899799365,370281917236675045944190789607358473382248863412911665037691494743,152007589652457156501589690885371029907707624464751,3763492480381300654496773185904,1388501613280131897320932553352704697344375,3405119383647625592,41525516543454031741221571468863558953422530574655747078279141074633892229,25962752021863695313028309848727942,2535592584787088904004961870215,93180765929396965399372434329674339281044310204810,1897368294466245769676115289157846553238125326832712074840889849303816896955130260,83086567571724999937675814845981270422,20771713135295107641551540827726234,1128513115656149547521669260328633063972963357056573859,275160580959274943604685319674408870309,6277865072216803399602478967778362282889814959564687810994,169494825839859850747184156176257065400,28272990831202523395631034033880916507743101491967139973719294119353360829,231612340889211071657205602231156614278945470215847292585069020961864552129020,275160580959274943605189786606227825151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 132338462562400164993559975826040620965663239279332924612439607955717895985564476335169563023710676144803320502160239338432737733194955587043708419577521651551736825787169745554287775713177118751146030803113343111810169288388754207396873220471074594731537959338993372681021675247884219554316213123326211714677729474622304430343349601985030147696329405172301949191508107280882889662168530091095131762333782130401617902916197580363098351599502915862345637152102420126962305924207230510957287931258507375708002309313205984242843599268431853644017590230030993101688324655150258109373511397102555304898578316314832312764865728299501068888384873589104581245265211442240426632255904658264202753809037952598307356338722648206754570904329699337170631114324537466411335329443437597877333666083443949676254990547881586380932080583832476105527263515340446537954320468333152007748865688351760857733741971202537321750880368153817915417214255920403105795930949973519034994668830717667108891906803605378499179960578974290669034018208639272084914795319256125485945829464532685609555049522359390853681711168576807163497200298482939096510179559660482183083225554465551542824912916916270472957922991738044899686325676220735609430533822079523234240435782087206351743550705093044251001628807416844612349981128399319252351437409396298819273372021616277851699455396581514496656429331577304861445429284605032678318684985216878417407424870865569171074280813142773761729090403339887104496415250616083689841574718456387188405089127628288898051490537534331391353364771652290421121991611487605794298243687088164661093996573854960737819628003422139187077473512636901188634746070565844383714319781387126331739991796003761421189763966203964257833480358932681020804076961379469093066271270929906359868702810450429899154010334661636520153861733968268806510737073417955512571275392849307288389412586599667544473384607900244139951902338522979947276511791939643229826941969319333086693158606632478284320927477747584087144186363514987226913357613598597383375292691942599769994254062726430036967871521862678866024253192100068030097651940891596995154320137199279053105109100493305836447483278979234874005024806538498995522561756155659648058905363574200083929668866744588210798800617431104930985463637151230555502531153507441580918955775162454988523797939076904250510172895835329080882952386446826411486505583501940222748193199104930860135795326890368547113516070787763768982799302719647376437253957343061757000352674393690331511988743755597227743456785167778823284240135054487568739766695700009121274987072719353367089228820943848415894470198444110220212818428607648476364546010111134893903111265283028736494209249541344797686251008001249665134786808145630618012629013212868082648804870746057537297387490847184472069911947196884727741980095381871385915945275481647718554872608824144692516001138347773)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3451292826074526781696164640894602459967952050772891789783292558549524,308313129117545159704912405,20771713129248412454085742837113371,2525686645587860659281306329633,2525686645587860679074663113250,3693384937730351665,1393966071437825365387176421834016080831125,3773395991840173693419877048982,27585225991437814779633172836819609,27585225991437814761618774327337626,170161873994446093104884662605880500895,26611551472499923318391359467463423,11374605215989866659952534544913617235686859524,3451292826074526796670710773798956936372877111355419971551761489568528,35569538438201992586001,37635880019229707379475,560818309374740,5709671415985387214280922161650049456648626965,3333000207026234135,127330230831245430696281136043115109653171702385675874244484612131932330792719639781155639,295011697790203145453445947,3451292826074526781699453376390520168023880606217995788951302502458333,28272990799936126671631539034285387262339832000681226058100723028276650977,4594197233455866850,15543241090883459139056197365450511198777142285545878217757796345230818413272227161087]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 56142221348202178895711602257604155264289292742299899881429964595453725344224990321426435046332829003341146317870700334418937976889925689810565647442772855878750117901116115301077370935599768930306006661378467850640923216027850661920140053927302536500452463625868478791031575914034642495323162208761638360982997880055847415573664024672141004956727840803496132934628344995339041678479611754695771689904350423130130443661808548237198352644199577102610759951368394297296350868980158998959068466713905184961410779642688329994801603466720789672164712340940168920999986912897545955080719387926274248114103241953728709914876342388915717576376351626588624706781789277608228926763681291170708614607802152159314128116338692895374761646432768384708516702517996589756540896558774807248162551340057091341467067601210631756163447250390697527713945692180631719436177870157050715824612459992597950427231549812067040373362682787915146646642392085673049172611769447237530814687931292385161789147329949365064831351309848171743938064549351847363656342010505680959119965906723742082354639459861410623605778351525990423359115168659009744792511649997363207562106567488259409243811062540071742369712150796875443014506003541156338275312636039399674168620296171262198174645996469317679310440418548082236255880342595765673642181747504473942492415140006430458046402685767384604246203208954592440968018311476679007639532302804520008630465552436747584054841620714337229944620461576083585783088564787669914634669669495547005746676449372658621624591959875853495650479074943335799036170389095243716389576554637872181033261095138194460892635245884789549134542166780741330907826061475272938908724089742485874154864907743010761234226267872977562717929826574814932819535754043813480421856386882122133290118128180043640553728153279577746866789748851426870101757893793812049941520396517780184941145379598261840797067273386100597206552439825917074841032991500600249194457403941144616024374995119430166879497743008660043246602301387889578323321767242005679852598291324492807087430696121391099228554082460490801714459383475882283942526905483793844157283323090680222339151732938369231392683523361017523438894768457242723216185574407229667778587788673564276504682838771211316704806760692127923559838200074876014253848399398885909240847633180166339808720734765711780877275918505530908655553389546569101746830946777292469317228226396559128021681847963019828451337376785238566011220139998320064573323969417042623463291065074757440029827293867611159003800227253337336690560457639242232965319847952390084924359171447717762647678439546450942012766055492310414456318915672747637090803580499105982684131925423785235775032245436735951297080721775356401960018112625363798057228054569778209987466953799712859793659919915139824209050328218586664776032648519675414804260842207048788614654767796716)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20771713134087657903736380098126853,218001829662727834747721229707197785126,667516031248460165039283364100076107028929202350597166,5709671412660369955034311818230809626464101429,421300393807925632531269727522287887766030077732037716246081938511,2535609512847940792173610345554,250569863037253999955964889059222496339,309520136169443359844508757,170161873717110042143558576968635262042,170161873717110042143486514976281896036,3405132584229151845,3333061792829809766,11240882415890219821677029809809432997272757355,37635699906023689299053,421300393342020040940359790998976878262276677283626343064907916722,309522645683396053099849140,231612340902691044990486515346020137016727267428092194623679209707100168627652,22717160465124172884609681695843783,28883300214535773545686455465158103,166173703189609294426126588039360652760,1043089252487487577573558754219485055403900168001405164129694920752590191998080964106522306043,3367337157157936372267916502524,1742395273742815946308355695752813931931135]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 146915292021453222717227852304698431915765166925145526019391356278827145822632063159805862753981229924484769771060705648625837870022277775698242873726575385577285234298260510711182886879188045381150411100443601928929618570970971609333027027443544714118035262241377884382354225971139508382134871113889404116621716400427445454873471724895719194257953707565199246620558262088239897670653367029860946114438775547190963339372275057277791615606326854967974802258654438478918636725745136239958639071357260200756451118154200217559648037633334009898802481257555678700968380470426076716242622499166110784816036248480348716826171183403849607057809717471911331105158556977634874051420664400350119051683880354424515796860729115115850695257729860044112235560747069833552039713650356693208347374065163724040550452975696966109747943642120425948899980129583581897635540387166742067039907427601980904959695952122603223498525040672905156008270160629001702007345046542420316626632088689217848220070885662648511086085795875848563363401945342492799820817007336453974270350224625948694837485336341453912764974344723354393461933738914676372797894541440925095209809883834487478816276002304166740350331491438932804333626038228569563181537502902080072950046998007860013595130433024056091224218821398460170254418783301512559573671643638363583677233074645816671358266980107729375298118038602183686662981591888052134960051170104541778009751750124582229038601868152192311143669279089065309624941045227342870146151303798117523765240111229061167047341190881751763150000176112431059247788815127496877237508253292658398053209176888563807146724346767615744852784320670436238066857631136960861975596887402435461630168544913199967590783382283192974000293107853109662148651978494567974595120078071439235073700411823584679018655353144798844038278375059818148749549819751189962778319768638246015504490013103194004064292967650388143171913505328468809028135629619846108667142605900939513545616256932503424546372998285412388839256938316873440075281339263096661386715743050581177484329876228944689626987105766129167315649087758341707042820847788210370168408027125993309866732827002126258155804666581068352799632395622685511668324355961272282776598251895211829708504879049425267105594350270813479567938773878414104618358736221326632799654114052870290935448621784814957258380033630919727460597950692332866418714643421292332445481593911258883739707065870274186331325086805130256591185063991295806370652005454027329865728949642674786151961560087352282648417412374781105053986177514220511615610367074154770018466661407197349185718258886648196376613178678599649037073180303676171137590784570789038265030309542085100289233076253622072625282087054842309289074345319141240632752223957305029178309238426254982704898164941521067383868712318431957912365566378729472017150174292807116674166655992093217922279411182478202771197)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3525801946881099906468215399943,25962752079892577412450061631661587,3763488852275532122107911186152,309521760077484973330573085,51428270671633305778498603936777914229427722113579582256424899,2254115479218429884630095753362711805306820,419648862717993006374063868442214993339046795134329210844738070485,294999742732520198994536409,696981374021653712680776631060793294464986,6179695559655398860891518752921938170712938318950887434212,295012141214655439283824613,295012731618552189046368230,26713858069393738999785,696981374021653712680776631060791145670635,51226667791294145788452715403998797018501534792683073850419189,68300874646696843534908932854792689808468100825697881130149887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1246848535626357492663522405167846106636131480840538759650063779901852100872834345781890857943644337838613458822715581303159021963723135317540752216163601784761429058125445785734961463421266994662516245006477392350825548945603418726021008633389001811256927644024684683590309242950874748272733207098615457829654384589732003176489257907664352533281230735248618763364147210716356639728130151916010103586523555194615141924746945506774402898314115749115368071159884722987221052357917429384693526687236270964704504340900216358302497958739759799635942753555185624563637021141080950660259486838504471187725670450134574052534454121205108420350260245938788566991742561600670572266919321148949575273249541655596761798967296565239732849437412461467167077293475588428666843040713217650004046202453156052028450335727446114857132369447201604021143490912062096231941358404478169600795770618880810658885862690555984033012566419429525092846061274322050882343458268745377645250898661592029012386871089959001308248191902969923501998584451317016095085553107025208183701708611922260271407744392982063636481802831281576794225208388975422758056872474418372037726837991269411022514684386870971498200112788256180165889470420908049833444265488474634476805754626207317395673127844830945611615795574549696156501872603355218406553637010405552093855788063887387287771170416810247915869930805265279066764265035846265321224270158303311586318291867189970446120472226766208970535046462830430289295941766987522845938508906414950414153026687326502727639844961616428851268802483036106702030176753409306498264398513335686693956434004278266456298505857784267446428161571845930513109866394577730160870788306771100049603569907950565376244618859627799641964204517036173409703811533718845313163440185938042709265259838714830305350505257263563781401830168615081310492009184346272994061368136763207179848183513288401255560976143538317817373195745444024872835094717402311533661831501458109002081798455354385753274617247784642666340893692517355675033541560944126124155716367328455791374921577157387693249221400255906307178610598933028638182667179340743575263739107645946783459139630627666701607751874737511606952445925348027296634541712146193216129670719722376172161790668512173572537921221092999069596194482072766029164580373638619686599957592774606840445769550622668090772651097725400680436444059337963573898163686390043098595244664221188003618992397128515526228398350255408249887749101145888233528106235098971903146214280856082530749420460785359785914614693259271568875020842647456092329641666057111172248071236362117034537525532724444208015672299704325072972225385252717995446474059779048944331702805253506502272000737370293555152992357227749221134260019505157668854652467224591901256288908521248204313695834727897147355627134107395672377137668)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [733369835175393600530264928378808306549468637737920513,2047282292328552606456527005912323101599758,1694929325205031355774613277988947465726139189949511690763072183207345071647224482501814659102,1072655101268941443005573813787960853538847,308309292032646025866487841,3621195402294601784,327668424517827,2684411477176920261,14273865442630990773737380889439089728961915088,261151591571659518334740689,29856974738309073029393002677151991,419651474213021232288528570865481683077657618930244436488706697547,538787542870349,126831875551988458386843306299973222849948777910813473934570192218836936484558977488234857,419651474041354784542977265339032077861102153005725040306545076618,20690543876752105810274801710049686,36602664210315654474186,299847991454552811915323852,265987294813891301225671117,3437784875346778394973146754382688976001741485892682441983238058125806,20852842751946983498585820564761081,16949551906991134145238471428184342731006224894,18466002580491216518862900270724431313412893183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2619436652662284841304424979881658996826894062634544612553926944745347202395393086167623410369191914995590730465395176405244993096399892600040420608761003990610521792124888868564044838673625017025660435083184477400032742751213410938235888000854590566512109453915953182906953949675718739710479727144362115012718519682415258000332377046609895148193500644021801363674347597500780504567247537960438020089837594581555960822158633000159963876259350825522462326943882840603698704116629172543863358939921519421931831142544417530987365247163516465594480898039208341659845639568972976866889242066888983873018106354574720605223250891895020401243753576441182092613562961913256771448655070196758069337225639227909307124868606349426429646672524872328802299827064782014003971630980478461441251242920037851340216773488402336515129902735731982364220773150446510660356107394669777239629125559117021755038071520059014628405617315010706095670303332202994048517775184811601192935823150464951514362761520119161333987012058313720181933260516881298891738880008737657294523996327237223941585066041526232990779393262141832769864003818129088565407925628773551218049563495264924027720649449107890642872385816129462237648758749302158174589062188659316543960871686984870576063239516251231469875658967083664246145702218381718635944742808854093956888598666610587511398080506836418136676754858892353915319293748727207084672598791435981274007315567140437838756494643154088298930537014828027844310615384247745196556595627688951698115383945420686996686873930419766811975565739811735065291505086257239147233446028257453460502077708741450764905999711615492624668039585821811652596568920843579049958611813021957984162166550285708567016822357182336304160290911514070282005910809465433337163037135667710488971220398495537395394951051244938774936606475295070930430456782025279538630162978605715951430130906171709055546206456892545163627422626202926230378899213425244082446221974204595036740631336917120791341628855007525757358878142588536961668171525551765797278130701153448715588375190908298221502739930616643350165888133344478460677240207013248278656881641899376878259311864050240253470614146494181406604038790899789161266948011443861009888391292261823281643768100774289616789225768685474559596800342210550358273307538131712667609294869150304546605438641057685681736964434702737849891994489750935362851384952597191687051902300628997992156964369548600685598080668296997386200937289449171362268310013453957330610151988597583013095447829264228048477811869128393954818921196442982345755759275883952575585607208667866837366520781486172105100245386418239634039217906467765315130944698536522552615938886982332355072018889088470904691269160387171167784089922378939334848702842528777053737078513554335761523757285245893531992965482053666473854425888983446712297512826793089384724857217079595268)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696981374021653712680776576962610640595513,34831632655246777526856,25962752079892577376412468519676492,332092512807512,433248119990873,37192869922289237240539,37192617700917553015517,272040188702045547884981040,696978715159776243314141106262990519937841,1252388665944710725471565893497861246724918,6253255345616961155816981860710948717226312530211526781841,4594096082679311250,35569466310229545757587,4594096082679311252,35434113941,19797870205722820133627166364707735,464029343230872,3909335605877943195,3909313611885718430,3909388382434503585,3909388385120889764,481642735676325,4017487970317314983,2720464469087759274,543190959205292,3909335605876370351,3549129003306855345,30108635455094245338035,30108635386924524415926,538793987550135,4197618765568027578,2416732202847744535641564785597,4197618765567110080,3332927621004274625,3333035391398325187,3909388382436076485,3909388378676407239,261158675986180504375536584,2436561007091605847881825430473,309521317409705596817255370,538793986894796,4269685152475917263,538792913152977,4269863279803902931,4269929250501569493,4269685155698977752,4197601170159840219,19797929617176841428231210399312862,4197618762345884641,253900693057180352771140578,3404994012745968613,3404994012746492904,551988125051882,309521021829217316309445613,309521021829358071515524078,393660598135791,2792522055609625585,3404848873453005811,3404862071351159798,3404848875600489465,3404994012746755067,26861179837974454250494,26861305978377311333375]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 450905702990160904121942963535788632130015072587145442565942648012752916774113346653905360804482388768951276777639988929351685735714666256090860184542660721164615044606099611678680990057677345053276413621964646004134384663558221683449739817425685082795684156534396349515301814588361870758682510479251463228000617119166842964993056254044028030176084619821052815185116070412825790959781272642526760716274054781996581164399500260817688006800623349572688745638866440413192247109689930123755919182005533333673464047319284255838494546586616155215074572664175390494241180664690226656431354616056613272238466792455441631602228376098231418875724778071058331844696304900994998233734912940951800389609773878818186056603232520797797257361840843984980838906617454302103248331171328268771496444542950385091643765059456675217637811842910570580997838732064850276628123054362038588233959325170588703363903299994499955128393156616001261552154456067623139390676177742344079419140017086847749322725242322123543804787707401696457350693449081257183459668264466213541500971604540336641533543895969695378313193316402847056194709300045115255009202409182290604598981588642416970420910986497699928331318089071806488159155562552519806169245268831314903437484033704991007352315630152680361573547497676776374151058292564632506549879396400629341945845660608362343811283049452070509914693951756116354691123150607278918714229703203287894633958003239104797837753420009879974120616687417611025195061222007028235852141978700578398118513576590018105580346656341215543785795325757175747168914518317235932813198580331045326731368303242531899098369523021247119949065622130229734613622305120341657021405035999242257369716857729166420205639268713989182766136809249657452481623052642352907912587680060965275131729747920750058111905867977875975474337304429279547144836089952620282148548789222061264717372779116518525092420821029931394454995669248252597248219233186773785986911202792102684786239919439330544951941085590763574213348825373540267220376435596741161092901241457417615368543926241623008454286219040839174425204052478731989115099691274936710647479209608404534699016916417645183194050724892605713570317137355147918201401047874619314473223622844932690002971529293201837611630010949880419977996259199508675036232446511313280400721751607396998529411225467324024023825251085758067544397985050739267084723140288267084435651239657463684495531509586721295669560791480604574422688427890250516038413702476696862102985307000258227470945292149447792227478233158348508068986116335954596413341959371987508813145988737200473187963954137346243527583000638358056577297919712707671666140155014835804811014375742796237807971045183841861281972592870090482953525713271004949985210609583994819739580655568006384548391572653142867405258384493047543324600005566904338813410159981790694532308520402228239363002373486577196649129649384106692933886745933389804960409185831161472726872030517658657061136586187810614272917538533108210428291145638988839723480711341478)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [26861179837989486832641,340889142701058,393665700834307,166173459523378544448469696753676823556,297428516934245598341311493,3188794843964255239,14929438182671795784527610983099402,3404994014356581389,4629973125887437840,3404994014357367827,4629964329794415638,4629973128034921496,2900529283439930395,2900529283439537182,4630107279459363871,1584749446703605406305039690787,2900458905031945254,3332927624225500200,3332804475701963817,3404862067592539179,3188689285478362157,3404862069740022832,3333066162691517490,2416674169685748197033971166261,3333066177724296247,3333066162690599993,3332927624226417724,26612115992504192394536138495110206,4629977526081432641,3404862071350635588,3404994014357564487,3404862071351422026,4629977527156747341,4629977527157009487,4629977526083005522,4629977526082481237,4629977527155174488,4629977527156223067,4629977523933949021,4629977523934997599,543192569818208,543192570932321,551988661922915,543220756851812,3441027209423039591,222465965343991384744143976,261155133346521670568651881,261155133526670053709982826,295005647204031185825705067,295005647204097173703240812,27747218096864454388845,295005056800169633320152174,37783111678449780796527,309521317409705588227320944,229723652944902799149247601,20771604159083880686265386021039220,309517479982482315373718645,309521907705524752689802358,309521907705524744099867767,309517775202445088764472440,309517775130387494726544505,37783219778036588031098,309521317301597208548682875,309521907741557939702279292,309521907741557948292213885,309513052187373504032681086,309513052259448690256653439,309513052259448694551620736,309513052259431098070609025,309512757039468324679855234,3404994008987872389,3404994011135356039,3404994011135880329,3405128180814589066,3404835679313472653,3404848875601013903,3405075402644663440,3441165772315765905,265987294922175630145367186,265991427100947726281354387,212794558642941571084332180,265991427100947728428838037,251482546378114711788465302,34831632582670418062487,30108635455098540698777,267204780931709796950387868,267204780931648221076171935,552017923550368,552013628583073,552013628648610,552017923615907,552017921387684,285334240503034159461444773,4269929250501962918,4269929247278509224,4269929250499734698,4269929247280344236,516831403191469,4305958048057797807,4233759698275675312,4269658764196850867,4630221644776746164,4269863279804296374,4269685155697142968,4269863276582677690,4269863279802068156,4269863276580842686,4269911669321379007,4269788524017233088,286545526587043738820193476,4269924866682531013,4269775323435248838,286549955228785302861950153,286549955228758911361658060,4305962459794517197,3188794838594628816,2540322667446676689,3188794843963337939,2179001769039697793960267754710,2468265085219908824,3765255598414245083,3765220414042156253,2900529273775860959,3765255604856696034,2139341748600321390945778543846,3693261764239568104,2900458905031683307,24794892168196845513966,24794892297952102755568,24794892297952102493426,24795396701117885361396,24795396701117885099254,24795396701105000197368,24795396632935279275259,223678138114639618760289534,214005550966207424289484033,223678138114762767283825924,223678138114762767284743431,281713661005989281802792202,280502669871779273676958987,309520136601859309996354828,251482546053851139497536781,251482546378114710714723598,280502669871783671723470095,2540322671742037264,3693261792425684241,3693261768534928659,20810305314711457541399,30107626648766975487257,3981522957050457370,2540126954376932637,30107626648766975094047,135596509685301224903184765609305320739,223678138114762764062600486,26861179736819384495401,280502669871783687829597482,280501489100014571170835755,297427631382417280946875692,297428516934219210062245165,297428516826132819005353262,481642737184047,3981663689977638193,3981663682459217203,3981663689975409973,3945494157615574327,3945494137751350585,4017692479480081723,4017692487533473085,4017692487533145407,302259497161586142177209664,285332469507516692287597889,227304030166014491901701442,281713661005971689616747845,281713661005989285024017736,4143749286164999498,4143764709392559435,4215875087505730892,34386910944130993794384,4143764709393018193,288967807336567047101918547,214005550966207418919857494,214005550966101865803591001,33945342142012089970011,230931693140550127528684894,3711348761387052383,288967807336567059718843744,269622632606906276981484899,269622632606972250363506022,269622632606972247679151465,309520136673969689182350698,309520136673916904034282859,302267762383909433500446060,3134819809297476974,2416686261009979831313793166704,3188924607005863281,23761586234516103376242,32173914188796843175285,194651372802356177241943418,22286062947366245019006,19797870205722967851824703669185920,262354761052225875018034565,262351219097215336421567882,3981632903649832332,4629973128036494735,4630239236962790800,3981454775249939857,538793985322386,262354761052225875019607447,262354761052221473750298012,262354760872077488655478177,538792911580579,4414040056906132900,327661982068134,340888605830567,464033908141480,267204779508510738827095468,3981659301863239085,4630186457182514606,4630186459329998255,3981632903652060593,3981632896133639603,4017696910007610804,4017696894975225269,4630186444297612726,3909584125302156727,3909388385120431546,464035518754235,3981659314748140988,4629946733313404351,4629973121592470977,4629977519638982084,4629964329795464647,4629964325499448778,4629973125888486861,4629973128035970510,3909335602118274512,3909388385118858707,4630177648204590548,3765255604858531287,3765464512067808729,3765460114021297627,4017688098882203100,3765460118317051358,3765460114019462624,4197726519855427042,4197862859297271268,4269924863460912613,4630212847609851366,4197862857149394408,4197862859296878058,4197862853927251436,4197726517707550190,4197726519855033840,4197854075283451377,4197832090420260338,4197832094176783859,4197792495115185652,4197814485347741173,4197862857148476919,4197862859295960569,4197726519854116347,4630212839019916796,4269924875272465917,4305962474826903038,4305953663701495295]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6490717862912805586616170781300455011169993053064895026720827229187743160643191355668682312638836512960128591440814242299531309567069101340553105606963044564226187754764747097748598805151940003571841045022691692908125343212648620392503044836565786192044695072586596013889053360210340875663114643539316390882038024147177173748998870969035104496994781753307959726278260857401499926602563664037429488546744419261527839122374308965567025314918519546584022228741404286704679344574635066140414182095427929715482420720010360691084789459703704279666611091381710005870369324493038985774167221025154436410098508476936644312792860730319414745069459449997160292766841819235138611851351135977057395521708471329836422126243124803171805960832548903891956142242157074135069537173903914737708093316343257596532737356615789214129189457943785655691771023112434587964499898798876733782679550668110075373862562068889447425359563626022155382597384230368506542315906869320875164821037389181755489199345815431664307420835936542558859028709404523028498893757148964168697977978860852061309297001651480686381357840324897010034549392369490294327409763037753693383530880902981634311082099962517533291320234369619309466025187634071389449497877464184864013925343549984249516044058987814754734967264651692597961815404797314319067629608962544709079383823886388875706692003412906276551525968946596721734041849566199318154126520384976243850047986238845135615101184513440391357718995535863610326296609732376616542596480071399566240692403040399892541970693020189219600304615034276956260475529120988138935750070704989237931607096929431293017380853567310444470830398529420960659188724193820754924816346876650890935811464178449688761989477019442921452646341150359632341712888682841431407138764681742285260818269253903733940561748042708760581363812416816255919436680662700561770801349268141753514412005909914299603830814378970337399864453946510837503667135334845534688078134355794040585490390179638276329174596550202225010263148053251035660274328844289079572533525344029529288527516628374021462599621691711699012597906216969578670176729318325114923779768623882958968496881660853422403683927927730178302531340036045770329992191777358136092193066292106161250947672583837655554802787295655220991372619978692485666147368669005957409566999381776779702572406444464245241909983792017055404964503385582396056984329018386867326404687297261879472846287638152812279572404088731685812594663577128864747384755174920172889520335499426790965205152481388763199838340431930164518982548898215005104150692039123554456075764077031316007184645831257169765546815417257548834072998138276893443256156311326014978878424943802669079514096337261505735041922480792235656922558834361370504315840400680809944632990710857960778779095890407149440048731747767857646396196271196738024111455534510832786479199243115207030141076163045824075911903977102911829940550537742040357992610978916593471143930900945590750710235674092148402609733499988557130765759773597035500500865917671343739584024809489959073778916010346154040657969117644129205049128231644372918448255579067725274680836066212655719199148990532953091932240870727167509017688576139946345011120932167392827591695098553201054550151737804887896363155395801024736484731346561304597717730785973507080418941553149704938258829593816409988688673130635285890984950719550670452468883818382113705294015923488510688908334933080114472441622347239427889242232757770312678280154027913511004204124972047656974322011565174526567606708696768365492909250931130969554651400386522003633667437428106642983566317734876364271854193180041682076893031182158380090956063983084689435503119553860882021564013446408964123484153750012429528343969217418470162514528400319373920721469716997459029825217947203784262589982891792658622332057650561760151548010176400)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4450068853925096960,543207871753729,543207871950338,543220755541507,543220756655620,310712384565024142766681609,194651372802360576362458638,194651372802360576362196499,3981536154948087316,310712679712929322119507481,310712679784986916157435422,269622631183768794732408354,3909531332636323363,3909531339078774308,3332995813542211109,3333017807532863014,3441165780369026599,3333035391397408297,3333066177723903531,3333035376365022765,3333035391398719023,3333035376365940273,3405128181887938098,4630116081994837555,3909531336394419764,4630107283754331701,4630190850398170678,265991427100934532141821495,265991426992848141084929592,285334240503047353600978489,285334240394947768404553274,3333017803774766651,2900529273776123452,2900529283439799869,3333052994590617150,2900379739120741953,2900529272702119492,2900458903957941831,3441156977833553480,3044734649991179849,3296967015181069899,3296967002833038925,2468265085220171342,2468130931916418641,3333066177722986067,3909456565845634644,3693384928871067222,393660597939799,3224940212033039960,402469310049881,402469307428442,402469307625051,309520136673969680592416348,287759176700890805498818141,309519841453954130643529310,508035310169695,3765460118314430049,302267467199971058545208930,37783183744840985620067,3188911412866330212,2972668238117613157,3044796222642990694,3044796200899718759,2972668251002777193,3044796222643252842,3044796213784882796,2972595670350179950,4215751927169199727,288967807336567059718385264,3333066159469375090,3333035373143797363,252695900208841591641124470,3044734633616617080,3188920201175379578,3044734620731453052,3188920201173806718,3188920201174724224,3188920188288904834,3188920182920195716,3188920188289822342,3765464516362776200,3765464505623522954,3765464516363562636,3765464512065973902,4197814496086470287,4305900887143362192,3765464516360941202,4269872090124398227,4017688111767105172,4630190855229025941,4017666091201015447,4017688109082422936,4017648513778921113,4017666099254079131,4017666099254406813,4522139652303302302,4450082058265374367,3188858635233537696,144901349133823219849134191889670352548,3188933395314257574,3441156982128520871,3188933382428438185,3188924613448314538,3188933382429355692,3441152570391604910,3441152570391801520,3441152553748606642,3729418120178446004,4161763684406013622,4161781306925723319,35274102256442300444344,3441134978205757114,4305931677227495099,3441126189897166524,3441134978205560510,3441134961562562240,4305949251964776130,4305949273708506819,4305958076243979972,4305958076243521221,4305958061211135686,4305826106662465223,3729365358919298760,4305896488559980233,4305896475406642891,4305949273708048076,215211524550189711525490384,1584734937823747352389596229332,2436561007091750084027724607192,33945288105411482234586,297427630913880183925649116,288960574339203587943444192,1862017788374426322114429464291,309521021829217316309970662,309521021829217317921042153,2535586537648440792181857595116,227302258882196275537260271,261155132968157723046751984,279293744088092273029689074,34388009956585591942900,20284826289905448847676945359843062,222468621639056402794032889,227299897410698060177747709,227304324917506126621847296,253896560878381844193488643,261153657138559822728277767,2416720103701300881718806064906,309521022027578026697699084,295011993460532464421449486,297429992673582371053252369,215210638998255837792579349,222468621639056406016044824,2139341748600753815682359766812,261155132806010540784627488,2139339328978659500904604512036,261148049256180663871876904,280502668286327467560152876,23761730499256014090029,166828499292906827820227497280958902062,261150115507762287208279855,143567333845580147722294597092966444854,24352170440183073255224,2792522055609626426,17931472532025100451799034669969216,2060181287704068120257170517826,155969288980203687767846725,295012731600467404611923783,2416724939404651450613618487113,227305210361248067991777100,33945288105393228623694,2179035627817570763241108287313,2535596211121753634608466636628,1393962747637560196879402538445858148462423,5296681772118746912201600494159380004901591657132820377434,267204928253599367701540701,6057083910877894653136632674686865858945947980350047792992,9946829340583293572720391899734140448993324898,8519570758177059402919017616223116871141961571,28041321078955369508711,287757109908769475543445354,20771623968550035493797628031807340,2535598631334360073257549311854,2535603468218824695829374119791,20771663611648611601989458031816561,261146573588835516111662966,20771623995127216659456479262945148,170161468177813165923924059079623651200,1393954106114065040293544507804626042171268,124239058494181967479366782519505194265149151260551,170161143768267149908631502665356947339,2367204931050850553443844566924,35273904049691459268493,58830838314534769876470470224841945966588660952975,6277478918638514307228670066164857963194022675999672119185,20771544684763355480449786313715609,151276838773832223264169989148585693964525464334235,3451284598551642012118139997191812364535490188383500932788266633670557,20771663609228546569633141534502815,2535603468218752640433017270176,6277850110828690433699075037393116337434977442547296251813,34536322565486465265575,34536232504485276037033,297429992673586770173767596,5811872652083314830375316955307591615684461343391460503483,34977260795473318555581,47610958836598740150695571286173271137710172054021442997170110,10571228424747192403343619699141473499823615936,34977260769088261107650,2178967919116730649118830899142,850147472651687765351810748310002561956681598515032008,4522067079435595721,34684058707055683252173,3441134961562562510,2535552680641041085551484874706,2179035627816958242905461043158,2535552680641041085551486447578,309520136169463166354862043,2139382852079341359376980783070,265991427100947724402307039,2535567196014765604528758206435,1393962748205616195613820747478534190673895,4449939106989617128,298632867258570470497595371,20771623995146403237001125813039086,20771663582629964478425108410544112,309521021757291681923477489,2535603467923100116571523133428,35124870803259837329400,2198842661361722366229431201788,20771604179638571621174652308566015]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1633441838738555570533969852078237899224011787264850107884152898033347886024734475945604368813268742279596584629027998673999609190364835418421536571724322543089410205742678076732498641820421180753457575510729113893796650293016555812860725908136543706395578365372439615972192555524285998707872221197574237043369981518683156335428865204766718690677837693586016893766022800079914360415864571679066746612175005368779659603653677506357571354754143831279098214880796630451622220968828552866415313066034584277588628437243138323952721524343367819079988986455351483536346783738776565543990642764587988232238023629475269857071537379028817885826126829536356276063217298930796579683480661655363193453336509939245164514608984663694509689349336062725932512384390891813778150666410830223881617254453449172091780703801468774468705659283906387837479688780879369838819833613544334985338005322817669071717408293868925270760351124637306422121965643938675836892612774088200683843921554603446207677751529288048381457724089603238524251990260870696900677480811216510675318218744284878036305557730471463058600235464165808949592876115478813119952590075757500981833347987715574549482033454994886211895237072023971344111075233429120241270118701771698913667809011181051261153774747896753751214097594996429059134391745282894141393260349810600045581821573695884195319598981293043516287744304011442807497354011130463621179088600431971357002711307195485356141606452788459235231900641070804786513812174897755585748932512030889880798656050009482338258094784410145205389339439819734381985469132187964461524192803729972908908430436979469795905482476076860933160202719714945339882617438716956826449081780490992785818826530794408168806343633891501794681852475519973115699810369168642374341672999666068757724281878373419324747365931465425959431106097196769804609860095023596724706983794615109088696530980541115316644099458651960477917507331989682188721064547095097955370049884867862499379644082107502034865550432001089791048321752289859057614442107655901116395429606998474198601508713722459405778333435762181030439963331344540343951669377529369069882615004692660097493941491964017027999991943293265336867883431129570708359765879715399823042955885068741222160384501747188602652195730601201888135936095122799474943916779679591766772932330156905856231970224086111886203847266725142942578597339484138133341702313936334765145045414030004888288717198886182886939956967823904644567999895332338413450607616929829164326886986566720726635200390745887061725514315165721461515511959856911303261069840734947710310979784727557891570913050143900808311202018646634121328249297099592304140766741010754691914557704836285939160699452425447703093066858058360079505221291428671647350868464579287490977023550530542933287043703340523446288208216314541773799916401121698307370000130979971961186394348071912683674319762082363559173053457190431544588610032037338536097404517557419858719002144062946831867517340029348358428876522703972278980040742010767031062359383472405509521502263853415358897093594375115000530799211377025513900979740494578161937472177193278629752823846204408928358428026547929581277189983968028820269792810785685348338029213933859940410663149627524615166170172393484696696432752950796855043075494786628863181353745590514035793166186018992594732609801442809178001275689668269503432807524759275607408149300213878945328867474969497507452245479411610343505794555178516300464130657702678181559314835999968473980345111493285105147498535934165711892128475364213253416461683869222269946811533306015810061779178207966846888008617341056974177317660479504250216767480366701023342106406818115265469914874105152540670)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [163513948826649093879038051512513998850,81484425958058340947725492758567557959920558682116,309517479477901026290970633,8519543529604151218609884004422012840639967252,2535523666421370264075031687192,295012729672812405223927839,37044827386399963754530,309517479982480116350464035,11419310151569971976482688010827401681598787622,4269801719767412775,35273453658931121893417,309516888839801699788664876,51427314098056883668928736082946511552461889148616607196098607,24351954225629182439472,14273816436651943170311017570728062706644955185,20365975776477002337445484609941556,16949372224608876453830047511762832968696606773,34683860315545277476920,32617572777710674948155,261155133094205713235587134,5296681769194851585949128029308271751393347567236466454593,3441027209423040579,33945288105411483807813,3441027209423040583,332092513103944,2337443590205144230533671563463,680641837504115213948245969921349211795713,287123064924724094276169424281807761668,13738544073474069125600190647202798552849461541,233958488471912458624851263858265829673,29856974723800044570442618959868202,281706577618392367849550163,2337443590943013993482053628250,3141197484412541467738419155604335146347261014737534954566703907451351,20771524916416913422198791711764952,19148654818123022965204587353256411,210802194778583375497268742042988901257476207868160174398202180886652055564789,1239252553229668365184477884561965627043412671039451642,30507051787795508541084286189220349,2535598631332954802822607352319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 322833136567313712403705328929558698726415202346179191185389268662327740114587400804348721989656009139908698548310942794197547329404859204275780835806951226589357455231679650842490392393163336706800934892619542294101512813735311383661973837360911002886861810878948395527070051099745135692289313093695397858920739095747216697239725913609356135959811320802565119856619438841343373820429109472561736748753133142393262337899410068427408266326377852043314104361519701443337956484533034497163698092818520029145254614754011946847153901148774098548071581699188884828798356014215516960483346286134021749697196412785370685273869457596312693318287386430413903056075393869725242288905512138255201739624646058884467671766845235423146488068925755087903002274267302541438492511234565259401684296433253908807856020495341939705433414143666392824952066074027104230247294816285480156987664639138700441619595055808392925434651484619624779748567172028420298420430564049659635752907075994996506327790387209610209365892125318062577648794227571676769020651852986188622900334938508432256032750767440526450221968626773022547280676771216223633133182243333303722769644843237944186297221792375268966468918668242607947107909051792838190331187411668635457704782208523408650119812445740123232042937303688738569711535948557550675765386002204253524536530737405049067050416432647181565150438287884332120723707351511964824885268800703271858443312419891016729447976284403825767349822632859151116163671624206504149546748387671107766875416334951394356930111972028525067001577653497734944057847072849852350017715408415502623968465506467881626582921957328947086360975738861944197723372682198527148419557859409104931349079404618454015817083659233999769826148451336434987295498104047794752806565695180175445569907549948604806860645984890447094839680209228554958333946772871260011056988491414025526282614734068497523677529753588009038923978757832300399844845611445491642730068680201902134764380644391586289887924984064976884248157109164025240557145326446382342837967147881396983032578170853678376090552454097668253378220778810714217648478233498926801682000609761414638000881435237330678928524595242530741043898323607086926137504822484015505220651742783330655420737979524235294224915317692662056696026599323004978226105100822352451376628116948574098560446857932986636582031314104441559726735679421213723770406993640823265409632204730744227170133260871128051274188995601427713003530626821597415206229867096537883589141296357796927762898451085296137447957303826788346272442220083805006322377849595202562956739603387826077127685570155138056456297887447099692987525231490634717414513575493939083327996908940846641051035493352971258128854715144834227186095069366296765041565988707322275563846961949717879286694992188609109719293355345763531371497631416746489426974958668295320607650504790763847295373619539759236154530650136711578336018664401393275044343007091702668547762320194560392571585737908493977127934)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28558900509164714169729300489089536,16877005108871725987103547402498617,35274372424055123096123,2416744296533735573023362298518,3723878399419406515654096597752,383446958546452815886037494580607317669343385588077997382288651009,2297877871589615669211180839682,295012731618629163450249987,28558900509164714133691718383448836,3367337155829680722554127004421,2060125674460034647933258838792,2069153403604909313644324564816467725267721,5394997947834349436787577310512380539696516310904380994355,36454964027177931060048,5709671415985387184570361218836958254500557649,1897336630689340682989092017117989003013598929150527149196602244548613354272994218,393320387992785857995782609321569610250026389896250755692064682953,766323777662349509022188151624091960906973532580754388,5811836756872529592477178834411748994370811236231311930330,15542981678607079090782162497349955489684974957051173577980607809050126611620760794099,222465965307936169381311476,2179022322548275746206972130294,573439185337375208802753622939849377590791750929317282921812176506347216569755441934674848240604814259199]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1638792458245737364464031558123516651788931674400965066210420019585260516186323160387851584157748645201447608093626419769196193226631204210527785142611408549122299355266742505069274196956268867632398655673771458676199639605902896029361922185839571885049920768145207859995257385073314084750943199826872390890634634152235304505149564146369522085865305402427938094858016032538121533743053396917324184816166630688527788870327183269667997743548141466977872944483997788035545420494721757366824880724418355009505650250551584790561827723272048610794822042525930789353772176881853782904304308827142168353071307024368219351521760141819288307793584634459096791066599280451947526952600532554289724454040843728918598115102630157690544680498593881161654349908627373248902622977084524820049176471904540510339222559586749346812130741519659948278630705022861275773185002612887404633219516378258870040562923099035818776813662090920956724224134419158604394900619542841191638756924580075463661936047679199303135863667150701758114474654800885230331349401900567382085297348748983544501764946037337537653002763293575530418511569157727792070230387772682945071037185965406917020909881947621158508258934704515090801226909661504268294476617138945011357113481993603565861805423268736570122208527206607325250399844252027893602942046670001381599478205224360033247346291797802567558924026596248580730237046869452002861155890647189434220820893502146988159568660258781437531638213827056632520370730517673911125776276296467925331716286558850144423043200728924187790794600342834774386957280006473926624935010471676908621615906367413780562268371718174380413125636551346561535860935574178075981842796586476135142332603753549232831017027732404066404560560574862026780245251450796564395706342717981690818180320655906303963934869523940583249401759633936068323265284339828670141898299945922554646253215307334193391642352444424978890624866812739760937865933279822416513023785523528741650324045168582109234210359915761751573569350917929190602895914308977391991396803221534016283004946633649943346173766622937708302643938444200414908716267310664472298460444721506272914095593117933860591529441969605044137497702689962883348212061463151375469122734347597675634376099598523789969508604434752512880971738465221614637657665528118068535978887461103816870536578937550598465064798024185785173601520150509121539878445293002018365538097682580218210663381952742444304410456516846199322608257479544338795481346689074562943257182470069674960203550432891971950578507826953031006714164544677464819023987444173525015677171337526311733506846644504920104868742943899060125875146270915180635581241589330747452814100061390032471517697703540918350005992745617650540011449458437906113411402264550721781358201991319692200322419219947787699949281058222387016296434077616637742592195877191892289554064578327228576220352783188041036620020792900371306699579847346150)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1897336630689340627041736102846769341561765636140744533840664601224188198379959384,3783433712218764044866278077529,28558900489821163078004112812979290,275159607195621907837771331519640646759,28558900489821163078004112812979304,1203363411144443282389293368076417704146030,227302996751809671010333808,8631781203356565153937626084782490309680453157890682303718,309517479045548845933933800,3723878398829110705291095979241,421287335915909808588854786220149999753107112686852586446720120050,2535530924107241687664913036561,1393921536620208460191361370432333686388058,10304702164991478653268008168600988,5174273838200594882439013017583741136020288925,84416120135610193865603435252910142882,309521022117588448206271909,295012730825764712262677926,20771663611646397596335467165922727,253228318989209752806616308317693293997,229723652836768020453733810,227304325025605711818470835,562767287681946225236836064603650919628157019238315450,30992789678531565876379088396989883,766017045384666309034335917351917626869415870291551459879768313976683182364144232674173531603,2188933102911955516578702472660,85080571874225820227346549785687111131,2436553755900015486608018257395,383169562316939870749730906922897427071880059746366969,340153398596330347182805729866746514037234858571768584437217950490432996226558,170159196399411351395590548708766201343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 28389916724781214933412384761440491381758413515113683621807976305286333134140296299966621420512346229586731300464003513407125916076414859538728830992035736763036592791351708435254866668615216748323179681643861409646880588637583362271545383282139093800868202411040011588624180626854480385319538903662482916448734822662160558555748799684080097760815452507776164319844088359455773123186669377085748769943200376548923052634986078195332539748434528007574798857579102244091907467814167454718406026667255576642087500452534127102210819625787167403193165177317641796723167068752935985298994885048365839361707933150280197044077331824508135408059114798357870857940847667304298104825585010384427301824118997643853741733657690460239734135970127155971261911465415723680080236216425775433704842756275175628289623592353202614207135248857589150838463457347286362444774107406374557827197220292604827438313904329072134088700064765155234922204672499281503288102493856174422902963738705411851490926907032220120733290134765666767025980895277513487736595280653198606991878738437388432602548407862034013404355385654473530276250760889911350918890432698720375362032595465084115026019265107989741013558512660816495404035136339396453614915048569883308331715566208498487827696672589319328032493080360671172875073060180024924265199324875431901570959944051268514699645257574991411118969708120840115551262727940257469378422582759312055162425001442840684223246144368518170235067036143697551736441769538506320550155069697181573159566853868684604963280100531965565424378189872691380134543095867155986819424888894013719746985200919439049236310516610608698574649806524423049118975692620297998886933206221925292122039369858278171061706007713571720191471515679309143346291488475610629367220301348331045022523417074176737844821023814151264041162117310564732338971771560581672073161647608200332104017337784340249130402173601911240117976605936349150485838933784479583023398859244536388774302242216071512772763534685185341312294511441447681252863170923941000436343831410997571311053813398859553897746355793537582434207874558194374702407222288768460450677806974900922801770547098522488698702548781195982205963944913328602579102245830577403754648412315678085930439968588451606471174965554520962260239554136670299163248312032024829217315942007941663515376161901060984581433145177755034816664204785664166205696631761248442341294854411138360093950619512391412562295924554325320652224476303636894356164712495104514767879576158809723020744390999864216636443123960789529598765042264176651206404899155866890693968124326792617181445537118972981866356003464989464874967863708412237802533908352809285327323379927145780989010895322677174042434818945855466136277314981551101125632323724561204666367713335247196518446432204646440161425531196437931434990542160251031298832847830533276765838940014055586303393937156130656104)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11419184925000570179506708031067646754269443587,18743006656268116523824427928139296,122302606976210525231227183333777127105,215211524946524076824606403,20771663611646398244932978344474313,2535586537500866839592181184231,5709649634590590866137211279969311724025722602,93907189875373009594500019697682782234767285335788,347239639306539948613212772840475716538061760829699826,93547078084425386124579238983620977641053162780406,28883300220580992939569960044345079,114633651960,113022580473,297427631382437072156178171,30505962323187913631267886192146172,696978715159895100069745281147934830769917,2476175091301586310109243389694,309521907561303985727092479,288967364398536516628854528,10571250204812923044729704138868933948190635780,2060145019929479540642561931013,19960208737324494362259564620625681,2535598632218290407782499497747,3397062224620361103849827088148,1143478891931747131265361611793079270862201455909025560,4149692291362706362119788443459,20771049441046023515519247469786950,99064264578,3496097430124626995241842915203,261155131941134673973360520,766328523929645190048175532241485325872768583388116951,70273306874098367462587421298643947633621316647107228320840464139522257481189052465807280536663209983]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6985592610849408783068563951664380812574758438036983305900809042219050920069740054164167806322136505407433637290890493500102329773460928501694273078270998887500293637089761905334487554446188286130984924518994793508429342765637668042474909749680887438530455108998977366010329894440734962138010983404038711774832750699012052812005545016185636697658641591572911034885345904386393194732635268432600609399194366931805162980075593025640445845359179135709255936536082502288899024986297189995005635886147781917651689172696293829623579353525857986855551187046802032119572718235190402107429264117637674675102223892101039410251939081118942322130839099927292885714447339355385757525911013093414616515178308205871183221921868647048728202423787272012433997290200904478995714174516115796188784895278654364455146446164568189168905852564145579915683193018377200391389626031414210022234132756582825635358201079910778871993179606643019082359906467432151394260263006593562071793077421896104224610799437942021940434915577410101287602299282939715849479774985081117300201738876025027801514388888587579158673502668497919804380180846195312635613318591039205061337386615285302714400321978482352147933742415491121009902197637363890682281712109855022478415834599043096865407456596139747269780844000590389253385502896074130894090305036714970138045570983899061598234042483527962029310146214953860096134352886071982538617230988650968572352398929676262213286094274519579672912273331131991075384646863122264480550916867814026425604828944729268135712458051899894513624717165333722608993525003541956294454636530367420638986009619675084028854355316968130896511914817587813231243965965431920815410141694304631515754876161602172102697407824551130775952881878552657879671695521725536568728876416378288054536433177080361535310277113254850524909956290766036463622497697575281243672683789259410516650488552891248636473647512634440281118669929750880060322669273041667924590514823288609882093382250011064835702960640884235916105723600030497672193341434620780570017580310518767907444335769992368140414264841805043550116911809927834563358373691006764865925357195061806436241547987014585352260840281361665684679809845065214535043926455323837166729410631235928058111647548111415586914429523459962356666194081600586046303043391565711791797826602911525803446536011535289530566951056531733871988387141481084053925001328999069197184204605886670040058718912461048476244078001216554221620078632485230655697395639779294607663709831362085038810485731545960404532102122388360583447416826703938412095043509043502488194313636342442319355168283655705706486245569428378647923710267260992532891303556921831793225421991503726738749538411351693480151972041196416932103025544373566870626538606636866567465920956186103011541788466750242658222138800077801705047198464441092204439116818922017749110655947214120255570682232066148870266411690480514012333396266357859741467286013)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3496253383621626832231899379723,696982703249649489134168797501668012832783,250273620558495683493509234,2535528504485741876639500744904,309521906696472113339316518,766339125258540128622677788609202236422039522379839788,26122913731888301881646,302263924560206647998691691,3040818392717230034931573065572225137739809251019606047178,265973126093116035815979468,170157735154665437418877463789403126234,19482031767178800019936,227297536119247087384541666,5787265937636072542149222803503905357479101987882533927403,213514636104648177901141341068190944944567574069158855094095738392928169507312,177326184695613537959529635172817301680176550857343742451601092753282990488063]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1129317483388568183905456862569226725804156282477289449950157259987270780803999221498934184971979661950374287684059179885015089394455263734831374409740300933235407764147762944857690548453064212086377915708150652469072314419450989416774893432901526270855942353122911389382849589466892985157760011874840848875417720313121125467491715202890993807993083659123639836161904462985592711082163270942410319882368662749451864085904525713106516060374852460275425392678154795166324976530821879962883547363629021289808762672484583250989557355278567443323708939149684713440605256977765944258709536959619916712942534308695110751040690425772886861213333259932065296011641605348427012199999829791875369877926782347652609590022061419506630029746813843798294751148376593925377519736569595428452984710074263904067240889915443362725026397497878968510427219170875266316615693842521825243451208038398993631907946127548143178612448764804880021803115800358494099966706121017198870660931731660603155631166654131704007892038282585791727338715372830960551233972398381993376370808144342403503786549087422853810027479888262156547916836595941203944191330399569984902183376990821737960418453705464109813216856336986123965363865124586951817486442142341666311818221201702033207803230309113200349366950002235433320405782076737521782836976276694660582096111620236590268741594398854618119376735278537348479060451320607846084061786306599153843707333836558025547821353238332748674285590425378150096147138512023651874151201956804019545347674823184494951441791843697288669250549158060741180095820094758636530561258700514015104746351783377201586223512376771682984382798365484915154776264727556245142759184882089370590793029143945626333819326648496536857878272327795743720731172377880963768675161321849817530690702257012720890223580112013828710663307673592700527937082840259955177209633944093189731291106760870889807075724632588678623257434518856449650649769908383965908659679839271669927419381123600124857453664669603259608451631102784344174352345841017451570635927982915605975233319364216213107125887137537734340968733598623227097805693784996349022694458741750093566807850901432956530393937278333869737816130948284658054616792234812942462101774166007670160325973300869169663321725308527304301451829020600341869386154739122920180784716188440010737971457486049003669148972861888659206643085753604642908695087803921759707096510126673165860708569597731011447659702053849740987745520608903184383981259407322382753024601807280082893853976963523896517233646688189751400014870717814193034409780185530224127852944525174469328180795377801454849398514588437758329115677387618670278933806318432808285190587783438224802434546239243253416003969789863992692263832443858843253492351007283522494517538666445919897212944853277660840043515709892261848893162177567892119858740246453732148674073508330080792033644616412544705896036)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [282921259344760264836659785,253228318989209753544558128860113287754,137390788555235932468236178149551065898082968025729,1624356273226471383263620119171,28558900489821163078034912023919401,23303372669094596786369143188995106216665202392372033918450671,1862006906713001397262152907760,1897334819228996599729710191054682845206474550116800654034418495773009946994293755,20762879695988610356560050490704843968187083250915103994656135503730850815]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2966936259703638054510057804514384063526724355549804949311506791876872645995932109167081243062739748020851868403010136174821549226569346932483168062990497146438137311959021167328436985611748033438317336207722132388107970029824320176062935017648349851864656155444945123626034237718898314177217058958870712587188299012236908965004950119516296939787558363351805123923701937985925131435295820933590701073494881149392303599131626989887477387261819029994701487345576079700665396045017473474545752353720575696307013348967834205552030218306048246770965226293327105784693973857044140079226715560814448750051287291725227879338552248433836145796800236091009762464379820682901403319343473809683146191930746657465721590593981852406252486696717837524320147281273642941505714064297237951643981736268938594456209385513484741563522226856025185702821880695404903723270166015412793929886301118058204702026158487408254203092682447247279525265259726911021992690311573392061492854175228080439970681415488408967001290614495534410138045109218741861198651524448213313433470939255528823071968260113636210134409736180063607739905057602734717208814130547820297273569845573445903100049750835466557418845643483043214834532370511519161620723522891228188729583196135144973932862366564864269196485953779874540263035171192685079412231105209473838423221439713363132086471644136793652237097351461001671272732062982850264012664759229983648978603498249276918317821258450879269072898496402798545715911254006020447284593428215269619556789030313560520359228455941433498408719894385449930268733013790479837232614749704585125288735545959226190847978626079161617933024389465993889096390625200594223607688912706685710330772323719848014643279681351690838622051155171841737753304878610718164901901191542329601289715675853239061178816911367208247977357723351095298469203625362151301424279406832026241642060313781615352325314780104109873177214330432063158575576449408093111288033223585267936924722555258468989119113965311483218793509209551764029396644861768003110420238352278005969063462697481049057663474993612755572780400429749728963956823905725677804159133809240763483983343462518976752414680724028332031462674750225601328592332544563633614172763549977607865634679781419148634205949079587867432975175641952655240155078895158548201671545899650532452983174627628620792030215869918033724993817562859634470818205047862523887561318625894856827395518651611174772390717407440427091966959111954731145195755335516834317886894788331407905980238761473298823861391623867386436375625161979498203483619097356738941259551802618802510646790500033610632065844505288601452674461016618900148157600543219758656665750171415140284803796815362531312764490323710999260430282774442909281510019429572778135533251713848284701785084253256548880492)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2844587125199353675894050705551694934072681999402619485294,25312216935758660466917780875940676479357892191797780433976507,28558900489821163023960917284535484,2188925842863928054217504734398,1862077030608663110708699839680,295009779274655323624324289,309516889110017677432470722,261155132914114527249054915,297427630913871382464183493,696982703574168036743981425088598631234784,1862074615857860480610784918753,25914941313978980012556096548846389053813779725715781490162986,3783299521305122719465619832107,28558900489821163060016102583024941,27155877354625513438513,347239639306539948612563706011717440230832607339330869,277818063068333778743005314008912379191,696981373615767816776353793599939138960703,1862084287411306759111644626241,25714074046467042682321269469285302687528015924636945994071365,2060145019929407421476946591046,146231631844632595875175642670782004568,17118070060666497472764807269400914195087347315628041727069012105733127626,19229903306032594525466783772097996,2763598599251004238810077527197818974195276133539612020233967900343778,149924512236047788801932773,4697616045208234112851802258778090648567219366244354713221714907400486275304640614525715037112440790377348594,658863766345693705949001741010332718382584,20771366435910121099558135450713595,309521020099773486748024316,658863766345693705949001741010328154160639]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 537846273142965436669352575899152936607737871213933685206082547965709151342893119074256417629724609422510127063006601229738572429926989374807237494791698277530216417899713258699150431914142059111202252252226625926042122796937923495427239468179954315212413220641268021049693046018967836216761182285660328366619698748769557021780612901895130287916679403889981950599222815526824654174752031264948822009844848241473921117505532012109247885663591020075561286971363411886086535840008549315791691230685911534903223946641845097075240985204109470654644839109161052421331510237940831761340434100315248514560450967275919022165196826370027901200716236314748999271296497359361466425119189999452873681187177243678212883345296173066075999906004105941303246897572635991530387979223499350723062676964363860864122257563641620687157274763585956523553235129496745519827004944426963967307677321887080633394255728490486394451069786244154845770196142191968709534026989138274369300149213642861032843992980835612274912425285868767838792675828044328907615924030845131199808572336476275044424593118385966920889229875078973693590551258708030968789140292451725430626571763988724054621023707556441995709433430398227436256325079718136118073055407778445461450021305963507130965285853129405714476102246315269916668785450656208223593759767040724267549287205957970914317268568813294875150110244569755358608674858532143797029362576201583721538057153646063614277587528916398924158668096361505094034617074789690708257501614978659265848695085703255667237852876250438114364329394613869708493704288435357915009105928381759144143878917862016838543722395943062831577921765245560533789107137119799214534453965985351496214632480129691321304025416206651162972993991298735405782280208832283512159346456812764731158685334683988369731569780714612607863872121996395137760372650840177794902789266715218689605292545019535705890790444804429813880462881343557110019275135620436823473049714310293164332028100531625918148587004806658764901021573408193453430356969893577582554603908185025516722497678107148439889981978223143982669891962334632913355143106165992282032546150486906808551407749801313459782792753440243214210771455407945976281877405347172222438069982809002461964207661757515493396364403341942266714548419589484720313910012362268031876515429542399098475977167144515018099316107293442785236902601143168841811606088853866118836674556459976836818767364338795966455792021166012135185895279179908075244323299223332231976707576447813322293694699812516371851934224621262853733171136624934365604516367239593476761209025801762783024299694313950574717510959376857286499898356502134308516151391766268442501808550943392507248991522490438925748851162139737430423351183423534758251213923564576406531776619339402123306930099770171407046315390696303983011409228136633197599140585479573435233774894782866226696872010457783212079558387828936)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [204065868063659856708480778306830147468830229203340920847849799200,27748544975168081707646068865154601,27748544975168081707646068865154613,8251972706159904779951581879647430340656119352,27747218061667197402779,20770772142470139824442782507384550,2367161405736433252528250470120,766334008129285576809480287614196562318130034286051058,190897814161878886519600494340118921747217192432452834607168536325,30506011840789780536712614140755719,1712155742718457323199937473896505705871912552852932792731337054797776,18012364437589522808855196717826002,309521317247553995839913940,1247978973460108983199693946853,658863765047480833564429114803056401858535,2070073923553399467178153263080,1771367503903759785343173825143768299429174904723621905757535763728587053161037812,4197832094177279990,309521907597321788165472248,2535513995014813347041634041850,20771544756097800347272142011580415]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 921756296976341821469376696072594421064233329575389960233136881804270003040970447219883469347362789130916458498419542489945570375408439713194756761580602338054890054583530750520360308069426603269785009959259613394777805062502453798662820801201954003251917132409772375022771202611336568034550491136794855764537924681021432302747455419996114656588605362912945327883364775166067521972109801984547863203432915914235189202491651671615831419155591798087518249600954229526320661112829240397605407743825971892020123131700383909531335571423114756978159189810512166029119733630862061342551854445874927509596086346316931977805115107679718206439808814521362455082673348173595834943809617837307175568844588650682732710938656438832024239581599689316402873732716176794006965664706087329452074019515820137477254743776715470375511204350218968780397356869615436448236244072046387618254403471749448878618609592687674832466088356193374929997174928899218214825644314536718990299862290142359415541914924417246111549098053306625498243978872816072726567384038087855305850846138869457353074394753891785168913472194661175132227511530711258555470835824370099344659039083800289716080385351276715589621215544017971139461610879917611010752530367691664222367425977244223167375428889149821348857467960453414064258904995415974286674846503665747862644547286232285776662800096202406278892423971240040663419353031001044715540824194226980134079088170621826513607422600005624597318943703997948068701643333141994025381655893957748828475167395929647049208419697693951313019735381078679720509274776421183065068496398094432674134946916373273648122481235062708422568606807200442553749153749437975795536689131591659925855436374173653397888359542466104581871826399395119268620798831542020209957268574380722569089287152470874103308894253762110541600218914433781268897590535857240651835755633775879507089362802144404558740248284870107983032248962906993265982794655169666606454121639717832166463274105456573132681338890969976683877052050807074094190665958330950453248303511257485450069084299445591380286728509951745543956237050574723299641890950904464910998688711281269501395009917887717400505727895024107680069269605793832886928452486345715533853515580202409614574530932493397792289600370000538507660102433270969468406997477659107851173430915746940109009164294487910894705131799708531810015991745497880971028544332351155322095343242274787762295187490724076999758295361267656805088615451044875746187756856761028570736913412082428965527406273695125640352268166959966876342384579751156754692210665567541841705992786972586035349755926002287259696966219862986934156295815890416475294225155361519198782782830529180531969077624686856612460746218147322483657335314915869217371612515028078109064057150606996365861783997506175833649704564389182262147397539488998317525515559149555623010700348798785)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2327479615039798573140093583364,134469569977220532463045815274796621343597138558993,3050507925195465184623450538055,309521316905196859665039432,27586226269962689858565979924742230,122963569704549305485727359834478231644,236611995357477056886263443175060717709,236621487644028318372981568469512667280,29075095441968912056465,46605739850488088163933233045156937832997075123988603983249586,23302955830307481264599669718684850970981864777017792622280948,85140722330893048249549840399188684450179494592764,227305210901653616742777086,302267613945190943207276844,309521317193286483294437709,28558900489821163023976310447587662,8251972704830271086427974230643983475534348700,5689174233956457098111538126114287068504755407351278518688,205712176580401765322857953145104717243213164928467911206368756171,51428000841637747384170479310901425235894775446912320188072397,4610300365976849186170419073366805360193973884961656816081,421299389471537190296349624742423374828864384725398020242805506514,231611125467354559741746126718333367352328312377909514740259100266932080263679]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 10932591505057523651614343671315733184834477485204922023307842090823119665259286284204480895059545249027415364761391339196863531092002913438860239437312819849864604593459529619652907767606651713380877439903249870768441897880256642985817222719960322843835060305094247471677874314347447067985738006352454374811030740883718601132542458081533277953850647551351063143014845774192118273768678071569314123036850039881778715311069751470332008670675253450281919708161862070919798544287412840151486675636238695555656463786636064297550188848608145796870642314875014962450028411802920665603341045186585188841693919068113575215425912020226709277159906553246472760400578968473991350518202157301389557263726925815720915469322151639477348284604965812799848776544918000683044767249416005683351832372998462139656648506415614339324175766219858688847071226101932353279484836323485841843109816278887047127382167520596760398643277543270875340613391080809230147215051794787964443670561309309147440922833303011974625480741723036770934135467345304420898714021498515560305689513920319148707947016624859429155067838098853352237726319029881214778813039314541795616399006137485517827504766474319845552235967867491516372027671609254736437193504901340276366200348584003552815081104549203593037336612473326574083412460831447855784053512931609138538727304953090651585772259093430437017198998294143633728105786077080475643122851080629547130448103888578602916273657798939443861938612286456301673285772689323988824942031968952272962010863485290304869005635118453458547377745428543064070479736769471064466313016147556168760789973891839560543212663016568320836251521734882625251664890448954222738693594776955604308195014687591809347846786330069543558858624435550596763480367738681556607231520008731346375721990383810711988943706332159005759298588449179779402657974257252492500856049126588384295465764876598200310022939110860926672473221777926469826527917147300671151091811129589376600191740642973109476330184400840703930655270314331650299598791435192151640892549203508721155216459051787235426385883509182367957542179955823644759244443929417188988143217626806525681200313976679830820841573812254770463082355735784913604736335613811999274666234974014959464678775439484786727109266797624329713104245732597282502140379791926504735991557449865423501200914658787186674189063165974450191686881937283784327908727205881117041520527997940127642609198632812746791453279105561549554348406798256038701041971008860090817878754104005233465316852596984606194480891627359190187167201640154269022300975804693716385230531299614753614144087011894835647666840354521935401761008092751579132413135515862914882166901846672759305022422257676152315082355399231652564657191836779233709293676819223016263664217924570475453496063426680190988169428158886647867692881482765963955895339832370590905335234249783030460)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [34643504541972847946087474830393866,24106915251010053486805325435904120371181724270428287792628293,275159607076763946997125635692680593996,85080896432399607344208680686349730428,20771663541514236550072381660643995,20771663597138697861373962836722352,309521907597427358463640242,3387150241825214643048379269902,3644784427818549212905823814415,3367337155829698736951294280464,23302857729633105312924069361730073618595462893930970958316306,3763492480676610742041685410579,1862147413749195516107245573081217633108759,1712162324736588507349730142097630261082564305195877959057185173979949,83086729880548446417990839195266597722,20771663611641675229852597520712539,28640000447902252550020085153940319,3195112441030856849395348131639890660430794307753782912009664780092296,32141605472305004864515135897609933383792739239342251969135585,1698680705898455866252200664551120764361090941199979084364536693179389,11419342834629717277219345018393819527503954943]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1042360436488477011457489211829235502618051545798435305108726770832999626785055552097020447049769238743043441358685679867134115184963190181201057854931310567136701917607971567008417777413403448277696016673770096292934567618197156048659966628105365039049566105030063262594417371873207235659573656713599777611007191036760015739970950027465183592308901697671728227150421103033044130986073452779319078243701633171968041450121333032360784342711354452968631563557987846653837244802959897355922402725473022599168715053576552079378763922602642225711742838074439813030923595231465141012588174660646845519814832413200474642607426270839972804498945422125682033265851215528930656777745558450533216795631358210018259284031273445017927199192181869327168787037508360316104114041801208119434701184262381169060280254120954347481386328500585025718095481871005383048930612392962815269039166128798527810201428736305767301778953785778734039775421530475533623287548718503643472263423822652615008642352485872535912476781497875331715635677057908401078103145410424302565671253634069843327375966540026597813683984522819906492187560850375547308159756643410332323188705505479539068633443338336396109610548323252619487189298092154350043778865172532726005962031683922194500128810506165473568279709464250383184203474403561387899690839617566270425304120618519576056762493438656016116826772465499788396912162756489222907000929807142327318993377590394897931884744219370835856848559495647131737286632655713207158218669074783938794858114614249877238594265391224536638847042577484063872892895764913332112041373511121737080990387441071618388429609552576269154338116994143178930591369959982156021280869578324430415567066793487529320165719728678560657692892436425075685380100316396899195675324953749699862864707455381708198427320733478648387406989489665759455247414301148441291741792760569155944772131471419711885477139244199223111086357320317402185081908448001158188577397772144529510093238298400627070083293620560551114876383990530837197815415666999558849163294063523092011008196293100497972082317533526420032615674238729154496126033208517213725236352127903628170565615555033647070776148038930028320513272011716219754802258028376034104987269159545879530509182497444927938552589152096862950280463892882076655924601329760268994826707791517670706159674402250230855258292968955753854486483207932643611832186200415521181509176609444979811881138316273371351947657757153433968229797885430568393445873188509834114774798742535357125130076745695892527280483205184604623231008033352859872053987370620273594510472656021313380766284368791867981638333546999980199649074880459313615504931245128074353509139194083361681015604807437453613778198673189270995836421473644929155457523629630783764823096459242451922487349764477161351780255730175570743384373205282319206877860104946511032400140147635677304376164023972349)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2844587125199353675894050786681333348679363686395263108244,28558900526089675536221329599480981,11419310161540560920952526444180803385414960279,2535598632220308038011507197080,696978715322273232442685178436080498787482,3387157494051966757516339889307,1181544793663738137769156596524914416600226,144231542195280534395648998597890458787,5575817930838815084378341715347453040894035119,691536856232048346562072438830242864874674,30830520495764186554722439661012148,237276609157276134076090985359933588661,2179035620733156281831045219511,29074789135630457390264,2178967913803419855137935213753,17850105160760309445463618707539131,1393962748367875472442148667154574142260416,309521317301526822622414017,649557099485739049499312483207478336681701766031000777,309521317193427235816752330,649558927254875427381437714509624354896690196915995851,34388009956583444464845,20771623995141681014752196869375182,83086567571731045599917705295989589202,19482031696802539783381,2139382847946568092348486042840,2416724948111604731999782225114,5709671412660775642841675329738924394325787867,2535586541190810320817108829404,1285044473919315515213890987942162798757089,10304702164991478365028828407678178,2535569614457565370476894110948,44195896841233133475102731724451781966903897094381442846835944,3763624253295746788246847112446,9817637093724522541903393038288143,1685195796051208582730894507133887712734568465696390283154151245989260,9817567764243519634663350095857037,205711372939740135250740630027924247568171139245580822485427406263,2060145019929353439854069302713,205711373013299921212303295229124904871385980059280300350240310754,113091575490580522743566295953191129803331701723736399553368830254102312764912,28271238232250200604536093936199727473049061006917144643974359769103844858,222456519205638648858428923,4512160789716181100454179949316279988189552211923730712063]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 22727113905332628184959624541225403596895293584401243672041054205120122662005961497229255976303508894756524177375647878856908374833529169138447606402345891193415210549337879273499983880439974598359414630002249339180099400792230124571741807344722062915777871694633660680696893664823958536958681549857337126908099781875005519114471750776203168482124830237919377678839957295046289580986077901502177328330872805284888649105206931719534871725986163081479534105198208451328815557865330680917520491437858611946211960064612343435614207179575131691455448662727382938228857558278909548679039176885832137624969546814028446027378157160562265974963769546399550486690232711303089854631849679909417673228958766188631216293181482072371144818502592001501023673106207016063325381136474045825156226405245813714757948005493279926437274708633347795425757408901422142624716445368367242454181514667558886240351379061415550246510109210971640009653903075515079169901557026553822087665947000868300807579136774615252568957810151793968016383117604154036694062608814329687796634363926555458396020186545278832858767307599004946488403471230352105130171461911025225159470639381327618288741722802915608019954311122911008910173838824872199132275999820297062216290767981357418547160522782462381346662737865600275236059737456630495575699149608060311888841810483724057596881624470645546543517743610986181545689884071435327311947554469436835497281920370691880004966491206426081208612903971072338047835442545340598912382063773239809560985141636503077552948915157996415303366597670377681181683815961851899931041268275095694929958377182514726721265606474914263293028557451240313326941287474635356036395577263391124892838483466522162921696479097560260191517850364297380413818141420459165775734734719358567492879485825638887500410188587323224108684335978425858192800645348700683526563029360845177721739853818812191244970885461005354639975315706257173708869771093107500758653672176348087993221020458551414348321211026297534409632099437320953613360621483578543109119780619881300206031478936607105341913456370511065752305333198081513450813031666957600385084424127221038225801147191811631963019152082127640893621503136358246012917975434719147125646171871113184951590272382238821854461424378987332631667955133012753916177065429047674915747410419155269069340994439109564437115249998965738467463320750995104790778026191538149243523128536893189889759148703036300566255192425799695215423486560510032158753589636166465542219735248697127195561110785023929260985454090070684002231440909368206159815360146097702687312448853124448654560583093098445006486788807683495179820446412515771173229946887704409478299946850892459082300110650316351504771865453146613623916836764747126039136511772121084493308240899845016722287932338954639149741537977638333209313871805214931394987407481345403816104292856453665378537288231399295648621838191973285767449010193946117314730831416035329388699374727372751292)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1198433564971132767903240701514,285335421148453955318236757,1938453072505124126963317885601132298520150,1938453072505124126963317885601134714439255,198285677884097350955353698,124961793134527297363079825343017141905,2275885573061478121616990073008753222502049,3367337155829680722554127009482,3773381488715303467118207026893,2535598632220019807639113582286,19960030355466986186761991059457746,2535528504486714880661361870547,76536456906848666537423070509715397433348273913165354562602740,2307751163739633055309863339831,2535598623364970281461831845688,34388009956585592342330,30830520495764186554687263879350075,3065338321371084278444708464797039428437268205754703791934,2535523668783166131400230127423,1339510256959229231974047556741453926680421,20771326824241697713866615808116587,2170481418078247484534542413231649554257859292772970799714721231128431,25914941316972135365809785060713537703595822360129216656820212,2535523666421370264075032479734,704352284014150242259630592404862562127074714252181332793343395839]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 4704343079656369396578092662620648515197818448942178625010792477586132330749395649784914965343435463563320285461320019774647276795054057926559980409362785943208260556702678352593930737547279105871102675505860860142987582616426122840025164456881338385871785250274937811347412916253081892391904445408298392242436202979966074364097342873863934670553189676715769739935923899933945605940438405739998353209558267754925589109876361010254491331505905965261712885760196287333600713003624213185036843472456742254227654248433651663586949917808963637703608779555191005369556164217737832661648151129710451795833915934777356206099657497064279473548575142796802404225233601034058191714897445133445705588724429997199774895043975348250749556613799785858870499535091976129054857925094460541149889677224319509079130724795151938756628084057311444417552763438686357625268946886436402356735731954106946849766902721722015957994549003752883888028307269669292101043969979800591774563419462749657230166570598771006232372434085651501870605413488964839558570171674872846795838999002254043147008282445687962039536172548728020742194450490226284630392848102850437643948781279346696659286384244942029559864556947533348141609790734574313406218790757348616028808684555652473495371316558218175417668594251401475189152532527591165640733617396561440394233400617284259040492139392963663355319266757733686331412189311022555051608791382628006090432061447832995443796086235570129791967189436543422354591688785783136052651213108601777056489369062937184667767070559695413099643594557397631232991672043220541860076343530790717297363670627753330377106490949692956544449791261044466923412780556131432854151053413632533756245893287758509011460048531401588241982228764140321073537286913425587774605212218011965701392756021461880692446660710659218456313733138007630814741900094562523060365770524086038939452098168756438586579549772020860942811779002378332723910083975858166903443894550931613414341139245635868286082490184791947380599410940548374579030423771247990525007205469705186806498063601507648469214035670470864644516537982954415792633159286282798624740901143371666320711432469150670794117817605549523129166633581059859728043032236871269635806850004830493171651049380603135223908767553774725699873761988623140823938072033028761852078270713691306908624365740070099566458114474513859344263583641024560489757598831251434662621680211554805042546063398424005332862365495268068047350393782039429869255283094718666778533135790719114109205888676374893315013589920929054222243686043198355075851409230659195373622189400566233847019509358990918934227631962773167610705762356160832505091773718052765490306495711459198759105283500100085955152748625178213324376226977973199594948254916918047285696723132452994471958832498799856471097961258122430321536304166946034076376435829226456477764738723667182215615241314890916880392323985573289010890734189)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [19797929626853561205993386574235686,5709671415985387095433842538950714818587936807,28558900489821163078034899139020840,85080409565402373451433233906032855128,5709671416650406979207696902906889940396296298,5709671415985387144956279961668705680563521643,18824235340775347997534425465768083,265995558306801545015478422,18824215495042599661584784279750917,2139398573428091102713608948019,2139382853850444941256790133047,143571552982918521759669971539892652353,1053669613641259913170790741251963410240296709643848031,295005647204031174551423328,295005056259517751550953825,128620530134518711471289370543785052138927675001193,3065353295917172695646321712290737925299085381682187585912,691137025473626621299477975176504100994825379153730927532939266464,309521021757291680311757217,309521021180690184077527458,20320426432515930867082961605708769908434091281382528016778617793305758122,124969809334626825328578202991967367441302611085739,2925359924758465398785218835570195232828089461864578629631568557754811,26947329714908363093885669782859787292304075857318478780950060330029533632,42388365009856058952984241292279078079973869373889,5174360963117194696409209141979780315047676355,20320426432515930867082961606110205101408840211607236114655145727890147788,2480520804750479842172116023753295410040538193702785551337807288060372,231604498901071492813681540138959725990851420484351102445317694086427844397553,56325878485490640672667766210784681700187773164123475626638328186561303437517735522560700257399327231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 24499482263024914461821276187656014802970986430864822635446797981997019657411208164869623628335491423579189286354644127510807887120126653901416481404432235982126670583237265538882088567413030687836215909912864793512331694962969753362176654189320161722485905539113004686174786875842126449134462244163920618889951639173859290253956056902581323194724136618155310004848169694756808148102605170492452417159255067735486349438803923275033316679241581673371209271286008417766893205890677623807520261626574809830611115586388789947735103019221262755473506915544416520308442096718942420329138429676133339011613832288104010024125274287120439171177216035822300388895805466843641651224819180136348039707893530729572337855646899078432861081304304549246233561192008191125523866785342586414640976000105385765224404645050477256105395442555240997191177085965608762253463167878524024988315426680461115620588855453282790472323640103863693013378170301283351522388382137985212488368110009935624424942308923167516067178146498974555325491674303982559644689248362912678247613514724716731259766628136625540821253086636337680173650329293321731799523525958690399504061848303642589456425061835758848505056865654182844480012955628864479586475400912333947231514743183406461443326517958367133045812066907656601443788533318686008122603551102147838123417242041210013652876426339187133716200944598563393099574338762889941645221645338134720913901051553083567346555214621724403590198567364767082726957895976549777443712662660432845877728622555017213007534288996577327656588130232755086672667471236396242657429786217595379917781379169419478772097767650942824457295555243311996367811460375563174809232052549418176813721825318346017908972254483971810188791366212456125143206041166207186247706670846235649400065766875878226134491491512980847673495804302424489180539447367840089010377676220122325056423633178021744474996377800033244436250371637368700241843949370740667974348460394558634522602765500931796267302956771055090444522780145926027703090105966262161285833575841346270076285562147685615084527212126587584794133069529867934763943055303241305876312118194875194937108726245382862991050110926555678032076114162243536818322445965758324955514416675432177646475715158098074924722764549609189441647104129890997633194394338031384609353066793087618298435703515351029189389074591156203362401071872912040495121357082937789911763218527065813105295666826559143810810776575696392607161638504666928625549927041356778207001574747042637070228528125508526868022553903820887923538197805378623938119517332914581969749221132518670059439554142157768163963683356843477722050325305049208311529337776427270312488682592271619211299044687007720446026326815058475534352642668821200135724973786951396224407068837935755547905044032761065476297363669192050194815515362530906481955449695045267680791296833848928607095359026597343208566116946456100732)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2535523660517745673921001998883,170161468306616958448945057085981215271,277818063226809448945831058095985019433,680641838234242345602581349947332250061451,2535598632220019807642335726228,309521316328595364503636664,3763491271455481050865130687161,252563461552855428174528744739916139195,30830500677841897104213320446429937,691536855745082323798214493482364932049747,374186806807993686333582576269169852104158714375293846,34977260815278487686040,309519841453951931620281241,2535528505667036179848013302683,312682829389612869364618334586898895914175908002937745125692525484,2535603466890064579184571403184,2925457011536632975318980158497636528665912138611113769952802033486825,2476107382896074436482007124970,166172729059495779901203433767468190700,5983425371982518831377173959038877454103933044877352684533,44193640816222611908613015116251997545686857457040179992316921,104142875098681036148433783096395476565052954921983]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2836237603131689856847539584903810316088139861368050365918620455600391748126833228658606495782914552653963807436058930859498026658796897653387585954363609133870091945501029123481336439708181422928224448547726869300707446117008324436766977408140267489113998224676026853216976093489074002376777296261349105996857109684704073117480983088219980926866035345510101019115031779223250647971382636177605581742396150237069746334098620155572397010298575628004966099802337870054911041107390035044828289466531065065184371952278962733103811172708939293667270728640171337283298301067453006265952237230245127563400022865552545915934028451657038687734092744731808976832973073854489219795107147640753902366141706305782051990757713110662547510996952519773628200075152478946850437440024561802229543501522083941436557394965997230111034110676165015735315584589936066851411456533926429585783865949934326034878109511956031154034645482332140420474179918129417579909872573829913130040846115372341522521696650080724194991060780275813250273553986045811462352304430191083745691815910096346901695664391336765972065284437516227001748813345050038253137770463437762259467055796757074053006447301051129106632907487669728129442025403567569399263194532783571552681390703247242762633825143487310869386405156431093851523781853302083186728218253427027374264157238543688210439271013564685097436563515508304145629841401599780868595561975455179261505992129633509310846369525482430928353885200818576601801290433584485320025603319057277128651640891134305684385216686223551763592678736742120122037115573478064057092617971753020111316415783621235284862389535477155643557004975004141426426156571334796821119947717641951276403076018409559634191366959520850683367395351130966764567399255974148640981605058441354982128821004741597283257546056581622465126931064766043046922024220032433883814735271836128703426670719433620594216192627361088416243761706791325747772330568717467061007322232093758986504544002654690198695698705325032480916810957082506586939827523201512880699775147009274642726419041880622303207098806617909576151634773062725993207297113955526333251295969083865342321906591723514500528654867377124913221142901594942460519538065642492384286713138138157564398441488592681539989434267670733390815707239921512830283845435640278913089317812673528151479147269017226758714160995106059444284141489967389426389607918913215309699612558363588908703920271351057772345398142038647321188619032090879585854582121649305432081838139160846575561111642169888687032949064459618256322710282949450429462919059450890229706984867636350456338993320881668193005520119962948433373643559896410658025634364714235330735368231571581303354040789564670600728649347536876043957021619070520995552077792308789085685837211504052106469015746304609777986731350606890908759588024016376490529673617302078147587257129468430552920965838528598434505024428706514240)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [28272518829716890137314724729133672673107121022560576484773979364004580387,5174322840856977451371709639765039052998986790,231604499372863976667021337904366527054959315836525207027492514225753202215993,696978715322273223978433319515419535100988,44193886075372257515904135981399262439694874657364527135968412,93547256452272025230042140412008119280048630713513,6277850114117916709369285306512331933640334888129493650604,1546350085606965695691462384620460487363763,25312315030446360336665782448014673965024086131386746887752886,357111451358318768303296986800645776347088019786471847958881619165,51428000650072880702185815098812627829201654395402774779677918,24795396738501280451829,20284756968898734161355306425994486,35126762262324089998591,170156112542091316681658199807118724358,46773449817457150932455018066683779756039619628305,295012730663685696769379605,1862084285050087471287615638824,43592706479611605795853658356059956223209391381471279165590875,34536232504480978455915,30587022612778262002377363609505132,5397422868256819770357688302587926526751821165,86599503255530329720942964101904171508754130029935,4103816282623949518504978340127244362323643761,730409567712768916040561104438254665990005277121858986,696978715159984231752573828512334404930988,32468539656637070855599,20771663601974991489778396503756208,43591161709131866891467231529009164342534673318608404327550418,15254035992299359008612283017776595,26173686973450886573662753682355059945392869612005229673059774314123480540,302266581756288517379804637,15543204007558168858633656156407177118417029043918507063087744213679879290706289380863]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2645940486148138882093453941961251633433164888543791028396165866368044769820789985106766461011792287029359325976276693968177673541293219541765046662345114518963469303382813049891103372979240137488784790267934708607017277156546319255441687187111676663378621390048297761580473832830661603186415312101881029119813128338395256566665880616463932850104853356253951405245078268795955895822300913690556288592750808651006601807147684836606191591249946529625524438231381633955242123731350173937101322386120906032408954595854832869610940183362059680045847112498299391363794243392659648423711809252444929680152596102423161785440726865986490020175672274818020199969765156557017908446409218509158938786831958342015332084613679227725085716984216443342219950060594559122090068942374427332618340468796043611844113493217653337154274495994999049453728780575160161110911537084496980810148548236331017355490963135489112954944113062558774318161744097394882252519070133626452779148874784865293877711910479246983121126955946293489800441305150637608819972152106496448545529867173381410792677039562658646935678122949095752300266717629112513681570179697819252341208196221443210313098474485922851169635535020694792362288344831987716589678943852773843184131547450031320320957421267899997123847055048581382001643394068621843918548741515328291154430802035565140645539118343004676719050404467269495827290768032500620207038118833801324546868187870016731031146903383867477488699873603534165226416082740482797916785002523497694577715434733494266303218716358527326962232037613718042360801441163868917819423836916295357041734384122427323680720285170777031501643338354707122158573480961063219517852946366301995249054855496720606284528265931141979848778480512376571075497307557114040384630807546956294740089965119743498118463331831451884281866524508950576701240047631650239868692970318890483525675823540440064792287626344576267940873037775245121624444707953547603201421841555598614150991591974117297009552526813203529790801991178205686995892314210096702855530526673191211556177158799267881515976455627545198974214255361797219592441745670539952404784311125023065766219059252172419866004656330047226274199363550400807014066296810352537378353125196899550720833280823891183405570609578400221002142334619561945566277651720804613423795764880823601598526368481429457668827803967987213192448715404942557342680955557387884168872547120882307450789534553909817703098309660362631478206087970145567271733583633249842046574740303014969154286145277011584882969518261077986494444913230534762104385713404021693405508781233322899792969376628349694095562289635796315927450819677908619794349715861229998550579839741441574502885086114054800444686201837762646344622439589267673608262904151041125523587929790647063036475248105873822961620439841816463452298619142466178812289446251062150110416250514986392527209047770801732261211783826352737685289144140912272967621973)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [37045277922313553989187,5665048144192231456496941942070899641259019873,287123064924724095604334960205500665495,236621812202202103276306461526291304119,5321186732071761095149808536255993043585869369536449990474,2476162995254988474420257279821,9817835193146799265425077967015759,25312241455685852507177412728628439738844614264329135825997807,2561402290256881401620987203593687061464341631630794790426382250397689,25498937356264352359757124889520025200053566780087788025317435866190630076254176006143]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 110194938686024975689904632989276095623936477097175579490817966255656659466520086155433999585324580713868702615268993719931408652114454958420825397769558952717569437200606076846997456446979732760953176415759378983075474630495327204377685484961561073707532087894625297510005441768694287034432874680692367878704536277206730995346950500410488157066046449267547402135419277834502824866344119596654986071278444811033388822064537811402406932379593519740964411895466268486956584416683396375467029088624593303343675810680997677474854711227079082105621311509150448794064090534749796210842935271841886323603468214163733778612032817652864820891574776072841663592507023304802596481919912364403713899905350305311590934102748948117182375799239675690700454581203930475004844111859907604765053286728857876284388769141965113652428583059035640648880752823909988050865044155257614825240184639479711418382507428682491923570518077069151437769738903917016606476663617179429742485590129011055921265682199815699901446016547062327560014137949814925176772262010915366538865001916362088395243082406192664060896749619904366981267870181853867385365352258733842561456344811031800489195013415355954736218741315261559682133594413013945396865536503324764483794577447836285832540609475347478602778296228888737706079100626945811639272190960332526420124036868627078637387599434746696754282464729978340551771860675581557975341664711183002759827324790557668207429668676127175592708676634943915441207410491202267511101405746647789119093532852073495852531430517178445402355326915211911599806775866674633941333943525300903326522309405678191581176530097034575615972578198828636825832789969765916221003605647431359230167127212960370874506289482526992190476625095253061216682843509387535718933820079699532594628195471395185726424439298767130307415129565405848819136538014994061776647226921982483210640960361029648566472568815330098527463360228556008392758840848826177996394213907341693734579930066559314604044545202217219823613410722612474938412022512688060862461257031426553856218319090446213258834797202104187599581426852367688367488776840427716887401503686162055989094424100178806292194243872721817282362882055570660859208331308229716332826993843437390211295117853826016723991290827884768539755525437206955307879778887229846032012419839500314306240292091467283282394712463725069705928516396094260572237198397699734221571466048202294150503641638366060684370141578100869798478272951760849597408759150015597513663007972813029008354943720956297590457480600193114536751000863850930040580063502357320822425777516398005876123995250057802644833768273632865972849966618274220908987940175456672946620516807236418320809282248015163605910852415131688645404887963905897953316121033087894761658947037224389829884667928747609035154253554274206139485032205221528623177502353568030)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1862084279737208899713297305611,5397422868257144318632788004089970595986558988,20771534832029731627527569276620814,170161468306633891232992272972762730511,170161467098244811510783239547822198800,2139382853850444941243904970963,2030448966096610019133438316757,3089873224571026917380055264725142872236985207637125222637,2783042754880701183365567271152,20771534851374907582130056791609593,170160169955086836293912956040779616511,11419310148911515955226479741719239709822767362,9244539956310989255098935606337935201023947088269918359996,84415795567515961177024967877585588675,24307782506542427271248070697446765696496999662676530791305706,261151591103100416586174961,13363344788609022162181834370992506244619783422370188953166845558341095935]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1198137318953070917952036936342621221947028544869599539486402988398172840675118147333503426215712235078990099592561744618848237648190364640389108895412685952887871466038625645582579410341169390800731922365092722559443472028962009133323379303944446636160029526364313257630431349006453290981442939014185531977455851371463688076095033736401841846621533515078413217189577166714594137947341727334236171021394634796209894081012140598179858656812600997337987792846611531261103115382238502868163792016636773738152193175272520396813359257228930459145546757365820089004797446629155127193611971113051470336729452446522481245184344505672022311447780199839122172954417797459647632804342045624777891084474465736984868541043273490295016516160259394745712023437842890381445225159956966425874546466246271436565350878292523424704606387211642931641149133774630921118851411695881909723653187559504136582858258986785571833187397225953625802791615485597866741861093058709917287584490154293775715069060288847085712588445375442245852325838758962583820012149613406241854542139712066750190112356346010261424516940044206086676134304442111401547459469176425258989091605955617781501189022932079881313759047587900124137364593895672854849228979505647987427258778028965690114720468448541948515982324371665773266128987878337303873068809660863567581551155682094753904739973315277395290942859945410466301095529775792782956132589944127736852292863858880560744540041987699851201550060171911752968720063890317906330210229254119618702064075131181930370505251972668699963022198464332472609587361413626201494455151544935945891973692812983837708304840107137298294952884412912353197853604038992269838820511481727556473573397988586945928386601828688994683984562229104732675603130031502004447083799234649817824141006652699917136983795101057165027902239590507472611001201320457593275585538938245187189933802928166822586657291261073378514963482302807414893557160603479795486019814161028190079696369523898369925524836274458641376039515635090182823731355521287262204314851619700926811757802837946141604999835627039601408154846552417974095287257136729156870493206467889178759974814306199606110043897352171384487280349488917550621322080714691717517857847516099665108760854388689227792095225111253932267318261943420008097905349209912304150592234119618133165006215113779026857662543582271576306313288561093042346069417868478500329254750268724336422097552630383046197853355480310765217030188359753875221612083440131413642955689539323952626829988778660353468350731023300391656212804971459254920863696202148794961437710444229436715260555268236373381057557595802878777321793180648942652352562188131654016500369037783899760727611408851691296681355067515173000898359753347290942265138266026100735134928037988833810215689168106608524766122492591543703096812953388731213840653692)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309521022099644417903317522,2060145019929677868381021688598,362214185394978929627657990119558061607137314983236504,20771604159091850724716283287851931,2060182498991701489093278454684,766339125258518418349693129643087976816876020432393140,146230008974524626888741065815195407298,479170747667531012628397372091110835770323,27585225991437814779633170419176419,44193640864116020876271474059119219086806046565598118357357545,43591039037650310577751615805540716926763435588070044814922745,170160981231630080002577731236132213759]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 25961674663254030083150516044435619666722484053855391327799108312359400059007446451440957436571229313751284032351544844533290824740627743898148349178950890768671835010929757689709105220075921130362609198189437199286500261336096310247105732280037349838312083171978793239936547865630087540730069424773343961649235035547926942030870482191226349327531642412254805755808164418713314544035382807142914111188210626021107249498876941335673400724356091857479754495046408963818346233759429378392946858939684038431991556697070302969146413180973657612751137425264025740042685281103820500746376222700100293919785326486340952931885885654761809242919937384870516130277729218892550718616661254482656616719145095477485719318337027739315890445968421168474905167936749174512135312230379730016890496289956637991422671014509282825565900908826076553938590724952209097013305911955011111680607809271830689986069071642083635517664453016577842976138598133345938330679154461862464690642600054308750867678845766349830025957077745198778198522101740576813790184395059788169737638468047641492628021270612823103009373150807551786925799405474433985262623215834304698505615095981721377747188402689690777733009071924085683471466373674502843027667064915942966776951573971974690580761386814379746999142445674557391100406518041612969171153530554083019672582368934256714848204649317991179845762172296435992258422604332807220424720265855503318785266406179439999817200660427561551393547025426860478346905792847152263632315462677319099461540118767935880930713163723340266708106135259425874605810833960570190985041312303588258347169671303985408004778860075434053316495389331694330687689713083071871915179099026263434314414131389964006245848795963406462662018067497112369778259354056811836951798864404763542376400676930995152039352331001910603747702018554716916858306546549598229869960475658298592556917310103989690609282206288475590809506760755993561221662745276841993399859754025823495782475668472609541218111868205533084538689117369941916532560708007126450511514489309150168124761358398952281487283269865740916205029733264285409998536692173114177529382438814001077535628604409126294081457632155540943329300439705889349231820532906983290693742734747072067635187172993324609015131733849047529054015142338380773901974366409342194607650948688419453384954063599874622594147074730357402270693528933737282416841731811287993495021642197442409111822715118620571666504188592679188032029337814814420332577489519139754597126492636470918519642508123603790657670884344580538906187422675888875628507024244181034913904426696734168227417579554923481747006008164524337064720721447979373146668750065702740199483279424962484441967379300690935534860740960908342030318891382275956946619915796611999738632902608764521792646117951932560102108387315429077286649975943355856266344999138256695526)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [42387651282539273439259093801399072239983373440329,79292039670364881340384190929591714478275443709272,46773449806552162426636118910055652885128020645233,2416721324433108794108999128440,1747775317240073450997332693717523376133547,309521022117447692461954482,30587141486450119707677250259244491,696982703249649478249851419846925911840205,309521022117658816411424228,2812770241374834219821772199413,357098796721232201376290086826472748547642360844090065257356711419,153106569684320513896414358054095662827260040631807]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 122956874594789781241395250310676230509281966354161434206952305210553952825504744389517141759422633820584628856788770941788056617584777580667074730882240572735279968037602722113075869719627596569960686981815285377694793791068694491156835755162556511214296598151764745870062900465667447224976507594833927538798419558971753654013505130064726485423090165775884118616850196400728921957588463913020953204088380447473700990572522737839991674509066948437035212524379087076242850115392602256680092836291746662413425596885380215106324376183261004047612603086538491479570260979591641406819418129591220490617434385529798436753585133005896849870100395042059476119026139029338590065743136480750785323008484642978295337835750517528750127524401810621218278097887989001988215508167527121168823739356454566812120296973968794625111533873285057276930591820713816143495699314954780053235185324594394159108765011321286963405264383652563152361135302500285874095355074187480430222769913296698607789418451956513761747371917432266050207072197650627139193335145159853848893100157699681900226143379331975917490957982562201122274642113930929938426314033621765999099292101429622482491558693642922522714589940467843606184592835373735046810554404892257034147667750857456443851258666971627241324458384707816399448130957264651510210972921469861902312577970648500992875128494049231175036199454599562614386211265458856468898581419691092504607467654527601683061167153912604274863966737425235280307739556537789999222002600274730834096080366115917519357434309455852334245416242710468897202872177236361484693090633568525056793801598919807167145484965121062358161468603662192375722318597615691159640753670664096951789486155353393720347114801920647623108332774262668017311363390582143192470904705465669944317064729375457353341833564626818684743328965796412303294066297273257814722019723678316429940525471386157812892069320796253980103924015243446735689158339578545850878538824204527735068626493422467257298210536375054714537682063306909357424676554822911629377350288488504084178434218588163371321110559546606366507588718911352418094348936449081153683795435891581265627039336192251733341103315153316105018961444601110448338003367246436304299367523605691003027652295125789101841724738600021191697406817057125972601452988817326211155412269726207555588561660422318613495629867031416734099896440954043258221433097626324593608566726004838911799000203374000769401985701299717072926167003067841907492240006446782230526310868588367136052387509128439217233312212949597669297385630761266134465338633106329256128301999300873391348296977202253788364737040535186605627913459553963543048680386875070166553646183890406942731041419633325786751891967073481293722121075439286020052854976569938391095729738416099511590753559688134047775498036895959958741243969560094040961100)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [696982703574168036747376076415306046264841,25111251591530743525783751958019629281549511025720141896341081,220742585700983304516368554697975457600547284082843858709086816919922546431659,233961733647573330970902385238375159472,2476109800747425380368759019185,28041825482103433352883,128983229160404372103968215566242111437479810324157,43591039061598111968277756635782917618944437528628424732170100,3763491271455481086040912353141,1725642298070163833241047239744512980780829801172728838304398247057297,2535562346734827658153605879730,309521021829217316310243251,2535562346144171509243148294071,170158708690548393374468855187337172950,23303053921997276658997988777212203133338827837883986792273899,205712377447681245498032922031196502089230661205800717829284681712,1685187567725149134960179784662672564814464295413521292742844457015292,5983557082509049214507568241219377256563792652873281165311]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 50968717793496770939251314559700765642503438984522506449375513698624386668316177588029373731667228018740165247880486986222953650286431418567120000869256605802835891238181704256037701932699171413901569642069289185362100245601204552930725108398068955852387783912440351448884323824761573397062987696775835635623241214910843751279424914520557353386275802277805920867632321229788421805096345892207075448625365237592374250690342515589516620460813421701393648188956040236844495610677776738927131450904117332045538900366063573527463306294074082781413596033685237456747259007394427187431780056093129586537598727647713770213229757428867365989161434338297959603924105281212290174885874459496818383719025492808756198104140100723219907351472910387504994439238897413728323532405295784845226220806740766949512352531161253674747313528985429955043381239769741170404660522680322630973461883727349591417060577136623956051339758681835415189025165350560110261155975608521817590501864830905726230213773301973257593587453568736903339417084330875745667552455435315157067066012317906462468241977766823968303291392510129288446811647494816159617562453679901842284630724699748613133106241688350759821285414182271737869726765046016534695111037476111175994167686282047007746652514647151285302153721964654112331993810638115387344063872671477191880331109445410146557637525579055160462962325381945900588474541160640304521994724958583193993800910125106802516008926888674550256420688406962046145366664521372665148037487593968450552430182193119763597280107873534419172993989200080478465232307061026839201318844236244052639951062641811132251691901361451426900665099648101622661807397391934616641050809624068565794753037112581726455387184894791984421384573410111717077673718772797018519252388066060464450781937822787635878257283694158442253082743105521057213240533554677615384305597286260657970399012210601120628331887091939258438823644448116025771982548144329457847282234354316131730722325527510396656751866704473809767429870592466693123810281507455511199429228683886479545778675384207849864600796936801924488282405200444003829159280790639582003361185980579339967760186421707005426138765268537178593702783254665862907748634893164148955915405777681257332769339294582371515631233718768844657698594000255940809927249174044521042784506464469903195626188224597740772987384067609648378961345465529207830107235373412060399745763363984836680946018574990838043841931960719449263834752335973599415199452248601281159201395671535849665150680475396619708813130496851680615820644653223569540403395546268397047284461017974973586824471272954293970636512111903578107443039455555949193052560730226460695715162180653263078846070310521707228574539779146719610391777828033841346877941029067131916268015763371894536782182784590284078687510157806591643399505633589078032004930884417439922820975704046961372)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [261146278368855160199469097,2844611073000744202034881028882025529681322270169074620524,85080409565402373894641550811883788493,2967258606755667369730372489398648711532809485541331032373,3774599890278267873522906590376607948539457526841164332794381060397368,25312118796179476170973181129477606865642587977327756838558097,27586226269962689948646768565180854,190901028136068078875924837013371958396719048729720984169626589690,691536855745032801360940196217591144536571,691530871947372372401733193414719901948415]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3077299035617553771053642347287167933264944883062276328109243612797493956939201797575528353624387346045074002190737141083946735788659507676936216923751566888877322394575390766874548618968861657609144634941645954055202596520840888132189248120550441152916521622432318036026544289883700967671047522658876774201292256501330584913709464689274530574913050567189861409603248650249729895724609677107934441396390638523352058639002632238880908294232642409491781732857302228801183173753368271795195761241315864078228622730941936005583158257721731482069162691152963769727732642323654518442279448339897427774199782843352989013416864920995444293625207232747668121309496549490031575712186499598516181099966656053941887878245166949454851498213344777776333308898282351384902347637723935827686874678758685250846874837359441899618325288362223993012453658919415305510562396523960976540399360691007730959917465928031314144083231849482090787464347146473033435536411454669505235716557766444718400576719706178684829150254493749373351300706937988078104908395881377209078705867561337357262610199355599845872622665461990547597297485750326874718118376972570968241215177026541476518772892169314777321682425519412205602573420107558256787152277598181187748362546274223104633794736542095143593794048422119584618274406160191374047829279874092248308994729705531256587467023833394258408921435714249559535176935468363236612689113003129158009367363381838125459357776695677076744963380799947003063695176993603808757026665874438757712456767174521939034586834384993337401482792765754402103477307513247620158408104450596375742302216391661785357800870809132618971812077285325327273991101998128794074688881107846516904594903476892841764277624146216731668843268091304273187398777188695382104237691301259202377634870339372128595651159921509089140581732137171847803209140591434317552553476681641864914291601548255486554423213378448174098701367248814149410269898690227253568231689852203828427113919145889103005915033621666953503479306375489883272558455022917882749108895818166526272030551184572412427431687394223044142881121622596033997780094450112171133873827625498854884265279534637509813641818987698285798122484810256276371887973333347335877875827258713864544294072716362125549343982005012327195099364802894314836768187355107377611015344895971885594176474488572395717113289795342845723277176733008130168310578090373331176547447558404663075480990170873873291386037325408560035679793923043876419098292739777596899821495563397233058296486959586113893670132830288840626834764191377831726803425615288731000051068818221172531792947910532083269675699340802903033948253578322714636517777956019513610797004073338178883792373202766310615597030629175545571761295540505249914664425385093061026416352831987880198591114059845084320569263171444847942005001260071946685368676228)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1938474340153056685617284796918037033409136,2844599100379331187278175104295875917890825248769682561698,76332622440623409172499864692904359888303926613472020758387403,207356877570621127986145714375471432703061768466616062258660891356,207358685474060498899564706464917796933963493544422253287227120368,16714448743360997212434284463807217,347239639306539948612969393828752210775999000552725250,347247312502482482909445264690574998555210332485835523,42387651282536614820919115457611353854492065520388,529850251144354053086051945057810750796432924526369541,529852443396810049440429250585059825220962408425184006,565748749416229793628375954658121468594448285282458375,347239639306561728014410565745703399771256781850401544,347239639306561728014410456796099462653256346857233161,565748749416229793628375954671420980793803508871191309,529830886069253457034140761101491513865235591372331790,565751673489978350545995912052278064103525993461439250,529830885177185523510602196209286097103366494651702035,69061126637723363480026361652602718334281090456340,4305962470803561237,4305953665045814038,3163444983154002597338626460612394945746171548816011549463,2972677039846906648,31879288692395890236186,49017397430244399235354937362463659140296899444739499795012379,27156814112127991044892,34241048387993196059421,35557771199708418415519325773718959213092266651536882703915806,49618895952701558663005972234852316616348132629243261230897951,4365008292352928386499392948209166146201565118555646188320,37783183533699854129953,37782895303323702418210,3723869935315049448196860074787,312681222451562624063814729333624151082856805305270502749870086952,421293362816406950878965143712681717350616302820403396937496779564,413470488450011326329346861,273246162682239038474312494,265981981647278481251654452,302267466641313578116733749,297431761831604795537120054,2535598631332936788424097880887,265991426614281858456247096,36963890902581279413848866753840671639731386718791601339620153,413471373767621662277950266,222465965307826231103478587,64280660668474616864542884497803441949313369465539672266103612,64280660668466943668611240567027134324326542731539923891444541,2535598632217677814875058527038,2535598628087192530390775520063,2297844012811094458693144173376,3248549315490802066600730975041,28558890586300848794992708804434754,227316080436573298571631907603017947971,1524572014448781904819577396587118719556420,17525824365341722594201208133278536,28558890605644399850649508184578889,20771386279225018552927245278468940,579253160820191866158231849598842359069430902414995784213767773005,213351235726747031175927329278895348558,421286129290065098112429004007722468671589862972510687269009087311,85080409585238430661429841973366905680,85080409565396324542186070927821396817,658863766751411237172820705648734217231186,691530872677321210459296418401600739629907,696981374021653709053999154202508603054932,658863766751341904067402171331178494745429,696981373615817339213923635121848692038486,11419310151569972006240404144317350303599647575,128621779008942860494481291656733814726587713346392,302804980373325420240929958701935704523235084149673383170499271532,421281308524972178083935417714661585192414714627542564907948563341,49016220482647384166244787504282724189842792595290759388322736,30830500677841897176270915827030961,34536322565486464949171,81484336727851632778866646382985802779331238943673,4090253029095270880087980497851,4144310971881296301538363010361073932633269920549562866621,32468593693245193640895,32765308862096431930305,30937186648665972535561090857738128826798679457807643345181635,4291478443060153988848117316084222249371098762985077332934,5787227015654147305186805307194835445006854955084601220040,37780733498543997508554,297410510623926146120342476,1822363807399419796633300786126,286547592640418585009413072,2535582907033158461037272194002,10385792183276656951541931841313747,2476158156303965974915583073237,144231542195280534395648998597890464726,2069015163893347688436400130935550555872215,24296910742594853069021416102509356286463358385555462945707230532637154265,85080409585238431694609639687687658458,696978715159825769381882679655331242073051,84416120086088964188185423317154978780,11419097784793466888600653375239019559299603422,2535598632218290407786259176415,70000367894758502511358366932955169654467639679620976182399328604528297786825889877871359092224285695]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 17233282255952965849561270046330112802126331672319589052723302699602716287933200378907672257247032220972230786723018713734623703296232306916094269068385727454269634662248240745946925250846932707067481987649791901235383003581782890752294561946065794460459068151584825664441459762734745340365268345819272415944783012094785861900569867213673079887583142754831352549764803371728871112039571478785555042677442786567713221412265724400594627971006916686290407195974714010741798076962204557590312640988035766243543456469911264081067959612489204246167336119998189655245645758458599914382548896794788145273896330206004756830684628072254109217046676457572577931349323449652302988465975033648915211328696344525610715998653361631282206466619008912677419780472703793297544105713361431298210638279187382465114524650508811968143478668998525032650134679446161453839060160961949877593858585965777380363665487727660016479901543673002919614643654316077787505673916601653044022368199117228235746607821831815241674706932336760223454206793615561506222254606584318630228557458864377628320542590708134911190314517271154257613031785910319094507604282871191711858918458910450799583525138504525025635036919511309403429056700558319590045722355273458149659668322768015246076334785724389362295028343010237377247163624885228768252967520718380391916231498601554505216993104393980287602126127878317222286595506365790632511485692341345171215503594603456794715371728928701229570433869304766956007047904908733812558963263908830164658150847164538783402115066167809332232532516367359007302294195773155088176746779362355444786691114555069826473111003741557603909123270739897897959858709753000213958760420424819167601625988388694820867860591082361045843689874284895409311698612969870704737533795956351402937098174387273530129190909691558639646446291463326604560421873161075990167199181281551204068068297990126382212571770320506223795654628401795291063924187479864744417704889115315250804697159264837460375645678534050941341744915807071094442899911453902465070843146454039105622994989582075261105779844357843627046509571612971788637482400246061878463669747724701189088515544129537486288369124094245799229778068464435710715761964316970549531265789959954788672215937975990158903657246354673975747811229018594591421895769502943969087032718195762977492203841079655150374531396696468357497077970436906291654417073428294292804811920583219284243283184884170851158732327382676915517748555737780190377419109686488754579248105516023752124383978847503025380921839330383556339434277308988565834669432386534138587031900727119821140605233871068951538129458205213427682568034649055899580399001654390497980306658969652096172529991610079160084137419929883492749412403218616003516005669481281639033165418746715186849001647521929795485808312566269989745541328385016332436422808666442456077907769469999848853003133374742658178717999752778511923850962887721462827371888835397331074615318247349622726580368169166114471469625469792797294019552128567923551270519417158607642076844895965073546963233131010098886914959634784523858308475751511411597006194572170420068503990907581051652031808)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [295005056259649692946291781,27666464563740175296339029747850310,22717170333582096533880294559308881,28558900509164714133658722028543092,347239639306539948612644835650132046930544993877220501,309521317301386068491066518,401528424301389753407702834582750732446737197892707210337119231127,155538499742175933069696183466681719961,295005647204031172940553372,51426676729585728531888565707884580450162888303364157710392477,20771604154251276929176833787714721,1214212566070311123049417651913548163439780,294999743326995349807455398,401532843282931743707723176618742537418277176023371277889071340712,51425107286519105383074411357239346773548170461800342907116716,84416120086069619604328332739973504175,277154422952952317414041030264829402289,51428000650072880702185812440194327454058791432654417671380146,421292558341810332291707565871223702008596755352036894421650365621,6056952209849742064981712755247940503637586453008948518071,4129922732009881355041239882936,35274372417458049735865,85080896402647935396644543494769073339,525619979148477,12668108303944599452461950083371580066676497599,1248232019289429416760264063970893321652916806067313859,289640943792156122788412547249197465496622431182172891088880786630,822207278890552744608516969918603631156463,288967807390610255246843120,84416120135610190766262119120027573540,261155132878085723250515250,46773226782772605764416787610702635094856084118842,86599681677824140808476148969511731709579281194301,210647886194844006501148979438697004612555062320137759986931064171,25312216935757198652955678995076005332688750544888551713660276,234619127048220928224491502469831613816,4129916686052077215054167694714,3154649468298633397481916262699253633854978595541055769143335241506177,941270288160271507198598207878085989835500073595726752432934265749328264165973389,189425375231147869802894231218145615252,210649694588643045318066657567131835441308818701957229189955968444,295010369642523277441129918,14136475185764919288861317686437681760900019970317078749448123025636056552,14136407785898251412261831018899964211823335877456022398016920266610433518,1897358341594606725977543800610325115439588523308074806117574410124074197069749752,1725627483708235729895081601509048753960966998097824327303952889142783]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 159944583294426866904721264636545098516610030518583056997841536156766722562705312723510250018459896303885665868897007849118104267884132352705905980673414191859226752489599588943391142732950074804250343191607567349385200011383433356155372017405049759599825173873029056808533991098895376584125685933473448564786433063722054380367576498550391126291437011574623785092770457378382282043803449347126637259091923025407503009077220902188734310083605256604913306739581605209733032138327982633953488486907157494907503927624351880610437907966348950305840958657650649714978741021249909392727652803424039234150202675508624268036081013347566283987403168955273480692876601750151403836424190287032840883813149275918791364773211591374492836676138757062689234246520336284151604568465654504428732353020541661649426647915823655344146704137551930021022310051570587416770423631602089152244276338074889140942700196908744715361989719275173519804592267438861285080914654280966466196382207535846121932166743143802478680980563589811158757964462751299843267520321335764325798479092249853563585339039391837060499889109257189400226219490783650107839781404785669086399235740554010913989364925431644720439068255698832322225942799382177023879292379448799815371974120575516256058397341222440558961937072046520074953848866763498285634634828563625082144982331263100071625903723111289427598631413380794477420258437919704013901951655904460632233835297269743465840391616715371180747635476052292567003945329705513674004511855962428659180856728157255169188380012252624741125893184423471865852649830061825313153748805053508269811249899958292643885071968605863143016915364344021680515632734641688018184282158048257363571393168144772760423743751134486358457211193153971655395118462458505380304145356411456111994150988341915852901277628909898415029730326161789676357532257016976735619396227203783550561664175727322002958376222252572689532135248303125167854224485026248477297840718837321414092337902248596388997008383284725515093982554476870626239784070135437024624790377461084575972150507949308882588386699000650276732372667143036217973667673057365850794399399930421313125697313047815662941507581900375792017837047861235856160843821337275697104146424547519065420562234515792402928554906425631132897769114346934450416053058441251463759563051782299936198435823231398467520117047799159950843783128523581920167992730938264184335931629457912782637942017214699440368353325367618121088581843369978715524508028341112702799570578222268107980500308089127848281093765428672472025747604943234232615141101635822079511888709065299395941183927320456203608410014578270322852361424069460274319622851612855641516972385843803122128605670876782522556836661395836808245013344833489538264935013518935936829174874591165909432728373116099101760209068440422037100769919892239452691936514306213696347137164550470972946067475849947060962920491392538175962667434414967627900800123943032685245466701774089787386924552867452510569938684120)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [309521022099574049157307924,3367337155829698736951294287419,143572526677257799496838896751829081746,20771623995146403237001118296858260,3138898107332646921866508248865505900771606920904951062203,412262447948007033103244989,10304612998245521277973545699925694,51428000829678645352069894930979451123904580992286430702755522,385073378728177687140146593433565554582180179777796250113300618972,205711372620981062750680348979785451646118597179036476507161222908,3289325788390779435151745959304300987922247658529244178973419710832382,2844587125199175259042098140137854218479081150543282429792,1017766366024558415000062848292608636744325694394884055,23302955830307481264599669719577276993542538293696865573134326,51425058246661796782563007707977612710814452956518425763143671,15543204024739209750135160197276456678830183945050563749090502743916571048434868019199]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 62065321505220126640549159551498050077563913535628068126154510790605840266685666624406039728561102251587967690078917948540883721774733900079655581098445859558750482435978206483586282820968475063040995660473048982747563694799350077020570516460582223811841470197561993511694276719460632059746386494366941199872361137463646726974873873048978985883075020587082028664613570936296564319824626260227913032817552903553603298813369950600486558748397648037848291815675235281648998762388746081306871032343200291472685116795269826655370335039322216189007315740445838992273243598144403501474459262127944530571699832397944643644940704983874889427859138818003068488459107428796940420862683457189980879606149741882473220584519803890835446264171981923613977758335657200074861000902574734236617438485923475794784294455625061369207764397738542930110089693005075694800739557375677671265823435407255402330876486376639086642275745895453547930420666973820536603837684611219558643066200306287986342118068029594349373277684419797510287531280586439965177620666098436035447231149200038014351775624310694189114735194808564111870782865668352402990370899722202872600501901189761174634277056330428813837623741034824683254733738136652104062081663000685818017376796512619189882170940122845781205544110488636850602914377050186501395944702673570743765590590084683651397937461454064058305667907476796251449771874365031212550234431920979126957981030398023176380935260990784007420944253809048104320244378004844384101823481326833855922658412959375885212705210579389566922132360679991121477584055031131043343832961673748175210038359042866993360632361255994190741331469924555376496538579759347899839000452207321941113415346888306144048069620697235124570956520226905103653854183311023097264092777069249482585240486139663917826107018613841595934927830822967147871438189064367625422473212288891823026592822385821314700239912815658348117036416354695815809548777502251034583818604291605001728238464361832792833791177412608755796698615607669555430355096279411540113264946057484803166992823483507066916248186393404752802100357445924433803354758044675496432930304095224781762159316630283908669964238459865889665368636827794383010094800372025047287108579328059730178986272712687365691461109184600775177395180171358677304463743673521117479753943593111459001761300885974542451158408425000420867761021371407458244319437044486395376364731778137570881563562864002678348244565451568118254871345835391599321335077015786942998386100950241902838004001996150824640139639768612524058035712197637314936938265278513209402682940847496541017711567220046210388676659195660871427794847223757913384381120039876318951155875428439575061733557086652469525856470411966587694525363035145520877785650260313971365993264160709659008915003919166832475794737044273142309059531393404754371000328204361702334548646066317391841)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [347239639306539948613537261672692720429198672933806151,1344880994886811948672336857882233263513675,124969809334626825328578202993147977076418531876942,421298182894702415805904822452833351544916481798058597981094568223,347239639306561728014410456796099462671272944389972280,766290158084226965793994353446732177450313993910083989,374186806807993683674964157046946038672863163820138983,295005055827251350549717485,5709622410006421602101658200946478297626862062,14814243680106471308317693107162261986766236569913341810377367571363986409813076238847]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 24003488745414750416612161849808162046693891647725663391345479246317088389344853099213701344912321077579177419500887498250695253186689244615023437102566173121144710466229309596958460858668979802193938214676045229028213697607127286646077926635502528437845059862529684078312912421795613592758577971275414945834119970202030950997635910698917020534510289592174006749953237349852406085991559000153427151387284473425727108207291314113850377484952715322262751548924447709462402155451681542091293148601111968554350934563720568598495504755094449249280587048111789622715040210014971330137653958309344645843151429603735946783746564161736293117100258545370075788585903386709945534555414593091484892787583479653475683180752989030178723029683784991769343599590842051002203917686565782876068986445538075582821705419442549674861188566664878399023215489873929669822324999396438888492142047685591704073830244724356181173903583076062044633965677308221449174682923599147563936929959547822375633515581751969584527690272610175179494782080122154533120336167308601440706568391313341719340668851959843401470662784089513089757375774076048061127890344721206111103218230369786883294990272776371330246393589042771854220767892507127831196594725059510573287978562483912976552316501291040205478262715329178123930147247943456019035515140507038325129083698336049560267262231175978828231958987939957705746517586973047248332081304685291510243479855677709002970608896410135975964900084471593240412528076032267242468483898715773881137801730983483821605752408050398300271144521497040680000723451958811281446274474068661915801495600465321623198220275194144935115612154218634144879814620847360637094505611004742885417996161934890990900585194203803619145433486983007309746867079144998288546344049194452491848081053198219153454209604964807076072741469052767076055464157786090628476656702758016383514092275201614997689541508892871018703739776847222383513513883504913358103905959427018785281431082519421418177925582907783110921529335434283076191175148220693822831649078113198764515765199613637719590397899991130357741897326362151432774158522714420149034641450214094768852811278215416473726695437072163864692321084420409509946537512648558195034448145077908904276086383909933645724960022101906768718542337629359071434785351039595836509938087884839910794078604999142145595092627037171253056554987847896845161912206673106702411574971672609434838853700430379308759229917749551184242972718150877104781577039276619855296317400710617368579159791606155950076787653844109344122443086117130773332661473284568060555174865432950324046967253640395606700384757568441086342893324450575354357723429554341970847495428316111491017673353381600499816201711645993590666421666179983153253493731740875352863065323575658036656544220316465934995403706539511616007584055901976277062328012168)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [42387651282536614820839871577585640944432818283024,227305209928726561501766276,347241101120523829230661239003542710608711665737917240,93547256457698592356981539955834224057236826645335,83086567571731045304679659947925955416,374186806807993686333582576264332820642108094032765886,3089873224571026917380055264725138035205523157016782693363,3451182565215949189023450902900075529919981344963843418455546138354681,46408074408124423904740745705822677702873619358719]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 3473745057328536812519811647211291099666706141330308366150121203380818922341181348086436209026763692288919322665622305774001192021058062165859786326879774744448193893076012411477479502180879985569531337800641551287447111175503471634945666312212371017231660868159597211695506818099361871064501824393598742402040711525748180996718577240956272239708892315167899137384209450870196828892307153443010096284839833616113805664590947770832277445084301502146185484665183634962675433993691923760176044414080430285564004226246542441864272094866083599283967582840058101535749891029346940476805210515093226377227304121381951588082112658450531735464696448268665110316734698962972593370742676785818581965404319305937807922972754537535963212775244694124334998421040975430694648892680385478910428547721357192550690595644246425290717749944238993891553795411523589523747213751530137318278049448728844541554114337488500454882660487070709370601739223713595418000925778689959830737615438292906677786128593317081295945544188205478985222375286751879572870537622917361498085200903327967788997389137877345004837602006992584259693718195769679004704311709380703523554612525477355880511105458475968964609484707467447000245725503287853455107700864641926009676969731965903108338991273203218831889294283788228718288038624864573378810186727905910955828287075093116974085938924385815884964891902668046632855324191403115737756706928764920880788926442538716986222628663926063080796079383343247776615391936074996904771168333857920992661322676699128205386619485322423161451967722304859280339263251462509976761530892640173608465101279791713816720267501358159261706890050255307131994840879987133857595763423989744718506168605077596643911337987610448758380212965963062399343338823407261148824083593049114411529658871296846666967563822711930330699056087435986496449742032086621859324683773321276447919735621951366361499961534477868054365117382835993766710696763604570255192199053093225531965087232214749202289419403882472977564180656311129248416386781293227738388663542481372155798565351350865407758611926314059351394651477894794374698976613409233032742569908932185939291719740848742979113322066907575517109514686828773680092114005023665073156683742233588939000707859965604530873840909570532900157639321640371822430718833989556212916662878165160890247494996775319386110140133812001464874325858412384371524939696180189990761359368194526273265753608716577615001468640669943260040857658460311252006940067531157285994880571636200914818505014932981377778209600647212128702283795373246771183210787556739972939239136872349970216879698856037035940695075813743971748143436314149092803153345397087307919187407340857388662514359350067055320651136965970010100130706140389942135704402752866296653107424103811412334642427855015207802575918829042314120739676716538051683300491223861176)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [42387651282539273439259088964367610189363030910023,2297877869817215028660267410504,2198845085706867772596064838734,2198847497065253061516075754577,27156273680172707112030,2925361571267849408200290045758672444252552405660603679219464297636983,2139382852078620761445294957699,696981374021653709053999172216907112539346,84416120135587221175743495349910627543,198285677812033142665962794,550784800597481906486076988220386666360076148251682145,1214254436833060366877486708486755272648106,4463129911874487832894739084621588969969063030464640476592,25713975966750600076111903912550345523376859494194388314744258,696982703574168036743981461126198185715139,265981981503163293176063429,25713975966752061890025001809346093374694599518918004827612643,25714074061439761581367037140552582105660670654596853480941055]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 91641787754595500896928677204424482527897507410611302884256466863203373710791300762450505270403905499597784459348559281651907729394931143743821543507268307549379311784849624361251597644859839216306035070593990314964205602018768043859243168499374871061191621333222843678880335406113778558570743645697796225018516904105579929986158905625177466689323970642063454408340378321893448844093454111600709373145725860334966522490102532312484942099848033503247011904810975483413645703950834534784334781949952779700111244002559821151723262410268902498961934658855632848216660588696102767369646945192929959228584257441407160566405868586724241861925050663698829074795114007083341053657641077183975754150719441674634093332569628045012961778165378455002452194374041366704665548480257537613158407318204447381807234071549599901148745347719946299601805296030682342471923130917219608889295469291221950512715915148603246703925152078422075380768322846798124380573520103953696526759849027148299248487731968707852988094693159407018676451468953431805992540851083282298401294412523075421420868058692171929760653761035878068699499351949286196758079597701407994871417060780270604534077155558510450089425966843350346980015647729905321286477552898969390703932288845119274317897337366673306758447107207182595753482507088607272330443868246975694766067998033072417815558136814921087708907249016678702123996014827575011935571250378294426063616746384481399676467593313160929389035761434514218372709114610239496922305118433834307254106987688598161038294449715202496708662752120134963481432336655530007157119131698811266701055648744376287967427300103645765810362927110323592205453578648078315289813950551536933483280403704599428302854583020023520375134674519304291494526400988424394523513314231706043567789123366011205023665083652600523917833437155776364638601317615392134882241834804565953714221014021879571551631032532566726183815386673442034576965711530706949094592950159411366477332585531987732647398881614378690546053384632872992701390194340407984800418735451298228933990760360653600722378299216719286616970464624789850513933461235116029988400578268502798830110570125467174349479945934546808176292585224237914043741871680499799677951825324250910015818909365459592500030034817681167027226897977965237943067138367662847966579113316993368326626381342221428732213573035819167949280045489852362709573141502832474776202628150318859174501779807744448118347878459261766297497786379200678826768286697467646537250688936078706419965949441402164627058831633016303095558669540449348516848248293960260603230939687129690057571774986307438808983888132363092013822231955040002086342976554257950463324271165603270019611251429999392406462754669830036359005085644400785281715736557922603607139892533420138930118465281181055976638840327728221279743929884632685077398107927998680405633158624474780802212165262958227057782924669186742980)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20771544752475597644929734483830343,44215598803098013546025338244303497091776216950351,2476095290095274576570725328471,4288302885413498270775617021558,20771604043019327310904456863999664,51428000976329738459123140216870003866144604992464826239968955,359221030220169327621410929559128392148024727823837183]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1928543875389603605451345572669639143255883836208852032854564321007432851860312865976631362518815156451898473836245095917987470462348218814013424936437818583432104049428247626855254163844844821570915554710284375438141237538558078158045762378049553044346508764419810086050478751582531835724669382264249040595879326900767664443138274232634569276308840827654378705517073036346779652953412580223213771379428792879097862144604985642476268802053606727874809118030835651818056581645954819329696893065279955229739298791785065868530419526746205703817280651775058604901546054031170280947787049945739036397305020287884356716632057611112005845912892131345764283258420252203160001061981259074277805871119930409101730130561075190434662340303372652185290105143772323657353921322330334491667505149316845657686153071102383511479534578264889057374299966768450387263635362833260211196566690233506583736227208303490221281294686333357880052594660312553678515286142973630442662477511107630488000413946958092995950457350209232943451371859182079497314874940646699757851354979334156972153793701661659247224816830626040468088114131603030428607398121085205893921783558568275002073129896599618510078938005689308469971402775119771675389804684007570096705740853392148502108705845871674438615818806419855277043999936151494124994253594864368837091583018977964833748696492342302070752534165902497733180075900035797856980601245439871747753232147942155724202599900418633680444994854441494083235082217286320051980780662274358989897398849887518701453107071163687848761836379592999131521553813602297366375240584289189712748346464825680414904308650819115524417424767697612435189351169305966550795798437764460904972954799330460965298261688680928607717415557732684344871851242246692717037891304272355391674391149360790528249494662948244841828740425824829178197423295360029411178962454891992235301654570843419261353883528593439859943910630493912774907389325179863104968319820426549569037632984977032170036926213691886419846146186019082564337826932531003820999207594310094811321190276356720820159900649636166131125339154488387067943103479202009890772882307459022911427629028374452245414646597386656873377619698130630808428909234524206376402437575048046949377272253986687191440351908572572121761103445873155149554071739232910592132914182390966606113023262919976683432656423556153497558042964689324657947096077343202861608278689836442364419837768218122784185831103663233531850666757562288923583853483096202228502648291030805997900629081430609337748080235954025766018391822258229924272870982674470230299533437881937142989789342609146186230740750994195450221061940214082119230107006462975795182260878189763636851739558534137915605189790590215931921643997970736436751488787918897960363986156811694326696127589761349350403219423656570927783157282372723741235361011806029709009457438)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [42387829726626443673345070774677237382746062055424,112546777481653502963762702923876632768753024264195,162180744597126237475716571027415820296,5709671412660369955031891015112521970000488457,294996496465969952686630923,205711373037834818201488309260078324624506940227786011981808003086,294995610878112840958044177,1712162325540646091585499298830215696626772673402342728795303719856155,2047282951019700642847627868058064464406558,5040518369665793692715454110888896775879976996,128620351630573748646313157450943194881917008504869,279811905220483191107787495941193787441,3050424501049698372586425673782,15903231575286415233894889966692409,526587172196081202533397087196278360589379774777190413998800562234,263306041486408440020678879382796381904201458288195669247056799803,85080896432358496339493670092348057727,295005056259504555800029312,152369753171853414094916466464456684965921762994424,27156273680174317988170,232502940620031327911723846949407846739818132132263202836604138135300203931984,3496082921243615920857425439063,347239639395879043683818384685966029611946867000207782,210649694686794599682518530399632030251834388699476643377182271959,26946143380169235247508879233528532445811870511642131341683119281515653631]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1380689316949820147994666650105363161316312097917708307948153645531865344807847267471444830850045020890237376344896295708338785062862924054201217749826342483122178239806235455596734368070664622216724474291700307738500709097942207079078503562265232886805721635798052417372526008159601641037399338313202751044278298852707231428153255369318396118166496253881401680847991938619227450108448312525935006249404468375135249769218917542895716529399356689150161941537223911103211229045590373844424853558184148248723000028418047530124292342847447815318172417655127027086557239670116304765995248472572193305197000966632304927653838555322785031738024103036244662056711374312773005521150776983848977280557993770390148982922379488123186103713370698104318251955895794909636848131502529277323396011959404374687032578520552035163863894134561474657380483852676202242043494540455668945615570575950644842217251524884014229690434324239960600635137284501967113141357634453185450365243388879456498195205081318940798354482129802218104566441695951322238298926036968517047839609789583907220594170725950402944663827547265000612155364606536871074819008590008317610531485464466282166573567983384410178323092241978487306651184100610350570323636353633846563961443759940464148514316079986832899808670562122620007897232741588140404236076555917121064739094295445814844367491444713325540712085809845837269994546351305532768860490967928511977602462365491125345142457986200173690328653903716059465911396443957444125113623514364350847898049766958201613941507585448269688681431432813608372515754399332077103397521075349354281039677061708320929810753630657029460516941801848590566287088471967796968742804074887147847037240962528336834333855596310153162035736616216457425523331811168704801227051058583114950321783792436781324602578623781979361603392839011396852597186953787123294520177053475681353594855553599170298099400413251109930550445833848585827128710880678778913413756173608318031028259571664997416273663998159506965893238772129150973170265647263270482087710746266188909517224549267131406083869050641008361735282055885870205865087294965381556080081244435026582231275470423437980865007381404481899382301561863360497535088326478724993864046114843003214297257278385776846094100533254108416120342062600383522215057063293832698185572819399986282010836952929537195223779694376095634029928635706727942205263989292890826509954985890103041573955295493407448641856615336123544139233036176890132879630846580943918865909692049280406406194519337367074073458270634137505564193628605277970307899689506621822164368334896052973630813981054660285039203643661466956164507782968905727629338598440304878686378457499654097155557645691781164625364762920636855868943515833551947988563373670206852123527515804298338214994079443736756466796682815845011769972752915394502170705636331981680739234124340968052237422183189912156742277904546248776520248775252284)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [213351479155282403686107757792408136274,696982703249649478249851419846925911845612,170087853403304342687300009905665559794948147204766402754931428071557615381315,2159119771468162565584593775432,42387651282536614820839871577585622927835285547924,17606716251562299090001936396479418,36011359208764097850299,696982703574168036743981425088598631246780,25714074058446606228113351287303743728498504351501728478784494,25713951446823408035803271399025967129988442940252274735836146,3114378178678882039227844977702677912337140012375844973557,210648690252365383449367462183174722549320128886813652629030824957,9947319380425929758629017047362800090773744639]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 381306678382219268215387507137758543701548234449159702893326721173477141970930404153541603562548288972864835406673542029015653904378407761149642647151750800522916326562026269099314430887918398284590423421269068340617505407802938065035964623844163387846499586931054529274443451010096069851181878116503486411111175190772770263073909649321595239413515715666134527400921467200343752936464861823735959472408640600148483837004988467878137372673680534846515373248593728575551396576490078821125232318939914580234602882130377554584955487120396546207744529330160514736811498001937310377522056559345817401119476845207267582806145553229210040198184092037186599431910170785184208855236859128796852717488980129023749071041444677906501658206621289312021927320711886811070800628853244591135201568219081605271131768842861133920184280189467262434477849168434233094613228521238815764870650771737491765660695268659245205852630989024226807929963114724732143181390764014039090053644365219986030629453334435468248092661409168946462224563035462318323138035573785444470225902319549817246625694584098967743289720027203486715268061947860651568058734347785940673356061899884416820768339171386790127561643337620093341930533256809501367433043981246862908407590138353198429974948465251021223746955112878386721213140488200082646012204205707164175684016405014055774602387271891027086517194923976710825184529497901862388159270032074922231675999084596679658229257974916788851141009079087667115049220642233343128493485726570155453699567581615883003126880199246337216990522190163799841056364757189577049650780997577654477561983139865614196737140082923929361290483306746663101916704886250174709825192815985467156564105550310268606770671508687532444772777317036851787503149532472610695900766583733270025832082064544568084172536584017417551775849932554551573826699665243536340910450262485179402498301893196485108083817885807524287753729067516913099844755178612991279367928661216176104580335341222000412354559974562827405530619803099853538452931559732922004275611319949100626238843220371781308326427316046595350646736699769234916301279431398292097332312732130966816100291544767997804858357443548574109693651887666280535694748473657668067534260983985892417270708966264798065091366233962043363403585460768029768589920937562484351744556294233508492312299314707799662193764301673742941886652219848949534842405012517400355259218034926096069508725147381166821489045610840838710806608402057470319019907891285554835651711266075886653712901945164347697113352202665253616312248830053696669057948544718797518437666010367858653421091816343890836331837500942952605642667681968938723147838116121989175583834220340013016716685749343348544970031895199253825774413637925297920495817666926051840557050321822995486371609191032541261804910178163464907176824711599705883798877155878263805393000035659403369729903675811480)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2965908460113579309133963102885615208741393961405363827985671839673423,51426627686735265470191409064298565102866064879456897987112050,107432869283412245751469235934665756277497050513700637988008252902427360122136362425642145,25312216935758660466917780211326678586899955739903046386838860,421286932808151038562806136517450831976832477615781378869485530445,383167735439865979877403231204613420331019443756461400,3138898108794460905747789986840729208698238335228872093082,3138925054500148375604892908177989998808271731657166941602,166171350073457306536847184107223805357,363682221266576885025691168643312114254431595380559763844050349490,3138898107332646949090426992914497847179225740121352039896,3138931040810854882983245870471064804703520242356862971356,14814606807714503320320176766207299760696976186024312741671903945078683841562709454335]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 8863837714350876714061105076366708126289573346054526345933972688258540263178240080794964800040125863042859586887126385702334827122496146143645426982429083900851019381027150350642028839319982197960306244539368682019779531097621890410735717749949443048803696680913211423291269679233479387707909366847107246336619420174786421029615803510358570643258908058613483456217917328205585675094995343876822186296836092081738568628576768188805753754039750819459360309075103562013144562316567352207749705698614860843008640138426092199646513517127051572943402711242929943866538236733576888511927007904155791326315939976064855457817403355844695990259226524102600338290404358951986168208235337167585444756965735952128038902500818266154909781375665819444696214468310362290058406803559016356060159366634236496909742587324179852568821158883635422052808677070809851161228483500498333636354467888763893017821980578084612297443045252406321399895310476642689037590413707054577586055957537500535151192981782590274741725616049377561169778015451201709585860563675121272022817974930432876754407422852913557146217330690260844128137074985607030735712399644645822421001740739803864570236081403420406786168295631901623245905931027311288467217059769866208171623000563121089949590057436261333942666296259396906640335713134098043440364221265431213520339892324746327771801625466353987385493381072847104548040021452607812391022832417976387558333511489612215405760504274707500238855576841251736987130290511562566863992447027347985965979752389699479549540659492479900886269586595459543936253591713067779559256854671107960258178279940034243813524663723855502067830336162116334210436280856214588119616590364135054460173218671890548137885316440576703716145612974628606432013913973342199061689618906866060486933465079825217702174654223757969508996961848428360485382771836494761129183297984844769847399307113432424522085596751111144407988897675599887579915137114499525830752545433439644658903338317505768534486035880516392375501657343023690102077015127053743374743522185005823050306681839883881447765583219155216692480669401725753822914644471681491758229320782713478324499001487683936932840561204600561729865925854735679847634953009625570124897674952194994453528667384292210792855413153640783536491144833069624420105645097816360919578080202601437870882627677290033444357297102213256856124710454947698351238132602725573665017564889645567891119487450266431853113277275007178856658162861270186517151621405968015168109460680880160304122372075354134814716774223027945511481713966125669626716187412884758232488247686876036860787703131922249205922744732874408981165125318798184732007017175159890050839818283966149435321305852134838970804429305211891882096557248610495692364216799009088958281196053075255203804620623512850612032936209999957964745714977)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [46773226668427093652881786701556992373975075647173,45677100440428916464229023077019780109233126240166,359221030220169327621410929559128392148022528800583595,359221030041725241115790841469776018972732675909611486,646565406526190627407744126496072811265490230381768701,3258398432372585272773056294911]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2922105396697790455178807919739699342095007465555539040673815126297067745661863686774599679943944665927678713157391543144385298410558246467825741868107259115305519022943932471029351633744760070243487855842420025065044490886643405472722186433291798982228883138262073817515291653431960301396137311154939867191483553587398700361697148852828139859421743221925253680621594903025503568881919006221049542968333168385626689122559443833196140210715393619721078354017234877678256563346389772987335733279831003896636969532596574611082469045870406891731208286811537124577085157331693197450742222531353550013459632240075219779000356229283874203008384000916573274447350620569508412486484177858013809604934199568964148574144801086801705552958701337995912364021601465652338572704290750206905991796907535366328585037488637784264530738370858918223091582989920252753566915528700913561488610785126043526373520539426768240311334939796334040446134617973560187887238531196738331051997630593952545657931801356350032314475209124557382599412284192184604607706829735684509269415769550512033515990043969366717163883734027600838538867546139065304335288335886056121541248340316714503301247873356381494961460559212177050913135096403482907326440283621986628895108145385555066173125120271906437295971662680715961447343886796160938107443828264296012996744075691275230479391663431696137137846359668144073801690578178463164773650722764484199749345081538724837927670106851997440965489749836440133983424510449830937377446310089131012149891373113503408012330628581421976722939967535412280220130709101182596957748191518399611249753550189712797053736238147121687020452728360292524409460022319420672455220148149782465338287471152152099949975540224164817453339736172897256289480745171207947477906907679756407048633159234912106265903053943028790580033480295697114312335477803747215889022466355565478938454523805598658599624615736524975090208141414230780370832486274150671137740638938067125658553918668894294662503777666129077683467186497831762519517092639174712306821163992881169468566459303353122015932517833359355886633540257146078213523142526245925952752352839577894434494984997328400992597540835141414592954381713758210982116122015623125493263637251245038659086318254521812510086365806158177155125882013516932059309647633031445794375450728995431346618098816724190180187550595827139821137169603045717445402078462476170804468299319690191505619821730204147332696933002723160854536970780884085374915333626441422807662570896842086524282118332264778217800878316935843204382455042300670342951614696847168595079437614328957059977941185377053755480688523027441351206806986867106650575440914271482845489211098628159882017999333262245052817424717430157707730204964255210102743240867529699984966367730786832437526740680095304)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [631625224389681440902350419425747972780484]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 453 s48 28672 (Replay.Compact.unpack 453 28672 473286751067947118513714484924902469345652534008590314641784385675356553226215619664713007405502599400691164040261860641128715739690739648827644678277062541895868697891763042866666342208355063069324051589060508471002676234275700960355962909116615341322048106859279944242096487507748021737073255614523685798918003920555445141778618719898908040753046922356173385990883085242632266127934079331217731983624724974084096561938227745430371525030104997612571557954519926741301513438840438058963952376544798700449353722865941708643512856025633845285185460463390581906365433766693732245489597796993115092522985246160079252163057484144187860483621729050019330809990916001924441241199538682507691663530584631002793982428534667731556147255291987177616183185158759887459069598950156672454288535022346105417118210168835597717470409303799125378957890732843787168231884274984577664836720288302544418460873832815710311458662216718583045896126813671055691584219926013667664146610644648166141057852325689882856981562568848599199696925718094012986419282562553534645500676799610567711508711375275336916045040146786933808800459623662632345388901141363360606637104131156548739313253947824474934394603024113990576636916722057141143546062985060393518538201891826612043352568511968349418710763691311974892916840722530535050918777357192642774341877059839311894686363329120928448151947972565991896340475275386693368291168024517106538780905034765714515971216386131007154310962471070047220148419113012632443205416808299451502441445355640633800854717099215627598714678125981233883865440677458443155623420691482054626031859422561640872823013209543819167242216571957648818965499087537681067511314150714176518825820318122560881460676095625412131787792435921446181946065761792733024706463953645893164540552915180954211898009381883761838085937225139003420821233207414057018329316488529309710552966703501580038673266343956850874912355697598631866023882915473072781981028723203738890717300545795984418947549663445775555924698397765812098684964544922405658958988667722032041292756066333456616970217731665400145070715668621390953165879562303642962586813413191045610325502691242864076363229873279449560662655843344210557755069631167794170755313987919009368044621817133707526364760150531109411702702804512253617869699633938640640154824044640751280349963348478789784207575074088282931107645981518526335443092195834121359681367429187220541903694099624186845514434102526886312866854248668206567988895182580997)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83076754727003026866831260680454144 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 29124
  rw [show get s49 29124 = 83076754727003026866831260680454144 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (83076754727003026866831260680454144 : Nat).testBit i → i=19 ∨ i=20 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=58 ∨ i=60 ∨ i=85 ∨ i=92 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83076754727003026866831260680454144 : Nat) < 2^k := lt_of_lt_of_le (show (83076754727003026866831260680454144 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83076754727003026866831260680454144 : Nat).testBit i.val → i.val=19 ∨ i.val=20 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=58 ∨ i.val=60 ∨ i.val=85 ∨ i.val=92 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
