import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,310099059052551,327691245096968,362875617185801,433244361363466,327692318838795,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,464035519238168,2911758290802637288882579902489,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,278079800105610851337310240,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,420062571368504,402469310664761,420062570451002,543207872761915,3268289863133344099724308058172,55572860989,58794086462,63089053759,58794152000,63089119297,63089512514,282920816622902522117689411,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,459651433074766,490438295785551,525622667874384,459651431239761,490437758652498,525622130741331,455251237245012,525626425970773,490437756817494,525622128906327,490441517404248,486042933760089,486042931925082,490440980271195,552014705430620,244119770468445,230925093015646,512434434576479,525629111111776,543221297156193,512434433658978,525628573192291,543220759236708,239722258862181,244120305373286,525630184984679,521231601340520,521231599505513,525629647851626,525629646016619,31947657324,33021399149,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,22281818233,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312835670162,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,547622563254424,556418657849497,556418657325210,556418656276635,538822176313500,538822175264925,538817880297630,279308438048927,266113761120416,266113760596129,266113759547554,279307900653731,279307900129444,279307899080869,261711419117734,261707123101863,560817778692264,547623101763753,547623101239466,547623100190891,560817241297068,560817240772781,560817239724206,543220759761071,543216463745200,279309511921841,274910928015538,274910927491251,274910926442676,279308972953781,560818852565174,556420268658871,556420268134584,556420267086009,560818315169978,560818314645691,3723878398533908750322635641021,295011697808224143180173510,398064284766412,398065358508242,19797929666750622442888318721102038,468440545136860,30506893365331175986269552153202912,2416735833167861125340178551010,454574999821002989960433892,468433028944106,3723878398533656513547049144555,3763492480381300689685440237804,36011917996005155180784,28883389355891336869634975299932401,345287726633207,111413072120,102286266617,36750057930947762262269,113023029502,102285611263,86176993537,468434102685959,111950074120,102285480201,295011403236843491831714059,111412809996,236619865813851644096680911161841193242,32470161148251430588700,42789360164889935380605789641119285159788815555021224165773662,17282603826867026243898903331508588,295005647095979992025796973,696981373615926283982748220930853237166447,3525793483219698919142050632050,1938453072505124126963317885607733932200307,250568889313218673551303019961871634807,5223346499118250362749003457983529782702322533960609468822,297431763849446150641553815,3723878398533872666546276143512,3723878398533872686337485443481,3724023470665244109966185075098,249909873983393047769216939650610631067,19797820673622551787526058064613788,2416739461273719718727813075357,101210689962,33207976841616005435821,16771336546733791791863159814881778714424381878,2139393737724758612013144609209,2828570663971066298,43392550526511827632377476233428928064207817088741020947616217,112486027738,101211738587,3733781915305948501027127824860,28558900489821163078034899139006941,28558900489821163059899554081837534,3477198968457204191,3763492480381300689685441286624,2069153403848387370242970064074012760347105,110875087330,94768959971,696976719776319439693567222224401157886439,3723986006510153318635075801577,27747505070471363116819264557584875,3763492480381300689674971222508,3763492480381300689674971222509,220752525415573611556911258590384525594193003248365845538886268310641478210047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2917124280132101709615515879015198695382142425727572106791326001693998248910317382879650113730020973994489877720496931543531648620731294872628867995858211169788152004095499208643693175781042398814429900669965678686984185797272664718954581753371476284018519104947931447967888314598067166155410605495461640138298031901725781995960543011521874097740752697822140732109283848974525058625522460861183017725216874698896494505059607236176870206374575794732646861706773791598509564650260929478527973440388264297877741719224071545196654507986746986003944009298558268265587598803064448869322137065653273031423555668159234420308836645542854016437791178041532186205904088153554784391114117953343061487156150569156556628472967878667314478373972380791279325906577966340323447735994720808612426960127238708071718801864722383036065549743224258163495880959511183641731288850946602471520722898697864456703516990444278295714242501472970835789807797058538919579786161594537437718486135620551996765355690047174579175123641025147693124733391370420169837019442364869823250818308555075111675703284393051223561569818965204553063584331322443488698120463396887701307417975829268569365052654609380367409561482696367982877932744836535645087598134535600360768260412417712887138222678800448120463168990757737065081483772047201396594320584857289350173549295693603699279420045537596100082406597438709747221938751036693130790517469046472388558393218901058594243576217690128985291141636414732759769775852609270240354440182908491819130360364208362979884674898272646366798221181854557522273945678591316414047001480666039884575610807119377954366142836405137547370022150498577927289966275917710521384000420278045539939691027808775069994433466318317413983981501244662863770093050689898882259888206014029281734980214406160537319740629805876940206159060883214342769040492020119042145787119284289091742329882664351866220143778708424976351631738966808237858022395988610644806778900598769750908221801591828844292666259111484167206906892654741512547085690513934648895689666249801049491866345275610535245742166509339056802993542834075193878965055537867803983953995702291013910809624293539680056103645361232014296750738985184152128436094890630394632893604664085835772816398282989183958282363335132141510535080474641378016814583065471863776984840882741146133728802610430381814877189181979435796774468409330982200870595302558958486633017324822809901966735941700913073573451677579208142665585768017596364986508684065556888397537000097393715377860202044574925583471433346420614674996467473336070081186294789614327910280214853762730423164938268440011291614134928777538613453047541681112392731450569239845628719429395229146140199331667946680293835154827825407316152649896455656726017372777830070900733697611234168327932816618437040633382526496289062753735476542184089553775785933154455434013344976551344948014782408232237497895232669471924597049767889929063683109455671426839270511122803156102070875592902236236353748989151761550649197120533597074163724853169416186132385442487092442730153841261415357821475339437927241805989427445580712297434857013840574935715306378412377188585355690489976519525237552391239161531235595626328329066527053330223594753585155016477041353218589861354193092346553459593387146914662389177550374690144671864631710670595955389544184062417156549066191685787017097877812039975867027278691513342713905158581856936285943331041191504337940808493222315223224626589917453094024589660453540275208258222233427827247610877670309779409348985123927180753998636259119814835492451699674306184715732113389520958690434333319717361540623346200441143564819595043792165006798723436932065891313563389130872179721476467148459553944131946099250973468897499158667589930683643985922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32470107067667943395930,30506011840789485334709264214954588,3909597323735077474,3723985993964926163634930586212,3050483746679072898637832458853,3909592900726428275,111412286068,3773395996563080669823899800181,696981372966780231897218115857675073884790,696982703574168056091517481936670884893306,42789360236729683924893633046656656968192058264966002413408895,3763492480381300689683561157248,10705577402895226992347561985749063910454366910,2228558062140731386156382589672,309521907741522755330183932,3763492480381354750475570647805,85080571636512317136627024050283909887,2466237714718169757560147809024,2972668251002508034,257530126738967899341624086,2535602259293131206185735328535,2468265072335000350,3855294611787322179,28558900489820572764194748761084740,301055737060873274921718598,3098725050708693831,2828570663970149192,295012731510465797989471063,2179001770368223919152820294489,637613710826493975890065454580941301673926274851902344,20528215269236653302680787537269644,3603145811899356045,25962752096817538851023880478266256,295005647204097169408267170,1875131692302582242991197723417825472475753114038008583755202264759211306001175503,8444842391719345705797915685393907107634609539681653607450847268504118946239635718807792833762293,10176527751008611611974428856091575355086216151363206517759]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 233316168702876180259722923608235561205896692289386004094040211004528085894272082236199665416153334368646871478138277727980788114703105873318516147367264584251384467993746145805356436310624839032794570952695682218503358495876533005606280035022073979940879302935640514368398181562911605767022220772335675874625884289261474066804910856252251742735417858613934243854028904224710433081512348880588035848603885234962003477631398201464192447035552668797648982813851980400487320416010088182714190201335255144093074926053880011715657767020903423044713122130145545209194678144461701528576344766986027533079883633286517524586737407450106684266153079970139363158419790467877585326486107322238869320252869791479206591552195981836618242233193680620655826297531746627477223163762112443265969660487248120575933724154093761818524767287813553377233139337824785048124861973202117147505179940993842987804646989199021418937715572969785817672850246005951299044591031177169162509585605204316505232674997667947414172880811375961411847123472224349212151459386358825666394822585635713523931092158140638288636070732446468341234285703031836957788293648803308264032098796753900582406304554383051026179487716504175038378753583111072021799646636648425275757992512745012265645089780440591511078630381473966697596780013541861661419582817258019264715027236452602854232693497684815409227173074489862041827118509254440560435576667482710933713858063487339571199474018007819155931777734775820240659004205810666023105051886818758457373183007966493281198317268106706164853665061934954962468279401854668831166386298599547065054257810143517907069522137431057862023057374629296317253019100006501582977295606292210150294083239418449178628904288846564860553152246308724903857285389697977663420968248339473233031912124099915813534752549543299957036175923581821667142945420226622580052051710508205488430571020621329969308022794094561030515593634028867034283837816447564189510030040798238109518986938140882298725168130331096984941360792747381909608169871789967263796969420711199078430844203137896636281601862012210068693044196486667710419241331908559750076959036680096659688716007250353089495485517535123518269522065620788626881380532746281839780443401538857901589159113091439052178595195537092744259492260466311601583344903162843331215463824509227445060642640911504009387689892709130142284994183056084656663828722474405134964336439981570739292851043814575605627556111882019200200898247917158753110164478466360780109926472705914431205935491529666888343992116313274234691986198835239290360389658963622077539919054212563048816423684479848128836368101230020358946162478074622771822212762629414929599914353190375134841147569418724833455344497772898474680324750771285996614780707064547511356586706276776797599525261949972433769002013139465758151824347241927529219035748026579986725881504946566942539441267729522772112181919376080155332852447967175376359075582571559329904612186720212481725057472228134992101924)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [92450728680177884885552962963543272531458618102829,33207976830610420044848,30992789678531565498054730271527987,567352831906871,39195907131,319167042423459685991584828,24795162540335207420989,29517817253581004346430,29517817271173190390847,29517817271175069602880,30108185121534821667905,30108185147923100734530,3134852824983639108,3711313577287062598,3711348765417247816,26861305980577678693449,31583672463447323907146,31584104822205959607371,31584104822205691008076,27451601799733551109197,32174472690159508329550,26566410312165588341839,33649960036470056162384,33650104151658132018257,43388579648772437709907,4143711926126646357,43978947499132458472535,3351060798986622041,4215778315720823899,4215778316257694813,129756600833118,402469848454239,411265941476448,398071264023649,402469310534754,27452034198080779261027,33650680691584670012516,31289353326164871091301,33650536567599693698150,33650680691583862576231,48110946184425621394537,3855534333513405547,4143764709665117293,4143782301851161711,4143782303461774449,48701314078768254817395,4215848693592888437,191337842971766,200133935993975,472847183615096,481643276637305,468448598135930,481643813508219,472846644647036,481642737669245,32174977212080062010494,52243088967314674128000,508035851195521,516831944217730,516832481088643,4215875087778288773,20771713134087215073809799312282760,2047375332365407694500056957029581749097610,4486062474086585483,30992789678531565876379095108883596,3763488852275532137509664199846,2069153403604909313644324564816465576989863,295012731618618168333964456,2416732202847744546635873948845,101211411630,111411238063,102284432560,5709469946223156043013043959928746906203985076,609134273762487,101557443197612856434627768,4035508973682332857,2179007820014908451136674862283,3289475547184520548618425186245064028707041887794659994320476561806574,123318403422882315544696050,37635699906033354151156,92082574582,20203696715578226576073574854595854,20203696715578226576055978371224849,32027385062549857801495,2416692306082340262381890442520,2466271571725911845520245134617,401547308005922915609028420636806094587188238828833611858657744251,1393966071681323238699775541481266995041667,2466271564641497293737410827653,20771713129250330392972684065052041,4139811735620833014505708590474,4169522296563682141103287571851,3773381483992414502928971339149,3050424501049752422387882792334,2466271564641623431916009690511,2466271564641497324523736405392,3437802979713632036532665046259248772885489789307339579377908045714841,301058098604371898172446106,2535609513438380746304740890011,8631781224916479858366417996212835393433017167042688587176,1867720093965696849824942281289179700218309781457766168314995741761040617902249471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1395901722283271926051975515267743576952796151561880631630845782969558283728203308090418182212182392162705818002064118485477914562549147450717239216932256016489772565344730346457510457076057479017248340947254518143236389243809077302076437538705369836897144404186570552914797237763710889663533997893236808909981354223833854991312149374975121604181860509007614589500092887983488309006985439904391976884507001940490728342704661525558465810984260797694240773148513870262697510799910874509064322758282442527012095991493032807945057708628542658314868486011257478180052577716372590987561261899957786754082100996622221432233039086780355442005285830229150611673642759252636109959777551315855243308687274126888591623724222782707026327927859915333259663336007833758387128614684885555374144668778288730024504783082896383943268257668947170056368766940168988906873123158866389338524819466854665558542424590554331645784929989698330544636784764138297141817631380816644739340137138988334240037107744492491817333543354436638758305452728759938564289418160500138691951158260495768637380838357791474161360718802646100477437034388769989485467743227087849448936249949474371012713572908621636463855868039979698381601990713089643263711685266417310022117839808403921549714761823223634813926535216316813115235685368135504969408615542282362987239083015199684076465123926139967290732800552522071228430441008649684667608074092606105641252788779479105587660828162423709100872988016510164528359308591222463054116171997634949372764437284590891017538555958158844457151927210547046239875777956641934795865895830641358119827612450125809578461376428496584054518702743721043219961664904971757626193106890277321190776676041485532462521566475047380951922144163316106694121691981226502441494891933651940916668079819726582331621457416737869323039840216710545225750117709796389500394213555895377796989363820229131276590561645005488593025234580277620897177321465570621717148219970724315919644897759076353230162025289829427553592005290641279521169124969741530829974874324227286076752186668545436618713526851820958625273521626653712548601768959856802195108349136570601541113788962279501863078140131212613745675569257929329858187789936116403877495082049062363019074120279355388395235194530777758526165666273102999883506919919829277875875293143374950805889022237169514850017449915388190900360519652603908525960931524219161508513709288864596317685344199587257174356754216419669286189083921223561357080299994642831275555013638846231179253794912230432651767710969656899879812247900645034735617056363225822948375158054897329047416975662163061021548650729556802679988241123946284172739727726284031793447718514928038497618823262032461582019671587154364750040221699847928972579908952246051539244675813500794439145501672888041785681525606603052238465998497140110778099134209780619952057326259241703318691838537817939287847267643029606841324794107405476326874423237074443116417873963535002127560070051295340504134798784111479760992823122462882258372844221455072711510112016517633412438217184340058994358262868119314261876581547946522033693366068560796899308362739618141)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [301058541002038669656856066,3763492480381030438512956446221,459410703171527897864082959,3763492480381300654490598872592,10385851615283155049269660640614009,30506893365320402961618717065877226,36011990053599193241325,547623098324718,4060598090105047969224826230511,3981650504696469303,275160580959274943604685319674409391929,251482546378110312668206931,28558900526089675608296515823441748,272039746142385536235870039,113023686488,3496097431305398786334775842649,468448596137818,2416686261453242209024809801563,3496097431895766654292889311069,94766929758,36750256177291491481439,3793203032468739777818262509410,696982703330798930958641585321491863443300,265987294976218825673774949,85080165988320243955554520523034367846,696982703574227489305465317472948042209134,2109658994280714175353414522739,1388496958548881500465190639003944322733943,401545901518178664796700500701961086634019806736740826747717097399,77833704934866114232696258289941956480918420625356,2069121502376488532262019579972065099388886,101553901350693110162790359,13737890662200313272906749523541115590641063896,6008103948468123398722363533000559276972976761765467068407,83970065588171339823866384156345749866019824476774880370268159]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4646876053960996683766919035372295273451623556567080307336347415563274195936925582079772825967762126147237793540753652407605190468297865287490160914320880295915442237546763640982512829029344221006360394113165458819887450924945170495763317650397114852299136300202388409632242908426314565499472697885956324627657568408689503087203774348157442196454631494055954919143085797336191493110243460429009602307085303238302622794897748609125507792455899932132750131929519766498408631472145807007099997473098215793452559225902964142162512475763955568869355739001854355538962949656436272425285865887148020120722334925527977995963042548776525263704484164358292680750477442089220123744397909694751035015045262880520636352802990149622564115278579979622512727683207325155824559737327756608435887007781177377251132943111884648391196109462205870300939805913759354870099478744953407978932696345159150367369565276868410515957880238582532843794140734195862090326387892789396905703955360630138157391771619132936291411402843492588150529435116636990606175328847335068249129537805720659608980693871776738225811537392238773459078699270117335283405700578693140694573179960990782622177146314811213877942882530150796411567914417061569332980963772808639562123174216426962907876213441133906633116195384055656301053869616643848686811902832780941333390827526417439074988403826330848677660973823969901104174369339559936802643287900974464100093050755035076254365966716406694242286017768200941874605127750654532207268279553071151223082942320192913422927764908469724288164971531135600986873768256666987318057237285332859933714307703509432476103372247177643975335615530134538094354750437452228892324600329711201275236876776631475820778022198554129032605609939940914320654197249768832128268467578635967317125413772345732765247100781625269091767992796275900935681098107786349473133513635557640151014235874674356392486973023198255956759328910781033640312977210728463417984565015645444378481126674951295885954655920392271073005898149335997771473212392202020897377480418285019674913069454050965001605429451901884303648779018047524140471089409796599165732546497928540915770429761341985463559599677260609129702079092097474346316835578292206235858566854776515019729251841636367048237567963576098121151083124774055940783158952281545850425916040330387185253446621424506844069983230132474297000362173322973882878041145710924778013956451288383149458405498585302409853378538986316459623354000613818271155911275447752958976226491645038545103817796718403869276751039684203212954916622099088636568515042792285438229285772424853073360001956647770087216582365607109550973699637381393763610618197803077069178450091052020464003027422000955366775333401487294627923581861216800818841174005931021578684972807114727359211309379432528103288411510231922707814921941583692772762216235569791909031886184287453706769516634783631864674113598488139539495671010252453431834163587211369167530799879068340404)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4219006047621419924979259283459,4248716608564269051576838264836,257530126901150262483523592,3405101791461775369,309522645683396082896181259,4630230433353635944,42789531804390510888020157967563418232255522147340090656495783,297428516934245611226208424,295010370129103360006691010,3733781915305984529824146790595,24297018684409232762399920217412771477770430090335348855116999892388092125,166173703189637101787670385428721015010,309521907705489559727773923,110339332417,110874171714,4110115682525797128192438311235,2535609509748563508814213519684,890609250474310,2337513710559841927693408278857,301054999245190919690525002,114634299723,309522350427347328759077196,112487012685,115168024910,101209381199,114632464720,309517775202462680950511953,2535609512109710710468713060721,37783526058004213340531,114095855988,3733752899757895970849162533238,85080409446555293239122726224929233271,85080409416844732296273599627350251896,3249035627183230606618121652126310209141799023282528822886048819911052,15300303703407815356136341830532629631497139393991399053939101965891316363773593852415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5411406594263313522478934560435823960489167247486719801793079095292094594487834919805144169558067874042411225683012305988207010981755585131106988791925022669673999650783143454257247903165033959352554046047124217288791964431455637259506605093236210671105770663394681766614388511585053253794981074892822304237144083334125005125768762866575710041220132232589798555358523734125247470345036078041872525319750111405812046860131681435615840131375948612975719316254199151726536723597442463096917118126530932916159719830939264524600841253795175303871755080295790947816056343835300176766126085362851131817770813412370642176023669895987434546860195139076632185880798114350968923835232164321311405339176534959088527744880360865431019206782460448201204032472327850517198226803314153894375854856218379063336305122739364926300758636193586292184430355536010402021676276673854333521538633782356401055006431223758410669002715618659433781783817121247092063407769000650709957253250655276304743060145910496843910797509350525680450630187479336328880312230776775912374676665307933940888122338576437703127624489693261281084123623933646611539855079291484443703066888849037788880746226214633432661990035459349517570051231536809463237348004845992057907285125105886416069714307872142606061176422197269330507929868105787915032326253673968974453127814857443914925720665406812032922772476979857205611474293668469097018191939366985963512720802923226261001945449223226702928302338450465155914352439585064823147217800055292913915417098136649203472594015271648428256378510960964818259015450433695747224460227400907318132673083753449843147712374275806768221290236967467832544018153309983298952738189020211695662507353091142806209640598239847530556021833010884273933117627989108879005046670594982667800984311825839239275498357672499201740951455182255140005512059214720526140789146827538939432884787656291860013449974509956058804955321949524371439031830524793365833206897856960127160702214345942470826728213812906692220846234649404000606287666014420704890719840812200246803236966195908136632498377628790739476564501730136630431502979806439012211913907928050488403651783379792179408097035532189526771909927343060664501404656526737690289045533672400750263534575100805858574875272064919358886465612896971231076897785521126370642668730365659361079482958478109960538848873807757858349999749043079625892468604100610633844208883853684735551248712151517890804339675565714517390897641692231553151485584288724155046984656798021806465839518788426293749337358094204125248924316825999958207925828871945540521803337841720946895171684546851562260823997673649960913863707711980039054358806795732759120428134963303408256864691548556036645620633171183169779347726667740263485518045431835072806157965259352154196213753741189466654808402589350132955663894183285551925701416561226394152835170246147443036)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [112486947332,3733781919438559667069225146886,3525797111177821447951516572190,396609387282256687631588493278417329127757819568144090194105670280,169494257635361510844028435956245076617,170161711675713076072135289223885757096,2069153403604909313643881680776333404281513,33588908374265346747397268000873132,277818063226805817298431785350772955824,3050424506805154587783772379825,20771415992205140432098727211342520,3773381491076774974126438882066,28272963831761335898176719212713779355903974659998659860199990989916019500,26612432974071876165585884099517235,3535711512562530955135843834681,2416692303573204730794384956219,396609387772655260708672927953088377815856758326140609292858366904,20771693319789193640304440762833851,396609386889904893865148284308693040588652198944828173561264413642,2505891697611853758122102266828,362053791946310290554147466450716255039194570458336302387849403345,25962752021863400147132921242688466,2535592584787088904005767175123,261155133526665655663467476,68086323241406459253417473156916800977634966834616974884865584300960401850134952168386603120684145645,1845465394207770994131314266321571419524701111965031159712858551784401412536900607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14627152110050603391092716789583030413580708935094265362513394220969000585199794701299945671078303756742674296988389046415943117306278570295789052584585570510735343398673206987457861768093494671933639506471716014732829418816728253022642158846656608907726863927900448224649060912775621135569700124556903538865294956029995328604494891426450604014446848886942797893790490037675836865122558829925879590517915837027769222723927660470065804137812496599682186431852840465530057861491547761332076815850763412455754572518811468131215862789688443609681276455560625123231755751295898108278687136633561871478736281794027809091080131361844957291309675177775301526670822739025616561020435740200970565427584121253670639194704813266671621041632342080868362946624101585398031740789772914485350130511969551252285256988148210539484807076217240172813102234803587817608534716663364422554395018526582940428173105177759852168116883636224676710778539027339528753704788073497976428177072304371921370802974549910119609775450036002624804552248622710013100448313316980701754154438982570289774408310351774684002294109377049795655072394573495353780536335562702402313237756226355020008085013575238958787045593404347464959199982809858829819866652212443103811119221870141408551608526451627383118895309736038661453386103641223326933356535912467909689129973718707135361371722476698627959046865203278480777278684074168164209030676675039834866756037401758546606657083746035702562349313549721713960210942154838041268964568221129786259021237286690151446092857235652308035193459153375302956839144668343934897538736196810231848504036595475739637307775725251615777591134864359792695064596374821686604710092110437008533221204662495858174466181150046165441201634390609656170876734925146184891778391991635189768597493457714582835413501068399919446064528165262094210563689700257312402284269538300972690737481631593058705068034512427434814670047804077683328628356529147030840520364925598186874452898452083413658986455229712372314661794607858088497084057683027504597107459097423205458512093531877545961939147864032413271056351428144249270453214592973964076730960259149880552020248300043593018527149502952646250578582490421159870074500228363829806167561064529768753603082659126243579522543961641146261469062541874923560412914766870487910486980305600682633693080206078356766648955978765236213684231843778137981561951639265543087931035522280498491654173426708269814427696487064171942926912855718028542871227281116949168022596424879850406411397332736079819997019506967384014336569502415871548609476732234422373498112061011159824478886548316037968562546101758049171841624697046494671266619115409878367165015443168404382509269290801955369670283324919357784674120965140483596514488301372089988553071524980952766228684544134005857263814008980636696096439680932)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [95841590377,237277583079404843588110059891242179696,113021459569,102284041330,696981373615926288814909220071280999537784,309522350427347328489659513,3783299521305122741461758975098,3783298311640982981925326920827,2047375331797450693488095628601432407678187,2416724951801295813707712208110,111949290735,48414231798084092374186498761148872225181176922621099519843676,696978713942792046971073328147257774087517,275167477691614204853775309866681638245,2871492693596727228503145138129590407547173872679470032202466289327499,228894598401805683217591483156783682734887511514557125675413527453507915423167,168167139277537778100984269539244154313,137392037870697263606948210896552437964368194051534,2357053581165948585712593183314739268006752867669722637789866520473254088515271508461629855732366017490264712074427735573861386231295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2098893799157304977501040466681988581755584120792985756354466291652123309684724067889551677242549746367451473038366112507510910634342246631555493549438368889366765528346877519837033478563184139255920173544723178051656563109642111507033522226509548417912663927797809964233330338223688764429003257445889898129760615528540242541171646797506275176448118342755429238331854575594155060792185543668026149411502689967547075890034187611668180326657531192972098001925723311648330149372877384399933416709658758734622078897005741921659451084772960920472589033432907356611731883528767309848312198627154390015349322825380850725733437658890723848977636394996650705046511877264307861559398990205172689875428255230375504422645622635118909731744957957888323493735812315959043901300270354881294473211595550190007726011066950139228693859848130783041969329867316395209026247684303124706225872124154857368666582676481717253653146446612379262765674900093518654428740797873972633462485041844354802729154303476205385972195958471358768278585661090313085640484494493191631641783691412468658929243801444908635197378068980883297121493204809200120220882939772992151777996501112485709792580585912207591659565921484518084464327276630791402320578647213069160958833396171169082667453171014298663335567905639601891140602438949580217691618829133667249776783355083295783719674613075445033295239280289487151661640436747931844052677129119970406135559956936873487820562737053721887081731491724013500696229210027851744837279486800659270711513273159160188123447432411256500190502037140902069830733196732589093926694453528426563588947642490669844540129908121550246252134947775205665561282265829037003683993571965455852973295867806609802079090660804509372947656143321876274823837488429882464307672974192460633197541216728405093577859679768435426719714261176266998545642475863374360658714363133735824131643521809746892678602090792795830379294108710103025851235719859258779355986594749811531750388488551845235173379411635757345428486873347405877210834658562263067742590984040200559806984551096255521143255207753899079801245873872923889271262789015599659024427182627550506055895285001058220879734832476936956669177060047850694992296123710321002553181643417003619595794167814215053747475820287680668070844440856355227873811321404376677285350200603241666165953577024706586788223202733187687648207196430269791423681086899504921124361615201383859363079987034921573547319433631333653735509018382027091467482027401910254944669656617794822537074973262633621195146320279356377614322191134299732838053584382091440744913776753772130268108624089781118141472759866200557888541787519070928845460478272864380726511639974331045050674948602184590355545142428896672901733568154649440382726318574705339925537229377172378903665076389544996)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [577748046133456869935977998561776830229021389982703220,167502200840368185860295686196086316690,2900663432448319124,37339615071783410507447,5223214782010323484890729371348824199811734914465356390198,298635670749404501880971075,3083048529988687057898984185827586534740868254910302750011013627518543467500871555,20771653708129330552812377542401924,1916571988692434345138632715137577458311063,7847140515203256273972411687400729882379929615674945576859,512278994392335973756337727549123344428765088245596261408491473418092293027732382968362267539372966865695850577338308,13884909918455886314252083610763589883631511599216593485795662445468843446346321159388780877651967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2907221515118469700247246035251055763573616372663722105413166172242558321792666636291924429377828968788111861918876968383292338007153214091062317033329862241153095609396911044266513317668124476437658977289863066648628186048907217892331322081202113078623107661335825815971269701909678729371460083401425341404164516610726670287975250487995502409881647472925121898941108950725136655329546948593275720828838793463067675986276345754221208396930589942070002285296621675029842614145850771015079223658746861486381701037033998494494393401474110856192409773947218979527448673984582120305199419816996812349433017742011957900772208882354525580297481577614349604946202193666239319257369796525919120637628650617794132264890492109593587454789431898297714987114858589961530129414257905373720720880688067837708144855163653536996612381232234882044273983161639572902656813726093396563304955594120161876725001507266978772416816966396555720134068209410946495998388446880449255188373593484963022095396484390485558164821041567199206661682675750206232462125582324214110928648582301364440690194535652773332773687718071284897164231619732552024301417089209211838126866169089722453644570150505668797115736098887287291934035875468023125102206296851685487375831491366104711530431539233181007313258693405169922511691981233801039903725231018950632058020822868629749710940994204850656964077865366515139271661534600045437766786614204702291376449366699016308161200103460001489941142581119292100105869127582946235060376282976819394221536787643563637906557657217028325473146478413657384651193696532923282406764708742659207423524157268381873318091672665303714980602406025394436888115114556075079765441925405865001644961253235545473411185614413046618888129427895036820742328337818484451648355792130117090365121774561539081866368913236231118397507907527107918953005903263522779204050444359577843506340207930175621706181441794165782409711359168285727576326555740449020500360996814389800720904661232538770790574320496577224993936402408116586005142061158068709869522559574487476879434020504243413826447830988738638614943629962012880339603356878579487273444197821606146036213983313810784819410154126485104931105343506327608766932552126709333434527083098273464626752438673003977048488197305126475528560180539788697677211477665241926815577173327199673961003642367034279486509723853854018671283881794606359786976174826803802435870416363072192818390094178274602470960627330365064786894721703392256560837517788746924170578845517305315758665272736215757665566405725267805570297239585102026415598158669619379378419024342211749366904567660251423454145560526541789759006646018494185118048322177836290539385600848425401540903336773265972329253829180080055168263880818419091493997383607676172231536390345570921560706661730106144441581035610900772090629591337015788)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [308312096280054001072414733,2139414292858685480646556491796,147559967137095173201442305608042389526,1911588588438081488895001272344,1808415543712637171314422276730826494940903274818606225370116212157884922327539742,2139403405146746744934171713696,220753850658731725054925015428199872653731250867419372473399323481951754068137,3083076573937438993984316246040778180714736313448954377747992182431124492407873813,301051014243997462827770134,36750112053307322605848,295011697808224134318661913,308312834257920928134242587,30506001942105612290022095569297692,3763488853161065929439659827487,301051014243997454774673696,1897362869031305682240679273038008524532596830948774893045068848962271651503350056,110876401961,82955903274,92084543788,1911591006289756746950906421549,113022509358,309522645737434884141359407,110338548016,3909566521305735473,4159589762029295949455062081842,3909566521306521907,94768898356,309522350517476503427227957,3333000191993848119,4558164037853520184,2535607095586705378292838965561,86177915195,115169993020,91546624317,3060328025496574568637892534590,631622565933907760608991022519300987167039,111948767552,101211349313,17607122367230811089945901224567121,265995560072399538472231251,261157642067684695001964891,111946932572,2149306924869202491183758713194,3060299007143878265344639770987,301056917958749768822235500,20528264756611389824956225522442609,279293744178296237845062003,111947719028,115708043637,116243079542,543216461881719,268413411801764561581711736,305890702523649436389351801,413470488450011326327759228,3783299521305050677269577539965,538817878434174,309522645665377284733542783,538809288499584,301056917436268435808067970,3367343204000553657863777165700,1225158100005898456216515513644431410602378,12203819410552544619424341401939994259178613068760781166076069121786852151039432991130,4053725690921361819,101210300828,696978715159825763332973810843096483242398,80426164181598482944800659010314969504,4053699314453062049,24849266278022113213030136466704828050230779488790612448268398752896262582,10036538682142428356381533619134124454213984704,2139419128709628192471013138883,3733769825604958437173826888132,3367337156567550485514051789254,2505891693922505007149987013064,2466237717226872897385677889996,642530211840993306454961979872010243285455,143573906237714960561152654918059434449,78930054121324919837621354413115837227751898227156,658863766751302283940482779332308317643223,309522350517476507723243992,309521760167592162865586649,4326845520657161468851263060911273432060404191,2047364698541441415170121905175157940036065,3060334070716022501935069929957,3050424500902124420001044242918,26043881727981985266321210938630637,3060342529211794655077980971502,393664624468463,833110269172743580856920751196601244328443,500952141814851964633178850178332608569852,372358007887384040822153726,505339848044993250039833087]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 200496512349355461449450752819097547199423016352331205216420582181197177802204342422576047882771857707504748470891871147288553386179931457408229572723884076305245516395846691624191867408636638628001481269126311449379382727745267187180564832769406397236338054953178346597668290327653004669930394723186479013292418442196248394232221604166835031556675098689873166357302941391478757396936387561990926562679955525724714751454908276303918820524579124387639602384996131650911900541163415356684912626137830722570530495302936933893286473475508220984913722932175542125028448644360710906228227274388008393507284574214998183277610114834567185074818850775043633330965303617767556261899266641708881078395967306276019083570501598970774526015291633638026721425175743074685927581350683794182912482182677810960117140884645334282578042971457809834183453970897945470406307085345271099610506592169037026426247388899963829618600350722580266927287678273031894291970534814190485511633913597903929384661861449144395131797039164745899595856082209953926796561331839779961982525938710515069546347356479630725853637694583578318171582208790390817532265423172915403227775081334946855498691243446960886027495826785722554582056497829891205757315437318191884981738197882206885325580026196278614242504050095699376828897089747554445654198398673130016329319110081136524051351933558625867542263317904142803818585865891380063837810229718963903840481373385045538708443669586570445350828166968621124927077291253828955245290290552331040649223778163589175049879467028856649769273173023265513233677574180551922001357085765790486696510584236409142301735899023466604349975881611434245726740297674508031260058856958286386796650124513776476263102618101395033642386532845034226030771176389076061498880865792421240569885984779890047981689446620167792318956350778087315027193171895839472060735867640863649831186636489923671984623790655996685603153869851071780017763657554465731838417740312479180255445296794949894423370256829491490879725363807976361514189369434895510549529779034532492215606336555102821154992744514456038852393975547536627217222359631418512034845195014897266900947311735655721949004993734858478394799192291464932320301344105201773982946732933131974134184106399161370390346989991888722571892557786599548433310150572187717597017162333980090552114605526778943806259338057094867588301792177111914933401584920316615486700952080112812183548654393089470301819673807695757265155768266913010951419456374314216830218949909586959418628851641367287213512711405464542993155536186439851013315058062983505558428242427257084852874053644456047358527230444914354849086273167409891377409230938877970017397626603294307501731669436171599445290417736584378519893666792746558577421364694642706499724710123282994747473905280108706614718154986115267880895631780215132835724141439082882317605254193274249681106439377191078845574567604190273179598697949216702831781323635256205641233922146306674231577957115226453376712516919637473360324391238992840384984958698574202827485826023185)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [61149356139072222536005628371969384962,411048357058066173695500808,2047372673909416101696358834950747172676107,32616942341947599757836,3477168178373075469,3477168178370847246,4630195248981484047,516220180421524912612188697,2525703573944166763373861184026,2062682772237355892464333211979941260128228135334775282622669357621947,27585225974511820179247453560251068,8609094984131907308454216425767499300405387971,115170386634,44214617548532536998367958494418294905372731024085,658847811715105648048572094742872805745372,3981650504697389799,13114593690276865814831533349039356435049886823456352752478116919903843696750536991489,3723869932510838033847187841795,192705704822712089839790551779688023810317660441076652150060223183862683181866,4053699299419366190,110873256751,355465345278290430676633175924186510020782349168233850212929119043,305885389230775280165593925,137396408299465830804906770114369660721789988545353,2440168105330947048079276409686427623173692189265890555645019856085858,3733781915305984538622387299171,43392550568424772658319566691424421848169334692107208346280817,18554916981897254793004451798469615983517803378,18376511022304555741844574881851185563831673717,309521760131528172884665209,2466271568035752169513573983099,3377255183991795019451439522684,3923646571002937361139737531303869200054281949890419532761,61250230105821174247498353028534687808362342987628263007937327868115539293795175950585679004649792511]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 206223091667300685954870873624078827058104585122136123470784179953015098145569202115924634882735388888496410876958013685724201458541685542745049780546860464862605512641242764851038860789426272704668557688834781917988219725303103951024895351145128556021693531132266158381103638199158243039735105372309860642730015816417190028043461678803111316186469607777605318910765558154357977602550201787008694690339143875308154384247144768343940793925058389468654788909939484209490989228152517747868271382200308902943197369912747415734545136581556969120318147282952461776650375809037386211795672715816789865541582116486307141899305249408706436081240449732192744665217466391560939547762324829974402116207411595900711347820609979240330987939706031979843726533007830135396197408138444051930568282771519124201552457145125860727391792861208862901291016189978563046691376304087721764218022917716748722083903778422633360176686417680970658300839128097728431771201429298140171814001186401734193749082839836544930775218297532737742800544352782061865214067531822537348436273320387592925492310585679059363481314841486165794675424303633601726093576292662770544839950142839821809827074809707044086354219271044850162395903398382950361136005008687422584564708210429966066448148086668952358977137416676554792821929448386362225697695685780787427167712798412706175217796072305133208757531522472811512783775279669295502044093798788525870099871763549747381951066267745786023941225033273080269782628719094184725833952568516445008369016783650978521543498936938318573925555132205833783553922737820312072464817417405961387380460078306383102411733284987058716276961376695090085598988427897500610474671208144287234263980413898980233541476177657880587088813365977901013119661327878228483070507518997879803000984982979772947535590837559340784872609759588816674746161564428997483161287543207709415556197066306389166847271434084934532788082248200484775177388245592488782504948641835799931429891536577997675582649724532311641947370382275016964756654937814693182101643230191551040581398013246018891900111707135348497303605401174485541837976548275354177724833837306430784528731697612067749971081749346618546337022783900284255563325243773046171471581510127938275421983175455833149597191012591370671149744007919348570151495805571696776359597031967065695173798888069700724040624603924798870257030359012131112623830021844738807264245414000062426984924543954696858856399031656134635438300532983336281798224097943125963529461366270250607777077422621188352748441767844256413982576919585716258649878748389721934128746479906198035566949076638193656114051563602232101522223505014044654419806352038538972564604913240818256886986460207175470926513158871149685691693624343866070230719362343518055623488527089594330129026640329481091819447917112575034422152247916132182615641118904366261002438851106195875748301321656562634705207656460401067563500)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [457986386261883742369141799077689990309797100397962261,673538885160910845210970912489533541127965465553019941,2386991418316611182935186613293,3367337155239348846021986362465,33588541916203553834712629387076709,9655298583894582734454872869577832,30505942512520507894589773817062505,547622561391722,658861771611115520670695318147372310733962,2466273985887391398776219411597,305894982708713084797330574,85078462236202976420017857306657694863,107434872860857602701666335075292145766319079369239580484635567563279530893515062396724468,181847435609875524153231845827667224319571012488967966495266365897455121704201,30505942512520507606339600282035466,2466273985887697643546584589584,4053730104537195793,18256308063624138000538945099703572,388074043542374220093334805,82219102192493999659364072259911539739536486704419,16771336546734197440055232848290257659450107195,5296942204769814027162228974631099915128951623081370723650,880106478476145481331829734087165466793064126206609154203336848999768372367901738726599304661,2228535088417871836494957094360,2525703575124884535462131934681,202659900882474252442206410999810403056024477742469922692904112336252546033119,36601799413621196596705,44214751336657546254904701072060018569287255598564,76369170069489886161462139406122566031493900510697,295009779743183624014013930,2466237717965535252081666991595,102285092332,696981374102595169701268721568162486298096,309522645737434879845344753,309521021829358072054556147,61149356139072222536005628371969385975,116241769976,3377206820907361338047855207930,37340551996459176797692,93547479546858231976288826740228823841092851475967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 42293458276052074741189593328413341825534534032841720355819404833052714223996097197271805185922831488692043411112147039040859600657323005009720021364693712758410368268537249076572056780242639556987094450717126277690655335530038607030802580108370945139062122086138445616848157622098597445023863340843457559398762886730078747531036598901254150596483660354180468574535909420949631703097323240966548351165150397139170768988456505349048388352582520789373769694721387785737749047256237832661648563826598259412738871328318417602419260946321644363273786968592770291556243969692431412814397741805834227902999005284806877629995008024903436749753015345953788993272454565910040188799694623376530479816666108712473541511141386538362422553622974722219258685142676091620648123779841515744698297781043033489572819909032753082984326303380264486021996325264746711889913130795975113790393618497533249254588904045556470548240430167588477332268925222310866194467239335867704275094210783081129965314733135068272112544496865828746357755326255499285916467891349975582267466334224960399073109245624016152551964618092231310283565800699595000866707274260550979090174405970032199506907901194622361028901186223906424674098627927448280439813418522803983177340714221095061802378302325981279801541028647203891021589315826819201263108075304122168867752545769865077304886980149905960715782196889815202331733207814496856772769947232960678352107813279167543444335751797989835173640351304792153436011107097173895266846345897708667384655986518373484613949400104998798503157685689037097343855278917338257067186063087199078976113862132913533346620356487618176740203782961003122447709589065136801705791819993898570290738516790708720430305333548491218096032743094922739783927098218435353592181865787716847738972140219261253623014736293885221131705884016924311287992712437117552015470403132370110296627818499358336647572099480348190126433222112366483464791559489100477713071776962829103295296970085759064561492747360979334479384724840362865178537837059652763476671433362063177709948262749736327785290561875133632114997447114520826515543196978769201205445278930327144596048683924273179048010149755939383521388003232848051798162944023870858096322830020645982454279756992682980591577916705742182922334655635370128302399333051051639897027822743857634515927169393072539248975628381337965892316467945192351809698017176948463218561071532469652930640024840708340852214991177106533278719175957580766355700277482804339799529417464016456584670198695360299959856511973658004760702862506452706922146652215588373967545548824978418575959188252855184329167308983122534847940778612602122714474513827332525595570563746989318913568506546536877462498053784791160769791069768052880206446092678077435301081182928548948248918405904911146971958763397885668961729079984433044692476515040362684503611756072283699017942822700947136591004529572568624691931934292290023303017406205)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [308309292032646041167406611,20771713123204816301605542233122339,1393962083753946938481796895512651570554404,9635092638687257991459280162681668856546633274,17526111601279579430322238547600958,85075865770822368599975559560033871599,516230216621349077870454512,696978714916476474264982386933970236352243,4110115690790947402684741461749,327668424648449,13600253494493096251159523484445872489454965929425223648500820419825629766563333023519,85080409288095339661941498308821919528,5272233667498859795427553471756529072795899611362445403991,2337496786336146917072230197084,5517624555811862370764076325980261889365159053363366897556,10385792148216774822712206363862937,15255065550300759433314986623613685945437202335,111409932192,91545708449,3387273555357886358417650165666,101028792468096786228734916771013339049,305885979526554850129717162,2535602258555117275268959971248,30505982130228542017157719531497395,3783299521305176830838654838708,18256308055154573659469040882067392,673538884848477163268113273809002971892617171060795335,5517630544678724921492382235320945639004166451518493042635,58492928645972421558100986090490570700,2535602259293131199588933609421,2228535087975149991943422388176,2228519375481486008107172145111,9220166707252735801035119199485911863435147683401217877980,13660976718762904012338095251614226766749584003041388185999476005647644537093743749102,301054408372735064688076784,455773889440793453876881393,309522350427347330101258226,658851136975565636971691910924628455467007]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 248445662022826428684021678690971161414637767235181068884853941291155128220465337294425443005800507873301473109340905970641357539274229500582907318921839683101799050831597612799208878516055401915592659061865479832024421871967231972737279567220661074670749806941247955513580418715134624312347726063121776920331402522022542539034608630779040382159664885973943220763853371391882771146550676249665000597749608967059515774479984163714084685936968987130913321916461505892275405456236652956902041569502811614474572899316221880017325337283102939404109433987621513225650637442349000182555202887958784235253893215229449743157203771661085125319040761907096666256249556015650931302328887576848470012659494286166695487211791798730559811491425937590547963604711351472592699819055582984720198328867551031769366377478265528763467378445962583986207084906396902916058895675044339018373063484251567259150830908447347761080167626941627913573258850189423941507992044478751215043381612041134733857347522705005407816890149826882151896520631990679723920650373036692170557125683732235942955295992749379916718632818972797013968372990265568696593392887028235227207916555986400965220371474138078228396660316458132764984884849700157652761172289536458201344166846963960347813975836148441767234919490899234331163844309240411423507620704070170777231963819360906807162792575442317981698142467337932217551189133782723071172525326982872481343150273293683406056210964744907086327851511679055816490801289990601736693269990604365865540828903433366620759580040171574429144426361096180774544871770908362136142394193615037954061121529004700652296252328343905278523407411572117231448190692096163839031897905289465568148460349987020226302901365686250301567626462513916111637475356241726267899165446829922799086595903896026644468985347995281005706285886331666336447252238294390017739191165957009038889456731768281053003903450283491728634246880124463185456507380179405146035903567296172877793556148867582477617358162190314025006064646498804987246929412364207546582294181746541602949302998903467022873412071112208333564820394824726530134306800610150078438178435035720841787166288498723125371471346330291433022370235424533650722406490890911587809283509948898355803393894180149837006827756890376601793379770797443723120033870257856651285786191424357589351004516715982900106903596649987565074032906279487556679398157843512843887118273777798822408732653295618047852925592998228511252519458925711669215935015730290690503451435217783428857352426403434180916771788251182680335889286321675703836693914453892597244881678934396823456382442926202314373776636645419125094857465638357762004880082810420962760390840539821315349616253062586559253420950311013854391121093294672071692632808443354402923057290447947270201125132103989088926570998760134390146694447271103890434020834879561331007686060230966172347958338271510123626196830337858949445750183661104650760796391580512580712929156008164)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2466271568036058535243105216515,116242688004,301054408678979835053254662,113020545031,2810375918173661192,19797543371422103634332423969351705,20528274693979708235415436524562459,301058836167914263832045607,301051014117890070554486824,301051014117843888650168361,301051013685478532941752362,68085388584101934621028878663341704535261358835368008259836511141815941404325347638908523239170451516,64474616915991932551652431732943759438,528176061775805911466235863845846427248726,2228553230422868340097043966052,696978715159706898119611463301403809294444,61149356139072222536005628371969386605,165506411576917374084186690055894607985,3188933404172626034,2535602259293131225977212676211,2466273990020489103136084240500,2810375918173661301,2466273985887697764501454628984,696978715159736631650144885105955707693180,44215688033303393054756238808523593282693672609925,3343403665630245048723424634472992774265806055192359715479852493187310,5397411977226668240695237446952129756540840175,5296942204769813923716389674213213649960035224065244014835,2912005025239521049825284338517267687643936669824003945562335120861439,696978713618332922894503631139159767918858,224370807186583793491665851946090292303784572477360364407320462557956121340197,93547211785441432194737451414709401635160091404594,295010370147111160102136115,2228535087975149991943422388534,6106108826889212217334055197889954092431909519977838422334,557755503280963048415650684423592435723551977963065811182930438223680110395195848254362243899565758032212,68084887929529911035593133736228475820837360525018032421231680848274953071410688965791798800612108655,1355848462382493110697730643467762588068212,2505891698350282099383929153909,100364584167914002897106703180253243771,15300155482294818951281859463480262465249391750954097445870713877123388011500899215747,35569466286038946720133,2188929472002876404135522216327,68085388584084030620245472450178173889425542451908822629392186795166174663952524090038640161417931161,501761884726371274074741653950303619462827896990514015620690911362442235691980538395704171606280293886433,555517946323592363590837887989628367166152461545582006788141023055480002566604682306401797585545124522495]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8982259882018591261941510334132540212685971878073431738377334075148924453373569979742590434995757427028130519672313167113210100932765160075389522053461113125433413193492058647373475553615705373625370601372053765648937692409284371851861836308183845794672924515173765320006202622776773752851279483180546623211000458964191296466564750386500710599059699678961343957338151148579572173299582036605218376268876599542541757126645489690383273826293432812419639854785679923264235063935965007970736446731696419831972251657576877625170515634349370669409553956408118208883193976090095120318943710197236042256088782340293592017225470984999703572240842601409872568017034613108925568837009439834899520663650743339737617221588353752691488509438319785211790763539976246470759615095207494901751508004182849863857416962448011575372124518638043357045903702197156954998594384074413355130664648280814308730610617610345841666498996169895971959707139213820409656527757223506679428768676542492652845061895437026649890795571980662751147864773649533066455792687446487927530512670563239440089411457233968847539373608164006122542105358689446770082650576709669989015392108157311138102397865369658183805562846285084795000691800835434263664207878813561934377177469336687186795284425301324350731153464993534238167240629301990381966261572677198527886528684577130877083770189660757121625724523767132923389715556778047988351794513566358445983215913947461656340454373387647199809077053524958878129207709833566574721370152769040423658141241838889326814368538557774935495689980889290655761147970874572426969771218894854258840832548305318785082152947362917042583690902807524991897045221793383365384297359840517687141945925477490661946626150781486524484185361444318312879837247724830114075704877072895336553635893535567474612813184272070968805159645502569125183010251305345518968402774041991035594755106611884107758699322760215550459702694375949760894381651055029856530018936062834256200052320057897976644949719527358197212831902466968744293557253425937380384109503745692223551120205201167217444418278050076303091507522862663575896060358799794810455419665699202544032823997436529150288960925078246443200273246026529481037384935432757538546623205982727145681311804144435597434765213082611395846095624314931202995197655002184632202816499863752675885928495138548677166148396581776753477821813001995924202973259190436010779152369911257637972263901240608007012627274961177191321454844588951647836487542032237623017028618896890486010342984224866848676664081636869527427793115571087729434533467301980769516695426418968737255567481850358249453196284274130761313770625625828630446729645076898749605319082170601761412752461878116753502521497061779976059407533868722348221346024481886770644674476612508039336171111075881449513784676260303019121461686914449561251041122600060946045419753441922072168676657235341454754684825818324862185881543631167564104641605929212453074623928318)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [18481258881314248472650385993523181269221249037708045926443638,28558900526089675608296515823446652,28558890615315806407566541582215805,18256347678913287934654244387072640,37783417958417406110338,696978715159825771800767841024046118480515,9858089164411217491131970223551321512183081607,65408755386621661544676785562024880532746805062322,161041044682898224006717446403721653222949383854873972932593172333956683836108,80426164181598483535150519161618836173,42185900179838573388874183527130995516586882485428262852504270,301054408534926234663267063,50021243560770299562226776398865040762384114313801508355451644,3356868831231688735238091926391044711679932086201406130720746934774535,79295429775667598486900260510440010185121506929433,2149306924870697767626322094874,6423115552702554163050822619215599620094864267,2466248598445738116050577992597,4630248034129554326,3855518929074498457,18824215531317459691448955432086426,1176158104351267937225403544191090550909853,2912019834780536958641518989819370776292424454739582349821668619496357,355471170943628352175105077795593515564069303142996447066063514536,50021464258107945132434652188243437518644031345817591366593459,4125695326173932469,3367302095947641991225313733558,2466237713389445674113899211704,2466248598445702087253022092218,6106135773694638875504178894943258683233354568034064935872,4268572012277268817378808966082,5517630547238583139031002970725250388807165928548095110100,45200429422005191196838919260212481283407951087031105373219803,408130330645081118262251332065776376803430262251053352413712493535,849443822785107083431142812144497842334695,5517630546873118488612505380747391867801978562500776045553,229800328540204985392336850426986176232490668358446800114270966716372298247167]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 484086617559607841916403619415432458697327017963854186448756440856282907291740507517011870000743028247433650846564801802770893240547294803475903398221453486564527062807673791815531124013851286108725930139930370215799189227263738876954800157358255921416444448495813429309599346921207040817741366499681019463824253208283093331724583372277657645979189035137198098871817783868518083438057186769621294777929189868212605309127088738265153341839815045558707574980857798521288360677350007613816690916248035910253849713893664673596505284231636878644546921098818517044466213416952077093420431775194287273482665004151484958344574415907797821217590515378297445754598963622798975540851902733675807423114132748284739301013357563078290623902336417472393924920796310850759261528594322816065154389246458353570088851067026531425520533639480469521733904750429835091132873675529486413732227078926653190710584817562230127048096654595337236165818034661049526584917465168889883310898600469695943238298931903671877582901758685099422105751084531514352182513517976923042860621076986693789016447098079089586310305223837144268626741171585030357416810021903568773762080492936812829169635642751303264697296853252705249385243798112206479816009802192613146021514225922044271991184483865907753933942966404299435870682202104608063632649463796143154747715484489285714842134334425693428262854185967264133903358646160317441553656013070496356139148861671494441191973965653727721864303624093924153981038811340342664272851784106979284733952926986092018132157585430723756472114849503869756020690695725312315333986276109384124388763953882969988477096150632118572180368925773332759259981441634593938800835494671409144093828332617361234826615814868126086011318868001267598060542804745573768377863329673051561266462749148003894070800868238852989859577672677963882058734099958659502435808760381899645457196599893731882691594357581674582032729120465314401621955385224298921185948278812617712110480896777962282019215337752761709178347118010265452251495131878392458048017094711125778183693515506421663488206865838117318553617308175241875173857236158591228307915575719804168751666671080053717292994318360687499920160911572218050917498704633857286760927037454217279596440376814094228503698573147243539640325432923994277274639751345051594595487461447801168722830238394652282575991980007897066557990228179414365276717381715784125767573299020622588661765473327936553551998213027886055322109538916605571867437183802372186437092577510378513748486869734360904844209917617127218564133000755501615966036080306153376711707035002388281720698046996288172265224955770004321159168563422756977852116025059920314457142745146413201239923389105494226069020689902981762266921755767704245159991830265576148789959559680722318050680780502295714019057670319481934661954137178920960423982812821374758991884467706040931850528887540733)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [9220516915199102320636307003103454759391935595938707188780,3837508939079101485,3723878398533872664338930379824,22717170371062338806881139238251569,2139420337929748923379275770981,3260977809439730792,78433863750121253229365445259921337449,165508845783009060923389862553092304090,309521760131561166825893084,1911591006289756746950906522845,2505891698054629703074910252258,115708177635,261158970269176840963730660,170161387157154585189711884206973070581,1938413869772337208350387518335600213241081,2060181287704392399250813889796,22717170371062338806881139238251821,2912005017003767404584510172063654206537814380887968346037099142884754,2810375918173662611,3763492480381354750471275687316,305894982168248144163712405,2228553230421985696149980949920,11106996268963234110824239584395507463916498352,696981374102783336584288512231770889924018,1667601507912779754842308065647944859689591656833311419259757840646438833332301258,555518219696562242581597484749537088007969804101901356246068226395054275596772420776910987029489384041983]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6744417378696409434536457444006849444469373351387669187577167290009777950019497825555720913307113313870920455862428121524211827638077168799154590166687319708542398936521609032785808904289113467995484127291632690409412151365511435682310719245535726117733817864876330040370479765271109120623194170891311969855437989955816741790662091414621931046058096022857843962189410839563486414340029390848083526428469005689793902077383326192386212318810063350987414579550711963816026665300552363724361513741335112949898774697179050958151552788628813673556143854515714985984163130845653370181430590426082632572532999904946247528261670932280382074007660748717049179673517168062376773534814343309572671071480471741667795703505058709728226405749205814016927314404910159132333503569634740213477247916104157715598256835171444180414440266503346142082673417538376783152347488043824507757951404319363330523098885182634182419434670678400785921973237837166258448389469844435655765556912022487003029427732328357970693742786555305041480536286448694764519604236756902872110615594850773639024114893715828305739895953696725972408241410382160512906705460732050576811166704162841783601171833510115324030475212847048240666317707592562612526296928701687733663407207483091771957849817196953480892811832028508837446098489981096719279782623391683136689267669916447545465006393091540287978050884895890465746074715311546697694093505445350405828182858779609774803960097058224538540297628435366408232649855438092228995800043028952408570545525058952664284212908209767484938010660056336357973851294150830249569443978051838892657459736289482393715358357253841015162683883529196480283157761979873748012164173160516168696648428696264197618881854469549848399540902258077712551283068139223175255121697522025587970971215556091075188261719794840621205021144592154937804731613325968426904288230405391341544216041848939864233379641207012757226229591580694502682042952837173969279600099064041887283848823035945412480920826805042984069462769423929400341353211319197258412988787335367998236115432781109209375130698992364597574622196496357393642032294945537033225199156323305166789021516122225304691714796016472387799548412646406346660499656528916543568018500712125064408142611489670268896456498710613093435665696245109867803749107532158977335755596594847071972668289121370388792431102062136907359489650439827472501000396071597801555806958324627572640003856329198273339138676129267958023181604194481605656170382250652934315831326297817386509096571705309399192611948017566309888578748109768319965562052801778903865927614966473359455536242387577533769141596387842105204994308178745179600105414456291567176935979475630815510269715815832920237638222925494213403016611527103551438972931391942085898903994164776732949296668314119993786687642557772586980390880214000269026352248059237761170952245954661458580671013654097530392232963827482248724736809691698991253)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1667601506366006631029033594519019675944094554665459230833381783870876411253534411,2505848169197843091267099700941,538817876078286,13600283149938443179176971421627091512212260461302422427067477579735135909957983678339,3397363053485408118209711258062317575537520099014557218724792016449429,355460524169888566612582793665215781510228884250019283469068808095,50021243569769132882888181050892497949212842727748749566455725,4305911890047119278,4630261234711539631,3405119383649791920,23855266499686195076578534945725532070641942319498000294260348021193191354,3050432971794649077610860654523,2810375918173663164,557755503714868008160394405751145736706645272578281896913863145321903532667242623832146272507966571982794,1014551351026793229166273645658427860933770662208178045446919210554249879988056246489755299834,10617874481731892365978684341804362138025436274259313831935]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 450881017115877221425472913254248172073457428728092433249953804652604233260432875295253129070113705800870475742361611054847059985171772533784732689946103963773379269804721858646176309039021153956430985167127504301782657437102773310848896951427342044958192113715922394741842791636422688821437045806128382981348838300625262963376348503105883157210678738549163926931880263661984514702720031345875826170453080108930132232552728062721725014530019184514930326323350446739286410704329240738732777692524062473079828882386918199483387105947958366407010075473765159591334382901513025793175328245979660165168496796904877029019028633794086148415869880343414339828418607000026843854103168079443774005741445971881010285137231429915099099070016367992399067145321997301895200698240400928705038280018405197507874748026477866740434327203198677197591339034209261744433698779769724263276084078998780758519407553059544650564407979677471320926178366604595500430765152794669224424211278346899635782659261688423392325126891181779022957470590713130040951761017759248975853309114720986514123492911634765646123018108635341530554484860865772725095427346028470235904244689463355097046382882538963905157582574693921244475896221706366805521046999560560752774151938605179404827881185911180335457593802784367204274766173057452811276533088731033766433986774272286736480733494864096725439449242770052902879115379554818212490765680882514474453890129397008400621765518682197216253507442652675388335773768269178740377650628285699572932447077215469668282878156845673677719582653942988915204921403257018918442268351966741620246454073038298704482450590639284710805641311451421285434268273165902937415693981881220638982878378068941283019876572543422537273376262150491414173972003923788871400033145960280599204948252726634848333614674065644540650706746734433888804276547936748110574991809277552371785534859754368909951258942816756798753587597958671190486704181246008367995563770703079685681559034932219371449535695938126867922356196334338972745049437847836494494452643590669990536920018307516907262977043772844886439550698330350269038904149852196303462208452222538086566635278497168413549453326816796461922401769593936058867177344570945740642567488552642840173154566475258713592671381424845584169283307881500881637580214587672130984874910275228914349477899665206530653341848296137211765490875486009887569800491259300699946929465867087428990986396020706335367631123397888549044720478670679557957228997405137451796910769309813712028699661461866634321488934984463962101722581609015292759497844810330661870792818157339145390011561660915450357593091454768648639430432025152363212674643711596331831602724842980999711364164752316954295642415105168905011122142008366789536038471842723083959441856670835662103324635338182822974454581170480)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [43389583208039772870354735573532865265813008816630482023395700,696978712888096815043700384670390925537653,85080409377229438570808282338099343735,79295429775667598486761529017756094139064501547384,673539249911855732306095021887101971392468523279495589,1393966071031929546616231770352971366576553,330785187276498868298474933450482178052238149692127398862709731773,637612614298776346206453193777013321063630217725751745,3387150241382492785279350124994,10036516933316882277773033317833114130697564630,4486062470865826263,551988664087001,2810375918173663706,144237545560727738000702436825411236322,5321426212271451923136574919239324196294838421859252974079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2260639648328478490067214092121734063146047525006442513983991780066151259337632204137622751665333582642994036219590690757279562268375859379615530865100055515486234168701858447475723802421173887020769881851119558183058552654261481835206819505512290491706948627252926421551201288269116431860600963250816705273605778428790501750994640397591639229678902878631792114262025015469905218889644928011383898974301589632211111511712834891443252609550212498362941680634387487063417755770490640100373567378359911792305370753247790766631663102178842618213774616308384800425279991682587580009182521064158869871736597161182588344039804859618394945811239157614102425729745761817278821433860687075648008293687299497989002836078507936361806047320881855613978987548164698096706225343556763434513284074763542421924712564756229343250381718596868598148993441123669020296871826670855962879005492077006318952206472515432639040165563599313318553520799856048666645235637331071782355175278983854674122443400825268451180580853241345655895153840117266321817991950242795446780354600217900882157671698081565054580111233201815860931970626368951704466497956769728367266317103309295608408835590129825213831297723362919844698622103487423573137612081178917151199511130170003384912139579364680111147432819284092863296633297355522363244691705152369813363284588639395465888037779965109262163272181129143333148539923939888341240412708453560256611771810671130828689286997714822748766192820973109334182875922216983109463719370597801202021538460263559960487546091346945699086926054110406654057043915809414273322530234582222943276460094314798518183464945970811354266072041930119286023473046075797363177495468714346029527566771770312842102032949634537381437495694184810355876108682772651959195483834194705595984591056113033994722704921058721009651858319358065702872555311307954032250373823589635174336517895300065732313386166602665999678797440661843296878465030775033691241722632673639554411865999111845574979763575614253016734916399417957316678534637493320425122474498225715724914409396375337040440250494995663870594481762910145195185819356378771188406884994015339308483040382185547433883428791462232768814518772353915652919550096390365167791537662925506897997814257439973062347898027427182468158191280241179376661216475759183452059950976851363774469147714389245653742965867938307762262248544371844074729828162915722657033436677455997867417000857730465308510098242067290449289951047961875284109589037851177085093765374692940949559271067429770060334872358222279449238264926723823764558005594615081975229168157279497024953500279024085832576491026158992070988090233244023441357354714811298783103771749607677150075788951588221356712414594583957044846780403774261188423880362669229329792138998573896142747782933574368229971101094205)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [40376574375054166103713556650393185386083878203287745457205927,309522350535479910310228649,305886717450398385488671403,5517633532353313208958694370202124086482348152186833515305,107931285404491728669081310956336460871646704808797334541664845625799646362590135663768483,317613717110868863481712842253449621607414918553644173162040177627,9991915442258127849211827223178911504066556900,79295072745955727255641210104778765118575355769837,23965559628337472008047429136701322536787720222154796766138378335017382911]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 212897767395776150854505963666710360160981240875632148064396328976472154911123996650866618482621894308568241642926082647546779065326272454218762708165167947717559693772023270728026517031192661980580440207564521554571372940101803399594131201303625990113504536683838802644156148090693930428536046800240102733376038963697439946177455085496374753931740696541794026434427475251157530546259244722609461068877640004605700888253671110611390357981432722643369017993565431439358342264122692819704701084902931799061352317137366813303098480392616251542217360688212115404646623665268539913567596470501401527552601321817470583775745366061237465505145328978749277454930702976872491877414481085120389222933418356889215590769620125297874295144824127633789213588476474598724202257261907926426498658327771581970096512847251809356897449128777796875591929570285977627949772963914426341496531479154088233769060839261622387060524242099301928748011574081567499824247518294256920813555254581298322624897444392218451071744465674924661748595348679098238806652084985271736583544386366286131430599789908963583893619118821251509934927868123249487459863164922812969216321452095190809782235263458687808522562750177202924042825475723052777408632587820159850736526522766288629482227728227835770863380018948944202566822458075820096166447993418977582405783050698035885747360301085767206125223290162920951912118087229516908684630039134865772870744932393213890951959673038813222327438694399838303812572533677209839714630981573718191414105408518851088717322400775186940490380926136862385477912146149528592863422236773943145648870997022280930573438010244230217430472669875652414620680654268856066741727706141053372074300853612591271865293256041304138824315721374433998100360240174849400907649360932654031986657642918513508085504437992150720106318730870091094749782721600258659765564130499366193108956875169383434256037283422212427425427437503227566194856538368728538966848974946230095509730487537826301241186368950376155234926251798163605737223477269819792777582827505592649295625022222311625419050811729752235586002536052109676204313169154169134314783691134541575040959978142750285125213239598464491122987318989798090186281013406933248499998687694030374590524688469037884954235285594590513770671040478874184810315190596837685293669026688410139605487019905092498427028697254505831649514823526007277582589868109096445899578173407768331095353628332310050451253738473722680917298917365341633366211465394067993857454495056668667354193333198455035514549566632961835613827495710041449406013770585580477899684877066723603728690314044640336011760540529825033548069262585045968430008889782172238169020631842074345919889975174215010699600692129869480285914481567004689012512083961654783955139424943798313220223208292373122172809)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2256013047035430721759080321474997713527984495075470259237,34399838300349620723728113476449321,4630248025539621930,301054408372735060392064043,2047364698541441415170712255066095569482797,205376111140952779020607747143664022579,35274390528624593089588,85080409565408419409273415886410101816,3723878398533872664343494800441,3723869935315049426208776008763,111411508285,464033369699391,32470161110855148254272,3367343204000643734258934494274,2466237714718043645774659859523,3783299521305050677263940039748,461828554846755164491035717,305894982708768070848754758,3763492480380868238557358765128,464033369764937,261150115777978264850510923,227301668694507496554771532,301058098532389076026012750,25962752021863400147132921242694735,305890112173789270858413136,1851340786573205404646491160347910930576466,2228553227175755047148752352340,2505885651211994240328923133018,276872497293144161027929184,213350911158652800849216742856032138345,92083500139,4630248007016658028,25962752021863400147132921242694765,3377240671420984715371491243119,4485992089236026480,2466271568036058467073384297586,301058098586432271553442932,165507141783267514213567019254441718905,30992789678532008598214867998979195,301050276302176912354686077,80427705743796209186721612236208452734,4630230441943577727,2069063687855008077195424680242260890793089,2525669720921750189614031713410,1377625204962054981138424988636404317828233,70525884537775496818356680808585900373838545433743,3981527350535795856,1203342803647942690460396748613150670861466,33650464503393553626267,696962762638974782829834699979537490392222,102823146655,168167706273830821572112055185643943077,508976661703661302822220967,85080734143377154207030551772196123818,295012731600610368238531756,276875892503018377040213166,2069121502376488532259658396730630276265135,23762162853617411601587,3774543937498765982604611851478749531762881421684514180140030113264821,3723878398533908695342758245558,308313424697861878548542647,2535607095586705494855033205965,1388512246455685037051961372330835062043943,309521317409670403855234344,27586206572935639493346091229558062,27666474501114692461457323891504438,9817686608908242480069699531584827,295011108088938316237157693,309518217924320462598321471,170161711527160271948743985524848080194,3909592909584807235,37340479921228655146310,85080409446555291025315261403993486664,24989127030200700483504968248898890,32470161148255189775692,37783490024808610936142,4053593749522494799,4053593714894320976,2535607091159018465829089359188,4486128434318423382,10884026937243248534600095947478644943449503085,19960208737324494452344765805180328,30992789678531565876357098164434345,2387020436816935488611519837611,48213658949332362991185637406048792887774232686106345047897528,257530865419563517665392069,291385068013400438760289734,10304702164991478401066422056662473,2535609509748473419240485959115,3367337155829698741366789125580,2535609509748473419229479876046,37635573774458804385232,1393966072005891313583303992896390014186965,37635663831053085717974,20771713134087215055784415351223769,27748544965491805048157392490771931,305891440483145679683565021,37340551996411657500129,416360264010431922610368782499794341538375456167646912000820033014,92450550317722588688372181858794121492704837547518,33264320482664617472132916907390463]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 432778275352105467881809918171419878919214029203232800018967549077098318094197230552045323746392125504442953291069586030356887742411437680421094890345854863511151005293322370217447551800710305432734297672281489690905210323201557396151996641929393519679674889738753888764239396290937986279120152908170501273018896308243186696922250202331885082038117952482931344507819065950847538004371617018293070169820742484738202476056913041758828892366657008002918459821507183708474792690205600877763362749340355371063260621575813312627600620105465527381799118067730195504546216514734274767831804800910121239379781535919647747775949956999507238110718980406617055926335124517860445638482311708444789899330731330770963840497348714542163589927529158560401300676472658697370634953008174973678604567087576197617865382205909720573884888982067325848320884041826771900727783024192569806379744492450678194365632626177606870220202938919819043930712111449207827542281109916362007767731931504577929388466439288010922272074103037163652079280573655647223474887799528180036333927899379218009922286818929379431376578283512608838912183730343406991318855256081798624281515211789178560054571273477809513901988626291516806186325251367656225740633477611270051300326947469408705393434415632535391787413236117382917615709229597874356127389836993140909981413008360430964372173137190738972477812099097894516148754972206424533321206056252771902177670695995855959432719694823364328092666211522020984720421168336139635426984017529094050570259753459339840188489819002873479575659387102792760338243078574853912990839305107701728558105656023936731211221681391692248045014071693078148788483065673356017010734671392165445953870483800014197417415410620386274653603046269027346898227715618382962553804961536159485556244507968495610171139867164478233383304675095458776653532047938080647473097453671025409414493010718649665929163782599841958350736499409770102050752405173502389462400390054211879530798790690788408801407934146971527868331330116494276492802554620546417104647431516868543588412691766999624026085644322413222007298093987563447648707094782424489919053953272761175504266331238004420202356860609470891790073235187692197755464374517772211657812289290019662717928693596850780355271386122880675768602894288040107913420814093929760160076720949057937866663212287965081552682070102875555310046978113342336343959979047872159709498732775698075716086366885363956541750266166801535838290560524423674152102246578337666894531624236488608392944649998208709342945207046690618103041745163163360342934146884238136812749947709026143437584299286300744372312137421224615094706067280798848272875481526086873238666704342330316863322249986187399033886286126369139671446576185626183111898493429437846347793563863531968805308922470658716488154437746056923001328144582291893860314589818974719671370781006878740590349209755857825877272149810494477055989093366596664271439773613338490169535696616970290323755172482209668291954799929973212995859861908088037502928940833179579570315973201392863613079603810009898127239779552204007758097033198923728955280764612355508224699370306147055180797)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [301058541002001273374520863,35274444571820121536044,37340191303813672121904,82955777585,58490900147502390790198005455852811827,3367453216250228667713392883252,6277847120962875655219191857390331363529418504176117888694,3723869934872273547238477412025,696975387951878086046353748768245974447855,6253339161641029494325319747735239096522094030736837162847,102822360933,15165884363526664913933218418854405305583417199,3367308141019678125708655867760,228896475784668250959579574707677964073963637053410007403397576137276255516586,114096781227,2436534410725430145578361468844,28558890615315806407443396011276207,50825227534324406443157845762669611600235340400993230450964413,170161387176995477807352392929375729612,11419359170177658461755825555295426930434815953,50825227534339022842177357100750283223777036135388203147179997,11419337390112333528039775472589852789741238243,1245276865699453586812212320080529463196825756075964405,21371640539758185857720672654446559917335091166784446767272189479181260735269181208574,2466209908391751372306081462271]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 182479103148142747464891647790177203204258890397567971137407638200435242694815427523009710019029294079846139779709866407160682835999624328734411121763835199534021113926455154474400379456261462962213130116935856399043507105426408046231780750176711078378922278715698348616230897793550911221847193433377697803714296841958770459871033973156805766603180200436722145566236610559780345294920876502414154395086508563063037610496190823181701942817358421858307281099599765364464138266625916140607047283645057861749465546039638872699935964928040172667517966195314477082410708779993810246095980763553934250521777947131326750643532307566167522142135197202480667790363159494776135432794278626924450644970554730655239660807263490955524339548431650661961212057842187403823509047862993679942888183683958710569059975927207157989607748129502191780325303158587675762672345805067641704910429453673198633904834454928367071181958707438148155907231803935587245302636247721828929701980310540328840734669967965132476761817957924993907178467160598503408225015375968391110202477897423266083479326250306576935373445780144605104300103902882836467634323665505786142922781476058227654180589176523261076425558408742341936880594626518279011685834448915044698052437460603321195521441562876942253710657059278941148417633141001851414417733348875506572378421439834246123344696446436785425213876567925740689965784566100955134486009802457505301298915354100640258369243470032818296289015122515568668321153611951579723880749783835866418592324928046630085369689429516368172395320478235757701508804849651117223181718633685568449762319136830311185964803151750067512998659510172869825041251838228287783372124121239735924990866009066423765379391269849989592144450277155102342328100513581347223688465254770430113704512227237969816519309664826287628695933940295622232348367926099623013094911014492917857784783844395534603340064635773969956391419351657753622436579565638106117692009371034054036932703779729797569038007524868601053752746191784731281324420028679315941356226956470554258328296536557350896846708241353798833877075459455121881544034367053216002450504241413868276170600930593113377778856970768298920581821033737652737727171216447564248929852057865045968630732972074454707060899609820980077721686800624909232305743167543695183281409874331190459146671541640511882686450080288016626297406062353393672316195965648703476788757265822878917275005498602761695389906254927891686612101974442764888372310302751324999149993185518482946324087039111677569319790170708119301271813586273899548753579001597353911192113994727459161291252720554318140906938235231885170695033005753835069743067005465908041949932162008178254345401785724166095582829631463933649111073285364874399145534031464624389841428696213965280110283054916374667633070397889348341867516891316752106439686238376566695425715015361259115018709255195628)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [472846642591804,225993748123297664182642430146966599746,4558164054496524356,20771653705711036570010122649647176,4486062439458420810,15165900697084577683212991300057834766845229157,20771653708129330787032541903141235,22717170354137377332263135310559604,22717170371062338806881139238254965,27747594227541633876106269963270518,696978715322035523773821349377396588558715,115706870140,3050424506805154581182138694013,3387157494051966750919270119806,3410823282370031837059577995446709109110350595384393635130260387674498,512428528089477,5709682301696516845443603174216382146270607760,163513948826715592325604758328233834901,2535609513438380744113234327961,35274372424054317791642,35274372443847674575259,30992789678531565876357098969741724,85080409446566175637804836508893460893,4594223630059452831,1897366487975846542962225387532540933130381073742920178067683540988969712131389856,27747218134252147849634,3387150244924393752633693911460,265991427100954327112661414,19797890041791246993900453969017257,2047288275395967057894539212131096501959094,3179184781838168748804972132793,3723995678507222218809292896703,3723877190198438995841274100160,261155133526670056931211724,3733781919438559667073520122317,85080409416835059856608916077070039508,3477168185889274325,1334056433762129096295370378574895902472662,27057879035472856562631077573492623266894607662717172616618161103950133758,2810375918173665791]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 125602400314277808994089565763876862735859993767991121921145154478675313939991515533280312110225899887424498061903785523931049066633026340088060436234175847557079331700336175384702594451473249088091392322422460003423787797564841574280408788105774810859290013203859086279760408514053223992494609203130372335157236976896834874897288010164182225149746855882054098775000521474089523301684441607696311597191843134953708730006715193069672072185073000860608820315645439816564469887405210681432928584925727371753378386621922419001447740340722083838145308001574448379857974663595148705772409414558557436727304848856279148550210970524570223501700576444290325409844780922845075989974741247475291806671687858213657388156286031207985291306927285655403398299316024482703149753695711952431946090754587282038697070716454369685996557076462885347437357073932776019527088307881077356463344105328928387171608265414564354861700842218694880695070626980571866281929898623873254952821066594883029910459922167561450860749238279188573746437425207055039701578786839740300509713612379342505545952510439203462333298445585547765245738362614828134901754374567263805161696926691406825458580479854912431403687728135949717656076593289298987002389813815354444586503843628017280551863318586855634364180714756921849093111542425208493914710127710962142824589113768862073508682731922120490144714573777762336101579590882866931239112062387843514771243731786161851311086668606555755596363205725561432398891082946544653839219053891653441051214103138278628252212608149977519363187343018362846575357168369244492154978732339905219152763458412464863612930589406068179627353072316415684013791949880015672932699717964498371085419456268568257613007374276150550874674838220242777845983020791946002890530212892114447212829291318372663035474777725493977837337638221305016204700493991341548137830280890869224869822229877867978869329959916106822202326876013264590622045177557972649636853939655771056841681679592540739574748201676306033282177377118202845588704987718395684650114449424681729394436409396120943571365744871182122879619911582083387335574874510685981024248655204503393725998506096537312188942204901383713319444479256264116439382067477186454973637721198461041321975507131643050509985321471902552262468390145740860504193875457042151182014430688403367381113419215783069124318775893758359933844703110785710018770870214870261936566084321939957891288452898429997071540385143395697356292230321682808355016131366903711578749553286260341391396371718135141895824352162602640888454133874475519224140392404597212087545668340284241004416890263909185826568280190677447893697601954469438872798852870872262531637946598085765881110066231775628481397869299949993740642206713230622505078001182190332062539329738685670679506145424157640343288404598258103768981491007621470965257626660420520291051022476255577657414780426630300451859995072618972195371065950284)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [49217995226991306189063516602181765777155016501204503885331006,4110191854149645906175587269183,3050428136091370625695795001920,502932032605588156948691521,85080409278156758284847949072724277827,2525689064472805861821340203589,85080734133502651802055275002784922196,6008056057977832256526827647126046850260719288049895815774,85080409327713050205361769213288135265,279557502960389980726667779759994455563823711373920828712140325603821069351588,230707494080038657235666286644863849732174634163422295089180494808681844128441,2535609513438380735317409577673,265995560126508718927526750,6253339164198836114047187248674710061733167116843630836648,169497097697633707674127224990917901234,3437809561731836831368138540211917040761660116642723617917823454395391]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 37594596081604588238113544895738750623193685365372052216006703413677256113065072384957634994111652631842057688573619577368478107249464951835419492643894057380853034461953129673517880398943456107106422532675728863159110657097308796402668056550522792510081101532678047955595075879824916136229049112829990724728491914098509329345005669190188277937720362404762202631274702661454364186699998089490855941226706135900401342035725931567826781463158570911204974538684271885374819210491534036638520751182858349918634977442104205309567565596792548354733028551097056325334540363752936130642171563223778541279222549314091545491037742378814820635507175706220326340769072057893466310337839709133142535015300520560729452120481453102429071824007741318146139707276374952076372981323216408681435128610901908818546355128140624554754906442683019557186756410474745049568545538550965528523199505505137472359221746692443604525603777931948140127439871588976173557289069951801282066289347696929318631908860584661353596128072438812997903462774839330055808657484193828932460668149203759213117126270508439139419687542930268376669181627761750190003243005496332717651446085570585834569139210674283807346157482522490972737858871254349101164400765545814685678241150871012934808919354323000791986885765482450708133392732256420586319099180002170262320078284869921432626260101690798045757506947111091159448001620040387494933857129185968909972617872504537359697880941426970038844467851969159151116195791173432199313868683256354353693487119433320084177756528056974635876440035926610313397793814009222342131171374950700122635113353560062276049790190251919255225308957185946284658175915777525198583523341694349633954595004935031231546173709767534238478657165394143000720500593985748081410514261409514658666956198593545436678535025705829279233806383078590348794720143839614615008850293236327819379378628310897187911388848236550108757493536935239180058565462179370820446694334515309423227992790293824723518038514361504573759500554665633193872165237965601526413826545411292654074982306244769791868119077463087572661276008134934083227508471625765335361022719375621627075348538852992299373058045678486090171659603410457576377904774240978323144926295568242948034061700946254996116447929545534225674927375911236327195055854739909913434268361630262395069252281186283278492114638004607126995119060383834323722319785669364568115725687528027078220233360835170081282258576127874461732098715851713443752154361728053559734760488736854766968126746120032435682831360225649855245873350804135492256921687915025742379102837945898096107198935398071572932795387275372025156682596038500112788019044118745920716601730939448836811955427898514246750455107607430392973385427511604545077966642383365321385568934741379766098577741472777023570611029123145709289837493155225631849633175227693006018343397368)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [308313424697795897379830958,295012731618618159744040111,20771713134086034446171294494178733,3377255186353266526451082476975,2535609513881156660471224090035,3723878398533872664346716028348,309520579431803472500276670,51227354376243619825158436566629812005445521556986952971533763,3260969004756778436,37635663806857926163910,20771713134083672740419935598296523,1393966071762383533127007692584784856628687,2228553225847157128276899806672,276489565526468874461227027209200319954,1388501613280131897320932553352704697351641,83086567334007867412788093005792787937,2535592584787088904004961877474,127330230831247239947769744988414010315014090481336763433196271906333426383579208661679595,83086567334034467470276515978724130286,20771713135295107641551540827733490,3289483775310325736084339222619003020089193669835368106723593763241461,1128513115656149547521669260328633063972963357056581118,2254235109981479056383734183173512183299583]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3021223199450252876473757678192138805956826283507608543188578966689856728334651303277950122909045259943929192915835454755858474230697868318178441987100369760555682068873807923131387642946861383866748705251775371067925964596821543282026768581453387433447112611824850183363250673426351275251244621492910796870997966965465263177068367734569136950286228262118150665699142040296068878145827517631706197174020619674162575399458818324693347706130782809555367512347870157615353748786987942726014062637030141793882079658762303718805397780723033655832648382276803992855088803695893323986973566152876443143559877621828520679893304658355998831575509015712996509630344409998857467520229441853963790167781949417607253068451671845788117899154787452853961578713359056328253347548735572754421542879283301809833693734544475410664771878048280467773733256693604846172003188680885922540845556240959159521961553398974406146831834031298228525510763572363567972510691228905899209665316373255469213992125582996294397406951082407826014160463993636379033313528790838131037134444833289833561265417885085144433594382866524908035901569227472666355233928902923346334594673931603171424644389309396846516180798109568807707954751263802188472193789027224472913032462719453016150626561102854581095691130884606721808306803636429379529469620225752451269798483351998094928148004429406944016344073804541422417638177413048197277975557758844158159754837089632101204942073033124031071351073304186290495124367482281230959595254127449095002686052092546047987495392665657527130364059609150591345089816658932550363726715116425313641611781313494119563968524033684714069828060145467973294917854948572868259167582455119022659210566983311296781934673290613433444850736374413530769782442433554622937121818363676779355336991978340233274274417609815257311003579651979216109868751554464533633896950697829069458701123081380210567245342979048239055977092076239717203327761384780180814863909493810527339820341361729738986652093308401533715580357120825374269833418322202634494603471496856435923121483318386841887586246667552515276325633397178819654824668413087074964770093881272610404920597023462836616540267647344425132262468192024507473491315155801830327462727374585023645469183181382722041072454088852921950014100266418838198346570778977727402882070829303799702211429946544380603512497051938875147843419426140123064254550595566128552659373136791244052551614542173357074085726248005133319747178040831825482784401895288581376896341154314091899122707930350553997774991906558375512121603511363175492189149305185786086520902867160727184472774172514822736815368293066770131932493347188404246180913357404219697673107149250754889174833708946780269456796432391894804415830057392640177879172672157637972054512406062695267911160891838348862095159846883733261084007166370989100584360220063618527482436695512900024626439950329632974)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [275160580959274943604685319674408877568,5068891273817662316398268707093436846171802016532982569889791408127501,169494825839859850747184156176257072659,28272990831202523395654980737137973340675841215761320023702683942751125016,272032071575991224856591898,1203318877138132679369183726364640592936475,20771713129248412454085742837120546,2525686645587860679074663120422,3377386961038708142478320352875,308311358410295443220348573,27585225991437814761618774327344799,170161873994446093104884662605880508068,5709671416650001093298491197036747552300449461,10151792288128241692079687796299741449536945937026879635141,231612340889211072662130382093439642214372254872164334453701978015363999809318,35569538438201992593191,37635880019229707386702,2810375918173667151,1897368297337668824164875452165440898720473268457111909845619438369910775848976226,3333000207026241381,20771713126829232270789476226219917,11374605215989866659952534544913617236760772513,20771713134085296324112199046676405,231612340889211071657426305501762906674639943872421633673256609511794413223873,1897368294466164733488472625330406909182785253861708118750380037289508319160516550,4594197233455873991,231612340889211072862997637625813426657117516414809659768977352238213104222162,230704402070703826648126097671802852199292419033666362941500355458923519098846,309522645683371894986719200,2525680601992122587179212390374,226183924057699201561442229364755946550839296413617056129152103542048531169272,22581499021349098471418,58441194852920746950651,218001829662727834747721229707197792252,1239316130111617717723064632332870882881350863036235775]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2229575236712595078757552759307549776511258453759812797220733666336691808483831275470247359943086442217907952535911649867610397650734560928368336377563633739018867750223951446686489562267330169556689690653481809269137057988174489474310406733366893154627669289982522893067437528998779287314051657089832726044743651483805338848813448365266849748933871025180500901492687984153785049296937536925179164122131619698988610033171618841705019391080023991584534014300358038398318846739147489958344008796416578927015123511255666640834457598210179389823102577547146868158838528438762428486596454772809737402999310300342835018815425261613490652440439054015791925411612532122583604311588724045467796484626647527004994882168625769549499832975019045698103706344467542449600332139948193476638271163691830667195882511657679873854646023007031768718662298158969048933062843311296498966951756626514712517466771954948989806350561482490205575495565835309326377596308657642580268051834943197692707032987972431961860358925404533044962652752249233808411039168808008413940794640669310366430118322517442304148043974123187003005527165612554148907002051431778111469314327831579475907829367168256003547172118910166891026925157675082183058961250575017446020863784615680254274998276811318801714859659189680560786356571573227294831571350175013301748766263553448942084351329341537791310927069090549882669688203231943245710110915430980268384145723972518414281256940662864425455227044902148453595993292924401623414487679116792682016956648683564053189207520698478209691096558006818286692795472455971359447961836283369719398693479693567130621545402525331299703214417768875660002886968873503279757619056018570245936384484448670751826106676522683535047202178352907853061069356583139286202958346942625378189951785668529923023772321117242295257960889180971184804570304097190520040585751082828514118502055790741162418076660262944595548780244387986550993588198502150706144763303975859342652710237419127907490648994659724854274352636698457931353123482605363280807682570722660266162835066648912362274365351893012411532880342262594497860613424035611735505580868884188824296285383657289589548855693112302689490687893290539419483146563145982293365883116990971639259549318549871170461538905978117517778732549674103825360506562335210183596228007921741390167552191142181910041220373541829053989206510213325655138020410338987459115738990960558768296826554776178232016612485065919881329635719873284188938169540343636063048467792475892057608441584801264587349350888493767993299647465879335415889941124616802265751868840079569230257944913325029138013371678157524945096751890666263767915405074069967094761184192905174961631610244431018615313345223585539791644703792236345401798641816072124469650961764850113484300972473696371670039613068137610827473889167216979298436820990786064082286706690185198280137554930105455204529065923917649399616252940636)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [667516031248460165039283364100076107028929202350604292,295010370147117771401085193,2535609512847940792173610352908,3773381483992360453135567307046,28272990831202523395654947121173061590690481984072374431245978411114840418,37635699906023689306476,231612340633076763957272852037904373618397042351450762593229093173650038079980,3120278421978758243064884240356884060196901162660310010728361811260387058779144703]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3072396694026527785108074568015728952937252900317033998308213865214799571247650339483686124856641463458794043648222749076023100187886531247148859812132051016536561285013714839077802463566079644030668227590555831132906742079790583942479762215352728189241294668016291631627805350172085751535257581200823065636659765191136825523616888419697039456525108661257684476007261767672295572271602335198634448845199225675760691560155807762595348928376757482222947737002257157272078558084072789413526412158755942529998545873402719706060487005808658365771151739977136090791639255039141283695726759783068644363172768199225518690359422753533409194419575965972895641192629269267916719801989010383152800161749679016814385169513778417868974961379972830497678086784321499648555625568519391802536237537624884138424616827553541488102368573873905904691212829432637704026595727932576100712601157004020097863828070231879686653373472466948822958455765993378025636701539217922158109536291875705714766399391149021985533499969566276139599548063505717213239348280267174392009426274745624209429051619899497368246939866461276684863752059749522565187969676353063027512789751803601640631933379056402632148153724856242043632506178108583618098222059437536650477733528108821699715343730731952196310354605864155270689677949651316589519091073974444837690223257404331187129475188055862205333772664508430979015068201645992030345506076890807817632031684416670150710078207606088816039924800934444391077223163834054800996840062276307503841568501607747301116923425300355618788238498345993737683939643657113436618857217545219763129626489235347692479009510234847310306547148679302278021397372369862149046691389219410400745798565055792455233551364160595095158687325152783096629614342249325103303226259397106877470501330824576727137177032708208421577943202841225394173989389219627993503708970675666636615373077611009737522138995125487402368241971071314627288348871579834267846063570101549744672004899106456647779278077322003113429428809772133300324315674415742088412526271419561659298939402722559550853908954994058414440895863001985884931158832691425381050082431222783886924250778285130971102929632169959288481522117807087630504845213378005406533357259043076838464447710798405022657695931366468499225906450278596684026669397127685812412774073760605449709855494572685290592316693950044501577548656928552035272678527711906548050487108481178860644121969099081983269465532903779536864754276077766172330121581535337330080850812007974243100014279697721810635097550069112200954916485925269258730325789771263326194084000303345346438379168742397303885611207633889365900425526612440455004772507497448936346577358691874214972726086906441317364418821272107326715717704052123862480724949317613390647329885396629212596732388762105730945003458326499155579458032108)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [22717160465124173262914251029004855,28883300214535773545686455465165368,3367337157157936372267916509760,309521760077484973330580071,3451292822257828175350906498569855396932007444776893555898239072748351,45200429436972792297477029643093116462832621371137023965479745,295012141214655439283831618,26713858069393739006789,2254113484646190218856530814700524784468809,130939343416618824950044408346765574986,123321945666186998746071886,308309292032646025866494800,3621195402294608721,327668424524627,261151591571659518334747477,538787542877015,20690543876752105810274801710056282,419648862546281633528567431342670706452958691700278316976960848744,36602664210315654480746,3050424501049752422387882279787,15254164748946138554231537517642612,34831632655246777533302,332092512813943,10385792154261403776670171677901689,1889944935995297201707923611607032525922493188225246432678306573320630904855872390,35569466310229545763719,30506893262560675186602127021327240,30506893262560675186564740404757386,464029343237003,464016995140492,295006827147071980487459726,3909313615108522897,3909335605877949332,3909313611885724567,295010368921859365391844250,3909388382436475805,3909388382434509728,3909388385120895907,481642735682468,3909335605878342567,4017487970317321129,2720464469087765420,543190959211438,3909313615106950064,3909335605876376499,30108635455094245344181,30108635386924524422072,3083048527889410318082139926544929198243375783929672456470457948949835223973577659,327677014590397,3261425911949321624627360429367444552963838184419521807296,538792912634818,538787543925700,464029343171525,309521022117658833593451462,538793987556295,4197618765568033738,2416732202847744535641564791757,4197618765567116240,3332927621004280785,3333035391398331347,3909388381899211732,3909388382436082646,3909388378676413400,295010370038993982719673305,309521317409705596817261530,538793986900956,3549056431244461023,4269685152475923426,538792913159140,4269863279803909094,4269929250501575656,4269685155698983915,4197601170159846382,19797929617176841428231210399319025,4197618762345890804,253900693057180352771146741,26861179837974454256632,26861179837989486838779,340889142707196,464034445018109,297428516934245598341317630,3188928997268407295]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8154273932261691984349978540063378477789115891365647657795184793303548470354933260981640110596224837595956906436636355350159566267167513543581297407273490096263343524169790833731876328958376464435128561292001509092286652323800688362448571975342497555914231371817789548588287705681362625125071780098361838980907052128123374779382722647704865182585182466539513883184992479963151335015868861959132823601154617818773856964569616027554903252400113183236608882582630507130407955723911072830118579255344068185403334577884881940478558561516623267058945564854747085052160141913835408277043012920845278791541110820584486924265008883859995915082291152486770056183377975517063534529625028264238978851054907642852868176773401226271973145497016032682488671521558720187703963887322923193135295348253993626153168076292025494381517092031270611809536492456192976277837876350213432824955662414665902680644392136682342542641714601968706740600395729927821640949658044818142169538964220222603030848310021126644996550970023919326484182330078521804252170623904053101457211975062591921706740826943244197919239691064266852231135076659134394493096956860112724765591864385987412484759043366078880126993365762803920911943515019932532314972410290326388649697244851350981496198402179274232794322428103361242357290186907571691187515881948649131314973324493390892286557847032792615290672290528722584414331013060030653034234940818655426999479069535692926821632538248891623892655451189381656516638981141079617826464017369320538498225275710922571041851008453699715230502662276994094396208402855393355049259138221545203367959102338333919386399106335330598968489569555741695284470007213940678867211050524627390406731440932968589962133678848227159577242984725221511493867552598466619863997442624472137279609683209392988773527476052530980425122693509793458375985014643497391438469077913296774029828300077229492282844516051120630767966609398258942490943008905409737210240265119711772833533169214784725048707874939193247018620535979284280817563458157921193236956830496751277490112953472285997692421834517055082256946466192392265199591583330115049860689537474282374184406621323143551359230851163475418248322073904870258976849396546145482253833072535793423953267187966051983260482476930787861344959749371247361339723949485561762920113322060898403278925711126630121552642962318001937568458076538108483882306145929598739831220347076723009616686127014698360475912216705853881088149307698568964596958325840238861091935722090548789022155758695871466928431752607145566384450880885977784461331222559326533107955945526404690239253193011060155788733093157544075119385316716310693930509048525994004654318441241458197096606246176390510423346537520199766223642009446324127387576545748394455189905919230972739256516249230674310642149294233899434021103668688136803940731738443861806695115441939041200744040705229793873105172194574707618454286395017417212733526698070311116919850388334207173097006614439742818832045555874756099691946462087361333086962835947859542925179415066125125068906064415145654349703827170593321596776860038296638315827692)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3188794843964261376,3404994014356587523,4629973125887443974,3404994014357373961,4629964329794421772,4629973128034927630,227298716170479831587111954,2900529283439936533,2900529283439543320,4630107279459370009,1584749446703605406305039696925,2900458905031951392,3332927624225506338,3332804475701969955,3404862067592545317,3188689285478368295,3404862069740028970,3333066162691523628,2416674169685748197033971172399,3333066177724302385,3333066162690606131,3332927624226423862,1808379354818532240266023338174437263091071498093020818861336677307790486240052284,26612115992504192394536138495116350,4629977526081438785,4629977527156753476,4629977527157015622,4629977526083011657,4629977526082487372,4629977527155180623,4629977527156229202,4629977523933955156,4629977523935003734,543192569824343,543192570938456,543220756857945,222465965343991384744150106,295005647204031185825711195,27747218096864454394972,295005056800169633320158301,37783111678449780802654,309521317409705588227327071,229723652944902799149253728,20771604159083880686265386021045347,309517479982482315373724772,309521907705524752689808485,309521907705524744099873894,309517775202462693835424871,309517775202445088764478568,309517775130387494726550633,37783219778036588037226,309521317301597208548689003,309521907741557939702285420,309521907741557948292220013,309513052187373504032687214,309513052259448690256659567,309513052259448694551626864,309513052259431098070615153,309512757039468324679861362,3404994008987878517,3981597723841152118,3981597729209861239,3404994011135362169,3405128185109562490,3404835679313478781,265987294922175630145373310,265991427100947726281360511,212794558642941571084338304,265991427100947728428844161,251482546378114711788471426,262354761052225871796814983,34831632582670418068616,30108635455098540704906,267204780931709796950393997,30108635455098540311695,552017923556496,552013628589201,552013628654738,552017923622035,4522139643713373332,285334240503034159461450901,4269929250501969046,4269929247278515352,4269929250499740826,4269929247280350364,516831403197597,4305958048057803935,295012584026615990945006752,4269658764196856995,4630221644776752292,4269863279804302502,4269685155697149096,4269863276582683818,4269863279802074284,4269863276580848814,4269911669321385135,286545526587043738820199603,4269924866682537140,286549955228785302863791287,286549955228785299640730810,4269775323435254971,286549955228785302861956286,286549955228758911361664193,4269801711714321602,4305962459794523331,3188794838594634950,2540322667446682823,3188794843963344073,2179001769039697793960267760844,2468265085219914958,3765255598414251217,3765220414042162387,2900529273775867093,3765255604856702168,2139341748600321390945778549980,3693261764239574238,2900458905031689441,24794892168196845520100,24794892297952102761702,24794892297952102499560,24795396701117885367530,24795396701117885105388,24795396701105000203502,223678138114639618760295665,223678138114762767283832052,223678138114762767284749559,281713661005989281802798330,280502669871779273676965115,309520136601859309996360956,251482546378114710714729725,280502669871783671723476222,2540322671742043391,3693261792425690368,3693261768534934786,3981522957050463491,3981509762910930180,2540126954376938759,30107626648766975100169,223678138114762764062606604,26861179736819384501519,280502669871783687829603600,280501489100014571170841873,268413411711666180753933586,297427631382417280946881811,297428516826132819005359380,481642737190165,3981663689977644311,3981663682459223321,3981663689977251099,3981663679237997853,3981663689975416095,3945494157615580449,4017692479480087843,4017692487533479205,4017692487533151527,285334240503047360043435304,227304030166014491901707561,4143749286165005611,4143764709392565548,34386910944130993800496,4143764709393024305,214005550966207418919863604,33945342142012089976118,3134881389465748792,230931693140413786476234043,230931693140550125918078270,3711348761387058495,288967807336567059718849856,4215751927169664321,269622632606906276981491012,269622632606972250363512135,269622632606972247679157578,309520136673969689182356811,309520136673916904034288972,3134819809297483086,2416686261009979831313793172816,22286062947366245025108,19797870205722967851824703669192022,262354761052225875018040667,262351219097215336421573984,538793986377057,3981454772028720483,3981632903649838437,4629973128036500840,4630239236962796905,3981454775249945962,3981454775251780973,538793985328494,262354761052225875019613555,262354761052221473750304120,262354760872077488655484285,538792911586687,538783247910272,4414040056906139009,4413934498418935170,327677015377284,327677014459782,327661982074248,340888605836681,464033908147594,3981632903651673484,3981393199377565070,3981632892912420240,3981659301863245201,4630186459330004370,3981632896133645716,4017696910007616917,4017696907860133270,3981659311526528407,3909584125302162840,3909309213839213979,3909335605341078942,3909388385120830881,3909388385120437668,3909388381897639335,464035518760360,2139414292856811978797349848489,3981659314748147114,4629946733313410477,4629973121592477103,4629977519638988210,4629964329795470773,4629964325499454904,4629973125888492987,4629973128035976636,3909335605339506110,3909335602118280640,3909388385118864835,3765255604858537414,3765464512067814856,3765460114021303754,3765460118317057484,3765460114019468750,32173914188804359439825,4197792511221319122,4197726519855433172,4197862859297277398,4197862857149400536,4197862853927257562,4197726517707556316,4197832090420266461,4197832096861144542,4197832094176789983,4197792495115191776,4197814485347747297,4197862857148483043,4197862859295966693,4197726517706638823,4630212839019922920,4269924875272472041,4305953663701501418,543207871759851,543207871956460,543220755547629,543220756661742,3981536154948093423,310712679712929322119513588,269622631183768794732414456,28188912916191249417726,3909531332636329471]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 198290815081282965946995277792122401574858309748308279472563072789927795209710802934442481160766230100744098732795196989817186670129377376026111039676810781684353051348419606662338043120987826573021163661600001769541645016426548586027416137714500283267492218084236973676910173845295077447701128310012754212696995849833656654351627019665704308351279517254034866227037499001714681492880683846873030135583397595718921361507517045019082490858247642975534964026959562206305901226226292339855322699360860317499760876001349302571212208218631321771263769638221268081820786049049782624765403128355990640707113061699842328958261414645605379483411854151389215289681956934547213879127964271315752196132745896011711385832539746903161389874512002464003832214392267212136571128331043840088605671223153073820299821617266787953350608184130583478067252527726260627113423335697407242924240785740357646439652738168938237320951621396480929094411706653370407085152449964198648799735631517495594963169142378378643513757434657370193011199529928220959469856452650030994424777749567154510079304872456780373892967568442247522839156003988107939032850694836554490556424693094284624265382430281385496944267866707090910066733056244726898569219422660410531993992543186163925952189887119486638262836920628855710387150922709110366864613658430251579605727935579352378645669079598500539676743402967444511964004732153676352640909808444510731956904509798013241099683339462755194163388576148262513047375496319349337095971582992293182365797383329458272615389637765599360757911838764434762760064637000824197333113992721556910680723581973575632098655264935114108666768159733574252246994272106707107984273621326543173578828424115631045334602946544850405576506604652583922340796266803876293101428439574903810286420525000048984812145787139794669571307040739060576600885135167790032794568000044468821480495686023067383585615896820988353081462686769520489909320202542889836481856504888849271692096127217108775225168778838871490118425865144552937607410600424844332228596535404580242584434718956287848264917231464426425234125154001994178386321821936843619409216856310758359733747472120136823239786249068864917030928701810655772601148290537095877805718054097418467612151565280421261043884892409602172332296418052044189744105644546553373653639882574430170927880633922207640313593019657405166368430245674354751682091944609379937171304012654014578192695133354991979115627953220278560424044496551057517285881091600193412513135770956577748834508993519340390370094108076937677971606072430700904197746798492937707622505413122888497741044098715793730758714401324129853631813759562721789955300446330613299627911286291635092091784635151195755948594708987091900174311947150755902662487571218690829232345388292790535971744967093671602647700243826029532063070509491823786513172155825786674293579727737368911946436680630230293256258104115533152919747736909557738167064466387616968882241521338610619664624119109823582379464600144517115105235391762511449821350110180307776218588842818323902988336377444334836366601523246966183921366896090091023996387192273462375320046459250991195070310395041434923739775883460170800860150197388475014562134503653168804754507611550174777049141160879433406060740793262291425403053709338757046412772447490642328198523372075311271062889943124249082077077501304614140817022380356275610402637905895864409023939280754159639908468498750455493776020512044538441629096689607341163770359397479313193161616857195493081721756654030767975019312967204878518359268006435938085761578854172851858146401347627626066288405240701817267663604269665019111849050413931032105195300378319532353891453555116464206190848834534420601826173579467119858938639068365615867086176984650381824023327466348482376782680787480661640388242798602087777391348221)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3909531339078780416,3332995813542217217,3333017807532869122,3441165780369032707,3333066177723909637,3333035376365028871,3333035391398725129,3333035376365946379,3405128181887944204,4630107283754337805,265991427100934532141827598,265991426992848141084935695,285334240503047353600984592,285334240394947768404559377,3333017803774772754,2900529273776129555,3333052994590623252,2900379739120748055,194651372802360575288460828,3441156977833559581,3441139385647515166,3044734649991185951,3296967015181076001,3296967002833045027,2468265085220177444,2468130931916424743,3333066177722992169,3693384924576106027,393660597945900,402469307434541,309520136673969680592422446,309519841453954130643535407,4089701713528899120,508035310175793,3765460118314436147,302267467199971058545215028,37783183744840985626165,3188911412866336310,2972668238117619255,3080825021809444408,3044796222642996793,3044796200899724858,2972668251002783292,3044796222643258941,3044796222644831806,2972595670350186048,4215745300034668098,2337513710559445538330243384900,288967807336567059718391365,252695900208841591641130568,3044734633616623178,3188920201175385676,3044734620731459150,3188920201173812816,3188920201174730322,3188920188288910932,3188920182920201814,3188920188289828440,3765464516362782298,3765464505623529052,3765464516363568734,3765464512065980000,4197814496086476385,4305900887143368290,3765464516360947300,4269872090124404325,4017688111767111270,4305962468384458343,4017666091201021545,4017688109082429034,4017648513778927211,4017666099254085229,4017666099254412911,3188858635233543792,144901349133823219849134191889670358644,2179005396702870815664835020406,3188933395314919032,3441156982128526969,3188933377059735162,3188933382428444284,3188933382429361790,3441165778221549183,3441152570391807617,4161763684406019715,4161781306925729412,35274102256442300450437,3441134978205763207,4305931677227501192,4305949251964782218,4305958076243986059,4305826106662471308,4305896488559986317,4305896475406648975,2139414284150363155545570821777,1584734937823747352389596235413,2436561007091750084027724613273,297427630913880183925655195,288960574339203587943450271,261158970269240612908385954,1862017788374426322114429470373,2139411874859382312565744092839,2535586537648440792181857601194,2188929472002606168336065119916,227302258882196275537266351,279293744088092273029695153,34388009956585591948979,19797097653767791632988659221415605,20284826289905448847676945359849143,222468621639056402794038970,227299897410698060177753790,227304324917506126621853377,2416720103701300881718806070980,309521022027578026697705158,297429992673582371053258441,178940503226575527728793293,215210638998255837792585425,222468621639056406016050900,2139341748600753815682359772888,261155132806010540784633564,2139339328978659500904604518112,261148049256180663871882980,1584749446704686358186202908392,280502668286327467560158956,23761730499256014096109,166828499292906827820227497280958908142,261150115507762287208285935,143567333845580147722294597092966450934,2060181287704068120257170523896,155969288980203687767852795,261158970233207414619784958,1328608592659095868902732495505557891368705,2069063680715243330078709641502123759650563,295012731600467404611929861,2416724939404651450613618493191,227305210361248067991783178,261149820359863701973780238,9857588241515988626917533604753585257411659536,2179035627817570763241108293395,2535596211121753634608466642710,1393962747637560196879402538445858148468505,49214831793983334082304476397463050175551622908165116823947036,6007669896726481189440071813590991108857266629543446791966,43390417077189467017988653293165564067209470144019548194031393,3195117361474314501264742237645122986708888934400173210970657619592995,6277724370165843471061116714369653680199899152738939455294,32470161141624292919104,1393942805972002060325963785051956774324040,170159033932141251440337205470414128971,20771623968550035493797628031813453,2535598631334360073257549317967,2535603468218824695829374125904,20771663611648611601989458031822674,309391818607489575830889733667752033396146712614889110509003032409,261146573588835516111669086,193440528647535644902180707,288967954964510066754930532,15165900695090572202071140444275536405828618087,2367204931050850553443844573032,35273904049691459274601,295010370146974803480037227,3723985993964836054261940635501,1125555037457071106449221045336307712733004350326720374,1897363773435877300370821424390832677170474654618537635151038016056895079297992568,2535603468218752640433017276281,34536322565486465271675,34536232504485276043133,297429992673586770173773696,34977260795473318561666,34977260769088261113732,4522067079435601797,34684058707055683258249,2535552680641041085551484880781,2179035627816958242905461049233,2535552680641041085551486453653,309520136169463166354868118,2139382852079341359376980789145,1214212565989171578701220236793348524656539,265991427100947724402313116,2535567196014765604528758212512,4449939106989623201,2047284944861694322636779961655707525072803,20771623995146403237001125813045158,20771663582629964478425108410550184,309521021757291681923483561,2535603467923100116571523139500,295005055701117575633979316,2198842661361722366229431207864,20771604179638571621174652308572091,163513948826649093879038051512514004926,309517479477901026290976707,37044827386399963760582,309521907543375366842173383,309517479982480116350470088,35273453658931121899466,2535588959633141468272687073231,309516888839801699788670930,3451228627691291659846394826911005498435768705317726483189252277815253,43389681383544494155053455712200684729615742376759493382457304,24351954225629182445529,20365975776477002337445484609947612,15253837913429559394656975781251038,355454296009766129016895772492772210214219232533205607990165915617,33945288105411483813859,5296591965764708759161798792993247647658171676850255382503,5173980346949950919858577519251030414120024608904657324008,83085188219319142924822189584050440178,233958488471912458624851263858265835509,281706577618392367849555958,10385831768338971542009828029908985,19148654818123022965204587353262077,16877005108871725987103547402504190,3723878399419406515654096603135]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 117320330859271977772689925759525851523056757460416684623928924111185899568631348807027239310105517905542185585443917408313144100294139267848043366816808913983822187267589735637133190423215337179693516146176684737219344279132604505395671722719135781708404625136714245024278798313274053736817999408770206671259143575625719339919483441917918212231652698582531220771939298803220137401762044178784043684741332305079205287543384249010247151795753052510916386559237684729496690355321963868181902039282252697975178404585309101395215528968341059861404108571920941325849886838928424669566416437291111051077276270454094484226950341795722932953539463428159200660481530856356731750749385122225277079552803576826825516880888919416400924455376806842327871601783239015507678040575509278260803334959170289495554553994956733914788438869205918716604603027911605621912456578615152158773446989286735057681335653281529055743731785514460812294302306674666330694087696480503736145243474658156308403669022181355326284532356437168623985172713128943576892631521174072040058571258997022246560302705876780954880424460116895600232656727119628763584750900159652704962252721457493461136507047967766357712599912828047235778001246198032896730043647817046088871265646725069470063217533762149908338408384602930698068716490649648246372710345555329440675001848689827670591970500517080464482936005377477923792289737102878010384901092902705166220411336349415441162918277738078730675462536283674339933140122857937273040295424800089755049675506467320615647144618176746795854829406351931126076880288751353950262776335278961336220406546932676388937276586182200232749914385267135264178618960831789771064057051833620310301487282813001940852927315474679349494272589981460548245971328595486572299758210344816482897659951063232137603798414329806061609546677007047300492136561254948400373427868463117336243506178963211468468204161815176717022532047173290170681686387431292676161734513151596653639174657011627995654997008123047212172718068076078818148324971508809763484755238129136549749275659952268392108931476448141501823476112020235628943199565001822131165959918751436521258783906727682703949542221683766456936350119586007961361831314496167767203015714515559589263758628826384688772451330365419376046789343435241936620378022006684220636670979140380282925205643323613753646740010854664643082799353642446475840951156372664193850009584062558482154295913221461534842921614269871127120778674578541154758911735385782013138200025686415414122149255478616683797098945538377948938095813394442823434408639985205856824681097703844168959556999429700423196374899754458875171476593743986925990130464394986980878112211970799353619670951712446907826830458690325327769329738529056712691663883273733068276067624751958588636345478786707026008571068189209229004627245082436131790449396098171887556233710121054061363285922095632435094197265079853211019039470265503719063424713892723092615621560828705742302922775864607053523847062653773450654693139720322925874058523564269204724218128620141668224115985351431269128141607288618228348253214911232537638391863287182527269770141331795817559482455472221600375109230669416391200277740096649224006869899916729721970515752418247909064873112442084070341921362975892593516607831463070076930861694294188994833909876481426573693478523216019651708962657708315935685797892541332715891123086229957731174464237849362172093655939802067090770149757953545898320142166030800760585882538313540243161426088786138202360160198910920971073183813654733098922122812283734923989415679343701394178422933004811826583910571073081086)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2297877871589615669211180845056,28558900509164714133691718383454209,3367337155829680722555200915459,1393940811561922637386066330777558029453322,2535588955499953958034035722255,36454964027177931065454,766323777662349509022188151624091960906973532580759673,51427412423242757802273201008731201062080126246840479970510982,28558900489821163078004112812984455,5709671415983845632300336168504321282371766433,1198452906013359217077702772906,85080409416855611595542364773040048299,28558900489821163078004112812984492,227302996751809671010338990,4215789310565009590,8631781203356565153937626084782490309680453157890682308902,309517479045548845933938984,421287335915909808588854786220149999753107112686852586446720125234,1203383350537975331182300942282685817440585,769309624615321388236043446384004284383967876746725791,1393954103679779698685740238782634281814435,303475654573278418782079396,218870587480684426722292163394278334939699307263788057700610951651,1897351099840789615787158010200181686827389696331313074435173202471906878532700670,30992789678531565876372490521922047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14876798894385645512310101724197804767662767996894311829922482476582033448746233917358139086080481952122343258253753934018693977307680323710156784147400900930727339471840947914132480837363694571407362870225397996000704401462324948306548219267525182935129662633278477753344330345058798636831607248886236406136927806025465005794023796359437264375090593866465425511037163756820960441124129859079497429248696055819195923616950292012252165675971780408102219511112219200107075327098797522899962674280771852786038939955340373031298272356789312492354716358758555568047096512801360848037813272707154065606569322059701794424130030148059788538173748789081858859013538380023632728486923563262043950012110752339903426660570536702123162671176261334539814418930634321172929575159952428901688252499531356655463202394421326086145878102081049634766454165311809236859824193688912447368738441755708432172601769855148487423136488046305235308716903043508331119255117830452736377766878323929894166131105635594978664546564747132331221934975434342065258512143041112676200231582131655195765225966644401275658030798070230377059691095671765609846652319044199765641143539354884941584922568334525951430081961142462482110848438623275438997825183497792496483808696963419843743007768363474101156145832441322192396778587509026793750497400744179796917505668645767916775980376392757239779893281046074273240529820116733463511273978418025320431832642325761236625544596517605119706640666848863541080742135647542508872686299152006133649943454056811013883843315183645754583206990194449713399388736940272283716480186861164185197209442758405666847583722826746197889906124967770558804779544140487510983783323103304610311378353557170207705325620874487791599889153770819008205458452553336825522595251185018962399400542995747918134011882622397544972465136838598678454700262973735689594521353834318939254593398151314016049904056849030179943625500638849495734231020860468168072315097703495224120521096662190551306253924270987272921929676998045093150295799585052273230527669412595770596279239503355427430071386826674878324907568636502795746045018239297128132931036717871155865621368167815733178915082483731554612128141565971861732175798597602376529522028331364094007642123880525619347324034223790616461036295964238197154411632205918536498926132160232788601615407666044250723775761228363866333491425719374214078174942452763754385119236784906596009967004010538072016009233000444809903110424680797507883500460055769758335928798728527935292720817508775416691713750249250410780287473752613804036241917355376764537598501908165066656432545500374469176038764738165691608935582337416279128451625113076496595368042069101370584773513261699535736734413322444327815644904880446238065871866475639818047344956884103412433502514909368289671672348598626055672268916203293630407455428898846986408942)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1257898213499792208667982187069,28271763910067774485595725869682135502611346851190631892234752473434770078,28271265151054432198759524529903025639443884564018814891643852056645159675,1393962748367885433997987246779476648938277,3733781919438559667073521175341,231608032204235738335071332041313468522568592727618502222800987482531681422226,231604498510106181566412165446311982685536937759824750984884744270129096182695,231603725514515341023267972753655407658686263235619867901590566067416030661562,231599639680678041009505811378184939659618412179108343032749909853075541478369,573441920101717125843522090873185979813658880828885952408547351578357421297473777275211144880534365981695]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 769931840534820707599198193214425674913760683064389753797286298184318200224612173260213127458723272022652820683050003514775492981519542736999512169710663238197138783985038935644710145345900604579437256773524150218449107167278195369381601054817285038698175635425307093179355930587106836950072754381299394014888089137560572423453422257548545210100644837509406271893478999457567999127403853018014332685605855209809345001123920643295525253200777352285753154475814644651753099315179158710618751131981947308268907576423235481669886776313600065575695674197720981026968960098547390739891573926492639369317860251809597527133958458260696624792381611213311406351882513259032027563081559222123027490119258983085190308247716617150984518303300169402667638976167706347161149590302752939602761663263224562642366464212341289424986546405021780821541480576078981046568889422040629172543105819932139706900907024098065492480888750532104029787723078964809440768309445182825711216543217476728345887197479176748656924691630672981081129388930022394714505904552355727114322335610338643305675672045349692707636182824605599954918536104942357969634518657911954705622739953659227326919450547620402134753246369523196546602756692718696994043473333588584068867093677525481846042457586457484016430525255807632089634712475315709620628763083796760675382873962194180902776108511858481277021266340564275653975378396740796863564351729565571803041088087871229357708011057480562224131929507059008399931077665927365198066924460716611850061453458237608495091973674933665113875844617423485011524596677373613802372281491213654871156572471701054253244631571442509562475273904755887538121914598130583591432350017876266721254465517065805642083735263545041231392482335201560063916236697567425108148105796716423321618854285252639492370174859843793548215571789204895401367111942280090408500342431060426709993982727978672292507310911653292643364440436976437727324452377936019825799360586287489954968310670251593085801923443925804688314619637289263563174537203854868789505034960704080052243569925517156354749571045340564612589718963607954804324354858831552450514258226498773969956064805341648639393687178444361057493806202538986046847946402171040656158133562915910429962588334559757125385263471588940986390608451681867623854816899527580230049224394452084657782384120585108802978824669176073341932381880591982695285158035453645745795393473501418935962723577730540152512568225043266238759869436874244029827907913968222211568862109654255058974960577680969348130546246503921263354167182716512686511886494068419595685164638054463415519140118821616642012345331862704183396149599687340678857680226443820942750555822447081527832837663446282862343561520943801207027849358083853063236776461361778725862326646279846)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1294228839299479987507677623416064952363729553287951177782987971775644,139581614008556842206140421203704149203535675772068,3783299521305050677263134084261,15461623924823503198758178147857801882718289202953503213615294355241061574,83086648750906405624236197271744302361,295012730825764712262683932,20431056534166045604869867704295325836082466304354928047053438969843174840,76335834895522817545884864991429680258954283066256039495355838,1897363773656328751365453981894553831418790263160900159916777710618420168494730703,253228318989209752806616308317693300181,15542744482123600827790572790259084867157334231647827900223738761749895498681318526463]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 27093065483552844095356172534820525978411348025453413904068524458067037424999874643960642010635918225343435450921323902193497788957336982627974194599681843062864375046515078693510137625552019106418303134991572684249412902139856656055139941096136928964275019668331146339423714550208852550829516482235570630922868664033525111089523503513302587304298196744281662013583089136531440438540574645559024310984697847398363417868195753937957124482934331256817513713705736345455255908382341767698658462845874567767640068588099459557378401810403254513509120241448331542766165207908738872114035026939680169885594231344718950119906637206267284744665128879983865204680508659968474497632867977822842336070117484953250494395103032724614468470376209338615286211147164199639841110919999052434266255773041153293690850157476812983232056040541823563782386322691548175266794409003221404105149397646708544346665418644647230861090306258426707974223452057677361761761855867802567660969888019166952353790665954292725700497175054019966036848379970619872347606153187729833721853223778334507356789255649788474316679938428758199230140415152315576259599165489826731081792455317459470719654778542826202795539873999756543715194205363166654396817566407235070022973493816364561957853649274277179119831300952135940440976434155799221623791617038837210066485044452410952010978580726821583716813632437004031727472258203592810732044683878778362312180255776383623224106464015237090308520514413705462392520335564677227878574182401275871814897452517746072978541183480521145802001133019879735498916220397840428691521985998097441365068713318834920360201280271085713804806264010373403732216535932624515239926020000829133633513375522520962409726536050445867183709451667781080938617286947836234568513176183806426033646980242659485421162748731584508614501975266822334653282758773425498650225683997759071557285769876748480612925349483404332537886143641481464085824853294168309623958359230876542744381231982711472626636277710888068692037355740468981527128319014580546726352730461460775685179316370185031403357029008261903681034078847114009456291525899399495817149621591516232602588927414768795964272138142883950219305503867095651394624235019544107307716558912618626691566249158982994242125697584047876829904625488724927065311403503757948266229906467175132213717349091083404897106723685040701945983283616222575347079156947427588714040728440437386125360338881985440669657826090681746605185089313853056689580215853795285831456028728288912507439802854782515425484227691204466694123047171169708752735367858293177347881236639826031593235779623753307738435936637926560351938730357796150599584985134764028031742020988405704850374017555034279592515225395830209955379393365367986293615340673151233651140863804941358230977278101071926584)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1307410975825811763841018514976,30992789678531565876379088396996129,151399276249277363660899239122680029146621006003698690014679813784,267203747914057069894880922,2265004514635143648297930482963120938241696,2436553755900015486608018263713,215211524946524076824612530,62868275123024976572206774,3763492480381300654490599149239,4305947072536497850,309521022045592425207647931,22529295329204660862928367566988720377675331963890903056387754542030737089,20771524945431133092949891904720580,205706550924032069517977619014395789880160117280085065280107466458,2535586537500866839592181190400,2416686253778423729694073835319,696978714916476474264982386881187235286868,2076133118453424544701173224103803859113475159803963601169301536919493,104449111916087803682640988101136587234803515530563312316300016260890573405835217240412113,15254204377536866687000707178319830,124345623701878063733941851126723604420191856709088084051083807939521640020341376347328491,3451284598953768940838862861284501904918886194959764196059540297142256,93506118524820889792367648412776078077993577505471347271539748386143719222331873677430783]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 26392650260403571387933808048649735755619567434935135881015728426518702148847947505153743218521680854215807242067501087976771325378524310042456146868169934391833046911947431633195088163639301851429474930194517343205448640512147132177324563648284444999930313732985670583750770086955462217438738293439113095828395174424445822240018615644701246082596283552184708523708448907515165092820750488804315657750286213326088857086700466290249406272752696419174137963899201740281382511402030967998705373475174874664731100893693919316385920334068439837048699218211760706824299322764482765604250200464166492031644305190809265272618046944147701203324254162093042509957095826828985876360744878055906874162538787570186494700172358832322030562125197711114203978821556629176046479834893436912924022876002591711459439054545420655252613165043237255934865319248421017708795871342902303367382932527163310797746511756812373717156685174310349100939369357601459039502543733464818797803467042090905973498363971611519652022976581422482161742657643660992220280322776237441629825402656758088648508788942288657600587697331786641792225242255663528847917604413684924065059738212171763234702551201013561986497412038026206417314032941387375577544755388779762786852612385892031433459480929712866831607010768421613740662467751939983053998407918545383400012933431951901035997742159591468293109872423348518725034816080244682189586551899559212873890207690307128427581805298860690968715399823910515571646462214651036195675205474186115551929322903046462053315558349797240317849385126314368431144102982206622010145325358010679218079187857132143405676278874572756327925053757583175043927040024889696018369223791256101042785097634659513950162874326913287086691214406930649537731416516400524339050248723394988071377610187601694934588349793291378109086457695169830939500904990161090471768729574666435468092325412611036346755184293483476056642332905732718966626042961409202678289123522354815047237333316558747833883918901745251857068885683602439274988579739200255896453947799116173576993905677870120686116436007225400107475122657772784597596936153267953686717127647494137624865504150858380247018114945198223331048331074075062607038516098483626543909555402166532859978293997762038335101727118003461889428930281121888545029565311217221658176532889908717963729758522724694117624896671922789470022063397971819910216851927262687697024612315926213321402195538841260159243323523674579491535047550530059900897321686121916535331009890101361527113205279634027803925769597786065044334073004716668796603374545450805465384873802155628346143442189534956652017984874549008485233569530260588640569220191249722486274718450437147551823969124134976312075395025114553054737248898765069562746211201134362246142740192642792156300402077933404831547348811862915310672660606126336386987513536270198006319718547937896332)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [4209121874843481996410426249265,85080896402660028639841881043818795060,3525789856442185996880531574838,1366659066207492733503746379583384257024056,114633658425,113022586938,297427631382437072156184636,18481258881314248606471194726976757318134075887582361531338813,2079918205322091903617055215679,85080409446566175342656931329540640832,2476175091301586310109243396161,3733781915305984538622388883523,309521907561303985727098948,288967364398536516628860997,2535598632218290407782499504218,3397062224620361103849827094619,297427631166138928536866908,4149692291362706362119788449925,20771049441046023515519247469793416,2535562346734827625166914179323,261155131941134673973367038,24406246796423825029462605391015909512503575646331715592394211945016086816,696982703249649489134168797501668012839209,250273620558495683493515659,24406246750343269647762889571898941059299263878475068532156564712731333043,20771524928510009045533165497110965,11463258232688417329015929795711814926282510775,2534439053585050500739982485542254776644441455180287779397316811215302,900457437958189715271334432430350046495137288072243816508226272833771050118299655649001624063]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 227392072700003931866262754332439570765117044898912931053802483098642973476352790067740195040130400984017631530445142792807590727945265727837519910061405361593591830666716948827789940579736297125676892880316481200971956209390783882985047826578504845908170902480057443607246005611132793853327815475938021211628555037628559762182502367330152998427619277798353784519511054196797679286822497071742034895441644874668521899621747246274800281558493514728193399381984986738869244207256239870832307344941181255199280696208630902822585147760109040362229903985546316893653430886934412176652117313593279008198466808161193336699245561526966798024337159743170839538494301279499583392567932562449686031133984649745846198092282088318979544799820228006016822093976850352002703026961823490263134209205292710100339207938953456930906789760926321532946915086082975063918422187776480165495804615515301729468809708931087547688104161723472673305824488701312244705455465789198332029647324013919736917466964111194620858014456606298591626204286186141935326682304273346922430831189944516151211555080150828941177067119513744721477881004356644944397291152652566669922762578455985719772442786126073261292966777804229162009644847940780846122608153642474334139324166237354059643720409555593135866929906644140866709301945448084695111645820374664954028591933151338137335568437275462508481154018761065439981678495427755125414984594191032862054809460344042177203755551189102207703578861790328887267587601168094971666932603169205152516293569109134124522713216365587543135110865754131503029538693910292998784261946410718265352962737390133098425412225159216540494984494071871294152002765352708298220638204576744444170861149770273185167350409084365989919437757667315566651316109600546969290295251585258879910627672924043838384837681030614621666496690523256784200647758888722744563603754102543765405251916233985324953875921053677716582657774948018531627387420293663907034513538626347408039553430460802915938684595410989279036751125955086679357373221511693932510768591153775452008887169602921126799301098738456562873672020129815095014803817914731377907332854826704997611470805405769858446325375458432418086730162624695312038002528760014943902371393552086340199223440229131971682043705380448826982999091360284229561952828706516813891603360848211561009894984940955304974921397728820173576172201104196862073324809726238334132650292411805974571327099884741257884161169677247988837936703453806194762931511222578272457084513699496811401752465988188108853995351347282067661217642809015217145599498042074338473943591098209955707717505465940202885586391657513764273521681894768291214277984658720895594745964226502134589007270540776738952517939615359220625122319512857156143442268309517816082704516819814663039076830958020932765778330232420547320741235769647582119752268705247188127292824785692206498405532609741738751328511002064555028976118937003365700084)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309521906696472113339322893,302263924560206647998698000,1995240120241571802254051696879143009161334382167756006694075702530578,19482031767178800026255,1916569993308789352867437735080220267434665,282921259344760264836666034,253228318989209753544558128860113294003,28558900489821163078034912023925459,84416120135610191061536125089752273660,696981374021416007640461382470852866134828,151399276249277363660765418316605680609157599269627221917141717904,16771336503528364846031643914741271408909505429,680645159600192449845560057949634146849689,1676988606225624182448845184644321301320604,19285512615991012724565761960300228741214573560519307251241888,1698674119862881410910141559529811221658182557482500777539792227685281,28558900489821163023960917284541346,295009779274655323624330147,261155132914114527249060773,1739122272207208109409323683632139731444650995362248785509142892008361,3783299521305122719465619837866,27155877354625513444270,696981373615767788967370575634322064135088,18481258881314248472650388652628219854727341816114263993242554,33913100087572523981766689873875900,85080733846266708632088552369308718021,26774038560525118978765806822118343,2060145019929407421476946596808,146231631844632595875175642670782010316,80427056746302973590760540080161870805,1228152585295323912352819631067,27748544975168081707646068865160159,1023675710514405512932405553099498145338342,27748544975168081707646068865160171,8251972706159904779941908111781124901233644525,11419272027979552773945295719950130108555514866,1043080297876149081793323405847526505240966473108000166555494929721910235018629876619139666943]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 13125174250696720371348353279948776867947183011883801349002587434786134401199035624968892302294577290379693920601814883000709398206371456665202803576646243451487572974879753340457613177763149786233871202812778669479001759686331327170296492258425024657533476174082779306202893371729802252809421302725350779011797758937409602312215066259953609817076838119758725323771394091029826370682630866106611981875989913869993609290383453935611348651716504041485936874347064846121912443420389662617875944851272237096803964278349968330114714374136808668512334326597738609057111624328806938212241951749548645665653676832130781257731128777711396576224326918436161054115022538053242067367178908947599758502408411833842895968711417279209376968986132046254145791275911017396037172549148275799843598502765594850048751018787961721146675047528927902772427633986910555692957174577567568472119441402567132882053343069149723119751834710196810958184371735440731140113400130453527400301495901249932533122930722418156472496741970846407156445746400753709440986256661606644927121791591704939432129129241384010037321035234792997735697828338421107460914041865675580906277801340541662814873606348512364134794656822327540149802141579451719735201269528644528466403427137834613202462735243298478806633636029228107563791945369940781822896004824541506196374852703342223782256629615265966347044147580183955092938743753389309207411270894011150368149518963260524920504676847232996342509532983591878828016919854499205066905104437823071471492407846037163387153039865610902283965171204750283509113922292381689870962681607301615119052215790979333354462915583489447893549898410481266767506825091279622693527732364715397168766728439174976223922004942392033538895457169297543868578441309683470893580512472678106117661818815798640824448443693362145158509325443563664343724998866796216631365704757523025451681514606801711637348054946219516232626819614247386211002682374494006365425247684151301769215234059732099165038781837908091220176275461045529034763144023619432006947415242826863997219082915941636589626693155243974752349445672697252047775515963650291303092935211951496699866733735704727870137052042898844026184786233865383011160897931949081123797748653015628596125869643695713799138030246619017112677142387864908276812598568670899681067902364338230242550484823968207245414923245510974544978285619176928776398255496521168604783750331266604949120808611523316426001506345049564199130413632034442475359023184779494328615353158589894855725363883194349562830611360036052012491313539465026367818209510785266810055023771256856441802640503578619096756228171438847180857320799373034961180901117839594546085192351810574185892358565498050775103141718203846971959079769676352586408473984091870960410074349467047522135751950342677647451062044326192097573788070254552346465678439857430625634103489116844314258434887115185782602714949448636533188498627419264488959435396360849598505303612472886634367392694650751212295242881)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [27747218061667197408294,20770772142470139824442782507390067,170156112898578149606661467508661179518,2367161405736433252528250475648,2354188552122269241220045244526108705793454034438131864811,30506011840789780536712614140761325,10304702164987936518102485066077429,20771505126306263556753721259873528,25513108651355119226546374460629323573433094523557455451444491,309521317247553995839919375,1393963412008169172878099115097922611336467,3060294170850303987673142154516,25312241455693160506100257619886142002958846653806155571713313,658863765047480833564429114803056401863974,2070073923553399467178153268541,421299389349075267984132935474863579123764506285719335492242920780,1771367503903759778757941621669751774306544096464620070129690400532012036830844290,4197832094177285508,309521907597321788165477772,25953572505344592733751931044993628307232815750460316374536840803649443268,20771505051339579931934955896985034,1852885134726830380336135595115868061435246165669231027213468539673582880097359347,15543115094616026446628159720483017398255237448948802460300318852643216124604213745151]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1476230829702172573500938410188068234521848606542436049048584288225598781170203615136723555927504384544652442843772322378177203236515801555582522504145708133305980556137230577092247647299373516573502985415412991894497923263372145260830817233862668798112056592388417985982523673117547612984241281604751234836678879125727420567321040068926805792440167776898041408006064233232006013356338474605231792382831535914661369678578643473352055051208275966212052861370746972648681544177219484026119721392094706070283997496425361306535384544008860909617751317335114515039123555616382418808209486183539785917837842167176993759519317434903034200180236044216872255761002193176984351742959874713909182971144866295227315492230347757826596281764152384959621886989749740873450774665380042556095925655167241511171206140276245156468442814570898391769934224245308596692934273257582692651136482216898496366072999774991400886711145184851162560500589642226094432442331047545498709071276289844556956897665083265598437835842331139001679563255638422318135318034539055357825937003225355341909614147845380136932663646366135532947428847469187865411907856290610292091846415220351579727360542975678803725045099725516918912978730921309591141336763657787655890347858112154225429622912729713046776815952463374434469842844246528945451304337968671785567309715167320169425833042013567010516703963195387929900128649618053333518612491963189132050647758513127411554971906995069881580596001454879913571370579838317136160766522359234142690740911450280567566967643425172251126666387600065244546916702132182926629305671893354671443815202197982349827671726002794652645219060500134322096882128844177444036372938226098952643106350057118654752174387697576364160058607251358943147084122119347941840822167796502085252173240199490091533687029395726456132219913064455078929444574673883237600180643710950566470563148813303198625263519232516248932163310070679606092790292721424129068736064104477562756921798392296034486638194618724436903632201014436650196478209199285649256878773519988614806033811048712151493241401357899182164451325687262760906974916739977157929528127844187863073026242098584498083367355300398900176827624423300127452436132334675843123365108027290553173124461929474789429659652627534130230302233858253481809819601958243569052020107217403394890145885459987323746893054816776529614831690931359542167166443654780322290653691029933961098989435277271796730121046186156464576408053524086317186861419367037503317363543140850237117619900472794339480340851858626770860108073669394462312466211054004030863545709587411455948636160053893727248356502940400313115728306935875390747094299287023728544338486529272433083911224587733885849924148858051213949394236869027836328884755725538366520950090211446585303917863866402012489033619557338640914967946763877869466915451513342955730377494578796588)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1677034467512700373543152785162905922917971,27586226269962689858565979925829250,236621487644028318372981568469512673009,29075095441968912062194,162184964378315542895138662998074644211,5689177227842784199685588382411881165428699847652677768981,19285512618985629624074610642914453972818862617870833268873038,227305210901653616742782800,309521317193286483294443388,28558900489821163023976310447593341,694457719233811179777962012922252533239659660135126944,84775302320069925134352934378095560781051101763501,8251972704830270848738650541472343243308717999,205712175991902517869821848316588751064622368675796702130350905294,67599981964770115072225553391411517427992521922540,231611788749442426261241849787510600275017075267124319220635124631751207835629,421299590338792744595379764841839640906354939275623769582602868735]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 295540549100635536780959961550442107924370773334995490146378146621104324936536538821261800925745080113321042646538392056106504931470224428254361563657516979838058223239961974292957275907318930617159132628948106735315777224639080126799939124169323022308401706263374559052186537442417783932362882411410485087874588634849728889078627437185211081843868644898320843863361593411497321194539025489234400836286185760808486419263698734290934601434717077948497801098446568919847866546398929811764278347971915114543056653315397542310248937180773208993271437988794959959924039914383565504670795065290145531176019773890586744849061613491985032641462753060970732804028737936337267156253654077633878069952950495491153179658352330197285450756086132117728207519224055691586437057108304546333922478143638188878467453486269541328863545533816537470825583257922257014220385542170635052035689819303339414343558046684552464911870153464886746101718115750816440781421278517159638741014869382892514862254122297778582934801708994349028215865298774973229662005104343379234549091348300411015314151563429104580838737954308029486223127785039428397240040051372078411710884948015722844571819160701247356613221158430394943309501401652371065713614233808422677871017578928860949633302289714658216043641338017847439695490693720777033605304390167308185482954979446635104962212465284715257397056206865837608685847268343561795344758463692889851390836871222065916040406302716008200000434760756407001915781768485056675238775188064234811991600516215093638009595779422827232162047328448004426368964574281638919096002134336502604410350197868727642460643970519907396105791433845603373208222513257062358213169109910811587781902962371150405479258012017000741681913234201640258988505571559346369064146704814719832031222617898802580251457168793054332697848075017949237999440133049006551420035877416194453086410800059774369778155318102854616381759547260175294247969750424542412073113737378308026416072277070121250985369127949870519216958768257238892622129553265311687990421940261291798807751763160171292806745943824481690024310833905753314376040989963577585869712146737274205898308699715660624960004011041744963915195934567882935990431520426555322431335890366400020742923534628760067999887880693273093190272961661636273596994411963661098809018087510573628526086839541014846365436977705025659152313525541126077964664114146005606501126184111838592746399811729223331890549959994490684694812509911710673100536812714250089181432264090148991246122036877020508007145122469597560299021475982809189012691010298166407653364929292693832848361883325572492574619660260070145456183437510322328425846580204331546425433021081539285814260979484979036155907132352577927315669523663349374456773454373227116790159504475817326485408912416020965452496375908121713575847999791576235162688025613389)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [34643504541972847946087474830399525,13252593283265315749334207303946525811085957607381485198890230485199771735,85080896432399607344208680686349736063,20771663541514236550072381660649656,20771663597138697861373962836728023,10160516525533408948027789746661279225489787345124178532386810497132288285,20771663597139435731136911218792734,3387150241825214643048379275551,3763492480676610742041685416224,11195671072365865904995880461569725013209110827,28640000447902252550020085153945924,38873129430841062361678300125445170856661309995758469580045530863082461522,17669710945211276573292451055803822100654667349570532594194245988431321519,113996532148032589781909418399606291548502683983821530616279479889825009916357,220749433042225192885086073190937698282314501653146401116268126258677427001808,1897304959733325286940695021249556918234914862557831128560028643110867963650398686,28272923434623449252823738181788187546546721272180297231010084550078945774,8544726384934540087690814058393385818893284053560687854201762588428879199987888650394525416086015]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1727274447992161649031808430323854652050174482286756995154221351273347987494496879596377474943521253703139304918277157775396035279904709500824366416651213181648264199890338051467038657894574256085087390309037245906233621912751679646780588472518395298153097482929771514044398325955685657684083895196288903920687159530771927709301388882696332146791632108307553242732911460118373332507924727317688523506250686970729779359563460218743013853588186585329768356281115554023515144555460097177569826122944935960904825254917276699921558386692195051855043003291567118911442554790705030588743560219206527694833176325864132260135413846322548140340785412788365750715932998500756726701844410934078876455884697918864339697517786696025048396526994453563468370244867521668183276420708512160716257759338272155322890630547288883479493641720938929921002875180877081546384202897764074376389993955163049583259625762567921359456277049357341415721264546273739662300736775212685306711206867492449330046633984295713497196921028000113336070928506372448875792196220054163027318305011846022286130002637431946958645547477237644946470542836306542070476526413532711528254114787250413751865320626463930150062817421752302033368223969891461167247647268009922157349927972120678304487611925554039258335830582600925677277821553055207223533820761955913438300498069188490504745559845977585395879079090468582624645730180867212328748677029514452133035875819953676632843599508457076923700819239201333194904402584927134770279727822654270223801137741723641238843533763521219387781985592052962501316901644598012938438779489696087480152202991680909027922163445130207002465679443393349060513291631744627428136150544272190003924334894103626750359540664769550394289735025700740947318433453417757491635435909783683117164107764013722085759152425396963728786627371652476552017297337705658344212025879081257591717234687992807927291640595047981055149125347181990832039010743115652783886002240832112302089515894882945573129530608125227044162774840077322001907765298917302340100087936404540418894325921372312114375821070432195996319421983715395493654076710314134917343509859927184613502297550404528303213092555973022890664271234039497974473606156389776671687383373235214485296347792752082045156414100087643548199859153706890386975645493277790463642697993242792419500490621074838435923790095397281501437625045322739862854943044529631076495301473060358890941010569180935908081944545344431819875101277695345356056197542547904974028990149467140401729603458920501096821537401424917929527873284195721589893533933733424001500803502758103664855679769801820910086140647103219548180330866083324398811727663544957181680108146671989319070654877563523486445138974744784620077654040122314825205845110453074229883105530746428867575366563039133722448012115903548179967834924209139309208232323651711782686492)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1240297427433277459476048374636942379828380814343012978183975505123898,28558900526089675536221329599486523,2535598632220308038011507202620,696978715322273232442685178436080498793022,3387157494051966757516339894847,680631866995914133150873128832839021386316,30830520495764186554722439661017678,170160332115212391907878313500628933210,28964152526570973050110250131806811,2179035620733156281831045225053,2178972751277585727135343860318,24989077542822864854470064651557472,866419994679906,122355966513232317889618808638255663951001980705447733306803756481853161563999246111103613,79291638120817755065834043360287882895715547536006,20771544757308350255089959535925897,284130922385447976535480976,34388009956583444470442,5394994977335126084332739203526752022339293911061308922557,44196117652312872580034297385727684985123199136924822556924617,5174360963117194666684139170815886702287149771,20771623995141681014752196869380812,81484336727851632778866646383428921008846011161295,10142403245063541571758180453604056,5709671416650001142848737750096235078928358106,231611346660263305594989108368159497287732970097707644971680214543742517467874,1823230599085514033119610262856461004221916784835363947100941587323089111061453551,1197937505223938101509312914254782700903164,28558900489821162807697973338233597,302791320394476480936202276720062665600299129362242574301541260052,1053669611143396757917007701444640738124002889399327614,2416724948111604731999782230964,1366659066207492733503746379576787187260341,5709671412660775642841675329738924394325793745,127329563090654203885973509044951698737552119165448393993600674036874352422389811584981986,1307708812633055307405010997138769357966008554550423844445777971010545,46773628245196810254692401023944452720708388117491,2535586541190810320817108835316,79292173474836071550250435085164511005350684089337,1556379578530492826608740184711250178457527246962143264567446004362059335242144767]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2537743412007900347057390139945808022851197255813358651188514430359124424355701732234102901363603647669013043350708315321396056307909911794868636615823956524819522239020071378996208709815948580824256707888375475905425575081952416086949810334723123318533581831640381520299315888780006962917166705256362436283718279480621529600376777387562548161913811269332355060233268828959637263365273045341386839016631039822203678619014281357103720737220597091778236175720434908634280007129909315695353438099534958016755670536857907665440421197999328486142942961695346382886347597242984660480744846990053974842887871723851406458360436254490933243374444560447949072415112822644573344399916464116355332645695854174603561511862531573795357922352353134917645542157343223525823590757285042433559162115707032485356139809004369554345266516358526806368646278198852785390956591041876830344540955038245812732755257461056938403858568928447799801056121901563732310810172649957088630268207968466019304807428857683507984164557613951877456830983501421432764228551633508506937977513342889764649792098464646377657898738125020696316119088432511440584578338903015924917811717072254960323674717845716182152797995378379289582651623089919835826791298029405226824289490029204771725765131729104097510933658471882567127877163033940203964607377658110563292660925889660863381183748374371621397362487425298369261429783909373187239902068333449668120878756207687914745513808241717344255591880616354739120841616689411066749794784854677841147519963493848751137850645219165367044311411609808663216099154519983979739827716773250720246145419245041214868929353692223418344711886051613833950595587014855483168983448253925319638890133218260260772556250549767418198930029630365119325637975430560602946581053260419935439820141681435737579890065015790494722379485699182285018532402825840825772632091676231687094566378563228547645990177076123218397507418615157572990138496772211713611707038363823879678509448656924753371457101183810727591888768883748249350163646639041532747114638268510590255562112518268409846185093419929366844616270938327603427865776026500538010476419031089215387793015793959681274515734425334498840263261382937787738003618244571476323574602542298625691526686037172700999429106749322363393557593753138515313669475616693416772461686376817061400476069577870967788341478312528522100153721712115762170351472961679439542143032060644469035739339297467274515756064153926581229423200302401498704349350365095364009666198887613164339904011625957483848136301757979049127664598378210712179000829385713848601245875097919364057630546692840088436225257437280567224420995807673630734972771328453569889192151475954184627924831568518914495026133969588919540720005353428477515844694815937238689019246061146635057406111629413818469965560268557384836599830523299082173020848035418711684345676273459196088693122116486452701753468461097099526854922013480563990357255934535544)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [151399276249277363660765418317270294607050057206079112252873923588,83086648750906403705342397664388897803,1257898213499503969488221264946,2535569614457565370476894116955,5395006938627091488660001431078737479799219042203334597743,1631234760282086517569850248862009345252939057260511337816697336257796,1584742191379025358923307441471,13805123921753766437854452739910656205635144514120828861885837742715592163,1631228177660642455959226997847025750150251261522265755766869981683172,156864157677276160919544403385244999147,3451261550238316892301331825793546611773995794769892640721798224141821,26063528739985067210754498674995940661913196543151538542749840690830630399]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 44560613190979620049345296907563837204136478618388597935874528914377074376157898052757753050561972054832733451628340954529502639916193106265585279230011636582733757436534907351511380011834424628781556778264610357488891365594492187004351951457940184521172043216070155556837194022340024672715033436011974757613407740440671105841238083658886000682171889752800195301798870443743638172765333302634291893491292350836585809821864976722465023485500300224311359394078369302374382158791688946167773166650231693634586834666527951716037100660910162642771502357719131571118460055681666448741037448242095136728916667058562226257356317247474338427742873695404520576308161066024241814189876963517147197016049548575023443320180603045340828313849147607800570370179391980148004507191850530131319926902987672684692580513809824851027676578720373492804723268129573754593191618604219341367165200630588767970664532579889578950779048730849021711847879571775749773549037207809167189078934909367637626316469671724264688002871164136188789950655195217020215741587929229647343934163248336737190468776120652226927635215719385725740232917765170110201747981853413428023168610315174814428270084157477643375462319785297532092549889684866891656596222131042749466619458141699119660421110185843926328612804045245416077588219645514698529570187276275596349725871134506139421934442321038246318363427607597022683198754527506299543840000245619683247650090930461018476840981488674339468927488756621369282080614813840952544774833358541133986285758438825527440377056403036994841431465445453959300267585116910025383453239503496550687319879666336655926126810806323031644247882963655966030231570811352317903988485076738633391345046477377625622873738824160562643599270544793792394364889459942312319426235892507936110635139659547076185435162516896006411536496141222613387292387972971672909601137738442148754670493421709368516992007754983163411185574082113747654011096036276208045072898254959776617235849560812129835977310237462057752583871080096902568673487757444900177738022739724552168491240178075282321492828677542264349228336387325353036067905864513278097307346949560525904437083967059952327386655010042739683913950545935058891117521609983926354406129257533465528600340512703329866615301497856909021286630363396517237787458447884928491772433722568927511958871393665320959228762429380424750397278818438479954247573177676456120185167361716425507663326936921249508631141960679997045219223231677028992472802059425632842605274019750209862608679958482210136710589110718359145336766781960380565425127564246849314230000552683372913387871253249820058477246979838148378795745120281656177738701547598268217244465455745522315921120703468845366799457755288998072763740057087173408704580958042155860855615291662828711509052245197438635754745950922745045632774084)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2060145019929353439854069308944,1393934830117289168279579051821067371830813,1631228177661157386433944858770108397013245530583471081524876878044929,1685148065973164264530349342177849597212597785829396160454779325538061,265991427100934502077030174,24106424852436610848549910604106733499349306451365979358846753,8631457921384097467909012363554910817995064725849911091020,3783443383182509027734415433601,231611346660171157339779120829798819013509758469428611763204734071394995363718,23131294842378698457192837544712503666000592334051311484634904929353906133973686706136,83968790560857883665128208676405539518717547222981931212234715,12716563822852946261712032829866118265321453401025305744995457599746463695423503787309373522862079]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 125737704271212485508152385596831672482536944570558991149404129537720682534905415810659708856394537037586591160611318884768807273136604824841819500157671243850688433678709077594040748561488195044149214328748054129647316433253905842072697400395958496904081179022478755102385140768051651961990686729437200286810610161656705874304005721250549986221456261140217310723804362282485694259327317273448365662857273110033766918023705375469620313265430263683586539263463705872362862452844727684181130292247875493826458680999426767312137788622655979220822510919977681536934215497986290915633062905220729919321893980281121486292487600065994063351339353755316934972525030527643822112915857776091319672139127513818086339472853747488361382871089975142332309942436637396448861251333542136353128435433398145797357952350703963189726475140195009394552600326579092020868380032634064788170242003236531046756304878530455437695430205680573607297179564071463743347909235777929219740210436359298232105412702970201439468500593348886412932545905831726572856360529202032519281118074755515904056526484538463599839634196337096752669004417354534033450534050270822829542865190327854663801842678974254330302681818215535431272346977076345944908898396187371376831633798731529752923335957574027652690614653263083578302852830767932692304366089437787239719908083810458417225803583210267962520984042365587462328947398715174783597695835531566048344278417231433616053837321078513856632735855983784179071914169944016798494245127653898774327215573947543605933386908366101411980515731154732213513206800350490391309808051584084639486482850901916680431207805612700336499803683260837847019974672121181199586334141967222045799709557243940061098589332730039152647252903164211168508089062340685443953644579941414727314451170494002049686591417717207094924334350530998115644671424723795933441123942393678248331912597573911425942349083051002084062329486758113569386590227496924207108935311122163242982032244185771098888044847117173235116495611924035403494063538136848357100669238017655430733753218060609421164382128533209562288069707153859094717761034943521837438863348494991148831699319152127526848198529206771801922707880110005887762958728890208480911737962756239946816732173899912043484428183601621940065884043926083064997812979584135257794852874013134841345139791437018752650809070830772719685806366885308401815785966936693380345294852278831849117121484647622066610088417522704499103429884080248404602886338354170907968009228395675508098053669738056588457881610016966368162614665393783709998106115415756925750399296940873790678714922898353808373604552569045848614950766098897237827409011744825047745546187566734845637337122589314909835788069262463673509545666049513546678413569974813642515165410422402767471572531042682574078946571841140191454710681650285334490252823474144132858083025286126729348623215196077)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3367337155829680722554127015939,19960030355466986186761991059464233,2535598623364970281461831852406,34388009956585592349051,3783299521305050683860203856324,25110662966566745408331591015414061954571732527998747275583943,83565927869654366254693435583032465133173774312646450940273115,18824235340775347997534425465774562,265995558306801545015484901,261158970233154638063100391,309521021180690184077533673,5174360963117194696409209141979780315047682540,2535598632220019807642335732205,295012141034357510748791279,309521316328595364503642609,34977260815278487691763,47710478997188359269647736050427446790713754532453719114145611667376595455]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 120478038476814186489013731596777866065166752067651350187805682642087757681852769971052129710247951663497355282489799824186772403224707810168525081763492590445381957511276974313000302024462277088938348961593591733568649053610834088888691710056949654139995276792823551631728863738030542766415614746772505062966544985576152768951199391131384474781559285893985821236129702294401166525420288641434919733724045185298854392157142111684632350837507469032295216601628570101645409314224229831256409656799743658565703473390677556765562127122152947465855071037993003295804779732230280482569474538578053245193821029434515820194326871364762831650258434745400043470675399880952147916204242449748871253714446087656943173980849360777813241560087979803464886880121855990974459742744977593223062882097747228728353720149166401191971924040180016398578380045702145318034125082211269981625941285525621976059102931656960892129948381682776376914033581498322300475569522865646475760454753577518873106402109344688517366906721717549731755950287581564001490040733999139340665114149628868866374638699567764851582079190866161934133632378325779535767142472347009106882993225686163384221729227611007497580110862222848559261894386873880765125600053242073859550524604746534406842470513181975052494976445188773841674788040725239798251000183305090708174896862547369037821029479301384743187877370662365335423302236153139273667970209746791059382043417331548872908944914602826323192960420836482581054310095452696455464640335856802071490127018738433388776603852839423324201956896221335972769300786893540892562024035024710995837035400913490209141850762906111506401689714753821165541863781273307885127234546310638681126494355579736654648137300940090954601960488620192955449561202557256511023798689232867378410287498543585907194825334953509557593339436514616696751127479850984050010972530590834287567944717576899276705321614561001690837527145941648980963254329265704042250444441669569147543076643533691122510230880470695147734034189292737057368744181026329390421394824013333822964038639076522436043787810406503575509371571318645797167842918708343299760564206505228160835329612404299224380518069239459417054448813291586658070365929798060226553970092055821204603563671612029068887514194045327756296272893113399946513750169950694878678808975413498035526489524558417040519814893940335266662211130049690877933339668746556875018986208422003345641783173256646290028141393238000786514163057714110977996141404685128442646695966320967622880809015678528471926699457668161674115717670327795375821441912976442173839160295498065106117649381671173112059980725676600338597860271990923658635193469659057849394331862610799762354728539685752949812615073517588797256356817082296216068088646148079138605847110542090991561839962829005161083974375018477172005816639938571547283625149010868112320732771694966250606325)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [309519841453951931620287070,18596551996449538073187,2535603466890064579184571409018,5174322840856977451371709639765039052998992556,3089882205865034220775756640436838068508365324567961953040,85080896363045947382709650666342572835,35126762262324090004264,1862084285050087471287615644460,2925457010531585464070377921831830449826027646555559724001948714033998,34536232504480978461534,730409567712768916040561104438254665990005277121864557,85080409535697858171204295729114801007,32468539656637070861170,20771663601974991489778396503761779,85080409535697858466352200908467626869,15254035992299359008612283017782211,1756486399037905759175782476896482094891744529599784491968267293205199448193786828,2925353337918637247675587569474833518218519979842842582339079893312482,27747505077725803496247982564271075,1608230005639527138860224751352212236526623937975321094000906850554142847628895231]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 40425950841015010353656130117758560554296092941304810533519902914272068981117975700986132459073696424058909398744340891081895412075993446528228313212697324733511395113278471583444680703100208280845186224595119135286453262434096104188429355425692351071358188692929858099092132010914204613867204405810996765328310242575387672897480067879424813027670222205155388158797001465813991931856415212013893090966360461567174787429778305898087659366866950684710152784554890749189890676826970572562503289653430974567572027084989099514521513594088365085888448607264019961219093674529743783587052321412541770572582392509649880570978834989829464864755781574929551830740792931640319980573110519001886034919214203909794444024612868419936051508434511511884848456115067398739954697113265732284918012197000497433519803120773227511671613539809836974083552419169707017278853035479386960313758446500243690149480562235523868869903517297962656449081922282702453164394466482767370181234714433552713624696116863396995679504436160397191109989444397424624941393306641727038275248399991344117113495257167254367306179814979785671227051994675332857413034486389613131191286624396347319333689491069584454125166899690555652473203209216264363311952022199939027645239284451990618112824349174749689803371198132748766870436896387927604932712259283951286353078050152421672161764195719336449608440749035240132767501333052268801264029086413429530936053555944178849613381547868866994617590659989921247812175080939769422319313262738947433154272117870010144359458640032140179478955739390195145059846376986174053359866042287343741647959070514646676785233796619280165284397292218583579019346744368931020187386219279885205406888839805159931559935231415069745045690972793787488038559118809269946185695091962752625705098500128935227965083728737877801008851644939023005077249439611113988457263084369042331296705734334680600322298984030806312353022831502350655916424903524157301271245624708116136943170660911933442006140488439752874231747371142552015035166707301705317947385471275374793488371485553311233589932353514059715221498128130955487198339477666029657701228645280594046299056600201963980890411033837506945936315440019294154296056366382519744328578165397983691815992718773866490625710635199395862495824113037119501943401750901593288352455528667307415376178410452694537770342308529805137397737883723760053690183699476751100107044855022413998603344500457525347043213594820043472927247130781297465198811208127438132568485377632518518175669392404679165216154110345836833983208304745098510649411161711125596885865037321570308178210814471376159668597859824373709931054579572426817391355139952977962883737531739069425683728990408989828588106578664633609166460153028467164595463713794507090869228168912432515097148337635038296090879235339890791160503109275042083011844817747803905212)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [287123064924724095604334960205500670979,28884498559839123862979032716600355,357098796132646148397898873224914303061906993473517937697506092225,20771534832029731627527569276626182,2139382853850444941243904976261,207357881416416398561796677612195407108478029700862170132782671312,20771505123888708074341511910155729,20771534851374907582130056791614936,170160413363811540364402269794306057689,30108635492477640697306,13363075156225830972461195026857916535487976160104207524352852123172890111]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 28324411416192440927896801138889953414215761672479065968583673564358902711370392764415655846643924449113581362367818135578612896438840390316194826217713782543571078493852498453363907377752702932727446152838242841776497906436023830708503520527926610997095789505101081145596210437588468594543163599035208832518207801329684017604683721807285781447831991263835222251012482981512685080774972741928138817756876048964205856130190456395164175150723832006684338737052233302846216193359032725953872400420140652289027522778981737501248785134310295116864483969504986214981448361958986597478669971240331540083845504845420330422714798893708390515790063938479475931784991551062972800821578240936064923086532607566116842006273937047712181470343560395777087790753216656812973609103313272179786964698448349568562174058643645235624566545276467938571837685276229005329569764995708080301668241159350372385301716129020829809419458864136664508705382516973446816312583303694898354993049325745162680118396905640162487262216294631692400056413757718088235462220524047859952430206049187187893660626385730154116187780638258474058477469623260994049483463638930390385230019663515309068054242785074378314166920138729230008304811950545562328188645382652544755307669780625846360046855928718620675772795215275693154432550354438032492142090508174741677110680308143582111341665641770146795595541642586557765699838916828147200092346860584610572586145158131447542967957690922324828187165639081904309647606747910250127758036581549407238218614704369088678136374075406654972999901762781964301497007228702896615290126491485822197346309157270033264758693551664711747427824811433633746559293999422390212453830647448101617595841042689813748415623804696992627934656456718938588841827273618979205551570494546572917860024285452926844398385600499039392619626372062059031503586133903135990935317915982876938534793344612426695502738621612101855052683574095365935911297079271537904826164604274353117428226048740773594763136793665563235293299142543705698436762490801126994930486176464410435518370094781628849703532162013567273032466291457451548217672574307391138489616360780335037229438957413382398006726396525190296203774155089392511750908261030503450282940281153378476162087777276724352306265017318228392860445137123138920873003026455366252460283045771627918582640610047293722450386334745225733847645991000063263274181622016295407908554684091511264032919397268407122104891649280192255262757892551339536207830437955076486959840916607266984265912576820723898785936875424661904813227633650733590503060998551921505486909435833363214338939062686559059810539343724215702533123193529292155853523183666090914545573556258200887482824800068713718933853548386466782185411547510487815680586321225632527325313915259383616388233239880383277704507408)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [43390367941546802073262000251668848068130003571886231636239875,309521022099644417903715859,20771604159091850724716283287856660,2256025020022352988433322583396290162310750142609224001303,454574999820965605759805208,85080896363042316620249683705732294425,236630168396481928782963299904695985979,288960574339203587943065405,3387128480717757740762035611454,2256013047035430721759080727202419158591934879384792885055,2771027330103182748138668656621841330540125637458658748224,35557648372566340411786298546774210179282888054262607655626561,37966167320638667612667287754143313247476230878137275390519106,18481356964023115681262114150717737371684323204852058432104259,18481356964023115681245778602776681588204748953979021779429188,35556250736633070721147475734285449097307427764183176210442053,37966952042165402385121223675426405860453987052768824715011913,212295198557405139338752609830090110301737628221265911658947438410,212295199268563885495062889716128121905518242131833903608181974859,31879288692395890239309,28927161102461859161934,27156814112127991048016,31878297830102413666131,34241048387993196062548,36012007788691680159573,34682941583427567249238,261158970233192013135505239,454574852319145377717315416,302267466641313578116736857,297431761831604795537123162,411049685295701477432813403,413471373767621662277953372,3723985993964926137249604331357,3723985993964836027870440351582,2416732202847041974098887894879,28558900489820425064035816133420896,2256013047035430721759080727202419158591934879384792885089,2535598628087192530390775523170,3248549315490802066600730978147,3367459261470054914375728949092,2139310312397661472357356463973,4278467070700948196155867686758,28272869465347300000579304232731840750541254479023323110062706706403125095,3367459261469784698387616655208,376348697252125280558481507576902142323426855439983024931777320040082136721257,26043812374326155910078478030628714,227316080436573298571631907603017951083,19960198763676741543545741379397484,28884458940920835214720812751185773,252571250047660835529323774009815230318,38873021591048567799452243912483742376294027805158737569770951356279318383,1203318877138152492454736826637942705252208,691530872677321210459296418401600739633009,236627572248052661368698637317915699058,80427462394501091991190860925938231155,696982701302300468184085237422217180800885,696981373615817339213923635121848692041590,2047282288028295518681825068084712668161911,9679046146374939158731400520604048405415126904,19285512615995397274095583272269724718273216027612014520657785,20320898246395360895186895775332248224754128531663604495457420416611936139,28271710039540381059610272008050847966233059471204446114366259301183809453,19797493790952403895322133731862452,9946818448222453634569121529086078627112347579,59621714433636843153340,111947933629,873017064449982,32468593693245193643968,32765308862096431933378,2076159446526439766706714778385308652521479153648486804830580686350276,335703219640523354108557850992334299488796475663591423969491249094,21842746636452204701640,3050387024349236269296121997257,286547592640418585009416139,1238086335987229891461845379021,1198462580962231474401328523215,20771366446786321243175550312146897,680641836936118580722173575125834830702546,5394997946738223208786741665868016860120396082727590062036,10385792185696870026214208710010838,19229903342308632714966078421952471,1181545455356712489141409179066028467513305,549954797872882535423000510619183611537370,588077058090127572922502725360445660227547,11419097784793466888600653375239019559299606493,2535598632218290407786259179486,309520136601859292814436319,28558900509164714133658722028546016,26946116418575456012926546021706744142828390848133009344364766662110898145,13694574667032758340309406210167480250002459640292424126022051631794120677,20771604154251276929176833787717609,309517479477894426268166122,162183340676215143111669282402397382646,4129922732009881355041239885815,28640030157249989430477396732700667,295010369642523277441132541,309521022099574049157310463]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 22704084257164210513132214825933298764300234019404578210378284259895182731883185290108191289442802675835240285912523575092969108367785923013436769669883316220512102639532236768585237582968731053107226726666333376955497257224559620314716434262322365379794996867761876230966592979286392107101717879054903375587309829342079521332661884523967061040568974537721873453140477922275142111913195818527207307933807006770095365542604817455053981990735689619939994230926236145869687020762450569892536573231420692677774479665074219809062766539739640921105028233554822331288329075910671772310152829219292546271005052859011911996876680018508321681606786816466431357684923226028090979170947891307189734130715334281595955937610331873123222397253310484857220547246225133388567754357210726009168027028346819126040277442605601933533781270617332809905863590740631810667595614056160110169321242934546918640087675791780493475968139562383397388743819200978235589367270447466600008108097230748832773869134626535106225635932994313669169638598225009360562568820691196536784981658496929292914705250172629918481774815157617090875682996395551472053578232810552818653794367507854144622985174796734076922789855005285695805740103075446407095664191772849786680770228570425110123506814369302889961506974417649581330477120134095219082657481179865058632431619460861564326405983650068410102307485993861215621065061348902055888302790472896323150325323503474537444696383027956521403833891953163130578754096850111773282620222153761927412710362818543485307149254836431571644421270608202720868947256931794116609739168403081101224890601670209401760390437388216465598933689273569652624895658348013313234295411303293547580261426148708510230356563231692733959808793230327320853276674279623061416157979771310797304937980081838282054620987031274152377106414321696464578494538823092143317981502080561426160321236942924639886643723538006879071976052975422245128124724811084794729987916745491382523645159787239331205686387262507948730796765054977498844315375340226064326924641528724401922468842781535883893176692826736487349664103304970625411832612901271315198168381474473543550146794745032905953555113545664752007155117762485255472576510735294630593639132540311574984935860055044334204208267500819134310412769227786009922778511566461271971731518988891761052331049696872792575449955804808230966334407389924090979367971930745759633217739523658559991322639686266180978737281403708855591712389948871197065350745975507131079912087489045237379769089741021469523619070225893717283443707918836212683621978697337477138086076244534030867817194061696138790747661104135189903628991964472633033011254129167772994386088713260117359506620971446806124055107890394709554362980331450537862891002598646976313427479410117898217634741957086499562389283336683647771743616740935811090796355804238933748683562719134766265791616905826160943737590546472898005311490515068821884782353073628828319859337438243062437971882147924294403365090374582109120316336763646073664988042350855467473537010941380944422964816044813005930604191501077990999932000049461110523907419214091539266981579369127229609872699211563926318320143573420362565283042814041468189893388492547315963359248)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [143572526677257799496838896751829084165,20771623995146403237001118296860679,412262447948007033103247368,220742916984809592150994800369646194726860000754384692339030798673744501303306,124239058352607228393562359410718467345039623874575,1916614522122050365728239021614737618954256,696981372074324498775601407787229225445394,231611125426812606404346427025657791154705425367514017408720517606997022369811,10142403245063246333712832389965844,3370394861416102542024922844039974700253105695966619083996782018324505,162180745102257761447096361679521769498,295012731402225464567687196,2198845085706867772596064839712,2270526135761755632660531070170253995206694,2198847497065253061516075755559,22728766788543378647081,696982703574168036743981461126198185715754,230931693194456982004688939,20284727295819214663316008589944876,19285512621986092485514954333986628847577260125181682014316589,2911881597733308741080421671612772679862123400853764507603230192658480,294996496465969952686630964,696954784917943419850766515666373256734775,294995610878112840958044218,22700255888205273072768309182581452541819367258658627878545467,900432571857085056704536604239452380110758104929904087765718432173276873910118299331763529805,279811905220483191107787495941193787474,461828406732355221535451219,24295845821405469111488204440532307115125134415356720864598980719960025177,17670169328485724406591565580026919172432003248530077444637283605356636250,85080896432358496339493670092348057762,14929438210477236254827155148400931,18481920922382154328345654474482672901984320649975985345030574,210649694000068967154322120284114016778452313898596682289100777981,41983610594809108609512424860678109948125149041171687541205503]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 5780328546751698140976761105793709585395200207068976863162280306496172771901175239160027010408847161602604290956367206540876798487240556559380307140828879849557250341845205565038216375342420604497432650622584434084489775236586623145164367291166205096911905501829398161767280804814741363292257782957418672543084893014104318143553516391390336372256894318464459902573249442298098435913179169837628796499105223133162346504310533061818462601139176035273931282752019190554857632529904609524795648426253801293688123362375305125028681376024883720730202303263965513846322178808185475542266377187319093393767313527832156565502342973903127206620305771103584839571315413614535505569158580365247216299930725896230287527609425871933053468341918034791350093884876629478299004490456628318737955294646726085821621472105144004861539770740752807710989109100475498279503884576378849627219887151752834153718766110729147499754875763509641299633896925639509765101918309862629209501020516932984225349261223987010971796663725504926170025040804322813413764315994149319185912664096749811168312855574757570838009559290412690467330998705852081863779417163740782327043096969272743409882305706410363003513422852306942558854683930088404097056351338423527255184092629391218334870380932141633736565378510717222738488277089596615797019579903604546913422768249344739114743914446991207322797678578416005893785073645103951090134078461833686058590534709666417444873277677754127609298601291220043449772763970761575302644331699259864117031618189520823210149290960945594178810441526562276274768557291185939773491173857096368702497951242930005736792060356038083119926634039095960863180377558250904698626984606957336357156926681887805803801970080760904052659235802536319776253313455935153081973313005989579590484481592184003210494850280147457674663821541393111952976570494761994839111501172868773538340704007909678704605254858044761984892930488406798466135181909433891263508290356343069032785200272572407445217605515616930500626970612638859788953180485435887038857102628149563354702529732741589455793608716869647749725568925096366125287709841932726894742280409966071844695445696604571811142129483688073495201291846129871934722364806151458828449926895624788593739089164248654004123060975678383644078661587324812517121866207114763563361585112163220990445164642277872780861788888033423548323018250982330931841433182747596617997586623701153285760361391696519925814639839976148082495613059346763088266901544792535070225717388294055861203198733267860350981978388638400763938520728294294271329854477280444279875162852529689061173111626309434789974562363322760384567699120892602770844328525263462816182413410621061797300542923062558339035312754448716236201772701707950647452848296950962243846014082691862068873978654861533963224728163780552491898356390917266901355088606006225240068527180162252131669954998384754409234589434538692042189952748720936698280761747674962035362963674660917560800608911226051826660437446300890)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [696982703249649478249851419846925911845471,3783299521305104727055732304510,2256013047035430721759080321474997713675720603642427239109,1712108017260874782780211412900782589498785346940020865699282214611722,59061844491225414500895187246776053820179649865145036809151053928942394907231790639440474170152348467,3451286242650447399474423058915826242341707790318376535109470152977207,139266049176426098918243670230814329197252687773146442776958520245180109103175647805991760,231604940626324243564939387308148275532945317419532208910776581019957465606993,25713264796020129179987299506146025688706333159905826829659067,696982703573979869858010047286813964364739,196317912679438600154620493142282036957181838553061097689774455101242936290252,7771609429401990740575960409107494267040917137694337641266524455529419761459032124379,7771602014182611223851170489357436118955625182530458256167082695200431572994293656575]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 72918355794868549187805779273441205263651623538686058144093934153833456764616637556936803757442446292290069630886644647340125217310917062895739324011120175813741130751432054698055163874591361577644188208271280905122713054550197508634108146910485332370496927650809996950716556043048947141107464260134004968668463218066938177431854370657540399062746061577454185175661074231245995220769345978917717434293343540649428975584110824924202955260218379319541156888862420468156080641000754009341797869296007584933423084303518761703407466360568210133881023388123889576566546310893105380056093670581927843937764930296467079788964174366802024947424047653499087867057294658421454014637479571151843489710477022779145691649089558554400196817552175418953657881440012950733241117187418425885760321713200328796316850816113590295553040831682662712178736488704183097725946320408110578294306764888226419146115910079940081029380928466246545739571835779694139617767709439233193081253241841127870666842748349115832252907633720302246026703224580256146712633114786509447228848937771051474625482637731174014477448830935945878554375724219440518074387128648453328214427836909510754204296348840544101596844960405217915501372397768058982267719306131496592367744865759690809589877342734654629156329311321485554570514684058741823513867370053236856863389064503450006098941873150976245648778586574646740999016287374916367410800752801197190668247751208022576602297770379629467540001162930987512762222602434238971385305962022671687397186071231139958916706594384731059566284159695993059403578664751920876117449661710470018856989957312103480494653370078799884907233202618373817042442987356053037064431705480892145334162827151152443754177541031677058093086123911195532817680745154188843235889404325705955740470642939426853558142799912486541013665165917296917509705887162919637231050043048998755090940066278069945620515817208234391561912493692866142560067666228213719823677794118403152641391929774288391308963548938991863824688149501482870802587361204224779903598139634030090071959689451613261114527026578117939702409312041600168429988630056745421580591048975407380302183696915053395599565519962410405665859652400465083446756499928554228609093343409057888817926995547235857765810311745386015631284529446939507433176759719709933251209005025676957916982838955195997327848017554239701650740909704914370433968078370430002526987607639428569936828267583700080995293786965912862462982194768784640719927134996444933637907541041277768812535429646777505022222575722667073457770660986963740181593649470460195609104771243235378564928816451516172417467258552114908454653777986472010889160177905282737868905860485441731597243393854393013204194873475480870615071920252014658147145315340248540102248316678121820550255063015839470286740637726096712471695106566623760753050198523018618782675696310975664530)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [231606818858411966684313892398502807114362471845219595486159384524662206000267,20770930606056988493135633035193487,3138826259910996074144671943088388261483022902968155794872,24295832295356400919630356081912493113940607872671328166764226519138463177,24297072452903089750918339886771281609311281366409515381389691118651076050,24295832323330781936672774255247405399662394341893939797731453457295371746,104946741428317813719287788802831092721099080281521772551402716975607247695338,1563828310591546263909542829922174620793781052616047717053212358241774,265987294814071616837643759,36678988117610559090156440754193804367922722354246440309876584764667766043992843745905663988911709646978990632446,10884032373782505633932747479771568886156553727]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1165435441413307628895737248569983386467513872904357266941137071458861886941304219048657087245414374768588353782860702787259084460006532001236305502389553131678853239586043578612134575014086157361996642653069345762422089373314353052689682012816903619289704393711101671533467518752146170573300875151362819041724675443467108990005694706973845374694331303499168414154373176720304171115452973329058242177935729509570704205851448735725191608347544116110499093847136208717069106920721553414222944248119889641854290570811185524752151723736391085165764142919160023137164338790222279783169880597823751039129359528330582442766918849532101672061022932358183669023965546500890696461370087753101980847173203131153310167389041534580791696453448932570296925858455803031336826867122589842694318340169941537774462535995610473277636491605270199909330454056844918748419670703803448455918416732827107683871701098605174184811089298442186063804900840049048792650299027717546241974912716787407821075459374770414722108087167042513225620207787395185735784104762428924604050563832978525651350847185585794773340947959339540776927137710847795582509658728717849118710635855816189511006189508770758645514863854258660700811955881878004710302886252603582095413756190560080580340154857124331823073995296779551350841472945432218797818077582340281012351394912169417660277765466548695689501649881493536291071702669993010979340240061825302806856538396647514690412156105250854132753363334416929011407788966292909151179596611656257527917354309386454929986954177778841142736916444117151907005972874762943758770025725038924963768283857288738055029025831538161298731102604548889274718936817281123833218014351066067807044593018661126106738020200408499377319518900684543599982986388589706586877074996441745534398359022030672613976322108570436865467880093650769785527165296071291374467716056718688420445128759375323970135937376434551165605792261417542574721330611628746653173777182469133372492573168207286001090817110390439755517933827243945217948275208621134341591550817981888836215108525793806293648307828281970976348226468466278016632874989500056406064238658448562986027813936949199886085483864150899166314508064048437112342891840301724041746477903100423190641420841900685104288566227113871070892934204697353277693016029604880853105829202161382573989261249166314598725661578761792782813340823152687305703406667224965152545925756506025055924075619954087728045685483871233589029786621556299099171169348045560885675076309313543398861719376455917060735017906883505986343946991888872896891482728146926462711245837097883108737806742048084302448499737427725081005401015735243174808568181834966563698151080582391291018768623454576434761282496482941221744382686099780369681063991408473809402679912289526454199841926358074754472759433795608815602743079706903674846341)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [3065266473949433408943471285785173420669323425103342890845,24106424852427841794108096583382626467792515135214302681001910,2911871719081019540040085121122577420934231920607159761537369287061493,15543204033798498742326177749197041490884622078405864300379310383825060546274220896255]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 979929439134255488284286580240379198118536264377498672501620435480222978342194017156683643914235752857401588104405655295578164216166712527515310674621756705200082874652878060003989386335012174473392550156413872324623996165856556161919119070489318165358012484068843254758881849461357950377165938602535556243845270518920033442280468770188299166998945958634313278453244014157399519522030727184882438202525850863335962297455642931801086641720554308004038122358210633686784031202737107362606747939923982578790805021938098164788885422613605996554663395432237060805376992845072569455607434203575741122735363544221794179675958061815246763419435488636534206554273232143686934376799309073987223156498334173587438213770253142727301322685189326719100840119557049449424395779607002908390789453690882172219504300940055415114860300607393205429876840496156159642301530004012506101258854945781930683180672096066381829653055691669468963818112947274892645248377338432651818347500303567369234509676043947967604767254344216310322065477197603067433649623361464207648842460511237379616355731632459412981786885542316273100350737131227423086059684327729810599681951994753598821451022552366964348808404029670949700797561178968621237693712942090121869276619429836804823643007310999816048075929953571379196729233622623722453534706793967886792890262279306893625871404959212910188230736621120232887233378291810445153642901088967086310228404936620471516265382582336359555720025628174648594575054103358387106005454328121683531958887806903422480804347677226529873696365353808318685774395405388919296782147575647400517513553454246927726560253261799661497393280920104791521487480280916789880276311418105642947327778350562694447396515665160332771383047363334687438884979076719347150911335897135047746847011030246001154574795685603947257391817769635951896541303904147493767722590253449534945872165208576232554191519832031430640909461365073216307143482323672663036190781072727329468561901599350456696856641045177206749267537707863630088936334521041128286700755269466226048832434422492989144378608452518717741355339347841225037446550443531315139538735836243677352302018418612922847615313611002708118887193614511857525469964123219463734545262319610948612065913277461360027704135508998347564603937631697957855224128146087372790232071081156043237291626169233105352871745590969870985343752211311721709689415831726290314878864247241281151607046833165017542731887843687809408857967137861551617268943709910581473404410199699368507840838678130989911745833452032422651047706332010930577115099399137465792692286534491068806548379268063924724196280825606813447254428606501599686385083258201309226681898111211453037249296526610212359178112484912239388849064995221759257789379199998126355847488)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [33617214069298367526517515204474295877337224737036]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 269 s48 28672 (Replay.Compact.unpack 269 28672 19368891084342539017519074459007600887445700437059441540230887916530588426877669496644498373615647540326610473094089273878458457995710734935346917686792810480851816022743176885957987257225392070412905204741009326409704929246818740674458202199134364527423148330868254561202785753337519185443433990624246955984572348479526860665078483112873362995810751893473422911399653834177337929037546077577529480165401519457800759283625405870881469085766735474246975885521486124858852270270800649461596098468956297326966533425688904128112158072370086845067697418188317458940910548080441132091900965662820489052693250271540141006934835421586912219484482495851894811846179912075749395629606027223254484881152420512174545402517653370800271613380159904140519872916748516521460119514557718539529049344542061191737945801682141287960236752778740921673263073259262845601854428685778495622643260080858172230712136134727329591915384464943048747243916646643810540784609243107003316794688900453441780683723358523628808219247458770790611196338153982653954189708106642360854799606890845292054223768568079949880176289470094128637861977570361849340014945574250908555891194275228454680425564062640032680081717708064815816638405587949716219697773841632629404889286876548817529981127462254028249414310014446059191670246677813202757980597229852125130504963654474232081041327850236124467296129078156346513368340446936427064620469343630672389016201391745821386674776)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 4951760158943595375330856960 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28940
  rw [show get s49 28940 = 4951760158943595375330856960 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 24 = true := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (4951760158943595375330856960 : Nat).testBit i → i=12 ∨ i=18 ∨ i=27 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=59 ∨ i=60 ∨ i=92 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (4951760158943595375330856960 : Nat) < 2^k := lt_of_lt_of_le (show (4951760158943595375330856960 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (4951760158943595375330856960 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=27 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=59 ∨ i.val=60 ∨ i.val=92 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
