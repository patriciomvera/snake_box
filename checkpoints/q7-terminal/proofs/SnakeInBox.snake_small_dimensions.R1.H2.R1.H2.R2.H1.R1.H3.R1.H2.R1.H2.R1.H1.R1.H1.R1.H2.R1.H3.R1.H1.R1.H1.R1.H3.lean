import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
def a0 : List Nat := [5100441600,39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,50583172648973,332092513292302,340888606314511,393665164447760,464033908625425,340889143185426,393665701318675,464035519238164,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,512419937161250,406864672362531,512422084644900,512417788629029,389274098044966,420060960624679,389274097127464,525614076891177,420060423622698,384874976874539,525613539889196,420060422705197,525617834987566,525613538971695,406868431835184,420063108370481,406868430917682,543208410681395,420062570450996,55572860982,58794086455,63089053752,58794151993,63089119290,63089512507,486040249208893,521224621297726,486039175204927,521223547293760,521227842523201,486039173369922,521223545458755,459651433074756,490438295785541,525622667874374,459651431239751,490437758652488,525622130741321,455251237245002,525626425970763,490437756817484,525622128906317,490441517404238,486042933760079,552014168559696,486042931925073,512434434576466,525629111111763,543221297156180,512434433658965,508035313406038,525628573192279,525630184984664,521231601340505,521231599505498,525629647851611,525629646016604,31947657309,33021399134,31409672287,31408623712,33021464673,31946543202,31945494627,33020285028,33019236453,22281818214,66311589991,67385331816,65774129257,65773604970,65772556395,67385397356,66311000173,66310475886,66309427311,67384742000,67384217713,67383169138,60941766771,60940718196,56645750901,302267762492004626020765814,274910391472247,266113223659640,266113222611065,274909316681850,274909315633275,257308539654268,556419732115581,547622564827262,547622564302975,547622563254400,556418657849473,556418657325186,556418656276611,538822176313476,538822175264901,538817880297606,279308438048903,266113760596104,266113759547529,279307900129418,560817778692235,547623101763724,547623101239437,547623100190862,560817241297039,560817240772752,560817239724177,543220759761042,543216463745171,279309511921812,274910928015509,274910926442646,279308972953751,560818852565144,556420268658841,556420268134554,556420267085979,560818315169948,560818314645661,560818313597086,552017925607583,295011697808224143180173480,398064284766382,19797929666750622442888318721102002,305892473645230301950415029,468440545136827,30506893365331175986269552153202879,2416735833167861125340178550977,454574999821002989960433859,468433028944073,3723878398533656513547049144522,36011917996005155180750,345287726633172,111413072085,102286266582,36750057930947762262234,468434102685921,111950074082,102285480163,32470161148251430588645,295005647095979992025796838,297431763849446150641553639,3723878398533872666546276143336,3723878398533872686337485443305,249909873983393047769216939650610630891,101210689772,16771336546733791791863159814881750127122059507,112486027508,101211738357,3733781915305948501027127824630,28558900489821163078034899139006711,28558900489821163059899554081837304,3477198968457203961,20284875877634163164006128634532095,110875087104,696976719776319439693567222224401157886213,27747505070471363116819264557584647,3763492480381300689674971222280,32470107067667943395594,30506011840789485334709264214954252,30506972598331164416485742591906065,3909597323735077138,3723985993964926163634930585876,111412285718,3773395996563080669823899799831,696982703574168056091517481936670884892955,309521907741522755330183457,309521907741452369405120802,85080571636512317136627024050283909412,2466237714718169757560147808549,257530126738967899341623592,2535602259293131206185735328041,2468265072334999851,3855294611787321644,3098725050708693293,2416686261009979831326678323504,19797493850193754778274345730052401,295012731510465797989470514,25962752096817538851023880478265651,295005647204097169408266548,39195906363,319167042423459685991584060,24795162540335207420221,29517817253581004345662,29517817271173190390079,30107896891158669955392,30108185147923100733761,3711348765417247043,26861305980577678692676,31583672463447323906373,31584104822205959606598,31584104822205691007303,27451601799733551108424,32173968282603196322121,32174472690159777059146,26566410312165588341067,33649960036470056161612,43388579648772437709134,4143711926126645584,3351060798986621266,4215751927441756500,4215778316257694038,129756600832343,116561923379544,129756062912857,402469848453466,411265941475675,398071264022876,411266478346589,411265403556190,31289353326164871090527,33650536567599693697376,3855534333513404770,4143764709665116516,4143782303461773670,48701314078768254816616,4215848693592887658,191337842970987,186939257491820,472847183614317,481643276636526,468448598135151,481643813507440,472846644646257,32174977212080062009714,508035851194739,516831944216948,516832481087861,4215875087778287991,20771713134087215073809799312281978,4486062474086584699,30992789678531565876379095108882812,295012731618618168333963645,295012141214655424519868798,2476177509891185314930331718021,101211410823,111411237256,102284431753,19798018802064361204413032713818508,37635699906033354150286,92082573712,2466271571725857736330663039378,1137511580746470614783996993217667969980860508287963542,2466271571725911845520245133719,3050424501049752422387882791320,2466271564641623431916009689497,1916635794394976446887844935023269713547676,301058541002038669656854942,459410703171527897864081824,3763492480381300654490598871457,3169357424292756897252252848547,393640733708709,2416744296976998177242364416422,547623098323367,4060598090105047969224826229160,3773395996563116707417011786153,275160580959274943604685319674409390507,251482546378110312668205484,113023685037,3496097431305398786334775841198,468448596136367,2416716486811801317281138250162,2416686261453242209024809800115,2846466286233031092,102821302710,696982703330798930958641585321491863441849,102823268795,696982703574227489305465317472948042207677,3723878398533872666537954480574,309522645683396082896179647,4233764126655844800,4630230433353634241,297428516934245611226206658,295010370129103360006689220,3733781915305984529824146788805,309521907705489559727772103,110339330504,110874169801,20690533973234595540424794495193546,4110115682525797128192438309323,2535609509748563508814213517773,696979375635865440794415236090391373353422,102284235215,309522350427347328759075280,20284846161032871924516318848422353,115168022994,101209379283,114632462804,4228957926297193634582754234837,309517775202462680950510038,2535609512109710710468713058776,37783526058004213338586,28558900489821458225909292165796315,114095854044,112486945245,3733781919438559667069225144799,3387146614605051960193750602208,25962752021863400147132921242685921,2535609512109782783455913775586,261155133526665655663464931,2535592583753909079911220318692,113021456869,102284038630,3783299521305122741461758972391,3783298311640982981925326918120,2416724951801295813707712205291,3837500125806203372,233964330687431858985564340726730330608,2466273990020326953752115188210,20771653708129330552812377542398451,268413411711560619584590326,1916613864160979947011366254238125171446267,302259202013680962824376828,308312096280054001072411135]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 315483812789148826697268973859746542779637070497540230460063643998407888478959194494869515133230968699313843494536750299282032570296103893878850286374163309991269681049547931671964651660975571804210764132404589760178223530523661182222239521002213712383523695182356247306763063625252001861295000131098491599133827755944018516441524975018811261977591874246978210333437816799789011310396228112148238211327417955256516257678568809183188447486861408762728510452339278538094755239165679985181420693807453867043038458859391805449994255064037605528920969791624251865151642439256127297616414528090385786582499544534237894516945105580349634069940113624199433257435356275716636829791500820490529835050614133479350547528402429671558060455563950294452433874550570700271117332580580801227255708062730021732805715341578251662296327314926085955769401481968798764192411571079191508877220684939906423993692509097626801767958379950462629937552503627526798687348529785184025847029225598368369793261069636407761135428352287304778133228538912965546393568821064473012749171338628229273767274354934697815337555797691296081326584828740167327157917663373009108627060914488377932493548681381917462134638877071972226550414651887971725230092047837160707006519941937195285855908917249925995268251648538989186105951588397843211518422714264000625873287214778245673846218580859286527208227446323791879170026236792711758471674177527084609276923813829446578123944313462662299219061313900137520160143258677206031595490853644812442159600259771447241559301887477861158637222790757880552226270402435537863602269208694039670380168094801473106563066311440097357680570636889693171542566706172862830792816500063143496465090045142886316405839370957770802706867486948425624681782215076070970310739440927254096052171165890488649153198315851255462423376942133235097068311916796629313082410093126515696004141062551854352503179879801960908348895663640150725422756708626881244575562692408208576825218831887137284432761831235781749199077720945059921884917466964736055330146599899705077953198343255986425672363474499597676938193486401423516715675454239778767490686890584793730519527163869554419760329041221934636346483456966206665399078419415661530990647669168619329835435647463046937050924937322005733088861591584437212947979668544957990830557462827381154035531300634917874047819840064056412294203932950369255450191182935152683359789924753252923814525888219124621863888915924485352863832179941392460195154083885552224368018173351153256803803687598231967686932522683986474933238801312335821519104415001005420423500906743465846138878638891578202271224538589643553916548036891463677222447587056080607277525207396126906199914542480623640446858375679360238182258701108186581672888986104504690178039839953455832529454411091103855653065405321769762655383870386465693312684788326801522172532651858986959023577463250106508512176170224367183069876546665463816602434462685955090090816955492758589100578311811264463369389112076880277609481013589812611717172077334173720196589242188312272750766361532651093690198145164397844534175797414133009009556120617809445342175175169754955823928615773590294474509667950877889514706397001985688176986505346174349374274199957196282842650781143085438089014430541142906606869688610912694369488629175396779220101760974924162397920027433936917787856965807742915780385143947422565841354175774291996782111600875928292350244072816710273564725794997716790917497125714704239454101599839342534624663413135808274829288752002434971387756316651519299477719213456019970482232779684771413305629443654762994671550324654531775713129679474476848127867114292052557173540044178101701760050960578458181340507200617180827828138625582139183712224478555222158155613135829463427183290316357646312176157661459689831335847006223860596019132041780438964138985441662248050698457440681805549240915038940662812655271087891218809513786135489975136661374220903674694424948181844381503575106350985118807473412687264191896187014870459987544352117338751728378604485202253841690213010233108605833000977161688112231396569821811393345136679712694194925881331929791220073674104832665774206511277535115581505667074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301051014243997462827766272,3621230590160048641,36750112053307322601987,295011697808224134318658052,308312834257920928134238726,30506001942105612290022095569293831,110876398088,82955899401,92084539915,113022505485,91545833998,110338544144,3909566521305731601,3441099793833660948,3909566521306518037,94768894486,3333000191993844249,4558164037853516314,86177911323,115169989148,91546620445,111948763678,101211345439,309521021829358088429113888,2900667845796958753,111946928674,279293744178296237845058090,111947715117,116243075630,3441099793833464368,543216461877809,268413411711560621195203123,413470488450011326327755318,538817878430263,309522645665377284733538872,538809288495673,102283252283,101210296893,2139419128709628192471013134913,3733769825604958437173826884162,278081423725371495029707334,393664624464455,372358007887384040822149706,411048357058066173695496780,2047372673909416101696358834950747172672079,3477168178373071440,3477168178370843217,4630195248981480018,115170382420,3723869932510838033847187837526,84567298647,3060335275214119078536250462808,116241896025,4053699299419361882,110873252443,77050319452,3733781915305984538622387294813,309521760131528172884660830,30505942512520507894589773817057887,547622561387104,305894982708713084797325924,30505942512520507606339600282030693,4053730104537191020,36601799413621196591727,261159709220025824889737840,295009779743183624014008945,3377255188124370147898277368435,696981374102595169701268721568162486293110,309521021829358072054551161,116241764986,3377206820907361338047855202940,4269795122701570686,308309292032646041167401600,20771713123204816301605542233117314,4110115690790947402684741456517,111409926790,91545703047,309522350427347328490181256,305885979526554850129711753,2535602258555117275268959965834,30505982130228542017157719531491981,2535602259293131199588933603982,301054408372735064688071312,309522350427347330101252753,116242682518,301054408678979835053249176,113020539545,19797543371422103634332423969346218,3763492480381246611295070229163,301058836167914263832040108,229719520333741153487622829,27747495166951048833777065364591278,2228553230422868340097043960508,2505891698054791874441326793405,115168154302,3763492480381408740888366944959,2535602259293131225977212670656,2466273990020489103136084234945,696978715159736631650144885105955707687619,295010370147111160102130383,35569466286038946714322,2188929472002876404135522210516,3098725050708693718,28558900526089675608296515823440599,28558890615315806407566541582209752,18256347678913287934654244387066587,37783417958417406104285,4159633288820155353187686027998,20771544739177414800245473228100322,2505862676308218940559023149796,25962752096817538851017276966015717,2466248598445738116050577986279,4125695326173926121,2846554257901982442,15659842680596105442085650321674993,3723878398533872664338930373362,22717170371062338806881139238245107,4017683700299797236,3260977809439724282,658865094681134689895133317838673648685821,2139420337929586730020476228350,309521760131561166825886464,1911591006289756746950906516225,2505891698054629703074910245638,115708171015,261158970269176840963724040,170161387157154585189711884206973063945,2476164204180790063686679859978,2060181287704392399250813883149,3763492480381354750471275680526,2535573240645719407059767661327,305894982168248144163705616,696959437215928667055878524734971201327889,696981374102783336584288512231770889917203,76513317652,538817876071189,4630261234711532310,696978712888096815043700384670390925529879,85080409377229438570808282338099335961,3387150241382492785279350117146,4486062470865818395,551988664079133,3387186512698874105117072888606,305886717450398385488663328,20771713137713254212412011548119848,3405132584231768873,4630248025539613483,3367340786149004507199608329004,2047364698541441415170712255066095569474349,205376111140952779020607747143664014131,35274390528624593081140,85080409565408419409273415886410093365,3723878398533872664343494791990,137391190420599654524171460926016194129685206799163,3723869935315049426208776000317,3773395996563116707419159270207,696981374102783342633197795423546388779840,19960169131705718057456368527971141,298640689741153570307314502,272040188053505202720510795,464033369690956,3405119387944751949,32470161110855148245838,3367343204000643734258934485840,3367308140872104142332653867858,2466237714718043645774659851091,33945288105427861017429,3783299521305050677263940031318,2466237714718043650173511963480,305894982708768070848746329,253902021312825652406752091,3763492480380868238557358756701,464033369756510,301058098532389076026004320,25962742186043669650287302724784993,2228553227175755047148752343907,308309292032635029942899556,2505885651211994240328923124586,261159413819881673613480812,2047288275071379202564536148503400390857585,213350911158652800849216742856032129914,631625224633317973171051116414000811086716,115706925949,4630248007016649598,4485992089236018047,2466271568036058467073384289153,301058098586432271553434499,29517763210385475900292,301050276302176912354677638,80427705743796209186721612236208444295,3179184782133857213492353766280,696981373615767782922593417160451519026070,45677323447882897803023700617724614941841792832423,4630230441943569320,15745023091536398202709564798879574753651921840,250569863037253999955964889059223016371,268414002115584923433702324,696962762638974782829834699979537490383799,5709649634588562268607797672161985380414723004,102823138237,168167706273830821572112055185643934659,508976661703661302822212549,80757600544266084901756893431337685036722810917837,85080734143377154207030551772196115408,277818063068330149456789276096889230291,305894244658814945802490837,3733767402735228284338795320279,3377240671421092814961251062747,5174273838200919420804549104320636114019161052,276875892503018377040204766,2069121502376488532259658396730630276256735,189425375231147869802389764286326641637,2900654636356604903,23762162853617411593193,105505985514,3723878398533908695342758237163,308313424697861878548534252,309522645521213707139388398,2535607095586705494855033197552,309521317409670403855225841,2069142770024421090913625362110526580724722,275160580959274943605189786606227821556,277154422952952317414545497196648338421,78562805465716443806727869477873541275274242331645,27585275527173273435013798521607166,27585275527173273435013799595512831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1659202265553717146894769093051249805285766125331851058557603126018946337591454904642948009954181645352109032374098156088451254731535600474614664990578925627091375916360221867798004174646917244888433284646554110375622977322460359612138874960245989951129953707568755502557584829355040070576560120307973103018034909671196150979706171358265126420919208131235317963906840322529284448595217701350107832704258991806474209425683898419644713764066151383430449348202808680399175588138325321422067883873467434139173109251567587195097429403296126909478315039975079917889889228534196744168708681894832927840166762598856904059971307691227719540391478624404145221055091374206792659686850578366942871022545042852953321545186792472791880811992809400600578374924997687782575890949066863186135749725472036631755339381689291876191601997000688646930286230716625858862325178111091203744611758924284674390406666773217652689002797839858268251295935949635015234455125497827254057573368931033547768382785022365764069809913031214793300582082467224868022195251813939257379993520468293307861408217707685665324068816822444787850554790570171361901732240216218116254751542492484790484736456491478711887510735153586689673571517094460038080442321051993178675019509641532867165315128987709230084467837319036102178108550327970639308781041229274028244915016075388766049619754674592119737329627905126827029805719103823485096683489492709567461190082565540368736431845616491618853902088760662297619250229178686429650722641639695328798430915324137925995566225892370197918651806685900121925013540794598586380417676760471210009971271838529407749818029464224779869110853317652625824471791734233714722755860011523249891073466806242032777084334781137787947886582491363915019516527410288004121183995130047877540758453522939028515361170546480946271989126809665740557585199680114736274530532535426109084122332848592837457642341474710179182461699302249479555331401802776494749122582579035558442299874618191909533007708082401131787221936999824616403943100748164975595196394447545899757353183434369561679323821892597654121287162020760650629067502982382282333059697036727503081626748572397119188061748655215398478705043814284927841781039693673355716127206604645967553788140347967101699588779144014446060240196428233187823551275598437623262531333036513307374167671488837857652720781442149900295508482303259113950606984959053703745947374386744264606682688458699216878527667765320467390378102822890343047072907333713387602038491017373807768353741993176352846050213373501652127086944349871703448807250030018674124877425517705553275340178015211646531666125114449105639992014664816659561889497624273529109220136344055756550669663369371232632602804716293965154519576108483621147961287468417184315959881946848344992211686409984524305381253902449920690647245277260174229895040897806047730484027993345797754117299664646744941352522295891048593041629233993913110098289567423689153484240329939270354936949367551569108773229919514836109167949533474142816187260126260552453554538041475029539831312365038997119230217304134820329499648762006694525268445007255621639423647267077319890605847119291523662709548127653623311455878400141594743942397722462522105332542845156304536808006146648550075282013279375568523706433423876039650185045816592612442404371931327867349423112970243516914389578506482253853350957887869110002527081910300615047326300232559183518096597134266107896875789659665397720467064351760069892860371719357134344500860149487358544711541130721900345046923603979561693648145934313805062763639061801187402049052644380232468147440295115489775716354155503516638825258191599311033787892899406888190684045165825412956237259097702)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [27586206572935639493346091229549571,85080734133502650473727616095751115782,27666474501114692461457323891495950,3169357424292756897252252849167,680645160006108070821134200514281959724050,295011108088938316237149204,309518217924320462598312982,170161711527160271948743985524848071705,3909592909584798746,37340479921228655137821,4125765703511381022,85080409446555291025315261403993478176,24989127030200700483504968248890402,32470161148255189767204,3783433712218764044866279117861,37783490024808610927655,33208156686498232374315,4486128434318414893,3763492480381300687475947508783,30830500685096632955806388292817968,295011108088938300935803958,25477232093217512236695174521885754,2254189915986193810900036167179131475825734,33798488866542829999180,16771385549389606205713556529441638531110540367,500530266653338143456891985,137392037848919196018428872005521506430338611319892,696981374021683408729886701797839614022749,340164553166588664636622419346913823517300823423071246380120332941343622861973,10884026937243248534613395312752691284942165143,19960208737324494452344765805171866,30992789678531565876357098164425883,2387020436816935488611519829149,394966294112930717623792741630351305688454440688398789921219384489,394966294112930717623748140139954244442171369251853493198207423658,257530865419563517665383607,291385068013400438760281272,137386863580520859698360655193359660743264448582841,10304702164991478401066422056654012,308309292032646041163240639,6253153545082666204001733150749528656841954710909341799628,571738349839661901009104160099082097915231570399466761,2535609509748473419240485950731,3367337155829698741366789117196,2535609509748473419229479867662,37635573774458804376848,162184477164676966329528653120705008948,51227354421148629341869851631004975380721342577029233568027987,93179338507455758550825135515235481311898166400348,1393966072005891313583303992896390014178658,251480184870609704674923875,37635663831053085709668,20771713134087215055784415351215463,227318677565578017557153854616320644458,302259497341747723753035115,2476109802223597352983478244716,51227354412164778196979885333072610204103775290345098626602430,2900667843649476031,4558172851126015424,11285467569410598715006124610908982907296028102,3437809562334732840067545792978951280268495833152592180645885859632639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1217437845133572644622270156240575037049335481079298298684042274116458230308123843683284360193945675014621483963293857961300905256030135767568714946459561523567255789400569725992266982302530767048599063509217632628087687556708276227368004806645310787042052463942792148076494353241991647601655802969198583440391594845040751851847931759092357899784854894219179227522883698787986857653768965097955294979286131274440949368936806476191242087871816431092808541833426079273068873603461083606262146259336738565721537814170149151657918811317520162070089437225541044893715560348371776809480368115883757490555181498757216545888667759243418971393681973437985209828375471050382358200791986727466444130423984095819792937526202539842077456211713183155334815824565322642638183813836363149561357848870772775560733654833225770708204788644438855033346565896802794306969788997618145005650715506152220850971345678529539395095822657182414406144745535054054650954963413181652792854712492693800484606473111346016337988127026255399577554097776701053726184052902374952623419341997235622918412973772205843191002856370094929247192536750379253976747731277002875179607518731556465016722908244971086466721161328436051071526264443408814145565056364513980779795043688093228358900169166817035215977063948289725630900329326922523412840228310382146490956864328796576698195424999844293297243259169208903776284181932173947743453422814562047103710460265126267607806651812576465431718917363032861577701786797903700544723760452136615566707651924045233021114621969051610807400378098866614789257810581039451532832407690054368702147996009700952211608411410661187978381683202270129124125647834589054574833549062725783152960889855642123665307879761568182919210480964800637291850731562359498403680233371031396828684435759042572223774315858402486678523680393766800171529155965374607289415199553248452959752133124847196779015356568658466029909200940844154550622491736604146440405290777887849925884935134275652719956298935335573282763193606940913978224070811998300203513435479476815492433969724132264073599260724701822920902887941926330194709671270398380086424537434025727264250083182456567320735138830499987805317737264238621471064073857052099584214455815309581851745363339730779352706378757085049686864120253641878343939813779203792961157922650748943617451400276815633692204393634851154447128952297728695175527029346165819779040550753558126669999084207114235580796906865470770075775707590444604602388449968653040954537446135147689399897560792690060466415319815750511279688824229237047894117309833490265259498727411136796020334849576667581526994499216915864394216675303737790565904448502271260703228324466863616585584367439847192879922836635179103625934934035859336871711953582807421129236595467191445506927504886345025584597695806174946201640619928338053565367438912618279538860255961329597182797967229233988856228651939980565667849313043716815786313612277720357390454832589123066305145551518914582514607767706670077)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [301058541002001273374512650,35274444571820121527831,58490900147502390790198005455852803610,3367345621852282965716307154503,102822352529,696982703330798934589699265315005591983763,3367308141019678125708655859348,2436534410725430145578361460373,28558890615315806407443396011267736,4159589762029295949456672954023,3729330174547203752,37340479839874189924017,472846642583245,1393962083591618358769424305634647139456720,225993748123297664182642430146966591187,1916598574063458259509621684160089956554459,4558164054496515804,20771653705711036570010122649638624,4486062439458412257,302259497341730127272023778,305894982114204948635260684,20771653708129330787032541903132434,302259497341730100159813395,124604166245535766366358273303286715139693669390104,500954137036049498684588010755248139671327,2773168248785530329362929948454,22717170354137377332263135310550823,186110175648617515027247293419416590123,1524614557614944906539621125509312399677229,470613796427568,1393964741804221002479084519859043618002741,696978715322035523773821349377396588549945,115706861370,3387157494051966750919270111035,1050918904524400044521096865821167014516540,3152895787706750782,6204251407998584656555090767463043705658965325269803865936,691534195341860557127450378257168260011859,302259497341747719458068308,3377211657200935615720426444631,512428528080732,5709682301696516845443603174216382146270599016,472846644156267,163513948826715592325604758328233826159,2535609513438380744113234319235,35274372424054317782916,35274372443847674566533,3410843031640287679084116524791219815266177303303650005586469426960331,5665048123586601056450138092091665438632155086,2505877188141015373096896567251,33207039987321870981078,127330170330365495142860588491691024386011716115580502783079429428494950240586221362976740,1039014185645423226977405834083248919292818692657654480430244895338102133257184518268986464255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 41359742945715241664718502656619074868325289755172787854702152309205564369195224558475670996788677825996023298373958718044304498516439507782622400370966125473125388548760388457905108349230898737376432954546075290098451951590505583703676712542857724576359258557674717542526779118707885751258503016580221558480799913411071937803707967757189725640651153887465555997710047198872367285823821877056157229325869033361637039933872127417461388009414029849352714720312137825533064839973651644330142082815870781918821957466432490302003757055077669256633060404571104381550306518086682485793163729114725785709105598241653216873260169591671534297871145323005364367375581617714094603232643428755437635395517924497637104289159587985732271065267185921509189359501127966607039549549161951934889727261965562983707177234340905315366469352769591745411839531163328368413999423636586009690700928492778968561720438873000901967423005848510682931712647500153810033627717029745786882963190826456537949431692637372773173457349711024360098824692553733996660175034936200262989117515335982755014094420094146287588252262976481723340636702715515115746866061994949943107325616298766526645149263554905979307059886884267118198141969183727573798099131775666876572750678835304292927795757072618853844893763171465265917458151831726982619449491740790662062649506623645092542097938266135249665953983176854157541504643929089636134100059285013236896286213317554027944466411868735344991853788245364692108641851169128485588373969068872923093894558092363734810030338494297381531103695796682883182645623349895677403324626149470936927725016796173423481512332885875974078062880319878777448631326102243142245609752809290936487958374861870377026019186033362311786585793536727217263275858653754529536038151521445533375713756155340867246505818070848941296606604203224913429462617670104049135738507706485817134132980955584680638529491219224618814834909276373944617677285535976656810359783279404667577674672192459818877565158690866761759021789992609279137971802311963824751561629387495802713947272630377257892981925736029216820115540451232857892101893699723437153334463736993924628937449833987927046573643619943437789781053688068268718730189181907812360127133341374951855005087292088098092306352781105865178439728598036861350199754627707396570708254326747609835460337048332384773454312094582248770669029727679766179912758305577758201857472755819007170451844253899155959504331879775740191934921624457512953553950300668846110839317345771369031299444506067536556145828460112668356591648929707441675986340262139554397691402464480424222690431509907369569105206404948644837490869132151817645461950765515204913551551083202374265391911928742039317565670834651390379140734416980703871407348384386259802941652474922302548785139574028663660048693565983072984994036117304988723001890860457445067154086158425341153863048097062178562065171312334696740051737565935155059872442747445203629931092042344670301835376214121752960527679406436538006311816683656260846463894556521634203076004861)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3410823282368756800780174622447734399782623606621151611421696769529905,33588581533914097254983533853284403,28558900526089675608296530587424820,30992789678531565876357098969733174,85080409446566175637804836508893452343,4594223630059444281,4269832506096916538,3451289536271081566087060105121959837586674847944188672892881766586427,27747218134252147841085,308311653612226236653705278,2594321892443199554,3723995678507222218809292888136,2079954478262363281442927646793,3723877190198438995841274091594,261155133526670056931203147,2535609513438380717723344640076,25475964356764217491943253638715470,3477168185889265743,538817877645392,538817877645393,18256347675286510475810356862949458,5397411971243194900738650048891019547103500382,571760637873435668469790505141995330867171492406630496,4110191854149645906175587260513,3050424501049698372588841572451,85080409278156758284847949072724269158,2525689064472805861821340194920,2864621454982060137,2535609509748563508813944887402,126951659389628234818737558537022478443,142240215299652394773914240257989679213,538817877645422,85080409327713050205361769213288126577,2535609513438380735317409568885,631625222361430574600788342186244982839416,763347066076045211096823171435167485813694231531657447,3837508939080604033,265995560126508718927518083,3437809561731836819353128182139308551768533524977719072422687087663555,20690563683795981453724519863491017,10036386238300503480278954457618937983026502102,658844488645086475197946986103024988756439,1897368297558605618367765969114219098551006053055225715346092167691816097045420543]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1783815174649575148664356182891376254974193312960616280319281332478952681990985442948686646883301387220756527029849994112506377963612233032249935004173931296495424232693602489760743930232048498381832214649986047381556180597713813879346697856947598397543673986614774460821364548075489223765327835468970042506257446935967736668147496913619554410623837309879338814961318863617683365682322313687500517053819451994192567103183757857210602736709833418212534608080681584229350649931564265400540208511745306833388166957390849170034644659315859930803044766071571526469679459758682845712818036417348630472286555872445006935648162178581617609330595463591935552630577117176067383583009164576907200449386774372159567452752662088909686761619520509162852985050644567480144564550528474366485437094647690335522248808958913657610048787101927779134580343809964658932897557410078657530187175220052747859787405769677573735377761615384186734871100887149710966439732512298614849299407224454922615312280591710710211899415861252173884280885454764804083327001103256394499596444788706190910571725554147587550758977060324590525901765143496854833960200230846209623398184188354151098699041295246362454930420787467730096254485236276333196814229970896829502078784951669496159623779252754315841968396776279020141282495542769450649669307768795096732671331786067720961034850529517868918491640313538115941869326440236887427795320568536896029865131554810850622390197825272924937736425606186475086477685048507721868354285217574842762950025634950971377996830570511693420258739938702984765768160335843247120927198512850532145804175832741132825332407537587115666125012034766801946792781911388368439797013942166598782924387558796644909288195097948218749854349762587646890404736243951245404863205857307050711159488364675212894793525754062059274307479207803386613813918041315140003290968297203937342543145171289916910568975028330304894799124894272193907838520650781017651204886656489890714679916979843215308730979587941513144459599266049985115312522806572979973404566743291035101206357219798706656547010624841913710080398693616117101478404501262087700998398765892328673417692924776662319180334298713167057893012597206647353751614925871963232886788898692167733778043327142792897902793506937237143151192247229919032045225083405808115755115712134180799965230584089524087049366933695221598026944298078660812043226875420656171724891842754151764878526368325233296115631144405964239481763743871528947699623975053872655156290003989593896979236051512003236138939625865240028153230467453082507482637511383628658174330334158169678923999399091865869760262534759407494751819634003312730089366883596574795536447722663369518155798635263115586643638149809650246338916272513725924689749879851862145792794480573010370413886539743830959043625708648735170646762414171306986411280315817148113004967458199246274650326118439297624709298506857737653061705170984671691895401027697893198853597928295498749)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3377211657200881565926217357868,308313424697795897379822126,80425758533430589018080236825316039217,295012731618618159744031282,51227354376243620182144584979597340273475052115607106624035459,2535607095586705459666366143109,20771713134086034446171294494169735,19473341764272217500552294321592968,278086736225526344729139849,1393966071762393449945506189550689575049866,2535609513881156660471224081038,2505862679702257599573681904277,51227354376243622813676095817149231920886456274687748745861949,631625224633337783838457141342288332069695,2416730996873926539914798472030,3723878398533872664346716019654,309520579431803472500267976,51227354376243624107119317331925374129958116088292716092726236,37635916076618324089824,169497097677846010301360746454853229555,20690563677748548000088843638938623]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 134164841336433081509793919606595606990856896334572531376960654176235848798471906711566422703950282878823189296019146199787595360422085129134070496197468440963209803578499641000135797743997217793350636067863589097666328909924647603469257939283917917984695591203876203042384032984598961466270511905783022379573067747260050173811437173631004311840415215531593155810977147711678443429564289536538496696614592417844613041107221438006512710634756524911984195056072759224370769968267913337898240495867917257165184555974541716562056967277186314982428195514690653531423596671752432960044110803749135498156674922435656144595069907503052639095220648766027418740228752715614107021444692076279664358226531409549999286069680647877845501838840314643402565620254243931443692332222484631559057357664267290186799038739691734033459866683063095467007581561077037709733995820480204278708007329016982743321161302449677959711370063379223014949908965995823290480569845677632669476479091372594133746328398328855690485457532184477645455268613665682067145945866270246018412467419305689628825238807637938663137667043564938382098458514525940963206252654783225509575645434661841762001491031244809190060659615281179996264505671265746428991121295349661075981180502966320924069502219195648356288069756932499305737532652914386360331651660354651051754754151545880768153019791266316855498348623827495389149303175013853896840814180436943509988459468094400801665391027882524147811556827428632516704195234737433143771063471631232153828195300037509575510949772193994968032536858147576812244044526798551843906587187285914850217405900078061361862752187749014577113560560577543216948247142630261847618614872910751636545095600294085479666279337805169339629226115687240105004971104578754667568674948661374566204290901357962455042301328389238684579308456392402665550623006961542851206925398143786664901226553585635221267456472750210243812580231111162851414213530620718930037784928774085525305620926707948815715952755193697708982408109207182456007685163866145977709045112745422799720930598528435371547878150940876950844911919717526567859604050975737650785857072570133267770714337840888632503035161167739458815887948237942765237418072715233209445700325249335688681655452337833182742449227080227559252350986981242582725585936989233517554170468542886345354010438096305566903363128658454297196533671793875163237215279119841758647764449975214895838397178469920865485830239785218195157934728916709946558985040560766893085029125161088779016529013451361114878775650069733061151580668222514372683692831646855617674054587218965304037578122182248299428252345942738581141691915047984947624757672382374052702193644467218065028601084762711706162814924631651270580098662515601480562372343565432842476290955302862554069460054314988633793249539576759745730814517621753400452175729646995317583239522031212)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [35434110084,6253339157256301291765696408642248613139845370370270305572,3260969004756770085,37635663806857926155559,37635807867068273138984,20771713134083672740419935598288173,1393966071762383533127007692584784856620337,2228553225847157128276899798322,295005647204103766479609139,25475914770253874358691797645729076,2228553225847193157073919122742,3260969004758605111,1897368296564417099015828293477636812477459209138092502094371929590757126712991081,152007589652457156501589629229416287683902421376372,3763492480381300654496773184885,1388501613280131897320932553352704697343356,16772022499487229543104469770582475816322145663,11374605215990840502853080362509074617657335172,1897368294466245769676115289157840707231467109540229962634738991575218083521240461,83086567334034467470276515978724122000,20771713135295107641551540827725204,1529994602086104729265390968916284338380187,1128513115656149547521669260328633063972963357056572836,275160580959274943604685319674408869286,340167535125416261189096384499789288602337699480336406791040992056532252859827,3437763481977398250888535854574949086950996236942010906548328859049400,51428270671600053449412834621222075913527726560518207196241350,169494825839859850747184156176257064396,28272990831202523395631034033167292648097435905771802308819669045987384784,927324323796371531267030933935281918114668961038625295213647248437161365730307240465868245727476835556863]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 123249797669131582655156541797355412910448197073489955738689787171739213825052848944320924074309137437469025776725335007176559609326129656854346642705400598987136808580613808869385517614442241751915666779614600431815996883615331794912155105201923223272636725213016760731158729997085711337694017847769702569136686617164922942346566100529036536766522159173349877847149055664864609046274291590898646929280183656609221155848637599428390932404202725266499786223164796558033753653568324180364141631044424017672720789062484941628704175493237910090585672313328637348393140820362698508120574711694363426125272466364872324497251505056240620846643477987436749344683403754937959313081724442307268988613401615632236355712579756972875130404407128926670838707593160811643719321855150615670753280099358798922588954097304064334929208425160784885156119728325953060016204400064785815429443407183995540222859518766389329486970568325406192204560195209383254115136313171953574848972305938019296767823613552399286132984788085515623635753336239635890910084854901091060764029249614815504857463695987050571849637855057804258140912817033029017831605898817801184649984537136888315968869031000999574088755490452340731775193564648112901269413450464876737879196246509919196203741603573158066586142504877024467296077646298086269437115168298629975641183030982562148168455854818265244522801653607748298344974819978070958291374698432422789687794478576239298090263395075910443383836681526582716886449124968353383246078046563421848317986248818873765922495169150287025056329750299661866523257853147980361753764325088103550850957077267343417086123285795948166417030504296649913181569718417785030544534398154682674270043599950974949663071642582061064378375956427697388460573088180328627601183334949398329175050351156543326369520459765350154645133040268294470616867226225879558040601304172812292802563606153840287616096617512550782756803311574268999640774326931026659589776165698842772858162506855223372015761278989798962438759435511303844037015034092066799358132730533023162508684083248946806875426349462038530780479781285689701688850291161642628896826947820932633777518836415667289055662126201975887833019665410952927226027708570563525363876499836382315830035648837408578896011460485774596542597919243202363680580233568516910902991527149561710510872309843725153905689580032377737062352011894267015141729839739577201433699979214558953712523860289819198380374216261915016983330713652445671047241731657232410972710373242150770144876283142936291132215774089010991082725861216600414173758466833075571697827023706076383917334996077217342907170085994261471897442583759616856904367945659763757779497168575150094737268421676585740434249908412345988871782189964680705978126105171106181035583430370488067937113791567092641290782476910257740193751821658710309623564248032217566379481158499033728444940)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451292826074526781696164640807490172007911218798183119558077422378587,6277865072216803399586527663723397938663052558657007722076,308313129117545159704911453,20771713103860527412232169717472865,20771713129248412454085742837112419,2525686645587860659281306328681,2525686645587860679074663112298,1393966071437825365387176421834016080830150,308311358410295443220340429,170161873994446093104884662605880499922,631625224633337783838457141342288332234485,28272990831202523518326462658247431376413629335897088200182099586413109032,35569538438201992585001,231612340983570885796290344893236253421582985361305226021365696446717361528656,3333000207026233171,2535609513290770745133011083125,295011697790203145453444984,20771713126829232270789476226211709,1388501613280013020013737127064650004602769,20771713134085296324112199046668191,28272990831202523395681922058677517370098649965811309296319139564004712373,4594197233455865787,20771713134087657903736380098125788,28272990831202523542846391312101653110147181770302035138081925541350744040,3437763483385798495696455122717364766687249513767564780620422261907441,309522645683371894986711027,15543241090886109557877118027100976540790768392260140470737407294695919671228767019007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 20496668694240856556315118990277409410593255365547795258856046099025720642274009054984989571009280921437967654879079543763114488938982667537201937795901520077370660652999977938845139303313475017028604987974328712258084845753899491736750325322917519233510579058246100563823817813219196686085200484549844371773201531528446760706760496178287533266251524460560283274833451729104271926458179518518428272778836531867687632954731275423793505821755912628630618672894610315054270555243846109371815431489262250351025873299934185764036975843987737121319166091735921260219626225916310030715666474297001370581496069296532204494234953074659711256581687504377907183851130674136610617163427256816704472332596183714039770370718575409383610295790015528735163155421531327362061924414500985065299810584696124171122484502685161345458431180997064692326339393511023157675335089880170183907766221704268349665413145932199953360121733134565288820925051001406611683619242538492158153082882251207947541634679054036310447043488311695765297332995977500574854190984755035524966347807999870439723772381454468135766478394487095458582573347960102382181769582604932662349682856690794638108387315052644950970604143771457009264443195815936160680174777998643801599572784406788810633484362938720009168164698412196865756868891981922594780961144757593649774656609546681005477909693452559027117214258098436034018103665321674963225412482175721426930732826731098908418243242264608375676903803371075576588842829729864444995467766848883591247747788427667241402380344873827054549407453533046579800538836882057371365538366178404311833261474187636110369757354916944898429083334240034464252849742541642663619020219154583560465902101774542374663723310712989545297429136877418884975650706476646484308805001102250959267646249481196263979948336436911399999372969120061444997740341375690977820245407368909093238395957097544436563397464269903905557672589120265333277452660493698746982207996913056944590219670903967260453997552421438527821564860494073417354805937860722153045789954354595090343339098472614422924479374120369961496569857602401818949304781690432153067701645639027654036911375522110736866148942640970782168429879086086628322247927266429759237234644860152977273492494024145939474146268526689869338585242445115942642178550529785081525145796885446837267669308723533242464209642343438498079887015085571070111168160990335487514544220676350174801833089144095712706546493390462625019719189702737960004483237127363082008990575163681662573947089612774325081309535630435912026665348582748833189383233455092439148096870046281999795405658172553752008693850115030319579276562794827198111059725919647998131088611991658857538506158803736156615663478393043213988953320554638801865845942135492615429917976000549065230687608416762143858047228736426263532121843014793348680349015627804059919201635124312920299826339845452010111295951340)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3451292826074526781696160894238736023599358070268646201557367105396765,11419370059213399892184681947863272733923811367,295011108016880720856883244,2476175089826243235139169099821,295010370147117771401076783,2535609512847940792173610344498,250569863037253999955964889059222495285,3773381483992360453135567298691,3451292826074526781696164462401528583762926086512436938371185374535972,1361274370817997264504687130654354963308897,309520136169443359844508007,28272990831202523567366319968275195905323182876797225643450257070222614989,8544987153392101644900606844700232962147162811870911318406742004335599825947613477622879189606898,19489287272790321451229085940626413863233989231631049020604334955407989011114576585215]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 250498390031362246547419902669145143148338507083354743102831107322817300092410402419373051842583967593909497935154890087298472528575512705518057151099764034163713133776744715955379069820488981535539902446313889629690907519585446869355373423060054403296624222264722149318902670382657848029007294115335022795463518935628683341741571986575165536760994255192394691063132325765155150548527453342575414348663707870322761626857381120691858510359664639849853452374455714932814489325276421200618997697774116984441054351310855681055141953884478305933735876339042132980766939443381148457998958653557924232206046893779929004922640330147269194614813895958816176393807027322839764388007870244386884076469949820506418943965981122253618372842057305308426143528947404321885209936058625008943511082130785941705092210764752337863930200900448024972850090589609237708539935698222617682331333597338921305697844434748183676460786303757836863584751669440863040335446588727168709028644865456499257759932742999905258088798996480180803142229224519453443566447746743154822912452898536308722237010744422295940808722067375269945696381828467753238675155802805139402550193822062278679022285886675538202798829957345186597857821378634209025999156623553772221258360694842180439656655202276469646770235682638015419683993573515052060414736961335530332253780451074514616257328023371549340120797619843348493705102490591096387513518186194805825102777381407719975801999794001299843428202657051020415885684993271141453378283144316129871256885250018165055187577209474632528254295571197659143396817401818080751718627084762813823755952124659451704189038023126794614553051487370136273094527554834787124647801809297037934167140273831621741042414220021322067273430490066004235644328991155927793459635953573841045163683032767530483900855448642670804854223820798281152704775124558473630753369535155132065391716808066705830116040928345124157409604212466969006533458448951783269476409066246688299924524719987827761779548996226690551853999268012056702351837932887231099840920903648155069801970557510756770892519350671981676384520716393988228687698705645310983203444639822783789558495462360836757317944156483028663644814793619543098270550857685447539846278660804456471603437237241935671248777307366871804842650567737919187687114045260057233415309722764564275563961608950183648431480439555449450516729355768904199400410922808700491509661016538989544554451755982209582838374624927486473723030706989605520926035688256960792515403214196404429552890400602296952350229256327783561789673749422456990254204414567876181914946435950245118635293428920786694215898098882699904543460262695849222007679464620068830901092887893312753687015938184217970665453494069032629597890262629282731518331279539555813338203518966173465466668630353752777891905718953026888144638)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [170161873717110042143486514976281895473,3405132584229151282,1125515574459775812213600940895481980455807494903308927,3333061792829809280,37635699906023689298683,3387244546008696476932430701308,22717160465124173262914251028996869,2254115479218380338013271559651699272360710,309521760077484973330572043,51428270671633305778411491648817873397453013443354367120253710,2254115479218429855614842974862695237329679,149556000185673378618320566381085598487,419648862717993006373350244587885590698883804107591247700452320080,32470161148238544118613,2525669720331399946787579732825,137391190420601647960328775714043250663666789131102,48213658958316213332851245658940562621524388745634809224209262,19797929666752393258261807511511923,295012141214655439283823528,295012141214585053358760873,295012731618552189046367154,2069078975518809018046887642090999889404852,218839925304473509805826998,218839925088272128576889785,696981374021653712680776631060791145669563,3437784876753069934907625338906171619424236178269118230942587438900206,152006206793912006289231765706030704293301541151732,206900552393192304171705722410760188687272850335633751313851347174854176343890940862145535]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9695502441951779939738665072127419314967575612595966068731162245206748708408830422370114900409858880693435863387990991595775876248962189986979659485414410371838003707363836611692234215967468376148803860861858847160215865639319126700652088460252994100018129274620219336752653965952964649347866575516476847825630526772724918256909168420690880292626192147202493881995506441392160159699096172115855436920060742192679964130619764629260726594262360393512820040411743443627981516441058098309615931539659295634698121254930450210283366097167747021630600134326422809125316834486976186243643284547528455460037051822892590740425351589423114568867017179495605465512203076273164187512859663455449494680277856857702102753173326279914715775886490557028510760461573444192658995307687700757987991097017487427715803845738571134299220245148042952187707673477478392058347500772604454998940721464225211234265156871255402721647602274971490492063916998353570737713543120689725374608673454862364087591416788828973377414586579966860189062927753124738302642294429175305193912665685092708209912396589290030972726478313048782068386769335707811836492351368732045490413370523942440640615349970060207830063765461162149283981826650829446140682996616522989202965413027533562570672265548552493180313807506977675594869567182497437809264940179814075536863907755635562421262909094641037114580662062068418836680587591169175343606256788943738889117624028648135423892770165588461017922755369837927994317539856224359116290412993009775299521682486735429042599229988077649454382028580290386858392634518547381560954704140351252969790350762219652896860458602078460264294596458239684542470813110745695576438170974170726613355907646553508978124555541800402501505928577572167232712653458633491996414256145767713486990150310085164403522149019321421676082558745374475790738379335945690330154773227345591120633679719447468691234378771850203937236554288281490771651998661271499020444307316260934930108344207585455547748250476451688270523025814041372655668298334210062565029381350789708042654560567064240546575709994313477713339358522911489825492187428344388781180182492549019638295386634856263933822652894192536939799813901274263510808700762772221639129019011894410482079678464932928654436645971596036746733880839620749427632657069272998342143785853221045261132296841569462963525209193978277141681861405511653569693682495261660983983995607171818985894405224751659457183243385355849969073735308571038426125128693436971590720256424419556334077956477247419339781633405413660451055021791295210167308941216927359917355437336476627124633005777198703192832461762977674051134312368140705134698726923887300399173549380811130317140214949296541287859660902804969821748776739098476491786231060408722595717435092241330024987019868292828252179169562653596369348925529974266659893600895420602457)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [308309292032646025866486786,21842746550680366228498,3621195402294600725,33797804233620110844953,18465763008412380742259518768224610347528070175,3837508939079099434,327668424516823,14273865442630990773737380889439085324472919266,261151591571659518334739683,419651474213021232288528483753193723036825644221574211273570526559,538787542869345,401551325645344564219583780312696139446244896632855468935974856048,419651474041354784542977178226744117820270178297054815091408905669,28162333698842014403811117239558069413581702452703214618914630339922372064,1137492215939044319927246967858733682173736159868233194,20690543876752105810274801710048748,5983461269384709080618575812977204473984052589611327268351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15490460255504088698209048762148915174610888856641155238117410075195143834533618012839082865679502849212913487463401939031889798599282616680484483142346387602623837255907354117358485013798044668403098268416171450014008578917840202677047452794404331240224427724852677543686047838772252385973076484648325082107651963359708126224280072616832862457373586084116480975901291459943604103612081560027656392220858255861158195014573558240670807517675805517619773500978909850631147849904202743500269109849729559329190566505186182640862754668884911919175509842856863018019501323972230497355213117111099053622416851003953214594717197278786155147696552931548856524978379452710037750987344948612597871390428496811610698325405657746094797947790089006827413216686977241277224884088090937492325491445247450205772636474100952351483691690500892252976604384539331104736595735561618022022190584895480011298521984179002278906770176074818622568688897001345223474086128595456515400661745321220103950564565789223549806946013076854788867411047337586353769473068864713749716496156485381896248540992386193867416480979099934322573134218791673388003361039736938479918622803720618317582809338889469457380695714906344431817216448479411485440538854907713822103936231068251527276173946246609373636183144992230937452336201112793713327904725114368739008025842619272925772973587041779624036497745361882770644908980005084184425501071893853407064345936937008008256570175623574006552279800777776325855155128988792518495603930382585217856876736938623305059219895191461715472907985601265531296236827412823048695062717270081492522808723409316874447265127373961667614083504200780743431659982207215930887587853590001188218961142974218416920224569986777488702789137375088996990874498076818663723464272990715155229013790735966825668569120932397315434524374705527881666259180727947622524584266160834616423324909631864902362750585241003117201995225681314710506984338486191696067627870540836333025060849119434296393779163122852947787765527130207639006345921354649827366942128753044760712906491097678619756222774307589210431187973565608544759835435607812767789846714465229638206180897760294158874929017013630468787168554124734618526630755405124724640947346557141274263311245703801584477697737829900145293486504611293927094359829638970513796019397493216932336848936020869866460275419029705142071254697618802272190488316743401777540886349528148072993725265167510073434446563606013047676280857348969928361854593219236544210800761295964682486930949486012201775908491263516079283657705708228818041399709031492287335141607021713741039292970259655289320941067120167984668135137403927214710045541266523214211081690033895391666928801191474362378253466994267691059278147943369342358958194005358840114313409484814813921701729625951467541043716808330192608964469608258)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3050424501049752422387882272509,299847991454552811915323134,2069037098021378679838680594278383458592577,85080734133488141592878647091749594947,51226986577313816472199272916883843188039793772090284076050309,297428516934256610372691846,34831632655246777526152,2254150704003746720273533663157827267340179,41524680625475127546084292058069802282036396215416946529147521357107013538,3723965442225992714942181812133,332092512806822,2525669720921750205012561242028,3437763482783196941613363850264941583033836207280093364369902052714461,340170184398370325052755298725595141315527468709136182991333945870895062558689,1125519593589278473523744745081330779924465042467858406,206901948656807672287759480170392547270007232140524819499973346070982961021415492948469759]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 439924597379151871333148989586200670391838838725737293776059517639471969397600431941031677604446087942614281489410237755795416090592572189082927482765127541406369223621835345025424679032415647331276210060209892214691007567811377801728872922696974720394001901035851867542634734261088036867652364541857644051644576083065021472139575273061694781822703319861711524450577360803889929247398691432636911923711872579819201597219560733937077179337337498371679515860693153863718660881635010121929271589124293491437016993510563496655211751393700177242422082869702051474034246075368886879442264251191399022422288329381105129322180054459799128096029743199812805879186608952192171160686712546275671035251360051136832953331438378413063200897125972176576437419291054825075471090080434177028434202664302756439156647482908289792539657538864507257267689958978656338852088001875254731130848448459436304178511064743626481190859378989873037141328898331136311801997152230649191914055132708505980868395865050464777962220125833764098813897328194655757126564058749420505695300437557686194249667171876743566249104364969517589190012449505410225650824067727129018266886396153857883575565850920535615954394645024208104997553492991174638693670218252552094921087044978816736621401551196060915769664826651534951190956142352111540476709346231924768520674979721585716908512925362527819851417968204975976508093817580957448706313273001739871182098039417340757221605127533406589294305362102307160041344601980847802065514291214712967521508502837594980086445643820284120917894392731793447475462056283821648458895823551756895914143873067396355215180644017237732483648744397785809137306583023642412498709520156856683936913368018287560929197282486642904097442993272199714126848330078637708713915144903652430273711698887126231828014762131038453953404834280038654139633510537742162811296412464427209707439803830294452916300583435655795642060697317454384216199879100816746887243052277707607685382131393379403470571474674546390250199699920822827620543441680124409524654566775094119891407583680523023168049980213526003873894233223629979166571831527261914405641364311481616157562138685665585065201454210206807821890315660389629133952151463107057128644556949763002025233184557945152512149911475561350051595642312280229385853729438829291335276782720463065622732773876183484352813541863575043364496572324601406288253679600823872406665192109538548735167429656146192961054607310171728883566411141084706875476858810662350984269039832142576594338464666585096453368485052720124579647430720581652809255248572307825040891910687120584040498606634095438707297756927755293170187035500533787000030781293117080836633715270993169631993691223643912810181240051303797828754147856456146707918917426873223195609885739757252261658289785079464368042)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37192869922289237239863,37192617700917553014841,10385792154261403776670171677894797,19797969280835569518417393873234069,419648862546281636452997959141700373476402058516251539337726273867,295011698258590702987815244,3723878398533872701730648795482,1889930461542349889505201771225124237765872972720754058435457557852414522463496569,25477232093217512236695173716584828,19797810808792585071708579990481287,230704401976339062336984559303173608317219526845017868976822860617516910520825,6277865078067850483641276262895129520871412982191335156223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 652217108928819850536977112048770630006732508645715931231341478559568045994410677096037353383434223427594619004392404688061469862508954138530190355884926049425718604513331080464555701975498258816774635523053014284708970086380015246165861927548764648920236495978602888505848636694907735869706264376986824422258886523213996350162577018309810372274436816993337290472446064535932090876764291438423570182683651747739799059160919857251838686573774551435558962716054082362776890117511501901307108304766903668019946013175494509074658118402290621030969910622728163038072758387078191396396940524073235344933656298658560599191993107345629787865799666327918482130215974989666466265618074849438040919696690467001568623151875481011852402785522011798753098212707885776184099526340705391712802857627649901824223131031920783276611906399196848642179105033721145545598853937906567822086289143042272570319373784126796962790863008616267373920445496177293272802578248467397111372460494733958374950891897035774100528025396726799020780430717488511597377225617927443172269812790050582898668147582826341489995716428826358437143429031454010166371444596048970246844228383122753022013354555413865742828290302107635986287526466373222584873681415627432149794512817673566666005858797159336863857283857668260062029964397985650424408750439746214473265769856156514333835595693052859804957917991879612879132598811303700176417265557507171673439515539675708125824097117100520518655798228892145432934707645435621208425402393382785929599461510322822434153735128172188284333009160796295277244089544560722380320795182980528918707759912913292651166958586826382028807181870739516273557634833108697320860772248734859339771796829744107309957105130829517328614606660965977773276126542379674389015224277163645006964891052111532411398999079019794089176269823454098994029522333311743162750097091014442210789328467723997495080392351727399971993078118345112107564280378971950780844089242978047418447598035339421537988150777236227369104653046265807446936279381069523898136593778330460826041638379625628182462782930085512964929590262084545078567138042900171103363566341600553312166281712341746457140321000706270256693246074317271420569568046451033567764289970207217496658421221676518045170160998564128881789163000623617185283602511198173190804353276814149530319728221227062237297123229236070716716067440903849859011185606886061314060340568369451545182006230218071372698455702141695481534997252369810262629039216676502369937627340410226597127843248892560325568386041259443406784254843152152217068562452706750463333427857469972335907182055867702541405458006480190073697615048888523752762634176135688345548961572368776295106262830300515750917202765176509153585994510686333957176735051163988741370575391493221047406255959282469370088431513)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33208084960996975356424,35569466310229545757224,3773352469772257303688146201221,696981371668339547112164735780973986851462,3437763481979654147183877068816827806044547535568896845870801613106156,3119749143249679667988829711341,169492229374514297495761654408765123571,236971303337042981392002036,30506893262560675186564740404751350,2476177490852416044204969438200,35434114041,464029343230970,464016995134459,36011575443127452576766,295009631916923894572395519]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8440449952817769315273760163128513086325478930533066969072453588045950471732586309498517080069264038565777937181179440608930417385584099259098737739932820913406079076821015285336523479780981766540332210895791435920811253228805863057348319646198966497334392762240157001555607692622166237378914881112086693309251584326408910161079658546909926676484381661984302578734400994590580110532131875489912249930986902459646826216176606939243600305029696104385046018800894869061241334373097484078954275753790879281455102381003871908593571461867531785718276042706555649268806338935004408463515886515982025696912962690911094508151422996012749123305138904222514599730557893354076482528488208026676888120012770438250849684354586949958036401993400385309838194689620752077351558954870452081044966783544637598788753179077544720785558374088065959308350063247722569493625927773627441873484330965450856043771898428283485134543410369740868268382849344923267813770013714850017820395848782405021306626117107580686653089686363961428921729547079919385734511218214705097835813675082623182774581079229915804104861735956743765422001798994374797975941858512186101172495506194935738916895025704304734431028652554639971397652588062050780750695124725833103895075961056278781370579679665862357980726207155241288377787001660027442925737381829874181651760470402688594411366167966952219919106026538909274062906217489925934299420096560783957634869650360233935679150676361580707986206497380694901970759859306435526305386713195890480062319973525212927928460545301381809865757419991486438446201348274898075025440562870391672837113103149047373865928110812237217060071705370013334527168895886449757019628750557985843001145282011375900559497570879186187478050660112735258411182539016198972299667298134236278741522548076568544508788196893684760525946008822205020865624661911203247889884692106581811505857439053272245299260176946940063268146069209195470999675976806473956351758038905569480360877200898379407793364546259321862088766910661296282683102852950483854869071057077681192913355382070825685226017438738159096322234724289000500018301667301815995809646109603054344317965514523804147959926783302324065190599079888889736085916397721001749366797795716516946559972138096789808985297232658391951007328772590500655362280170075742762435084745153258971626225707010540119804670469253413694984655143188331659413522060771484326428542912643023686063602845158010042226884531649039866426565941475344290897310724156115226052588723999859803929971698309386996092927945119432824073922672647988444039868492627482112308072174912829191880383083728990388798934458551447122740331095011620949216923247837862754957844922848308767591991056294530821020982069776678047443429298702348320057923711115860956028146309104485816508512023148605084824)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [295006827147071980487453696,3909313615108516867,3909335605877943302,3909313611885718537,295010368921859365391838220,3909388382436469775,3909388382434503698,3909388385120889877,481642735676438,3909335605878336537,4017487970317315099,4017421996933458974,2720464469087759393,543190959205411,3909313615106944037,3909335605876370472,3549128999011888170,3693384937729829931,30108635455094245338157,3909557724138581038,3549129003307248688,3693384928871459890,538792912628788,538787543919670,464029343165495,538793987550264,4197618765568027707,2416732202847744535641564785726,4197618765567110209,3332927621004274754,3333035391398325316,3909388381899205701,3909388382436076615,3909388378676407369,32469800785501563268170,295010370038993982719667275,295010370147111172987038796,261158675986180504375536717,309521317409705596817255502,538793986894928,3549056431244454995,4269685152475917398,538792913153112,4269863279803903066,4269929250501569628,4269685155698977887,4197601170159840354,19797929617176841428231210399312997,4197618762345884776,253900693057180352771140713,3404994012746493036,551988125052014,309521021829358071515524207,2792522055609691250,3404862071351159925,3404994012746755191,26861179837974454250618,26861179837989486832765,393665700834430,3296967015183101056,2720464469087956098,2720363298985618565,280499716879306876570184841,297428516934245598341311626,3188794843964255372,4629973125887437967,3404994014357367954,4629964329794415765,4629973128034921623,2900529283439537306,2900529283439996061,4630107279459363998,2900458905568554144,3332927624225500322,3332804475701963939,3188689285478362277,2436561009454662877050690350247,3333066162691517609,3333066177724296363,3333066162690600109,3332927624226417840,3441027209422122161,4629977526081432756,20284846014734398791044142944169143,3404994014357564602,3404862071351422141,2900458905568816319,2900529274312993986,4017487970315480261,4017551756753841350,2720464454055374025,3296967015181266123,3441027207811509452,3440890868369665231,4629977527156747474,4629977527157009620,4629977526083005655,4629977527155174618,4629977527156223197,4629977523933949151,4629977523934997729,4017487967631125731,543192569818340,543192570932453,551988661923047,543220756851944,3441027209423039723,222465965343991384744144108,261155133346521670568652013,261155133526670053709982958,295005647204031185825705199,295005647204097173703240944,27747218096864454388977,295005056800169633320152306,37783111678449780796659,309521317409705588227321076,229723652944902799149247733,309517479982482315373718774,309521907705524752689802487,309521907705524744099867896,309517775202462693835418873,309517775202445088764472570,309517775130387494726544635,37783219778036588031228,309521317301597208548683005,309521907741557939702279422,20771663611648759644268030440975616,309521907741557948292214017,309513052187373504032681218,309513052259448690256653571,309513052259448694551620868,309513052259431098070609157,309512757039468324679855366,4269898481625083143,4630186451814722824,3404994011135880458,3405128185109556491,3405128180814589196,3441165773926575373,3404848875601014031,3441165776610733328,212794558642941571084332305,251482546378114711788465426,268409573888082164520529171,268409573888073368427506964,262354761052225871796808985,34831632582670418062618,19797929663126354065530604550761756,267204780931648221076172063,552017923550496,552013628583201,552013628648738,552017923616035,285334240503034159461444900,4269929250501963045,4269929247278509351,4269929250499734825,4269929247280344363,516831403191596,4305958048057797934,4233759698275675439,4269658764196850994,4630221644776746291,4269863279804296501,4269685155697143095,4269845698623712568,4269924872050847033,4269863276582677819,4269863279802068285,4269863276580842815,4269924866682531136,4630226047117831489,4269788517574782274,4305962459794517315,2540322671741644101,3693261792425291078,3188794843963338056,2468265085219908938,3765255598414245197,3765220414042156367,2900529274312731986,3765255604856696149,24794892297952102755671,24794892297939217591641,24794892297952102493531,24795396701105000197469,223678138114639618760289632,214005550966207424289484131,223678138114762767283826022,223678138114762767284743529,280502669871779273676959082,309520136601859309996354923,251482546053851139497536876,251482546378114710714723693,20284846138062690803795623184706926,280502669871783671723470191,20810305314711457541491,30107626648762680126837,30107626648766975487351,223678138114762764062600570,26861179736819384495485,280502669871783687829597566,280502669691635288582139263,280501489100014571170835840,268413411711666180753927553,297427631382417280946875778,297428516934219210062245251,297428516826132819005353348,3981663682461052294,3981663689977638280,3981663689977245066,3945494157615639948,481642735611277,3945494157616557455,3945494137751416209,4017692487531310483,4017692479480081813,4017692487533473175,4017692479478246809,4017692487533145499,4017692476793892253,2535564777426914143719394913694,268409573888082166668012959,302259497161586142177209760,285334240503047360043429281,285332469507516692287597986,281713661005989285024017829,4143764709392559526,4143764709393018279,288967807336567047101918633,214005550966207418919857580,33945342142012089970094,230931693140413786476228017,3711348761387052466,4215751927169658291,3711403721937431989,269622632606972250363506104,269622632606972247679151547,309520136673969689182350780,309520136673916904034282941,302267762383909433500446142,2900659047018474943,3152834207538490817,3729294959841914306,3693261768534535620,2416686261009979831313793166790,2416695927988831702742238637511,1916593254474117787731016725012141701082569,32173914026069122264524,267204780931709796948553167,228505427822304281140047316,228496573277049315358846425,194651372802356177241943518,228505427822291087000514019,228505427714204695943622120,32173914188804359368172,22286062947366245019120,2416732202846951884514156228082,262354761052225875018034679,262351219097215336421567996,538793986371069,4630248007017180671]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 311342528120811182715994872378606572319344852476925892148265623971155864437728445446126723848936300439305637598212020608770194936364362572703625639476207382329844124483961019845360381393561458838408616268947236633337106298689018281577155023441542986590196775918716329429009923979868677370856676559743792135621842907316152921681362030077359822199248640815563322126403092170911720910537042953830902628703346937686330814340898478061785677841580264316212965280665631738579041038035454828395581297008385918113802982492828628913665800291486809805457062393446464535983094309532155052075406391383751715829854953660717789786401855328671742027809023443021169126581551922662574964453989881214216986850609242111550503641834748312416942399615276903082973168181359010789857666745737880314401679747338022859777039488051212679442639371109063959072338513392937903350219148112321463319289751014014670055992185671251197749612852200237184577954242249405142300670366704342273704277252555012276769240625843444283294954267687058950199776368704822254461464703036379866763500071766877216188060336307970493189552296065553316129241341803446863052901101429431685305160801777010588993167328675086147417837323283299997323667304594015191451252364127853888641855024851109219111454653890463601817013526833272215741710630650626264256526757001827501662139086944094404300708862464110262427435294507980032586759177723031549713409363232370351765566960463845891561667321878742790679084506927592511836790153363686672608439421531098792054730625482220306078079064933042980812427824248321303550034879421816087750431713815575430884026832815496004980336169699801057728698972380570081085011091019771690867773081115693486954126135206298304562854656128344893303587027732811999561025013717365084731846233927353895219933964617408563379870386371536575805897793743015593797069465339857452972826504496693160424352006616919448630617742839967873624835189625232962395635730217073717605446364487693324878935926435465195214409370348498101083193165272938419345243709696138547208926408206066934462800294129133376474426758229975510186300765042126487265238813251346938896331490763645165919160439984404640692866561996775812038289595521867994162384937127567933433860458212515614215586750006718161203413694239583660827781215526222200081000254204621956625697789620776516176077024391448864368097469825771624248572451373240009409328775232317572597885122577186341812951265876649130310546575061411008873198162121918748800753747284824938782711025506273218245200246013662479698981581246766537522611013431775889452972403140992570372075096391219876240998567290027768643386931899327111024051523192364733787536858327403110304403753489553302098920387975700865057530784893199741882528498245275123989795745872360323573149835270038108587755129723486049942322976423401361470067127273378096949458822491828234824384168207294661045010040567406110939288191847476695547639679214171839144355328146965051340724519422691005366451185055074591684300494369013154321961120498769384736480943997889409647391022590817835362295919021676286223895374452716534671667413670208019610794472294934730580071491750645848167076279543075221561614812624465182009267286085282801837893661955598591248685571384729903540378462613833014412238405236837805918198040501325319657414409181397226373753829505556899740521648139054054019462899016455187268557169003863149706088514768372185913232742716117922099370926368261664793484255206412187621650922407539909445271119476268816513967075470515751629831814267199688553033301445838776987228575531763965889087805832715576092471471542099213120605659845168378229472783352665788649684430214764713532790608604939395458134527931213073321982129280158129829769522602985188180182820145947393995399481957852642585744231284146570328508996668406723088027024200766594569950721512049661)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4629973128036494848,4630239236962790913,3981454775251774980,538793985322501,262354761052221473750298122,262354760872077488655478287,538792911580689,538783247904274,4414040056906133011,327677015371285,327677014453783,393665163963928,340888605830681,3981659298641620506,464033908141595,3981632903651667485,267204779508510738827095585,3981646117386989090,3981659301863239203,4630186457182514724,4630186459329998373,3981632903652060711,4017696910007610920,4017696894975225385,3981632896135474731,3981659311526522412,4630186444297612845,3909584125302156846,3981659315284618799,3909309213839207986,30506893262559937262784987995090484,3909584115639266869,3909335605341072952,3909388385120824891,3909388385120431678,3909388381897633345,233961733657485314798940380381366464067,3981659314748141124,4629946733313404487,4629973121592471113,4629977519638982220,4629964329795464783,4629964325499448914,4629973125888486997,4629973128035970646,3909335605339500120,3909335602118274650,3909388385118858845,4630177648204590686,4630177661089492575,3765255604858531426,3765464512067808868,3765460114021297766,4017688098882203239,3765460118317051497,3765460114019462763,4197726519855427181,4197862859297271407,4269924863460912752,4197862857149394546,4197862859296878196,4197726517707550326,4197726519855033976,4197854075283451513,4197832090420260474,4197792495115185787,4197862857148477053,4630212839019916926,4197788097068674687,4197788104585784960,4197814501453868673,4450068853925097090,543207871753859,543207871950468,543220755541637,543220756655750,310712384565024142766681739,194651372189866627919556240,194651372802360576362458773,194651372802360576362196634,310712679785004512639495839,310712679712929322119507620,310712679785004508343479977,310712679784986916157435566,3909531332636323503,4630177654647828144,3909531339078774449,249909873458461736281574923807824293555,3333017807532863156,3441165780369026741,3333035391397408439,3333066177723903673,3333035376365022907,3333035391398719165,3333035376365940415,3405128181887938240,4630116081994837697,3909531336394419906,4630107283754331843,285334240503047353600978628,3333017803774766789,2900529283439800006,3333052994590617287,2900529272702119626,2900384137167253197,2900458903957941968,3441156977833553617,3296967015181070035,3296967002833039061,2468265085220171478,2468130931916418777,3333066177722986203,3693384924576100061,393660597939934,3224940212033040095,3333057393710477024,402469307428577,402469307625186,309520136673969680592416483,287759176700890805498818276,309519841453954130643529445,4089701713528893158,508035310169831,37783183744840985620200,2972668238117613289,3080825021809438442,3044796222642990827,3044796200899718892,2972668251002777326,3044796222643252975,3044796213784882929,2972595670350180083,4215751927169199860,288967807336567059718385397,3333066159469375223,3333035373143797496,252695900208876776013213435,252695900208876782455664382,252695900208841591641124609,3044734633616617219,3188920201175379717,3044734620731453191,3188920201174724361,3188920188289822475,3765464516362776333,3765464516363562767,3765464512065974033,4305900887143362322,3765464516360941332,4630226039601639189,4305953672291430166,4017688111767105303,4305962468384452376,4017666091199180570,4017666091201015580,4017630921591041821,4017666099254079263,4017666099254406945,4017666088514826019,4017666099252244261,4522139652303302438,4450082058265374503,4630226043360194344,3585298547746287401,3188933395314913067,3441156982128521004,3188933395313340206,3188933382428438320,3188924613448314673,3188933382429355827,3441165778221543220,3441152570391801654,3441152570390687544,3441152553747689274,3441152552137076540,3729418120178446142,4161763684406013760,35274102256442300444481,3441134978205757251,3441134978204643141,3441134961561644871,4305931677227495240,3441134961562562378,3441134959951032140,4305949251964776270,4305958076243521359,4305958061211135824,4305826106662465361,4305896488559980370,4305896475406643028,4305949273708048213,2436561007091750084027724607321,33945288105411482234715,278081128469113808173674334,297427630913880183925649248,288960574339203587943444324,309521021829217316309970791,309521021829217317921042282,2139411874859382312565744086892,2535586537648440792181857595247,227302258882196275537260402,261155132968157723046752115,279293744088092273029689205,34388009956585591943031,19797097653767791632988659221409657,227304324917506126621847420,1881862307326966142293371596677,253896560878381844193554312,295012731402221048802193291,261153657138559822728277903,309521022027578026697699217,297429992673582371053252500,19960169120815644304629995424493464,20770930606057578788956996522094492,222468621639056406016044959,2139341748600753815682359766947,261155132806010540784627623,2139339328978659500904604512171,280502668286327467560153007,166828499292906827820227497280958902192,24352170440183073255346,170160981231656687144048347234068344757,2060181287704068120257170517943,261158971134057100184596408,1733309505859761724858858745787,2139414284445511014554293710783,2139414284445529079530338070464,2416724939404651450613618487234,227305210361248067991777221,261149820359863701973774281,261156904197888751336828876,14929438187508089520926071361908687,33945288105393228623825,2535596211121753634608466636756,1393962747637560196879402538445858148462551,538787543920600,538787543920601,538787543920602,295009779653006064391696348,5296681772118033288355245485938265533832096186882154967007,2188940354106518711008780496867,5811884623607531023436076340560938164560285091821766717413,739390125839586749649169781582099896570847583512997864,924978551634784339343665998782283978371228690356514815]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2918967449082163178008820154453616375713246361376805575675802678246341692016998530433689602277222665226379878260942929473696826607863408147783054042276989936604530756246110950551976527855177360301070618395992878319816907088934607525228926658850766341608712494595493089172425902798692018559230540476744274016407421760276763204000201189573857165701650088619664166979399474649708469243808826423441848909208380573371964186932399155453688132577873887195774206061022671642063307828470288814725029679690555110010967630320441716555039505556887428555909120603115776015729482681751567696278784135127062110779433259880670744464054426940769680354150386125506769665133427552301283538039154218782920533330335786026902195741111351377299412446428699068248163972886051822895527769027820755970532598862519712489024494822656826470231413779388583513811872360076042808955192168531615110275385019146142223224775506355482124607785791560998635663868916587434717594409565572699464272487031290364193198369664489698593723793913777400884595819307074607874315888841384656690818217077364847988116379423672785845705779963189033136773562271775460441998626221827162820450494390046686769471703959468965321263692851669627615366602154879053656518430332957852492985967669132317653107079950282186133163598759095616542200001519669231669163163434304661215075362628265448079231294896815473265669604313468374285383078582817925266075266235212070311689767637520368183524423569571374578382709214875322227914783512647245979904810909126768012189078017397892234117247955337344582302352757029721377616588332108100859678644007118350721413148091744043080552305030793405391536338343360072885773034660437095770266498367153447774653096321854890363939699208663610862865767277048204272569866602470139830284997760841167901688007518883166430098011205337814441096469693096500355510818593940402618205108501878713011092849753390528023582734666744375098926149012915493019013651136042163526981112284855024405370196482234058658187558093772438676700316347518551823698206453468405931692068426229796485187677743907926743520143525653164565998160364288845793200407616814572770234127725701969732352724563402541223548029705430892966567318371270025472382670167106514102270406981494536598834315559667714773596709507575233736770677417469383159946033270547509260924468713985815710492161398168807836643395430618914414037985793306473194220442020417417651843304403577046084706047197118434844601132367891546538150103494818281093975866312002369673909909273336617597724164974731438687561722728515606617651763564449819052807809967043188872922568156074488972515490844257987747341509097136407197701407331847664563507579566178548097590777702766749445988770151638890306695119865726443134658837652351862936578696075796809480664424077280513715515332276739936588861656112775101205992392186428646578984222401088102500616685944398040576396793210831982945042778961122034478929836866372544358533330994309102112105028994645465236314810666019192502446976419887993270897313032794286262343192120636176125201370868202973895149767045249736224797314240923700290230536584933562653888588485957975425659207827142192369570262825891449553228235951819623600861327908650302902088316129167327245483692880114124869377030799701925963310238446406126096986221752444922633991386506244465689518832620985264122609832896779604596755337847147237091187085291440136280865477721207380373012282117906431916320337462158523907614749302991764997234335952820047959308642159859516362088461018590646818261932075734907038239583743328204070344968922490603923740180214736397328697819615431070405898818205795814285888775855475888666207977004714554193775103405701260994920386851371184064898224600008673693921727792426806729069161892313645201153452675069)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277724370165843471061116714369653680199899152738939449347,2139310312545325496947902656518,4683683556138034523246314520422680861220789252053212213255,32470161141624292913161,295010370038774063212277772,170159033932141251440337205470414123023,162183503628755323419111549355014139925,287757109908769475543445528,20771623968550035493797628031807514,2535598631334360073257549312028,2535603468218824695829374119965,209004190153984344289838103303346919028122115695733611317313515554,261146573588835516111663143,295010368723722972020092970,32468071220708540952622,170161468177813165923924059079623651378,288967954964510066754924595,1393954106114065040293544507804626042171447,2367204931050850553443844567096,35273904049691459268665,7181498804399222298555642986110829446556463163,25476598186909184560250470242529341,210371393944979154694844482,295010370146974803480031300,2535588950776776772254004555849,3723985993964836054261940629579,1125555037457071106449221045336307712733004350326714452,2139382852079269301783479726168,309517774391616823043764315,2079954477524385385892320915550,3451284598551642012118139283567949395881034271695075270372278520918112,20771663609228546569633141534503010,2535603468218752640433017270371,34536322565486465265765,34536232504485276037223,297429992673586770173767786,4269685155698978924,3195117361474510756485906931298366067148850171885265594678691181768813,34977260769088261107823,4522067079435595888,34684058707055683252340,1040019231064632088874565193104087734431861,2535552680641041085551484874873,2179035627816958242905461043325,2535552680641041085551486447745,227316080436573298571631918611824423043,19960030464274294592935722260115593,1524572014448781904819577396587117108932747,1916577303738237712725997696316850756923532,23761694406671751458958,4449939106989617295,265990098719082874792456340,20771623995146403237001125813039255,20771663582629964478425108410544281,309521021757291681923477658,2535603467923100116571523133597,2535603467923172352289665986719,2198842661361722366229431201955,20771604179638571621174652308566182,163513948826649093879038051512513999017,9946829340583293572720397065254828850918600875,295012729672812405223927986,284125609867331494414266549,309521907543375366842167478,309517479982480116350464183,1125515574058329688326262593106151469799995562346164409,35273453658931121893563,2535588959633141468272687067328,309516888839801699788665027,51427314098051037662379399178588051146936343841660478291325126,137390788636904365143259298210001503348900149080264,43390956527603070404484009397745306891456916526751932110975179,2972668251002777804,14273816436651943170311017570728058302155960525,20365975776477002337445484609941712,281707020430324315832627411,2069015164136825738992925865825298149945556,34683860315545277477079,32617572777710674948314,19797969277208054009418049148825821,355454296107857826119084739064510219379292025506896487414430576864,25476598186909184560250469437223138,19797810808779008123937548155891939,32322586938345965367526,33945288105411483807976,126951497169917125697488933090054779114,355454296107857826119932167382054383058670382801257125151657832762,332092513104187,340888605995324,26395419227611528464618246298361437031023729030384450021654983992517734806,287123064924724094276169424281807761817,297428516934113639766045082,1726891579626154928147870841427369897175901386246226430349035800191527495175385570,233958488471912458624851263858265829861,20771544757314549063708646326677990,19148902437564278814242887327298029,10385831768338971542009828029903345,206902009461564954426785238055148971650527794622652708368475031281997412962141709812740607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 937541966225053620756567822017038985625557009742436938903425781481999945767703666552112326066227093533675933438950230835585112010774565909913121520622035862285947348734658700140199484224939876837418358764329387121916533583221889258756187831812062559541469509843930392286948400679913070049959632863618848252116784531461416009807690875287166785491745412207550861547258726401312583281899947960741657591675970982975772230493280517032517672087581898766715769072300935075426646473311505694840309605265974786471201892736912715173711023508929277295946037656731734159102110564234653277708217650544559144767414660416634426902438495644370580787570311150426590619439994376039511324747399034927377787378259225128771887099681876740679954678314649017016746352699763428547038972280768031930579008807846608176786897656572443186471486397362725911080202615881789899242808709382666432197709498407992515036543914443693981911744120996380370063941385970331067010668970352769105670587313323216035778475575403081826513694239180270513490673684034851875312321703444581650569577998582063190822576633468147990964745010017153466697716233715132958270016013879160021662680659067683237312139217367759522214725993896242235514201053543269957575370082258906428543424501135655234087762290125633988316878249129573569021878047493548091308598035663850697262158786714278513416858165348163896649986014589179075918190606209170741286248795779982109325941616735750148194559632818423895294091035638734166482529761790054679460051018103509128908684662769573488348691332138258458128781410749230082016247434704230955196560318726423402999886822688722352334890832817445209255563705241583774531556658087339325644248147147561303802915340658521445851153680370004290125640165859196898642337497913612294712732513945921090143925042032906310331144195513801470065905584992961204188899556526817287139000083262627275218886977111232875454388967612060080859358260177209756202456103143581843232787366771286861630612276167088035583802741308537493615932168948246613502902468770910776755369351878685188687553451424169092516483058690976456008513284873491117757824287010989327350236888141722779772884342457211221854992441097055596692841467900819617211185323730082922033017196640312742712484933305032202650404072296008077538910177559884893375241761441270239402099533108265845539860676294657038348778758054302515931300708498968808938944268459722159266746392564011355529821421115406053505783796186001548670528311502349711540499738450919704692331229598054964550819892259533168303434677287659976286969653503334116007690782033751292912250047789350407030894612764225487776639186068197886277567057813231002611522071022883568730639989333507245129547490953261635873153959901656520993709654766362130650844938336849752583882228695316314080877478700551938672465911391666768330632575423658077540519582529426931200483468952723680916766801369556249306648128500773480068374193869919545304234839983889581552911965150097219245103422394387492658301082937053015428562102928033010889649291134292708125591988698901013388946591241267200893587025975761472112040760062379782102472841680576314101478355115721)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2535598631332954807236491752015,28558900509164714169729300489089616,170160332115287353573304142090535875329,295012731510465780807545602,3723878399419406515654096597782,2297877871589615669211180839768,28558900509164714133691718383448924,13418076396514625422042429150864960227028398238186254052080550874690209000171969590145,3367337155829680722555200910211,2535530923371389792445954536324,92082713477,393320387109921731880190751721792664611783481694052879840911438734,5575845147446642798244845095272027204404786065,2060145021258005555851467174802,36454964027177931060116,261158232363391692902642581,30254461931863394759575,3783433712218764044866278077336,1916587937562055419904715625452750540649370,28558900489821163078004112812979099,4090301387899555467252321825693,28558900489821163078004112812979102,227302996751809671010333600,3723878398829110705291095978913,3783299521305050677263134077859,309521022117588448206271396,295012730825764712262677413,20771663611646397596335467165922214,215211524946524076824802216,2535528504486444589916928029609,1465880603761299216141966259115,2265004514635143648297930482963120938234800,696981374183962498649080618253984299856825,11419184925000570179506708031067646754269443006,122302606976210525231227183333777126337,215211524946524076824605635,3763492480381300654490599142340,227304324917462142935249862,309521022045592425207641031,20771663611646398244932978344473544,223676071773181737152852937,3496068412215102958068530688971,85080896402660028639841881043818787790,113022579663,297427631382437072156177361,30505962323187913631267886192145362,1214212565989171578701367990889923564483540,85080409446566175342656931329540633557,143571390723706983691033610798794290136,2476175091301586310109243388889,166173459780890634394043350048433976284,3733781915305984538622388876254,309521907561303985727091679,278081128271184132114953184,2535528505667036210634339333089,20365975771641299059039754670257124,2535598632218290407782499496934,295012731672674532231132136,696982703249649489134168797501668012831722,250273620558495683493508076,18986494603093320319665847245747181,309521906696472113339315182,19482031767178800018420,297428516934219192882279413,280499716663134092308689911,16771336503528364846031643914795314604437943291,2139414284444898456829077337087]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 373755745513863890907432879993341243180856530252108668699948917707549080685936985190134939812915846565369233855399342626494451405166019964630518919615461113845137661371899353375860910037377525900418221795422313274632854038250997413290227284273330967440554180483044916095060091535375254137524061408039854672648154153968040602411728270021725068362099473443827869395664055560737811442648034022991151164419034510979235468305241564571333161432914361681028936727921728609530739124975366029892429814002330092201229445582033889216634080443000389951682633251307923669585294645960230120816623573504592146049168587740152839173068318436407774586718127726107393551864424916948117100036525749078207210690058514153121524893695205495492122777076780645435021571153077684636752553943885688607782850087000657385633212062230668234789757369937838520783463718505049879479596130584981466120161288716553222775487680103168117989946380441888891734148398237704201875572258348061519450237575030368781856743973473567108136912848231212109312230718238734043922518906756007873030678024342547732291482510431975075603836281866297153272043886610263810009702335707555508440216358883477182080785049166380213566187487327457876919508729091687489272409404301787576031316293562476190307468390107714314138678003715727223485923621126081087579205268970852226840339082454602724291322028959320993622287084047615369039726520490179862117841550405038412143699994697997978174276554166439727230465005583447436500937904559370220464617195109768444775893958535523132208238711527445412305623556574541905406664160000616253007098032156501251905048008032055955084851854635008439964831742908443472632810399212803979674406806262217184319196246730487197751917102078129821168542876773622116781559346137707845077342472740819776954970378716436296522812155201883192139613258621115215933708346640881032372079182588103376919937946143392444706768118390165652210356769505986607683856936702234940934668763502664103482340697036681430620031462731528314510261148945135668392605492244152028639623796454205896988863747757931166677174157187966305080437218096955761708988252859494787024597215337004080410208161832960885994232174043575384609473168939272106714028478040350521856169438955624925381580434568464240869183243740327293823493668052684286593573524258107884043333862195733339723607830375876966912039345004272065991779406848948789599249759168270888694235445547953520269810433321437750471277125168588227852684933111693589637644135098093790834308348336729906157774159787112933615057149115044142949676803404059893830082403342591782160885531792782618929484202070393479323245563235953731089731080291344094173395402455944789099691136979303225144059414553757166574024079373855636976842090664984412408089423724713885065989851427580609072796694743364665958017894049449228287583176497378750579100493667223239124732955226639336766464144900016197180302443686038318832432142822369626242195892036090308651259104452353324652472828083887615575591642181298636454148852534153417298387229619847054790878737698659301954871133819527668834172)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1698674120666448593571273573685488992738458877522976461781169626035200,28558900489821163023960917284533249,295009779274655323624322050,309516889110017677432468483,261155132914114527249052676,297427630913871382464181254,222460947289065810165511176,696982703574168036743981425088598631232522,25914941313973134005897879256364276847662921997116968056271886,3783299521305122719465619829775,28558900489821163060016102583022609,27155877354625513436181,696981373615767788967370575634322064126999,233955243335930953367348563517127799835,33913100087572523981766689873867805,85080733846266708632088552369308709926,1862084287411306759111644623912,282921554708838226303333417,3387273556539072474077889082412,27748544975168081707646068865152046,27747218061667197400111,2367161405736433252528250467377,30506011840789780536712614140752947,309521317247553995839910965,658863765047480833564429114803056401855543,309521907597321788165469241,1677034467512700373543152785162905922909243,2436547709794907636436384298044,27586226269962689858565979925820480,29075095441968912053313,1393950782881340836688520320968166743651400,10393154581407842645443801973325412270209774670,309521317193286483294434403,8251972704830270848738650541472343243308708978,84775302320069925134263799067751684794426485159030,421298182894696420725117881077016644087273210566384367447990219896,421299389471537190295636000879454720372947696299735604254692750457,83086567383558113670699728135531574396,137754915095614286433880568508604052414407876588677,309521906696472116562375814,20771663597138697861373962836718730,34536322565486463104140,20771663597139435731136911218783373,3763492480676610742041685406864,20771663611641675229852597520708753,11419310161540560920952526444180803385414956179,2535598632220308038011507192980,3387157494051966757516339885205,1181544793663738137769156596524914416596124,30830520495764186554722439661008030,268409573888082134455530655,36454765969963087639713,170160332115212391907878313500628923563,2179035620733156281831045215405,309519841453954113461597358,29074789135630457386159,30507051718885703751330304679916723,2178967913803419855137935209652,288968249103578110230049973,309521317301526822622409910,170161224363048968507995225404590798008,284130922385447976535471291,34388009956583444460733,10142403245063541571758180453594304,28558900518836120690575755425920195,20771544740387521481586836091712709,265995560072326957819901126,28558900489821162807697973338223815,2139382849275256179978232542410,261155132914114519732597963,2139382847946568092348486038734,17526081796417994928203347501462737,2535596210234580506016970192082,2416724948111604731999782221012,5709671412660775642841675329738924394325783765,20771604173594680392864454817101017,1257898213499503969488221254875,2535569614457565370476894106844,455783925712684010339972317,20771524916418241695876078283928800,156864157677276160919544403385244988644,3733781919733707576651456394469,1393934830117289168279579051821067371820265,303471227354577568151385322,34830984026923499435244,460614315662265965831894255,2535598632220019807639113577712,19960030355466986186761991059453172,1871978128940227150820040258816,2535598623364970281461831841025,30830520495764186554687263879345410,3783299521305050683860203844867,10660888785588778901054776067967741510870906121,3163444984981236494051680229825548519350951846102744708394,170159196122078928687156436324649284911,2367161403964789185943174788400,9679225842054182594416908786597973084644717876,1393960087964485400333164543738041089013047,1393922865928957491712750986820302322742592,11419321019335469127831442936624400569308460356,2782961748585600693330107577670,4103816282623949280801146951076617601673475401,170159196300359219305725800727160960333,3451230286053315031204413055474699049332314790229761836107727785964914,3451240164504418286475506887108549210007685504384418944251939338335626,93546765754191942646071549159253527438182148224407,2416681425307079708164027463064,37782931523471180510638,28272478503348756735638522909646444628790107440375617725731924586608866760,4697631722600275678359251877327540054969078402937165480515305879547939366755573104083433097437766467459626495]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9187016732828313547593381027349706535971143097643574088540994754697674322972706406777228045925161835491721425217183414785624032315045859258702851509105093227030051244226215280653137220702071302392254734946150185133355745551889469802876217698964465795780781802875880626511696212137675539918804319953537947814722437833560572829833789734304659096559489265258356957479146096245243910290882865197484259352126880750062323953034367330669874095581821616473198986641824309531780029067787692036500955010958371709563742963089707257299863945079538915127437071042155070383382437665753520279709231282443219676071930192257001764312764648048258367928460292423688631872103620322531738536556645352820634376076564079041159424225127025609109802100539432182594279530557641795154514483791629400284376634226926688173091793127602617495731276021443006976743237074535799607518994901175725085584686597192025925953813067848354082592199025145039614032154403026943795866269269557757490086538099626861464120480622083966134299477212332797529437584022873183739746110156464854132706967820439568550492583575455123856158826036828992641552783125212125453368929483591071248749188554141082643729759022070049326587179366727718787269425560891226061445130318077336265047760286539052902879730772225487384638893117615871860470450805377940058937897044341708922378160441808859781273683760820734151578602078351955336650239955069772915405930417420413831873334692762229827166601547856667659184912919051928958485474549040695135160571877317192046484684424473765707463649046722204626200989283482871123487011879544907877373385980524693927807536509842457719465614883551103805150806147469363561017373921609941201213841312426441901021760049921954208803494549502661846302281013458121459218737236910638831658399648161886633807484399248312582304720400914526538242276316151642625375021182624712394813862249563720903554536204770079104762734313230745743902436242679599076451066118165225412714088613892543388031661787668119639679468923777782971090576184826602246558669919524718616636095942730923777512816459462351591060235482260047878001516627524218481242788740739456511382878997489122099232007099308733356795252297487562118888716945723103987165921228463208995783512743564693120288229405960130975758256729030767900127603260561020358649967828296668807020885554560621688774316337339267320595240267885328074081849691204762466848562971211579165034738970813563765433664282401390443030787298727679239213025426083585071829202038096971329275807502141051247802754415915782827311627035206823036618090432926206639057317854526358514343467487201384537057850723158830273758651146748826091221664641167003193657743512993533654497668470793498236554595772975146762983859070694232961215095634587257831948615182703833947557074979812481310566274032663259691295323066957653410116668596910510857877952659161012344597726488262740683914274867855644409874018133241107888608925344191861920845777067478992457382225384247002964250007018306691904392270263067394603156246352238783027886422971352528461020638521306614245448608442832849509975432203316942010036975673850714282028972651517603076915294699228326009437263066189643256271607922006220368690987906)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [25476598186909184902532839894759053,571738715348848481007111508051533513673332036618466968,1739122272408271605187584385937183926377227565309891623664270711338877,147559723748140028630487319772477273992,387193603511240572564499610619444266653826848933210864440639965946849870100381,37783219707650662971323,696981374021416008849682349984063517505480,4100168640143597696259904124873,28558900489821163078034899139016650,1822441188097977417226865096651,223660722298484636416325585,16949568240544502921736047418691165591451613141,23964548511849674802473671578488378819102657524962892443290102495193741275,113091575274892721080031926792463435405307117942412651108754474512784155883495,23964548511849674900568351970671534199919272995269694933010683064184354795,3773352469772257303686535329774,45942768980433082193284298085963331269743880957097121673006173641817733119]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 625480981993299937259707372788647226939223642916178517494367431512459995944187513463996804933774722084766781754142290116685115698438205608267528831353395051823673978094620012304085572899988344095010308022221764575295686978770425200679432159354409647628294922884275039163611628723183889905729000359093814546606539653419756734378251694689777966053817269562444680190952488134474111839535565569110987284990600580916218803359850721049339787563735370035830017104776706663014706327601100935968391634708437022960741782120790921032194861043594752121667390698741853103454408818409678223376960144560994532126672941181584305500214585509899792532431667978503137674837103465401835998012030945375532481808924200591124128426994035794457196315996243168302727837932835947531712375497076962092392897335955515567780301622349747140464707493752474998592705702746810017567688047098168901077678957668098699185297585529639479995861834559408029000709055241931853696626190524849968435233001599891942094854723601312260054637994691993654764817158113430678897034971530451661128691222675599083542836951462356060192697368030611462383925429904080862402828794901541285347547555431234135950973797505043890516256463388384376909556187040268543432857676440817316450569968653472844445235961732112313757105541072687693793066868846914309551069624107480980494787305841000835000701781616853689056033582724343441227604477417186258553546952432348854414107087079745828613272815373777536566802949505288087104459585468158434725400279938638095687937585437346238390197571751531227212899504606945833610958199051507810466306126760452190343222684692626351449376413286670690319507599455855036704161564061991177745258877055713157031577234442190686286917908329796090054998780571612319058844853311640130107029540738962146428819413368052786208749203342135715885362600589618019390447821927385386087351695148887831957412687187942759142075195354448840762643294611273647676494748045893588116523819022970450850690783117684072698754016176412829516681834347776866631741183198201376618843553613816870031573667808712667626132124134227907225494187138103658735936899753282530920701713362322832391130890397719530499110451605007041670233512279835263161170531355187545868806543167182635454665640070400816840910865233200184738017313490263410357915154293724134277749868903632467010015563266059285564790722168275464057615473725079775986882443667211415376692309209126556788385494562671748938598435455499150856581679648788665966014183307720641892564718879611769374512154537474303397211439906857423153504655962700890765461330369705265275280430630963076300357069820059437375252714903452247424884580656097161768847701638706147235093343058914153689994045965112390687982544611187859695238078061756893722277036575960499269231965274394387538945182333604566383520945770818460631763488616452173764694615104426059197633993)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [83565927869654366254693435583032465133173774312646450940262402,5709671416650406979207696902906889940396292132,46773628239739663419834078960440030344765999003687,2925359925762899756152933049766047676017261919901676812832829562304593,18824235340775347997534425465763928,17525041888094793540000685211793502,265995558306801545015474283,19797771170528532677318195191363700,19797771156016109621097509833816182,696981374021534855929305049270319038740609,2139398573428091102713608943758,4683683556137989763846290015919961920557772808145825314989,2139382853850444941256790128816,17525824338735171113240961443444923,17526081856871222749514195301316796,2297877869816926798284115687613,1685195792837430594879616845701829009022643894112813486398959153199339,696981374021416008845697781199944704375023,1371091428145098646536160543469514600126565393026231559688180424927856148967995638,11151712112845340789462122867077162191831742713,646567233626288307142628393130115513755753238200498440,19797771156017880778713777266506055,2139382852374705366970240088498,1053669613641259913170790741251963410240296709643844022,85080409327713050205361769213288430032,553780513980172237312431943498506340885511815326972370,1685195792837332458295049716994799721671122063669057026243492290378205,261155132445660990427249120,166464933402576954349151363212462885377466601865582342138196161798918113737190,295005056259517751550949864,5296855388284177784091175670857169849314083879620063279602,2139339329125873209517441563123,261158970233154638063090165,355465947585731072214775588812689603625706801058697857527370758655]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1834271742006018812136970613237547180487762076649121125273307244567397317851747156338382839383663867399681594437730680572653349624393490498470358051079348784401712920683380861664116960704952155176034044790278477402193628307765045530258706859856881268355701732349097868778048890902434767737469010231754656591448899376281154630604289940507698942905072478991266878343565066027980627887451741473250305763921288326138453953211670174389883213147774039898058183413075058017602519748132328569650122114871805959169889159279777283355585356765836286601125853759117188709271498785200624169315453136612894742181744459391499176216974419439849624771583532385934789805760076369035778302514178272793595885648002714017482490484824656903638717654583387233584957558517953371504877582191094201226428463526623663039368874266853892556279081700955739604231727505802556459185888017140995636888409572261901780689728792916238934634901121640130977371650811141397277684145886296901317602528485657453093174274885714313755122928922142615988759001418997853076073757920149283420842146861404039538721230633189113279380468774073280301280325268636608023082907172759663661967376211771406658532362207727183797950537734676241594203450591409490451273095023406498943944344781810984541816428187943516507467826315230037669834689882623246209364625474614756054293652214406973813743100583285831969670996856371910342131603831791688746144423460178939154692577420655937203092399125993809741139515596085752660149100494121151385906460566640240877817741440060203064411545138818717850174211992231997367126883939055956165449308143939199335099921979236407310098041964269555230256883617521657791870113030434797624413960249641364638597639663275011409410456148540257026291084839141727405230548868404270302760758602019356845403198125423521845353976426037201754587123241848002703760303601817728082129080803593628132148361427542507317036490169424529613116200958068928871011910236584228558954100808707396648898254738409289448040780988152579603596802115159068860063346174353108984051328969929533910298912182069231226091712159737475016887782917402605348158892209478757477284909599026569608350531758639127346341751559361860577729321919796813478322405955795561548312771879255434230855306344867658843539278942869685447041843504238822044298582551751998752781601821750267387388872599966249175959802742317186162600109170519184610845621187023315996583843676658820149999094992599309827457407881550381902105025199767262846034219389130220426076179855284911192210455778421702809154815415332298987356269355629599532121944760585727700086261363708638950234907110025076103503262730766221624019836096459929752837927586649600945880378428061150484454081331369719515758297555702875116843144625654474747402530095200314682707499045292476822476274461035667662616734218600657603880291335880394301284240381001136334612525922114079575606847259339142880371310068715939074149120394924005)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3486291835015143842081210907202,205712377055338431561912824417747927631750056024698633087850265171,2535567196014909728527961307736,20771366353693719840076122569882212,309521021757291680311753332,309521021180690184077523573,20771326816993160454655685795003084,205708158744892537097022639832321322342298647490240649436907060055,4512041061309486259224762421551232041001668866655866862431,83085918346450797260202215567088696163,2139382853850444818098602654593,1685161235634494482340083493977860905573431868711525471295599855156134,84416119897896688413538573676711001002,2925359921544491206598609916665013903353062549481809761502560084442049,295012141034357510748781508,1685161235634494482340083493961525358038053979403446704701302611786721,2139382852079053137811956055013,261145687928841642823138278,788449211157721978024874389151438511267465636585707818610118598298355504460701672962219873262274716515327]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 46460946405011577538924568608030351638396145933452492174014680144079152759790872695082690690697088635106221001744944279378038081040184172296729837436535617661239877031612200921495738446282653590623883326400403193350996909193551768380256444035110081095192100672745644446064099247423097190704628579902031435800626923988718332480678437995425518014292629365812490399313097685036357132850647231865637313073393620374252496425053528321881915854823716899769681812856390194424407892072692837144535105000023570466141912683064699955251073252018856375155504414446836292710387785057702356574130382665602635251928272254257080673538806501908123708105143992211602969959470434764579605775306015107826345212153992533813405112620774325299068827370180073995564121894512363459368024243625694354603844291215510936284256906540424081240624451865669539434622442473842306758148498556045786620525550827129370509433311764153577130619616388397248920261793773302626234964220345526415761405588412669982094278573378012576947454833535565529084362838777421082716744226260843950699612854214715704057508449168156844318684513589680030692958588117784479236144473013551341823985773065247251810637770562073579719983747044013420060227742429901114275292667568306412141944454442909739399816213613390370837198706159184549741020861123895512849349796550526621159399652809757346765520220606954100950007427823849792921661850583946979460460446679779685119710014881462675514078269260805565096501658936813600734440211822572592157283828329638350083011897767495814044409259441680396315132254707954332465950895714275842152618336700366704119974085614180803696991855259817454409622876266239092664318121359733245632485851976447574098246809157835351657300381879763077641122055637544780048057875282699421403310919144723685355979317724958985843612842151284906371081201658441789763483320061730966088027418492189622362213290629263284287879925496919569469385099691853441482845207157279976780379061262006090742872081273106196157036663531637897985548262910211293575363318402699132849262963353037559336798865475453387844295339419291103114929631739394185970443145572747369547799015249200971642524294527718165845047532785487088063323430293831218837411358319161116501604230855382987234408758181081396309408143136286230323899702668944448373029597757734098202312040795945618753349474681033676774889616762703958682498211413755175337004284108488473825420740688750778416954164797153395688639937922924795323248162944710972739410551501100047998782160141371221238602954452637139681852470088191062865936960384581506543355473622239758462297593244021501068878397450468053995945157587448729787748298819703426492919800387186695120237336740518534036542284922143812300018262488598778079703925336638938857380970878173757331514736472945859099324088629398152595087238954903567947461047211316816783821709903608305821979329498567941037599260921822360317)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [309521316328595364503632923,3763491271455481050865130683420,3763488851832612105955277454380,691536854203569667852945535539870905547918,8631661474948665881919332286806226122509584748166645562536,25110859209805787679447579125285090209333921998041565691788494,286533720598761378215673039,44196117418823005401567122930136735945937098774856684024937704,2535567191292615268062612569325,2925363217375131107620805918217372773679025115611824537826700924075268,3549230175824264453,49017397430244399458362375390551376640251775504596386854878483,2178926812096728680776285044032,70711110351969757193464474875387720846989822945612118304243068,4100168640143597696261514739069,144231623334843022827551643220410383797,2535528505667036179848013299126,196324096657623906274006123134409085497523582145888133614252717573452505431500,2535603466890064579184571399632,69792323471294781097346735364755642958233507085786,196324096657623906273736376979356829710179362092661963791288762107618413395451,652577296544666476773467933829741529648101934502559230,110336327167]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1120891097762964968973229548881592750293564519208332899515636751643096257456755239688152794503488339959236098850686439469433588680034136890379584389298764648649288011032605241153037854934132033510923301827551538029642435250251827249025583472981838926843422352686249962151469298538802515863797614445275601980070882285217100065820226681194807702824626652065587963631789177427572091162065833987178624164276195028577289781589945369196922688988038595872353128085105998465562249618229440383474238226411001922053431427477743268771596095628964334763822267478064560591699194273333707701181680295945980160017057620517430475485659998587139455910988380230128521697846822599362055212385313053410616265143257482924867179114516929983196231836805911700562178761272817884675983658132521552582555329712840393303650654042615796862761375122734486195324650208862583633486766997870540170649158676073773470898141037392788734938786833623870328412750125112616643352413491957518939378312474039320753660117752379281214128283726991981872679993622353297345323768036306258286290362551772124707244457108228910422188210407143793312538187371722802554860712859535267315905507471255841008379496085349509799036846379693182127741073962512149859591957154028268220209323102408506797063838860558776188843148319766256688850713106234536495859166503436175817283187018871904853857987164498628720594015882006840823296858718929942680174502863972184131835539800849843422336703425367846944288451804981238848535033468303904138872142543148826992651512684102886097191075082461471046288756041340658509619433050696270487441307085348493518287673902061497675521901169942121567359264518349110673444825986349974801734935843869545012434100036414186846924355261184679289665894680639569675235379722017763253638869189642898985620246254424984531106888656216718591444545802777416827090220686192273696736870245056018483916406568426901248703933613762511300549586878075418402751854985698531339931483187121837466033871518261549505246664862437818384486084335383314617133174657689194083345149036953995917523789275854024317263563644318433267521598934883878012583263132854016241760724353963645300878895022766212209067770455985512040518562614269417541867897146444632402986413301690865677771590644192475590991197115939337776096679610484260011444810958083227312835730421302140907439672975538789449713363708009326291917353296409469609751479544859700342349051738836577243736180980326163063481220486452139197302462402937293943175929509425489368977261924706503317237222627499117875046302313093503979267520783781573091366569721907780150995222270459465003317737949775816445300923956906241425686151905599126816272833905084267240222194754527193728907725563534548678655621729500256583119997977766892667187124875068275242386767429985342381688921360023342665028048530454480098396498412898174935353317485325742282909149598767263274970191087629296921544862954071570524)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [691493651210394096962417080474420256325123,93546631873488192781522524812170694339798318923276,2480479662315438356282760439044940010445727629176472359488156357508626,421298181325349148225717485184910189465163270141979030379429248654,85080896363045947382709650666342563477,46408074293773597153119898763790875200104373304989,295012730663685696769375913,2925457010531781707309420192947818559697055901317749194044767130238641,1862084285050087471287615635122,34536232504480978452169,4103816282623949518489261861678327824063545035,138256263751080854946814046342690127566,23964494557399941328357781829261181043469066565496285168546116533584543508,85080409535697858171204295729114791739,32468539656637070851944,309520136421534974927126392,691534195747578101651962115841720429690754,23964494557399137663176223103289636192554476508955448563850617497665814502,696978715322273213097510593066416827121643,24297072494042310793632250507766779022209585565031459950475079196357312504,109921609903845132004778463484919245858513803381891441794218243731514801275706595112009727]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1554383870239411376534380671897842794694758082702360871682578647825205648832666631494397175789898050180920690984727556456200214570188034065785936642846954181219211498086221607037973213681236699078499123026647077164281509112914316587359901793210219957997853670820846350699132462001953060264270602790558280220193435292296367267936617820230483043173127137952484204948182432953577885314715676928456637750611695324808031930319145396358074755170851593949919065392144894401448926885163843283041068680141994844178155081762567269400700236805835118441861670992354150943112221611595450255008697371715211496528977327921084756079197190498323597873872516371176364479609334290065538720190089199656794134793548067539851771409435203332275220541848059907515766259949523057838217589258898087866716957986319266755684236333515958456408030007844956582596502042469730130401975449932251619938554387901623259011949479691067929554338446342335313000558546863857864990303011323092911751992770951215134363854369441613928878136881755603755745438882061777490751898171004794345312317299706042560766998749274623398358027342559084828585236091141474341657523706214988764588835762174982938101899098153069100292795348079080685550739009104813745550187946109285409930559720980461044593769071483120901666885200451028140377586349061489822916395034345476321327016114039897824547784456311293708297049912503826454567743792184822932785938746269821165829609613846823878224305703272042921760797843701326056172524435210813913685014752568891199170682863742309803055901686764205837120856135948613120270349949776913904889891880125023102749398971619017096672859228887064053419939355889854141878067279438690696968927246225885449365271605265057470987426968744746003032731838781112598510346986064119494319133554814511237613205842164709332910378900716048834727493108171767815813763632751680317297817678575045041114327965894699734268053315345164138417089290506096138443282651073990622976068484208044425868991690511926265248347931765881010354516802355277652924779791023506375246810363044451522861872445979420522976798410672488966923875570483792670918124138655965768248682060619518272406150040281283683069398412668643074500499132061766760683608390627427599822749661094669476437226304164737807386888519368739155893288428383641469171567505269977695609408922798821150923268489479567173709685368966609081763349296522845593696495314574975821730733239817736852180968657650188193595289177801973327738470619510630402055182731210958127178748943752427454509816986627873663161574141620679420495272622533584492987523992454160370181774853472220965747323501630351189965206903596440076564865435103998430804089803120040853565825302215653664298745252811634198037886758213073728367677781830623137107444992549211662329878451073448097701151273898998675890068261377065070153573354153759294347955617344451462398183579012657348205978274470795996169361)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [85080409535697858466352200908467617808,166836206648173924227845689636334354449,357098796328889387440169989213024174090161755662987980515922296994,37045277922313553985699,691534195747578101651667040046919189446821,1198462580962195445604309549223,261155132878006552507334831,36454045292853947482288,2416720112407803767952223387837,265995558522983128591253800,19797969265108021131307258585825580,78929295961323048859411079594142278499193861194032,1862084279737208899713297301809,170161468306633891232992272972762726848,80427705902258579582632522863996846554,207357881612659637604067793600305278136732791890332212951198876136,2139382853850444941243904967147,102314928117172765154336683786472114413281030586861,5296870342002485070654019497045967520646279716896368280063]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 28088444380760192957702177960477337462468715349759391340546349522588575219551933261785249530548960136221641167331728149778620828177069800876618327209185965909924005405678129887246557637902201456262616019786585106336551006522177591295973088492788807246059402104319821533969924855101849660316690256191830572402006084097422592932313229754324041268285256448584542304446050872915562014371838658976371678160543062083164937212104757231143729497650723182678866087264907690652153047428808112266024705270520314056754260782514259989916180124726114645600969076704234462823740950408691817089023086057464821718779150160946891107907607964743133580354889586234061175828479732749521232995759854068622180677601987500703530633662906668728391717545322077646708901355167904437252743848397586903869388077116251538257645630990854985639800071584520447274475154789720098871215764848592997203360334122257224390796807451308732986014773916114374171198413275306005520493856884288594042902078187185173932096448504835941306396254443773120221549766833935073959865954798948282400974337162747814390398398880204594448107453023156761026759941067461356516446115859747130738288494184095263807841868356155277302454023157117962241464243176774597988563167580207215537904347404251669132281384633562932649401759566052398101372723142064228066686418700732847338335375827079071991520266223846900218211960897077211103420283708482885821583937766857176388447804401488904950769849835004698802236481792990624441747211208270356098182901242547325510183980170664534657751879035235423929005685043480948849767479676621154380296656539934058934855213863017359671709632835161834798864354194059598795541226227205656256084110183677586083653458229469476581836999094967280657701080797205547628204891637364690590957734096393244167223752811398132155370502713654261791831427689125524405146501678625261889130748866747534134839979111989498044185346962386180100396188671133771192167382778142163485805756955340028937874632518065941516318961104504202122504323770650735450911722655851188312603618124539202186195737454784330196525418486719149522080399729984218113419214970814605052296898171558997324568934823654102145525003990558786627809817047660825898613057272223581509010436232587090228452637197310743641122815237440921030258994004652859429643160296631247908108556172069440353248558500257073711922848738098898369124318997532782957006525850104352068731301329680662592577515843036893223243915455363810988745271521242955089969924030025493684541873357401555309355696454739573050298287762521811784807078001533862563312590681418401729512744042993280724105186845843420243471730274701623950346385578189296386254121756742096386853117348493152588878146067367227028775562048051251450839612875077014523953307763061329949181934198171258536974951802246565340207881970219297067366441572860146353402408903657238111317065625)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2535603467922793871796862075413,309521021829408666232439318,2416697142818636353835506483735,20771534851374907582130056791605820,11419310148911515955226479741719239709822763598,3733738388515125134889763357338,696978715322243508581787191930305257685711,4100168640143597696261515002576,17526081815759922472238680201904894,30108635492477640688411,309521022099644417903313693,17525824338742845138919611322614565,3109858921119466429900986860343,2139382853850480939254598353787,24307390187676292541676598079114508908072820501150169274139536,309521022099644417903707027,170160981271278016495393566037111686041,13357449458793336839415267668231661891034497231344856461834828824855067134886167331744,303476393019532904718549922,164569741244736596689767722838995330226509978415310914838239527905,164568937579495173395051039133988471110342302739691226624214582243,4326823743913851750138608859152325692061533165,127329927444877301697122564851453278021132337530128527415345491508318452313445272111301631]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1334076705698652862008727189552758823343943931076947810248877909661163405921714249721969702948867149748746608258979402913693072885639325242746425203930283517240509379720878296818708555040172952286681459490342807354813392917634173516496969158097826729196201704123013660933976667280562231829995431841315698778185401597043058839189168990365250292421484654379389474535417194139980431144268854938347136417440684061819716638645422314994443728471969788528491931286375087729469578095206700546887563153829123478708950321780538437735284682319364913127749067123685945333160611298613269693567914934029019336216218593578773880183667564469342340908618319080148433116551397794061274970331266730520561565932302238719737443705536608306751625008430964203469251371620335141946878890105004361633978955645713222774598263186806892123271800569570335230341725549877865234077998689039861635188575641543283135080508292038873176324679557843468453527153913893272997401843210256776848275110197206019177924805019416798447832458338816257307477527280236105747090051176835431980330991448433277853974532288312937627546269444472421568186337475410292062744540217320682144881518747500738444004531447481297569383620906182122593985441594204074092066908253533119980938729791665624854758568678119780281665788830889701195539173765316990934027373362789099178053818413682037100342613899097465445164930692230168326093843134967409172402223292043747576129987508557007473735453972618430952086143158327756101893816100945439170451948479750317316890813709302741302152931736901443601530813249034225882018224995660537520746817131283740814404162272722453702906963131593723518861970383385390894616403979678345140171390745964885981540302570016851194699278351792512054000358172144678892677401840621915020015689976026524420888393184366393335425780767387238369863666020178777561176562643604878317086928512665946610199926585030690577243062407349387888340988758494419560713310680120183617807211787430497508253068441492284446633925143247087505005153434723327455725265578881221069444325418672268591629560481343693383954346659652231790593249722969754553217713580334769230442073372124267771188082178491196235973602576481205241364713379460016649183440886713006252771253792765709157700880972364504554710632471877852781808032699299556737843237190038788376153467145036599472591100145887946279166367041483253014480140925076347904225377916557358229316205462740300786016294521999013342734996534251360337507885102543747299964888475586552588149516110610110927234745351423924485430726701411792359506809933689089015617938943658364293086767428221142861242421002234156164260309050911174540931374521590286385998267681216619690736602735920473827715479476362329163501669379466651839791532155743950344445606255799353106722321760560660460250589391745491694157621592967756512147967994452889847219963864073660695214097371490031210517113873314404211718502032143160)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [33503214829785167578250,3397018697829501700118812443875,94768055541,5709682289068445465075797019453564479049909496,143572607906006375960495949711672100092,261145687928903215474296061,20088981638121969408575564306450309537652953449819899796276599,2925338529985245971055493156910451017992060257768406834180861202941400,2911858556651670651158159649383276750190619574865215314534606641186266,1600811170738776194439909975650640162422702682969916747292827533707775786281747939,8544828206392996582954207511858375967533909505036074421344939626020196227637939813079944687666687]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 34425911999698542971252589554579126179956783707329531727950071830684214139954506556717553791287708812570592043956081451967753468356205422942746221587388922376943944461700918762594753250242557991625679596151868333953771327054148978513500684232263129563604104604859112499056854104877242947173691476789900606040138873642399378966007606069920002474612211837469818243508288553251809684633239718553073958314965942176187428056002486251940051779483282810569281817256195753570112367137234291243075517594783582882792072078358749708041493295547491934184288206019249504973249176941067975871775944114474213832427456221397644434588366512043728224897531714654585724070573216444684610832998496529352525740949606670824459858563208283925560021709165907969780424401378381060821104749770492803856668752426894492965081567405167474898896960077717199055438151879226853552627095438803523923597720256811492046530107372847035475203351955046676350694364638451911940551426768454477323522188527914089953998005604135869492131173143025334673974429231135479040942904327302496324950779263337704669217547614408845505933284146582819189185325691167873769782661387221260524879733351892491648283113874294128696763341643108937387634847601753074461399447281163299535598846808996503843763170047568271426912904071363087111232764508555185830242704977148797897529670708580422428568396299609524979864093346601372450936190075860953738976565282515277856673990627500311433021925928224115528822069980333815816561939087109210067231309772779724214779801779570797182906161159061297434939561803215007464194174549695168258281125536308626478183865771603540537284182957322601556989452950746360203326596482247874661240673346604383085167701387681798969374648503959811144364996435030571895215333262439875300409771635567148651850958471331597779922340168858840860915515608124439183824482223786498086881772411419166808442876944594284796994132013578781493545002618522590511001766766379740685901417593210283032682453496172416023067771043591377976261275967599520257960709119239881090192382007908423132876721201020062631986802125470318807941651473289258921212228189178147014217273626787362825001225351413900655056686854684115510799072500392536675644979558497016390803740537526462395287205974923980477176158718689299433287032074529870166729768281745672335437749514414061306375590862611957961351036442333537385828261811041747879038165258710309290375057562657200573392210525081676813427239400717691370486291574634764887114535085617519766130960760443142491189897631967868629172644864346867072828300797604431890373346229190230866161224573053152062120696018890366060169859328549669411382009067236294630673567801255574191844235818107071162319243075472000265535305740469504563500622431556252911891856731909557255690364362357358019220678483271818457749002190186751635433994624134594985)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [34536322565478410045061,170161143213603510025399855116448646917,28558890605644399850649522949900047,2452268259064624104421432454424544924500220185427640207217,79292039670351588735838439290981634215997428516737,696978715159736631650144885105955170797442,2416721324433108794108999124902,454574999820965605759797159,2771051287038066477789700912669902287287893103232141379496,23964494557399941328345807746168106658724443412640246836818294288968730614,14442541524448822082642351305312249,18600569270891779773491786372082451019363796991]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 873487234522171725823204832490304184084782192559077559132884904983520498241552278683118322934351429604497271022927964459495415861075784619658475461947013264567302899147829818088233435879530676414613261132215516883309853803069063022485333306756822016580121440120423875669589200189782316577101175660735893965823368307248484096198567766909380145503897454480336740010772112841247758915317869844208641423811769890009626415197956813332400494915525379759066773144626092728102172154594884862385988457097995138598648188206918406930323007156082883414170774316896175932741455841092276803540418777722591872146531192574455902729681861102520389940217904708791435396237959846689361557284941673093179373175678094679856038368069874029257416119155410058775372022554510592550745257275848490012041034636837856427325532161603649466391373806630991774142929081559732287163795817117237307099903078047519820264358856605149214691125641773399347880889804359579306627734442540869373155649162911727614572534053725310718751360160878499555536582273025461460900597610687242052650632933708922487900391491764428949399587836974906936580810458893604529133989715005977913672002478040168827267557875490341755694470721509346536308174003092732175812146411558373553892374104806075153504315939337009514821878433277236494005054509834221352584813168589128399948485919603777785780183095462920447037777327433143029105488751459990731387916456349266940304300767537146201582229134427311500137538063996613583795671127059116995969901816270899542051133764816741172518308658816771124915732456262792835742731933908050310840488398233266138862878181843816635733131259006994707697208770980495040475820110768529386797278428511369930484044621102188130062356744907149041987948528012962976531373428314464783862821744346615074351456303393225943737497699935517994507472309119409665227966327842370757170696250258125364829234021960422225168700543994252723229741672758087504777614784639573783074688934490872154878071897243792377213720241483570874260578795912332549330989190953271790948285573296827401460004534200103617479046224543184850383396699592060629186832727856382191064241518863435455391926325515819042103167447814665795145074442287808074521810120329726859708895366930566713383725655180988411634672932859966581762679389719861267995850106081314348764091218495879208291629886023232409549813794890435383242551103469465314225165481726782968065623451440647244597901378352519581974201672584199004694231178855074105214697365531911891684746032679888192643834761023154314899229936209432344663403684010347076325231964150213185680706491766760476431739126546990420278477055132255690951454388995560711864893685091447548993563810669486322310656770872926260342133798338271869427852750470629045475129840834722004305681183393773296733745281575527279167978215926175223957539584076201853)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [213351479155282400882202658588556281857,9244779440161534910760419624682398889352559214151657867270,6302358065398380747788847981462787703861675893425423009831,309521022117447692461951130,2452268257602944023015322272917776836303014495754574514349,116928070857639294660488869704176333834568384661681,114735818401642940202004144123420982787905436862644,85080896155065975563353879781588355291,280501931785632422989285688,93547256446837478030520227552928802510721870940482,28272869511441917978290598187580450916849927391522347451731055475730205009,46773717442717134147788888370525066989155690105173,2925353339526261849935789458575044837058830135660944575171683967977946,5575845144788105459124091946769296540402567645,231611126074006003844546230676196233647593194028038745672195641306002407967201,2925353339526360025432837859623325909828445769461482614853246835378684,421293561427583607262889794046339829600401280715092932006366956030,898425876539280611742759053136205806455295]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3402566716139918026614754147690007359220730497254251326906403159928266211834287759848935534544212132474898795164932625888457456745830638855745506193072084053869997489102002469587282357982610483900852617427625553341668933320374213205084533677650410062878112272266131834621939349566594524730106650828976743736985926137969477827603457649478240649130524628110589676828582659501400629557995592997133534853927673140802038775511025205160214060422429544460824233388399005203293409239527736521550925706085589054715591210363655256440111484817685443169100643722418558280208149295551383543069716316089508922869237377641829762376432115878753583422689515653332537612545344549869282380437771716853879547400061612924432876983486365536681774205012469898970801905207036553981727776593577512784138465694351855613333421309902344667369362304916167068271592321012346132230270101365663523078020805123563862618013389502959274155073844751852651688442618869018911710905054242281740317060716859326728394259375337423971578546782381775959382120493507464921145120614334077837547136763653075111883098253727845494910611092057395212129878295860632314637707032146460292789656042064716361112194960697191973133774328684431069453816759334831887864592687823516308631176827935993537247827070309547778375681890285081377523588581465797121455703251274471941523511632255888831138674012338201217600207729835800195975786674048725189750378632612009912050407206079729299324994175843846944271364488562431753057964873691274913953004570797874270582896389042519025680529404263984379986423306192093526408774881625204673730566826983861419067344885331717560848392697888971815585304818643337302780409558197759799302141538351673817699543141777155373049568665672575321676568423087864256559891937857860186236835215275433611179259414836256526451183917249338089523262156195938166623062824079678995480069331672753994750140848689748805723301062874479354383071196124158939864299485504556956549629334546424251081902336571571694049325161343283943338528869478581656332682058031516612919432401362830182500870591787982186280359574624981724178637599945779921834715009662148616149739820515879029232945616969365918115090753885458345418225544254136685968290393277901754436951682468999455388184814302306403994745939485656942451887166869571083904678510157518851319092720824358769569763999043074625767894887038581029875161365027720094388777914074043923023192359751785336217967854694681407214120403222786143145436451960970037823425039171126932762949605717909760291104596399661816744233046001411628054195402544378890036561182424855369262722725938011786224133206667621258757647895264002173403454673752567841498525863391100763166306342477172030575108247236321354249519141078512742308856078009314494084233189238721608607720911945750900732549749379508076056519751451520298195696039226020018520459008204604125)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [85080896432364544363243069945636604468,309520136673969663410489922,85080896363042316620249683705732287086,116930033214322419607451976279376686899348718504565,14317775380219136732754224898269296107404806802,2771051287038066477789700912669902287287893103232141380252,233961733647573330970902385238375156385,28041825482103433349796,2535603468218554270909085993716,2535603468216824822681478056693,15701118573208193702105767635496302538034006821,43590646718782714168098737077026953370251059220867204908469036,261146278386880553826667315,265995560090341356329388971,261146278008532001342770094,2535562346734827658153605876663,309521021829217316310240184,2535562346144171509243148291004,170158708690548393374468855187337169867,20089079741780365971410606542327712688576088837490039941647314,1685195792837332419381106764572141826071521492224078241040917896514529,6057152786335876785483267134050639796019417883304111426553,49419328385121754927923338053792571256724065007917487319075839]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 849810512020978253475950526705450798148775925719638613361736441416668301319670952020108376812791384403864236422201592211996690171645095762315882752158918062593325258138555810755544217716837584251847317819464680186576358125739325516246833937418744203399475681093786093551490428021572844511496303523396179519758393826669875589042719342451225797285861708123672717027323633110029546718063727578678530821346460753702026788797845238128707796731897359673960174788024636684343982685873861472685010053894358195789237089463280739723236434780058461347665373001466857336120177396355875822311554978240005036939500808276326935170166829177677766535765935678465131220794307655397508426388783362932176922505496260345369212123477155621932903764937775812299990287263913845682913024964913692865058755180890258078545678906244577776365331327411401968826584907579435135263083308349906379297308818799351569146226406389346265970049409285039306311015200207316486580461931050525883643419913585485663252385524695411787533661054605741052238650903131757883152825015598367178831352490550111285062826632444477177896731930757796808202635030801720207010712947607455704713173323678196149161657350451737798736582802422682925401766783913579186181700296845065917289895285060289251409133063763531223138982482541062574964624982178746329856385672182822604855087184561690182363668110720514057342313359868786704696023840132497554644825729254354729289569326108966178948520046775639066712348554320026587376448571737318590113973358878748939835976372116799859810501452238290854455113941877606510106589722433757745957509539123129885164608246808720023691038021335708178003648905898403207445978265106879217338792390969305488421854408083127816331108733905800251526462010759741542432502844401647498757366869342325777639682834115743463328941560371558134692869710384988007875091471017958976242623134652398744849924184503251282148959238900372785469796682832148674628361668798385054333280761977472227235038806895442757711503586390268561239804439038642827831911497230005349148007585607073212851585468043486149576496320721387292294559554761088135378056226684888262973863390621874881786200125978086544256258358497867857700374283262177643610405001518447790259320205609067120961814091249383056428468030752940075008326307348174829799748765754829997169091847862853500410044129316114062881535234506251912468352008495272116437320370032163344338058593657949132838562592271235269250344733995228849394763179029453053190597037478219659509780864038160272197022555976065873421990117050019001671492722679032907008448763425707667330962676475743079560508238973180199275888467795262382866237329852161116123075174636922322947953224519568344429321799360027381236644634016802738272715355551987391859622374587234835771618806689605858743150753021481532719586271559269671084210646456975810564584648572204274041376)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1339494962966751908276563427338598570970118,2297877862733449157974850948104,114735818401642940202004181603220533939775837391948,261146278368855160199466166,2139341745502133229442694794431,579273852305409103520542101066708813007345626687819414250659138780,2452268257602944023015322272917776836303014508949250919691,93546720629981966760006938847089824081539987688723,170161468306616960515737064056525114646,11419342834629717435670828586998769538481212699,2452268257602944023015322272917776836303014495754574515484,2771051287038066477789700912669902287287893103232141380893,35557648396521813927688534385166528420036643168317802532982046,35557795516093737053018936786481134849718270567273532158790943,37966363563877709883783277858099783525649489632144065003146531,35556250760588544237049711572677767338061182878238371087797540,37966952066120875901023459513818724101207742166824019592367400,35555956497489224470470332725502597598454820709585331232853289,37966363563877709883794169552297245126312063427196002146602282,3163444977307995939121333978500188794888442950002577657131,2972677039846903084,265994672646913230212189485,28927161102461859155246,3289501857780220827156651894473986513534976151559632958326916736503087,32469494366986883976496,31878297830102413659443,34241048387993196055860,311020450315274226381164193568639643289592487931698167489493355829,265983899748374183834045750,14758908595999746706748,311025472192917746293422384261164551081978508373916319359634394429,2386241631584275492405199652697995933681838832689011670015773847735614,36012007788691680152895,37783183533699854126400,37782895303323702414657,17710892081741086608706,295006827147074182463671619,295010368921936332549573957,3723874771755891354516119670086,454574852319145377717308743,20983681632855662333462811529442792963329095907432273742194683403739483468,411052636774753270959328589,265981981647278481251650899,302267466641313578116730196,297431761831604795537116501,309521317301383885305695574,253896560373899528607059287,20321113927615809791913957186154582408247363228283078721213690628433923416,413471373767621662277946713,309521315283707463119883610,222464193916022786269400411,20320412945961382531428524735498926970207327019687875520722720671104650588,222465965307826231103475037,3723985993964836027870440344926,3367348036162075268630511242591,2771051287038066477789700912669902287287893103232141380960,3387146615047755792563785485665,3723985993964836091648558124386,2535603467923406563660082728291,1257898213499540007081870249316,2452268257602944023015322272917776836303014495754574515557,2436527156283483226676721896806,3763488853161210035830299446631,2535598628087192530390775516520,2297844012811094458693144169833,3723878398533908750318340197738,3367459261470054914375728942443,2139310312397661472357356457324,3486192700884326153643471719789,2139414281789306021509197712750,28559781940611000341638938524405103,23123214749892437849155330336509296,28558890586300848794992708804431217,126955472433067758596344646958569901426,186104982232517322365671068919325674867,233957190387813648154716796426132671860,20771604146999492466574563649801589,38873021591049170523830465693709429428975967441565727333726763817833483638,35049202246809978369700637818113399,26043852017422370708912691553783160,17525953113526168670173089348996473,16770857370669050137290785313487732704216403322,691530872677321210459296418401600739626363,80425758533430589018134332803845344636,148219307371725046228104183661603016061,249922448552422044208484159472370601342,69792323650966529531190707912319528396522185870719,696981373615817339213923635121848692034944,16771336503527796889041511400633962336591039873,128621779008942860494481291656733814726587713342850,28271710039541184626730084550530272158538356239584396450426991525419699619,295005646213179894176730537,34536322565486464945579,1214211236355279976222443309724670699883954,111947926963,31878153758902320123316,278120000993370871508911422574327086667270084491364004157637152182,32468593693245193637304,32765308862096431926714,37780733498543997504956,303472260372298475667934654,285339111073832814094208448,261155133040171328833473986,222456519457936985014422980,222464193483615634893589958,199944919295821995597854328709543383886716546962622432977787519601961284816328,2535582907033158461037272190410,1267796893830773849479407357388,1198462580962231474401328516558,17606389428134829904078548920487376,186766919199930102154062224684907023825,658855788137775564083296878710604113169874,2069015163893347688437581208956023376334291,680641836936118580722173575125834830695892,9817855000187427831535869195472342,85080409377235487480055438725952228824,61151384498883296907039192653349932506,1203382021391119100291639982768276772769248,2535598632218290407786259172833,34805872744225563285568462200524258,10304424831359697510227923646303715,295005056259649692946288101,27666464563740175296339029747846630,2060145022143088970226807098855,10973219020360998240373470658198802275475705323,28558900509164714133658722028539372,1339513579948089040129841248959328083922418,2416681417779997295628741398010,19797781064377440349285816248978943]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 31121659183120097921427596579535992374057501786393862983632676689568792601379937187853215118559228856872114634583897937421199793714827808251995056958902981313412635641793319965809250903274953010465887389138551825280657686110009688155624667560910352877465375662916031366338616760901241901673972951563344807264712598837247709005444832517955774916835836214786469015261307844605749877516279172794959376789704235519550103078802988239117027356597887382595425593849499049051567649218281616041720604592970121169236725052343525490799707838744494001201044585681205220225102543819825723424665148184360579994840605941912378658748257555831279864012568151521575404707685433243016414094060578746531202565954611679066959816322859896765416292868559308430327069713222424423676351436068613143537484376060749821307422444604792226892473707540004829491333905769042722281738445738545183236248751511869582077067599780708420755117412832691137710385212542768261517123860081171670546142471722007030263253078684194237397465378933541170990165060781484618894275341524386924777392653828128857146918001529011809658840631918937130284699770994168956631940527037172954521446944687654329310323347540274301545337397496135878783580226059365609537183155114870481429503906041492755735536593901135805716030530223370350736649286969575127436619545324706797249366142244057936588074508960361468151916768316003841821882577160025488728493271522243350425772694730210226050735803104904452825162352501841238390901898178179615413323300095294117973525382800920826829485578957520835867340358159785922956015846640936813910015908085101510559875279211371238620750399244152623876015521990569890588662943409040706486501268033160431569643790923105314060889208418136848753092627998129496380708141500926648551122233084271358213153518104415735887011289013005060082326877048906400479492118279675227344327171386104075753203017711457376101787135416471867066408593300854740106805045718112649097908492086727725540364308182473481646098898416182606209657580599135885292955312745783042919776619177767975984815447596698789157293544147756983086762258171341186838996766011871852896281470728480136113296264623598548985681197841880994074240030609963963679190561609384186200937264991140140404838444575904331119205050440343030540787226265528330442066706991675165060164146885046672073505798038640108599364868407776012345718319118861653117297933647728905639350630608329296586904651203190404815708868317323732904410259263230006612288058484245268081199643669737984870190133787927933883216452386370652116878234122818800674131884517905903363049468570568260963862421606397300327592052613030308118651108186827246928963683666634854582545265129463270544504232744311288664481857560888665686619455083722305387445163853644394397180932629448771615059849841153617892775865174251141648787627030146526020441290994957104759605789200093682447944244550466594188821765708592653881990516370166755264868505921618659777981205350933386051509746916849463991977394953901849199391976040499014535069104918897841519537784654992078650610325054413422461775830333566512935263762877331211997917120561017918068812972076028651043253710081517883748513683795251113507118053300709767117310445812158199738592397665368174663649423354896594777071662843934940983625592862995943707412539211973339648770300)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309521317301386068491062789,26946116418575456209169785063977860130938261876387771533834809480527105542,295005647204031172940549697,28272114521028471885798955667729493805214987286383726113416193391129415252,20771604154251276929176833787711180,1344958095141238919487567035523473047605016,9946829341247988720058309941968798556655472525,114901268664084586074592411943936904681582035835639177901980849238848446025637,282920816586862700989271974,10883972486082852686502793218097122847910481842,20771604154241683505321800661094335,294999743326995349807452097,2476167837747515523350016708551,11419310147574498602906571063192827898444435406,184316599499716865856516227113590356746419971397671178300094304217,573441372153934246203630898943876998965366465776120707863956621407198514323373475640432615662738341253093,1043083775738710936840104223060929787846791698453103173586355318844154781038024679590468145134,26946412971404366033613074704705685436135220413976054557990268361201045488,28272869511423034886980153966904736126532238982750740952725387080597557247]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 13713542438454115301230693177589355302298417481753065366611978040422535627762147635081221849580871407207453901071042193156038073031294823762382526238220899720288365923717760744979193401314143079956983104073529496534656034170530319349741995479711894779697581909350814829896947823651082224581071827920376305511772877043519000981705376632164769461730493815717130348808625731477139842256258649215161560170846158044041227667839055323508254170581659960808214822900239614881638655185743200811024952395642939319742497305067555051437236409534214001730567355724769968788684095964229238243798553432036562201326387004162958889775120264578084771644120564273675685183942306997138182239953810971523704321697274463635465129806195844496076652195595025689344332228210258230351164285471565957635832452566053683138280368305196608788631829121976899351281675444018222096185694326268421937525584553407725241551702293931277817476447625045345839246480896139863624408064654389470870305548010671197297919759782381832184847408097844347158208842681869119809788643160923081507819155836347028491993792654491776586353835145864313052532212309239927630321592978431247007567110901895097143882768838429725438194728114791203116637164890849146892189578207626478119191000102755112266740736981360804236705013502738769031005469524607630385506004557880857626218355072985019291106325650338571703421207794093593886780761187097385964316230249363780103086366342007005543168523332937875030521183757299415454293229591635374743825498039797671694368872335764033878860299931437005645394109161911103729821524219965602937957083372467193303819889567259201996780035579503459790786624606351623931597755097587374496160800587567312674138722199744852101504696352841802813606132123416330141508757467927320016673792689412359727109846379772599926039411102610302193170403152140004466880210632825839882549861803848136776749164829440752798432677309170714741114365194177730022719191807143846260654790339851890511708882392057982238745349573415381425199898922162262962502756295911333541713217680457641403108058527771064162007019040131534767897740814510825148636560595132642762451206343156601761589142126554922875230242936257239107716808134056212618704894873239315232911273703356713765526272429918824393462449308145064234631184696028765222015802907905792209684392694991185534340692200747991579521054772983213005929098426977138318669715793195670596572795468994993758005280745481890404122411132461766689948114872410834835795321241704765485323744838124560527197567132141606141886742057302965233058699527142650720176733429815147898729738840267417864128377461617686818272973136746691069986429838657053629836927108827666685106650104360318309898518701584959814441324251700232984678727258357259908280594940220706706119372797757771115953526209415647502776283983295844714261437817789035942658084742401818683179830140166868124076591905458626918454178841)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [5664933796688874373409154091772483727866744838,83086567383558109981278849196071112867,84416120086069619604328332739973501104,33832327020620519832999479015526579,1897251586154948376010833706606866673894195099843518915561721763293109161562624207,421298181325349148225539068332956731585679867988631269300857360712,2416744296533159259623604244831,33945450215193973838178,22499584887892235989878545239821669877125502800211614053585338,562758883735255790927723546573800172123941922776568260,113091575274899303901705701844486550423530775843770769581069056684469954957775,3451037742332861388890772982177646714696615301114512220776693382926847]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 48551668474733425158798806608673016592959226022136249204487075317794465778175054592850606961702956531571215474457348495945475268722057233214532643889073198431041362813752784223069508476171311851968505427804346024194825067357145342138359644590048262814125603800494154579855962625314486266945939689578374098056098551215961674511533917958948557932010590673495296613022444490188311637000371568876471576870438208075969693328451744298205713018605007943760108985270369958391915682940943053749460697129148801560450154186932877312642164884769930519513803136321823538198223584243449667836901769722447871701218841069373809499199823320563570527118868773501103480047477673160670505671117254024706046521887021610979495454879453279371467945640786902158984416202673610040825228538859550498983046907205000684889735910630663707128744126282109594888915961583664199921230552067400075671328657649984220591807665336294734878326088926432692928472664157030473087651003347078839075636210262317236289404264471280183100830372292620589525950599577664092096883426188530138732761471883975894227417615380254499038763349842389910417106590412936415933555186703262933595874853076893547266136924884884875682698893048793737860067220292707424236564456107042375252640774926313036128399970570337978874720705430030416243115122376660931541864518326150168817002520978541765550046801851599319155615932422086893834860292978587194103431694654032266860453911352391968898339714518688194556973768447561420536807139713820693552536471087798494043291095081656573134112036416302925325850264102332310093452397650920288278245657529430207651772140290797557272753711395753190876772488595586928302598568295383317115980119910078097831490846011189859153866014353049320981353465597035574496380633603301576683283408837511205268463618247154831559070367774763297771363518206503997320037127852274933220369886631287022153910142594849785868750353234967100520812278981268483095060568404191061063116089208097580340810745360874726444157543052369792663596364384263632222913450247887553343344614248997135339933667316342024983537087078880546938134316919247349133308428750872655824034166636924961433569124592197726533888653842848610589968010898346294256771468746685873381519570147421146237119419379020537407109197161268542102520515010004238173676759786712692988845771651065632298992380270146323067200756129802797829741872913900444771146442438440961793175641628736076354999211579840148527074416654611105991117398731340087431912440711807290759716606808717628190973330890408551375895926786717210512373970026652474568726680765758786408848139307179575068127816959482211372733184393903089425057630476159939536420795770406405108870200769760371560384322393168683465559260380400093754257584581758082460139206679663221641000711953364039299756957834957937806982405118235387145570773095319644272075935910080788273444293740)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [295010370146974807775400453,406475182105257910187348211673106671973313395497571072257695306250,84416120086069619604310258960319697433,1617761368966617882853415956260311828889329104134859757050641636545162,152879232176882277075528826136543384232,20088981638121969408575564306450260010379532701788706852721335,16949568225257407206564939674668450489925260066,20088981638120507728510493743804131131599414262706525706801975,1832367668261582994059498640186,1339496299578436233903888876517266375562043,696982702843496172789981111226475985130308,85080896402647935396644543494769070920,20089079741789135159678667167100188353554446710233605050094495,525619979146147,43590646718791483356366797701799429035229417093610770016916413,24307390187683600049863252593705477804962981168217255993299938,26946116411991027376635201224663551068821645383681366187788970631692178431]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2140651788410955498123792042785750109857456587698342306518814381639360071162921167807760837981629649668388277725120137150500111368198847468245692949388050752857631716614883978106662979904778773127968014111644261060682146697981593895253348523187960584580820059497683040309060099966160496552934359222636832383711509907156970628667642014776214282900827467904746538304710676793606636723528247598864835084195997071576611885294168747461643057003299593495906316963120301891912220160547021942035391344975605622477124255405349952639351194180742176905968776758430706541404594786854375172851239735895201775444477948114541841465625616399865228300078038667284966800239982115944462267158338487888414887858301587913811652075038693363414590290762803948211824597234004898777724613038293752169920922173279165380051502582960236618157510047354522701497237608203239808345658013589614018637405375057534763619576454991743622348825950742983925004019466549238647844949143920293123837594655555986122328060807165558110162895771299480939029334471953037474187518779692585480446018209321457081159704007316837427695212271303553814394752403256129233169900550615507001246352523946382519168519100020764514689482641402294200803781676167531297205353110693349452007709386232622580280744301144660207032867493015313981675874656883670310910601580252433455688762290409427819289339623338537403190037547344503622684065250230803374448591467520043740283721774697676765942394519801912013985363574066903138794567732293039313289394672175775927754186446999278856234521222899758490609030549833786344252753117090911885469116064711332244568540785217321105745644783145432566544075579730101383871446438793642967529620700999602165288042578635629202630788420812460493242620237100224010485715525735483416326267670501325910292909623532782399786434113328455491133137327046444770161073445459262620577491191673017584481705506596160435319916732571187157441269720969728338419765738655968442813457767801726225315820115972367163549092909623522521441659403408394845031452516138930062485424530855819018727452527540774115490287896552196905707105698543759008381228525262943939471708612847051045486865224504346576907921196832013685048743827972413383045860266816386240889127877162996001573647072966622999977948555433407834702718537383163898609032478503598088025460504186682269614927195269052514175853717812122538424811528471680460517111077461036718670517276163869589280762392285058113414498464033546071312781583258006189868047117344540420809045143741915186551587773177724381667828046349415983065902931948213043627920196671849956386974729061094352693434624999334378137909519615883338892354686752138183007693609102590287485612043779587588460565466785339290682862796900628269174103525676176736124577488100682221768289823359070204091029016087235763772395866342562711744360139712374912599973114674108036420080610410305489250043278181443917845138)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [4129879201086446822857483113486,2452268266372132291075947045393441814660887252514359366777,19437474705776235634886352755626859166084869047066717890892746779831719036,288967807390610255246841003,209004190153945430345636681002045676894086453727586178462023832785,261155132878085723250513128,3763491271455138766296455206125,210644672318692630796499492077555045838173731262875822037368460566,28640030157249989430477396732695834,4129916686052077215054167692572,211704942135725296843595772407218871908224481632929230945973803462790304126243,114901158222663064895661671656080218996826719389987054398182751641595130828075,23123214749892438353622262155466035,309521022099574049157305704,309513936550057976763143577,115803133271768487959775586645562148775282450835380984398591765605424063469055]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 71440394922308911249716441547254395022384706207571169241574318243012793033408132107298688876604255897521676219065714393746895160742447974045532688866908139897688291280137166443011827725543917817703461948841321444221269821963027023357749748992979584651405910300227911622120847046186906163839437008565852867275169025321615956574361242611540310294746106508744775198245719569121378176893996995640580742857566090109707555983775802818768918151288345840664355762501061373764272970276690097480078231412161215668290140987720417244833836033555916324377549222364315307519033935588516390907797141151873042761230830136304218595911502499723108284262110218157593014043807471122938275306773074420216935675167632109639963474913088361545369037180432074247679334720046628596985994322205807465187447080053555152844093919863018871990849021635422070749620367378066267789475811824796242818542591396529950704277427641994227986072259347965696258303152995076592134722794976622726373914337505872060671198149493682722892267241821130718911223415412204268370811039374252656280819394129397285895657011675139019920265744883279757008097884830397931739325811537700121039380578764694765930477268999384074703668540453377271791346526291814325620818618785464327875758955897949050546265675611683861462662646489481134639052530338436249268864532285914956087711585784700529740623000225494525478863017749588358451066929186778065274860895411285456686063664687912113096866351241017551589819804731453318753204368067434898339314813721304275664273579334665330131603607949474929823950752541701666582214235301912327793008489365929942621180815510215858190045210742868172138990402229787745120425948543876335643920506175547111791799492566488811408151150994240753671482488312093216137814664065558734531401889269326524971698818092658257965534385521145355193312030839753752639899277128602138614633192710939390324621990649904863542685006484429572731643727759258999275744126148560112801644814753758571253133453266298929931390735693604274773575110192259434187601578148043913250316766220539131431798248117927181745907985949445001857413557541160859875762952978747963954895035247673640883342631758389118981728642634129755640610029969632922377278772737565531350126138720770380233900665695441397466244775100536180130991446027406333034704938859766393350551780334844431583636424751436161024241716786811432308831715050722473347871329249615639708529562374848059342979615936017757882203613826259726380152207128371690660504962765774490963756724072512332339077329537133391739724209732524397718532326880204890706769755637297394437897465090594751215395614158902889651773119551244171334393947145040641799980754190637735589480179644231337555467166233440562248441129434113190166006225781653469816826586633708161180377843951553146675574490846176036862465023252133834103389830913336770150985571195849372703875570884988332452393939923910643901531205840)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2535569610030743232707168851511,299349152539421877809487532616009884464739131245090790,20771465466279922465205423906445288,696981372074324498775601407787229225441258,295005055827251350549714928,2452268259064624104423426539817041062443904025584269154292,207353663302213750446685795669393263816178273516541294187951577077,1043041999251267651357416146452921462865526286807561726496657570058735141410999385705949845503]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 42155960931824695049753091474443999990801059766158241652395967841768604582549197812980672953902803001441723205730381811524217979082817164696014941948703297109024497603978321848403983340481014279241978084295475479196200269915798280583593259496246042310990854594515299477502142929666421461043556539859118024904631617209132613573814799660731747430291056515980139000103655989078864446549632600895384510347897233684919422268356577787469834252060190444297620335414926988652059341751941270939721859943397456883638079194934806311932925894695000057934762474861225003222899568728965317173373751440459347178825028912619670019039851960835606379821272941523571740410934204989338333648599249248077194465196685047840564238074173189841176398435396010444720486571052287836807831860471433064838380973073208775929462688353954042973785560474334361364380102294858483977800979293614946606236780451833281955580516804156645528739720353331578116711847979130388429646179707806889783751178244111129384041157681930933935775549936646581422662591983154457982743283136131788553824387262378059033666393504354697778334772530835436211960463206167605818814977362385541883764863689278296862188734717400328501862491334209813816940482049777814366642019501391035053131877939425845905626832809610722783754315812001435467739714188473777094590985469781106314491915568054706165565708407645610684897706769366497934931776831595084586147305082167170608075010350121397192989551015262502521055977353036884262552193873448970895151697401706089941016842979089500199123958143920920663369706124167953465452944887414891606222267420586649842964015816773009075101977620454313511548771877041173643155318911105342851313515574694389714384264673454649015493685117854426857961010886669741724465563271388143189856196318284847485974750680321767640690853071230250150858252336026711147816342159987692429202777513336606239244217480877853017493104595519982862281906816232334546227466310629565084298336034599708531420926662524298916393994079702926577534550477319897138665637915413131388779665448530242072984512101511924297092497708713216508462622309684172602196840740365854557496069781616391850958960862081971866948741225025746143974583824039966461456931232970090744266018095317306973007588509967669957583486504726217417432189921290137761893573113916477013861475904522870048427966006432490253678750030907303938835533105636000794766938737029390445454247296888316101536026951375641164636403623741928635430513620229719932282379956939798314034317482844192000287436377381238036547129426026746056635645725848280679179690866027998763171209185355960111132607089482382911958344473410997416700462823346170179963341611452088528468036549799506923850480601548694329434719775396316985151679849626987880956465004431320687269077436194847771542814342850419884952088453412889907766421420096863383586607534262699250777)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [227305209928726561501763648,2535528496811518125377856493641,2452280241916727008238771075745748282396345861220963080338,696982703330798934589404045295049543506067,2139382853850444941245515847831,28558900518836120690606541751965882,10142403245063246333712832389961977,51425082706718573312909125770728395302278130139580864525654382,295005056475738919154768293,10304702164988674459927425531795879,2480578399218404406339102317097576772487534590801538558123480017426906,2480522452063455485333669048145369822570365177782107016408126164720126,227305210361142496621648383]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1264626426588271110691705138794905255651841804576212870052586340143778459612907423955293991273672115363134158193867922396312313516944896613694242609646515383497142070094484181063829873031095347383680388528056555211219865166942325960727386162123514592568128955891001334065152364252974723889330793253473688042316914733229981735386191175523586212909909863908694167200617032904863949635543624132959667441276021510098843132292946287311143621721875798593313477237424576762932131567966313476132477674177766055561908918589210993578728489221842449830648417792576785791844769821217565806858842705286209001724362673905416275295523782627377451513343132232025278455838757170339024939655654158382187675394669013907474331531820222863517633773628725443587893626034627644056262207305152277809714662038298895636754684038105231264015251013939094589735946687440586098267458620928600904214802525910719562292654619555811502441413427341253150695300453732159821798378161651818763333699154543066247040649305535628020121565507565160384577487286539539884701628112053133507370252752754099633664242762018804709091591902166662563487772068470064617403773816655450251476093642814031401983820826313372169253531070766388776121571737338204737783118072324678996806238970309544929420353450635002051949879831185099734217082741882596059575317726489204506816904424056028387324261688539543316103467666437673849175526235194655776986718364049794258036544954115022846809665871537170691425952324017692399548147012082920779059689299130927709523213460266486645529354693545278069454986507323273577099671359241631580019451247634703700327641932302359786029178210879497673757618664892658066515177887911728959729958588408539828617871012106061027589421542579447009290049738224471346630474666799618948869046795411423531156417815575108178202644483383720204780013046904907769148718029896794103985390735565794156435658363933962742330160477696199628394824511224069723346491577911699810957091910998949404568134786683899885803933304396463086853781206991732903073477140213105583511756950200480947663028124050431780739016276784994526762744065524795934025463520792703223487756536220672624551126287169520080461815312060112510909295437275528407418956913446821488083592973565315710367229449155277375322802898601141010730399692539562090938252216424531175642157233198905031846760130579239436085133548492956401354333811348025974402831758077717717336616244215933063734901865368563152420039273941319731393420392620148546010057635697211548957532248155363971242203737473907206446182502665552996862635116457559005608615878991306633865158017716945068441354178973062322000395979692707301094184150903736507307457753231762676547119596958156012655425911167989162222986806646921327664574211804091885490457355043197960464310672324090154376356958406365946743585567137811828257105767699467172113978469069642713323452327381821262239488829931370478474044828686496)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [36012007784290412419769,1176154114070726064132913324680281995107118,299349152717849622121756891403200396860287126591659002,199126140515607721698483044639762923779398046147957899181750115327]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1647559856202317377707069105697845476272185293110483428526866887462729756583062303186140639728811731360113873785052152950201666255434414556956400134414154173941193442697189825671246426037863410273133798964556776173750824035632839079731548313044225467899832943996117703731410475456732081717828765014493915007008251274037375283798987130160071467233543459453624513642958332336204886417502565069098524724690744337388065460882369189227861002924509011353544591394329805599197058767525283674800632106993918185995429395645471201317925140385718773544699213124804430948146482887974678404407413761340498430598607910528740693895562319637333834446458985407861905225699374608671356976928669050587778464968322344815125696769184382164677080531403873415147325864160430258814207889754179498810844030618383503416249935222803224196348928848026692121158919019016909751206182579637066962290677644200985032080625288739133463802601988469583795274314126861212742640547261111538529567113314364752744233025222824432707638173083861540258028127777840173726505945047267212559402184943660327498684889359130311720672625027827551615941114955233194653688848508402851567712480366361451022839270836658718990241970674884829763577516860869794787879502093276364946645004964827526847304063980721632528465455358895819894058684563218490193237921520935202047665493160404296633373271422222252998075269947820962632284882156119176239887736905398605692450793312371521572627866701087258968390042648259459674156296554279561315353880204569729124070499462478407541866522577511977030525543157569082827594619811749825278269940250863743962066435015117137501743622367315244538263250656394395562150234539046020406059365027265666389492486980942466499669989699461150081600870807283903266637005238423580789292597930404304055732527877046238140635429557898427980452915938583075059354135796357664686637052155970550962563473792668927886489719572306964316663978535865799650898157804315444562132181410434606153796386394083512409791847325917737290385232627323755574778343190957548795513279200631089855966751290697792737354319576767149445086473530293142415325187894460023263446274682414351491187352179961176867484511197960369582461174373098973287665523445578720884843497292688688507504315396272757382848145919664416480591374176556717937691436965857814332427361047018602520436328788272456258807478632033155737236325291960253054410009611581564641530142773726608732226801274127585688216327173286145878232029764820911020329134547709377948838766688747604550195922634275507811146066962554082784578256498681649622053408814941142859533788973233407495541770625292169267401321145895834092950227478547561685841951111656098086821922077931618842183191869833072843508206494647689295659625892556594147468809657082439140912413841363073217620588494319779044033247861246755880926538076912352927094951513614294)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [13805123934924432300581199167566410588871249511139626294905421011135913030,2297877871588480788506247715921,261158969836807070031830099,2436534405707068896059181259942,5709518950208928896693862191479610937509829816,19797771156017879625717491373464764,2416724952244666249195367849153,2198845085706867772596064836857,295010368525626168585641243,253896265442083553451728156,664560880647328664751409592097961353279272134013377848,6277754317795894018606107528745059254390559808418248416569,5345955096275116910142360772721727248643017370496037575994,363681819483016975830622945416668568907834415464066624191091203388,36962542228673046308174339946673119921219282502166369496620422,2198847497065253061516075752839,54081136426408136608649502157369039976233057279371,19797969240934818338162183346216333,196324096711578356811243488332185617871245207560541337588216202216781470129574,6277850113387165890703835145504464040411108080689647214013,2965801491870784815630949005170070484443563034795927589802043188338114,766328893631932715193753310297226063654921273053502927,81123198933824880592662964514368260672300180823517,27156273680172707110389,59333415014258709047189288125437048573717187818564570615084994811983792015380084380508259485233864191]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1271748134960693317744822431870805641413699586264161265698830260794778730502242496380213478258034927671615715020031440192048452195145747695353587265859914325387995059512684823565199568908891286910497836949961495096196326421769523016128746769773684410512702321134299035576198275773416604290447202694962578974826740005964098789572456271563856233149737941419291354214173484137425456826321344622591516473936551913835605244262935715131972361738342511857748943227548812550006187339667881514402619089929807448651135266077878036817368829457557272740052850794775225183331617107175417661833794400121098144997800655445633931383735189118660357181237448542323372285252482678644078528742115662178807480549852382485424631568320991846072504038314136973850740404897256225071319650612147559870478654019924670686372634936185464281525662435495192269442640654800657470919312689651755656203234864716145136528934908074802412620946901261708629109487648925565966048859916306011633434537341508901720443379425160380233157423788606483839668113473485911695402561822109745040522393120321770287612289339288531671201938290768714109012057460576357370063894282396754065043193162009410459788823440560656709618419281168886169779652344056965212377298855120860364253162357993106224123668559039637349543240276126409590825570235083013936725028015730910779971325272296501367247261767548913501741889175953966564844437702028534755122054641762790278086544857785696450957835773086549313036174205704834083741161302847709329678725493731956392133302317956996434267339256841845077652409143276210700134007541180743756130592314459945566943837394639421617102064476103146891380341680780152711545438234746988482253946011965953839366486121540611447564214889512721489336910526386154371113577507263395897994795570599875396513332831557634474763235326393790201957906592858443526946148363069874166534403209854696253572329200679531095552109142225923181898766412550760680176068832514774345595892578699052307632820090534865498913933836012799983073571061616150132596353064583499588150854571225677662516154609005707726055510144641911009951748696338146140059876956827525052587053567353954093589792853645723559179638543459931766143142347890317837192512184371646703186943015200481842127781099798425487444256388130582478545574964275244548120254923132141313968842135838640573533923368054382864826258247813225685873346579141547995080785117122273690348549269695256887354853613472405769248032451149468002117594880999947743962821434316400689351261620888104307131937224284235048033398152869327067600129754242206071846292770173869694853244471882762275416022306584407408779135843691226297670222216589988130556973312274786954984153112372250565194296134856390282014222394225081389005916948164349942216658106876958350726560307689745281508819454398409425221855629578160558359957314963260585285743121366231667540212289680833401023519394470285690935420346133222)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [196317691837014085434476610144698046364082168343976295343989207677136873610773,2139382852078620761446905831032,696981371668587136329390731617318590045868,22728766788543378644722,19797771156013747356886596829601608,4512029080648565092494725060202494564526371972738124767105,115805452366398902231945685717012640971133811093827627747389657882101654380463,115805894361251119655004265768286076536050034030068334868872429153729198317508,121357919858442916297221403798729750325442866095432809651761735855197719511578917665660887,12008543421196725100011542805438431,43749954487223690961416739612281666081631711307719658357019838327412797839374494105309810384053886952,130277974594358223221493389057617977328,36678804545884090811866565522309653331028613040158449216182972966196685126646992696583997142189592122705981104119,7243084808656007280691037309011299960462704694910879748916816451698436260638694715826554540548095]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 34125672845244740481555112978875565712215367445311145190711449638190981822221718184838693524501763127995967126146032152796632249300221777739376550906797443095515028951847819920827664687224693177251588723576736384004827886352981167975947327062352035810555766637702619903941461541678949224984769555067392721541472863891394142161396030936328579149493594543542405658208918400703444031051682478094769196761926397368461114017207902342577041309492847208243178869635892807058520478381507915690958729847280625375386838717690247021454533768548596673855486149654138382636730083316053065564264790189842235373350096111904579191060455576763474583925618142328521546422962479127001182666715122601053831778582867267889697527049651812343867188405720072505167931168098446240660518366231105558068021344746384586472856728352108165764790004196828659951239353721413373866778460095561489771018370859317165501068516911160276656399997065101034164159550461261554575532426506695194370040846276640089692840561434149814839537883968199793020374086932676362050952327254170096014968595022982746000147321635362823339475860813698433965627864260663027956076477017049631019637591473019257020663261422337291206773710996163264872984702381189848998201051817175243017313004224628297615090299326973714402052292667605289992062717647145226742747331405849596691602436993160563000013530211035593516748321259222514175967199638559779141493533690609811947793451682455512129488930404328775765205272051069684921139954843994207763104154477338978236418182728237496069246606758210392784757881848496770102878622941424604877042620593858796247397289208559942636150571988013812493304841758651016994593629053318270442932228145929282384326488770571793917351492178870412881744332106628459790686667874025811486792395905483798341548211011226288845554035904532627431630998786325024083303215728183844041843237961672253483979736159217040980872524627553003404940129468083838974302647321394253387300007847342701279227017846188499211081737405433280512611953895957015475235240435469128373615185104882191875142391425025888192404384705184884964826188183838051412112089116059501539300186407290624940111945551230888502783221483854853963408459961398346796506558018393324331973486022931546497932402975135909969182266173613810511468120909572010854954579684399483496317355640602634193090020712294372398006769129042455149578659294591345012172212411475802206655468887674126653803623073648804111833669211228604868168233272875670108433876424102949718719150631819478233286776843969944572072205765736711012460627071621828279255643994567235813428851563846618248710752031329004647558606977249345804114560741127988421778328634906508568722665264499803126257319401187577830630111323169126553329729388094810593506136222095109877461518956192900143237153419346536589967438660288289282031947265064961772940582479139883004056066217067154707897988212)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [178940502578043981342204019,1725635712838058417985588559560258605035399374249476325849757844398356,18823541949264540235793133170352410,294996200885657632695411009,1725635712838156554570155688267287892386921204693232786005224707219835,17039175239502735727575826860630396,1725642299074696285288789198328603548394230587045229778308329044861370,16770857368008890353983563540348237605952577983,1725635712838058459889763505111907075771450897890743065424655716606434,1725643944579253606494831353297786105744735569781095411888192393470451,1725635712838058450910297445350839546328011285681900192658606172561914,716785034017948642794694471660543194829189207738046670908362343342972698026701057993100701539892115956223]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 206223720837559638320078972991745472223148229500592770789037959715583952740501009619035578253789332083804172847871297742759174102437074250428416413695037129000765013069655718869290261816742242846816511539918759905195565463289958102448054595476215467650171188052436619095382779400725514965548255545438028581088047974431087007128782571017711622757830431333722885491101578715523610757488944918612435569834474310536313876489312612113939145692310435128238085047959793854021539242836883354098660743904627446135126098324740722260707871385474147411019846829760251012849355380160375369055849169710808413062692146483292372262772692503400667824528068346572650983209429138488585065651546481910610635873330522084188323541934423883493995670604931778172990625018839722980541242108607922010161280340207154380070305539880257470537278752440309320170597551991983303331170115022465901591499776239530624136419628415473983713717222615574658582554688557735701773531392459567798235686050617344886531067033233149816178508077056978385129935663782892280766685402181641396234049789158696354005675491160720078527795774276050952574857263471941567552953130132883554673992576499913669550808910712415973271706912795137944880866104255220699163475354269243831420152332503939380082764504447410726998758803919241628026541214340287013277908389394613435069568272197701012407953003636707202092992355191496693703535538723426417146472508957241511917147884278709854408468524334042894554023583712659089776874160563449033730680000673538498474003274346228071431487294997212397920543281831889485935627998441452822411105061703211347699332509507662088193032113821919658587319396080136018628508783478097762034099648741239292310569005396446415618759292735158236573953513516965858624851944743795009811563842952335118032670936578827887124639302615832780901489714043090554373196862270078956856985419150121949344602327463410042623503036641653243543687167170713647883514244216558482711908459451497685441066429181198643871610789213796188934660545437554068603398412373398000956844308419135256259755446132023034943747090003965372004435582503800324733789583832957210414066927157690410866714082339643163310500235176047364842867648581589326603044626574351525016429820721117042547231794418461465991975315253198794647575521814621243323794049578164832976240554433114015445938733383888522016587645793723548768657754042880093523377529757104685930114237949246796606989663023808094272037584423998780418464712443648874863422538993408053489521074288169005393883161472801817809958608102667840561336526917115464358535349885697607789872358547301126504397949836688069316961805920621912839895369396214901040621105231416076530904785358920044010140562871340774862091913713959464252016107758448584637037364373630598746611835208276262500382601739781)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [696982703574168036743981461126198185714319,2967210716268900251661563417537638000734775551028271407877,3065353290071166010204445466572602695190282241396804313972,3089873218725020231938179019007007642128182067351741948886,24307390199659145670414694550144494622073757168650591872115679,199126140515607716216781447096623486231131304366223091000645411820,2198842661361938574202359800814,2535588959042431353140838294511,121361198512437526142680618147280950804705081599093512293008662756653406279249399640384511]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 54639570069987583450422546718284847470067250986446514758208764944226364247543597549818605826524396152275872006109306710287781249150074720825380359756094034680929318958668450328419219078124584863907269263959566708910883052040197044593086188261710975702024884881503451054811221018849315069638569434466680380974505009953187430048260107582853265350483661808398611772695443056787614913041167886431333224386367660152841155911942865054825268843105612163932847122393602956626922146463939701007079328273018491029161350502623481786096358032450850737060645190736966462964038823933851706699432649171429199327172679592966059764038807827247611145499433122024132764843937080441673302105493235272623278803619362954937300598021716227103989060412191850021800115959935268467250633006638378987928105158515624803353061633123935212229073582451494590020904786510176235438914108155112622624975223296670564360000980078450947686516807469909198810224512145323086541765420682140895632946053195700808855652686745733214335796933364097383534573009168630079912436487969720675318110820818305598058211349073994865911406528804387827203885852109387822504302542714449123128314119806592976572810560147108410783546012259901111040566211446976213422092581108859356653169879434307225343564383665347402169830555001554487737974121006571699128446359029141469271820954929959933312761395830148583063946453954626293416160458762046978006238544990657769268075461322198726402571388159862344626701895725504650191605470391707383056874379204345564900912719039765202298065394702192149858353714278579047592763160254789292482138783057812957042260742602826763012207181305696409307792262408553243385251301635321726144775003793956620324222725142738110815989389589083687665389564607957144105392796571095674960766639283491089983392413972807427504469653481458829604810066996478138478335034024073991799083284636883719433061114865322265052526472510713954892835831107960072551227527974172090914665363064576284175779926166310331440031381679556272088631860547064213945854558415698562407448888912413882277425314281206591500080539042201836750857503416527629894749640636068158352555416561286610303022203857620882910704627317470988192854697494050752376738399220853092434675146395369798917776346652222402876163555603280720278489769326239604828447878388258684061967101392476694312690679337217055960390631055034259318380294318210946688284207261772612715537058433965838653200823692491205510527355421998612195096517301567611126064546102551669057615342998763074710916488197868142864029434307277781212205345004847795574504183440553301054170564356463760574697877143154557488014127514674618550898927684217198363117142398481055167923186011017492689119599774653275390603853176203779297465430684583970816451116975107077355705848138893205218670334707679310778536037975775326251307869765872616086787101581)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [362208339388293487751412271984327952803997029599962167,625316843180730487665813164965439462619855265350628489022757299388,170161143768246595071960188640453223616,2139382849865011472601759638724,304443856311166160153699890779347448077576599875986514603525170443,2452280241917128421652344626962295925325253531728070731037,20089079741780365971426942089863041050610894484051128469579085,51424469696529606570185304858401613539635932688735220967826908,422914760311291741968986758584406179968916672062168256469870732773,28382461457665917397538409299782214360266028896791788993046062013119620607]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 72811921683592244337684715745517047187045117255036785668092117602771294091278063947499439097880455017562999535957832897143328158380166892924875024245142067135839638775400454463807960431997558886115160065208343995201878080083910176977754987439128274425696157223105128459315021542958432434709034110646125173090349337434569293363693919913588019210937623158014224515150714385303259100109961883576057795312512695688705164191111013051527491290912814572899289374121746962907029677493765438137396329397250732723328934723339002169391731697653796544200066549037695815849312925654845846230665261813940712980242894350217131106911927499385514744737140806122872275080186512230533704736856793380414069191403333275573937270090966359983982674420578970671652276778239849693852040144113021575046193195632735964150388823445824530585378364316882114639950348660523387706214416333621325858856695449182248001090877821281077148644256663134106917882128826680109316716420552662213423298592067987382416367567458017607203100551771001072992119202977554673477071782310545939841918343326163151013035679201787877341955972205959242807704160265443933326193779774303651601720081349612326937108419476975384668712063209899508389421989757527465264746772450226047714153420770931757844324635677581173678998003900535416273706661188706545570748402907595622648871517377058071670504579087899793999353978307666856578220692409884468104074120432723718773888377495129401001116119997461844620078477620856542555322021380774651766796675548576847273011048286200512607281489390359686436952465722363993843384446159977040239260859614914351524275931230758836519838894827343229064964144155171567079835706347007717157354917768977832188300538954382617563323867688499233999456803321104901410446075430119753785782602843166473509458630023290268040114810724545921143115649035507205081939618000043076441484705486462167716666717473521070900945838420316167298676277663213404556591659527599422523151350985038436156461696250478228264099710224081834533321257661483972963144044201350244203736897719718547470468372676655782949030215978592174958253906781846361267491307747378664115073235637678588115786359118955803093911292118935553317547461393078145610416463296335400309290120103492223010397425321130804692787573595528790610295201097486797896981622936109044310953745338640375936934574773747094432704666459567064886507797501768741662072029056250625217060024635403018860467216069682384932443528433737720259377189253903646429360673593544344440742319712047537447903182476367524835341881801490593561084917447606365701064747503398000188117627375036051772104782374547832969597275007162266144390014834432533448251528671825567187200960729797179962067607064839518600197065212826416913983260493753025501111302181209389766547069696279151244505510427969978464957655611451326288187136421940709729406008002764614915745150905963180578243654860)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [299350615468328684142389991014033336411615026859107926,304443453963632932356473629380303193215328882621007182206433912535,3367308141019678125708656174824,363700300766253574725089036797355295505152479591370550997259020063,19797771187438735099141446534194977,2359219148713592703147848293285954969696376430995665803666935620462377,421298180736846913463334659652622368781162748139234335439257495421,261155133310233358740514708,19481275078863485691797,1712162321522712427819619285178542579443038776463273259981005396535200,232509124611685084011846771075348587559571529973932128863301562922463517894577,5983413378532432612618279117370535518798452196583221782455,401523200968021379009659501170360982873701013349432833623533709288,3289416286319906803969875331469271845161366489701331039040516882065388,28383270395939845502875128749700360474921165280473615969680522249163401204,1904748229909703602490600857767021564423081387510308285167673877195175528227432447]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 312297622727714333630480621659239387581535390648927520468789078636072929929057806917165105623758467173606765801523800034727733571432708966456130935268727594561779100287865516714689221888255763362052462042402665593545405522164834657769341405224343877555583353360380371016434368886386357386498743548517760097842525417987823256706405457011783401505496745350215112678818165799799175918016232820737167321780611223696994707816333682511013798490788947655976710847038749154205800195192593250998155885269920472955474647708594053952342128762816054609933426689333401961474801448220118785867143628234187315521943391294648787145241189773701393243113348227880941437037687731319060105346414880293795237215988101764129955054639513923875209420021316927760079517504221988758567891794768987193858716937677166231400573892696438027689266871684994722851441465563673732072168780462965573485743816836784138431292193201613150369423123796575112646640787732137198453437434628865350006344926611335104278844649525799307489460688821662813975871728518289515529438683445589861459137570676084466418975127888050370668259943570125457911752290341312038958852367136031050919661042994340970227811456891452915544261138953823694501550090189261247839520439426995105173717998946900115237497245173783447033310033487742869580760472340461021362005766320171953104219271028291086444202714758705380037832893915986787036955912196044297183694369742209988009801913229500195524552759382176057925147895467552314975656398738973272330282168470853310595470005607670113090408445691179861665298781538537206222788942988735419728737135835254702637223729562658439803536975292278624137066237363122142199250783529116270858933284311563959923106180238203536418548431671499080155383673932835986867051864003537813977003541739947668823449764982020234184368345096109402120123938287412568526540705206623672422217066625578637850344781758885861198846682011583248085177140820576793839960142893153297042049487191494737220978181180638124927045308504310212987193789156571942432900464998676512661984569596444892856225957116242595407431687266919781929883472333988056879237572612146257776123245355644908322333599066568758390763093792526366160269131693622538500514486758078096728425258594747555473076637009416855934128168926940500789189758491396159146605736796098859478163107638896716630204671182340697574177350347653410286131957398635000539691355290864104239048260595416928499784167016828016342785427473637902895749395215787196927326483481392778957323410785044156935569554579046579359476186372351530783860474356372363640002112762789240336934206466056209495327410992227023264084210488835954662503359339793182941412904003327163352971166698571662057331804770816400757436988097296782863772598822357504087396914839943009124998490023592180001375039592995137571626543104522729005413508280185387694584920285733850421141)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [461828406732355221535451217,374180960801308244457336858133939743301018428992022832,733359603191750945635074442622293458211660410753804594,2452268267468258519076782933486121308498983292136021453187,28639673586992622737728202538314118,67266104117715272005788217070899011797053273909639202909852742740019966145731537653865220790622251519]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1529809663370442785584923731776957117622031169282235162379546638923280016169030068509015701736019084996094324995019918249686718419576185430819303615885676058809607632123974447128748564631315823553046624104889130576622161356382069115512886527737243819694789924067653286519110200348898338352915027108077278163928906162227709431183881576765995903560935607856541275460597010227133032347109387317764659787568045548697661306007347317370085608523801586905431914138174482255882783654195665652679930850712296435829355861130484840405368747941605473242177292389663737694652891877556818755360067171843207926144644282231714692820213229125407590605043258946698248331031536582932885573765395834214494610747781509800768110127838563626391467341156815428921452748854525436088299550452730385247054323333900289460080418265155098393733024627208094623287373210236605854011999537067187651003298747680865938232000475087221743062084129478099784941355048110074958888700661617850737802833094316929514533856993403944410900762763264583333793318476196893023495805221137093172641532245552395095660562927273481536323865666873395531749322126192711269956580715947294540758538456092499706480054316058687255417253548995208783335653290364924582127465540053835013189797899166527954959860812208758783009553592840168281014277156210338827604533087918734204171426071489570738133562657902273428048913609448185846487693192026999304743802516868410671899290181711751980771491362802725125109919802078948461874156980256404472998730571678631564120976395817933970775445067157291169717244043711011990423644712281377821905189478789276169506768477829515140184000707058381543150739671618575052841826612110123269680064266607157660210359996582854255026705663843301848359830055217029823230109061416967868209060981333908189329638070396036841472732842505915734153585794205503100627712101631166027061505346783878598336996807434574051745067727919406788945090347685008940519810754169865748295003224649567660889767647022631293957618233529157318591207748801577294959791880016442795289148752692665051351093915538875193011788649455577911649572545911668472452680937320167350151340630359242144309382532165246280796559367890547723455181598058552027028073898844297570240059241137304076161343901773963059535662620587999066475306819235014692390954800021514931963006039951280077483346983325528778845086509030108746940593368694690111431615791488411249441373912975607193177056894136881050916315147151678454901440937887128698276926871787142959431735481953953622598256323752497341216491552364390821493051296153767741900762549282979637163274142149926804878424925346471777607204632975970331150165834371681160442319504181766019378328609839199141511285749068921825380526490983327010723049300480099959404211073480226164641621047647731172125617103596042898513730178499266697889528)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [36541644597097397193540958571290269099697990167170]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 131 s45 27136 (Replay.Compact.unpack 131 27136 33903571679160423773084418979355304979252331932456798622225634804541814819773316869312960216143200237232365185722191935712097607664185564914603243670665747091287593824150165484246375996591142745696129979555833430408813939652591045922311196578600210723632126195062247866795782751592647577456326062659920655407085074847661976118137255853079163641211440600397594288443901247398413715980138717142997973195328210636250696889946065532781451757289184587037525676659903429019768289160892668260284663129592922360902737910009054764424107492821678224103849290421187276837483768270702733663725996571274443814604910896011539517374246826974433708051195217716754473113276073063179388077366371032163521367066255590965102288512598940469447631490297996)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 1272602360386596536118053179392 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27266
  rw [show get s46 27266 = 1272602360386596536118053179392 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have bit3 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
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
  have bit9 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (1272602360386596536118053179392 : Nat).testBit i → i=12 ∨ i=19 ∨ i=26 ∨ i=29 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=92 ∨ i=100 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1272602360386596536118053179392 : Nat) < 2^k := lt_of_lt_of_le (show (1272602360386596536118053179392 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1272602360386596536118053179392 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=26 ∨ i.val=29 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=92 ∨ i.val=100 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
