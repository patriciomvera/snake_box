import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,393666775060505,464035519238170,46981746715,49129230364,62014132253,49129426974,62014328863,62014591008,278079800105610851337310241,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,107764757401643,138551619981356,107764756484141,138551082979374,103365636231215,244104199245872,138551082061873,389274098044978,420060960624691,389274097127476,525614076891189,420060423622710,384874976874551,525613539889208,420060422705209,525617834987578,525613538971707,138553229807676,406868431835197,420063108370494,406868430917695,543208410681408,420062571368513,402469310664770,420062570451011,3268289863133344099724308058180,55572860997,58794086470,63089053767,58794152008,63089119305,63089512522,282920816622902522117689419,178141555494988,239715280654413,239714206650446,486040249208911,521224621297744,486039175204945,521223547293778,450852653797459,521227842523220,486039173369941,521223545458774,208928955142231,244113327231064,208928418009177,459651433074778,490438295785563,525622667874396,459651431239773,490437758652510,525622130741343,455251237245024,525626425970785,490437756817506,525622128906339,490441517404260,552014168559717,486042931925094,490440980271207,552014705430632,230925093015657,512434434576490,525629111111787,543221297156204,512434433658989,525628573192302,543220759236719,525630184984688,521231601340529,521231599505522,525629647851635,525629646016628,516831405510773,31947657334,33021399159,31409672312,31408623737,33021464698,31946543227,31945494652,33020285053,33019236478,22281818239,3664450022650534889795930886272,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,56645750927,302267762492004626020765840,274910391472273,266113223659666,266113222611091,274909316681876,274909315633301,257308539654294,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,266113759547556,279307900129445,560817778692262,547623101763751,547623101239464,547623100190889,560817241297066,560817240772779,560817239724204,543220759761069,543216463745198,279309511921839,274910928015536,274910927491249,274910926442674,279308974526643,279308974002356,279308972953781,560818852565174,556420268658871,556420268134584,556420267086009,560818315169978,560818314645691,560818313597116,552017925607613,295011697808224143180173510,398064284766412,398065358508242,19797929666750622442888318721102038,468440545136860,30506893365331175986269552153202912,2416735833167861125340178551010,454574999821002989960433892,468433028944106,3723878398533656513547049144555,36011917996005155180783,345287726633205,111413072118,102286266615,25475914766627096899847914417197304,36750057930947762262268,86176993534,468434102685956,111950074117,102285480198,3496097431895766654288593293575,109798592776,295011403236843491831714057,32470161148251430588711,308312981921943310526550312,42789360164889935380605791635367115205793774141706924568088939,141579090549694678990019816091685097848,295005647095979992025796985,696981373615926283982748220930853237166459,1159815909783257295628589585833954167525767,297431763849446150641553800,3723878398533872666546276143497,3723878398533872686337485443466,249909873983393047769216939650610631052,19797820673622551787526058064613773,2416739461273719718727813075342,101210689935,33207976841616005435794,16771336546733791791863159814881750127122059673,4100212171066779974075084870043,2828570663971066269,112486027691,101211738540,3733781915305948501027127824813,28558900489821163078034899139006894,28558900489821163059899554081837487,3477198968457204144,20284875877634163164006128634532278,110875087287,94768959928,696976719776319439693567222224401157886396,3723986006510153318635075801534,27747505070471363116819264557584832,3763492480381300689674971222465,3763562598521722343127789736387,16949764273098238051742470418896503136633885129,143573906099076552951251240096456380880,3275988991832838636341162286253702710575300570059989820919163502203391]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 446361676312435203305714128597756905853916451728714136539563066635071725210929081022064984132557795311380980991790981149548137249331385279647539018364814677166925270059166457582406434754095373270332652084693599261758885525945967660371367220158952255458964864625232904361365766582368512345610838935656116512848197765735958467688633411276378522163755527717583926269839756058395052410436583554552162200024266355221617877418490532178059734333926459074301960597489044115898391951267020918753541475490917352938939429911513227949324790141005886816320570608433806124520583728455691804989324678393953400012395262869830769969666862019379797121144116186523225920679601129103067357403078792503673147825893242490463837040931543813495322362699941378961214084835299142756856365069996769184536642289256631329768824706479936071024115299192310582534890467764098534587230882255344789703304508242079343983837247959444518049083600780448141916159659983336492527104899998453815981429446502685405993958285094622133846049647250950399928877104321431182122080264013893514889448636867341816729794319157993236543971184792813806672710804681245651701905424191921615057431290498239095629978943229250731657335347184778006731845370541010916852755599092447282172777863374166519254984856536749233151534927225424767133201787926611532451245364887350930496466415357240402689565265782314886315431686080702297397960509220210425505511959086853545874133192441279248176244153935457469498064990515650610709888871505031243311051060694654438780848252500950768952741430216209033846304550989072593666783979590388165150281250014482251791161650158397207434900940732361491106428996512858189490133710466845763841500877993704779083665440424949738994994806196617068159469502274920008417097033760346988030258576158952662021472622008105993020526008434392017827836779016120521984027082542165177417994741772257314178667684358692758655187893688531161068928461054574316671247671287939877875054679711552339200004150700979419455279951762161859456886062038913203280761610322241818216274329849887426097842386960837958895833602115745409158544601718780768821100696589182756833095042730139830209931123969197639176779322904091075056400585817808283830857477860857466014684298204408687798986684999811193371012240565749704737564422688667175079137041862162347620969455955952100586782855404608343024479237195121452940901153039952406946354537214377626979502411258182156150022985278682249125109145992826092667779473370308194734534611397547404912645589610494470752993425040724966259462785045497939801824501103529611452913765412493232237099504028002707004534701738367887040324646680892625360445680131582778759468466343043971432533941507705027443650023712896067932242408218379086841590970899041935924984471993202037749225781397760032202420870523833086330012077274691992615491395652203793913201762704779557800032594798030137576588061599457646721796443618523428791295036099937487253456260952192684078620001225441325356383877342174882934407364196512022505932347328215315822260877161223503508843681868893192102914321151879925296139533015295587654933486541466662987503685046981280258031294884723760606361991208341521157482618711381494117808001359612678960459345608114809990172474144817669266992912668482360790426280746197908560758087883180771884293512596041982876215612165200921457652311895444561015389377986895085645746930249901925497889668406297010795401156336133509034772972557192903520503159986325697591639046000995279060322648777609584933089656429420467412786269630473474322636768384063346567220661394163504892447181264288206400026243003372895440722038113467152349510351384154210736717989163354489500780260356751657360445525084900147789597165512645491970446268713705365252503583030814339622721640960242668290467413354348546)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [637615539443058676635619632851279628099899311971635738,32470107067667943395868,30506972598331164416485742591906339,3909597323735077412,3723985993964926163634930586150,3050483746679072898637832458791,23171650879269461594667,146232362090591979492986958608155677234,3909592900726428212,111412286005,3773395996563080669823899800118,696982703574168056091517481936670884893243,1911606726309908463647973577277,42789360236729683924893633046900095424008958777340384016077555,162183665868291610893845926274540933916,5223331519821880265242261633200910996030635955104986501976,637615174067818147227969140173877003390188559740703610,2179001770811017834515887461243,2228558062140731386156382589820,82218968284568326028752919996924089324231050892175,309521907741522755330184080,85080571636512317136627024050283910034,2466237714718169757560147809187,2972668251002508197,257530126738967899341624273,2535602259293131206185735328722,202659680013170427607854396057198757867056568802466758853761081926957086544895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6757485909740838870497548450281949992774331350071389529205591906327566386764288006987540813729821124374283489051399337036064904019595452626838244850370739883737125913265735942306846449856649918712974172396648893221765008322370051886812883310423539745608335958174875041622115852897898982918354326153155749711728390565568124253760687985498731216170133709009208081115337860601884788949145928754163847197374266969301553504897797707244610675705475435284440543578082156789729735044465451468992918495878935639012568461884875644872236284243965465571207214791436035638153453032187939283494989442642892011906959780547531425296522948994816804972569350924710005513464118131787095502150637187497271107918643550827718437272656976949449748873722049527945258582081211940714278751396984422905263737508348165695757905861330920135516041475110733820579560781935864650546717587298472785165043430080187603981450839065457637853317858130315413913119685823344963037552285801415177222772029786313176147434035969410349772634459505999289867945250768478739644556446965634997942100434770677779151623310788593347318631511076079084041669476550721212233443752747166679767766008494067944092797249691164488732313497380805839926549820915420180066828674970407697470942359635504342383589263370305540776578170350383324818100118718777499755034104587024188754396767220581880208890013316805239612876396887802549948343143506011968119338230993946834553661968702667264280262863280340973505730215057260044614401028726499341203594733506086212462148921125160527267061766330837387646218582530517201194605158089854134701791868559616522127277152649097443159753280039488239344460155002682867254446986497550507488614595252810013992565465393978800766905891777748688269906611523775341840713833989019691119057257246088626909639682546015735669570103325561556473706631000423376513967638576550484590346764456802569951218305813663358200792444147728239476945532515786613331143334343344654407650378251705844411823986713423898182017324232848942888742533784421980281352381049600642476667607823390399765030764384110872275300344289264863748673688743562518785741295690130450119205709673412992912651059749675347573052815730886302939166870409931580088849591772234068107120746633483759965142565456556125852715315964738842934393639358419522528450850298972753966766879714648708615615372103086320836881642680084150310425253842383389542513745865286270989367415131971950847166945802240775938331491256328029596701396955431677218624050039240956017460577852776916069778256842439097550842545926953173796337722653253430832645942067454426446196623059631810473043370078136162517833944381164036822075343331784006118786692776920261819154370725310119043945351999402468153245300925768438656955703759871225624182969172202142827888561010503334588526027931773251581951934256795141339912992682973578693823399035935038981027956517728314027849886393901793892474871800144377575785488)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2468265072335000584,3855294611787322422,28558900489820572764194748761084983,301055737060873274921718841,3098725050708694075,2828570663970149436,3109858921857354220447923508292,2179001770663443881926211048597,295012731510465797989471382,2179001770368223919152820294808,637613710826493975890714808602117138004457588901090575,25962752096817538851023880478266643,295005647204097169408267540,20528185524821359583308699024495934,33207976830610420045121,30992789678531565498054730271528260,567352831907144,39195907404,319162319768746440194659661,319167042423459685991585102,29517817253581004346703,29517817271173190391120,29517817271175069603153,30108185121534821668178,30108185147923100734803,39846372388271364216149,3134852824983639383,3711313577287062873,3711348761659151707,3711348765417248093,336089347386791491111818590,336094070185633119124133215,26861305980577678693728,31584104822205959607649,31584104822205691008354,27451601799733551109475,32173968282603196323172,32174472690159508329829,353021097515452191935173990,26566410312165588342119,33649960036470056162664,33650104160454225040745,4143711926126646635,3351060798986622317,4215751927441757551,4215778315720824177,4215778316257695091,129756600833396,402469848454517,411265941476726,398071264023927,411266478347640,402469310535033,411265403557242,27452034198080779261307,391706724319651455163307388,31289353326164871091581,33650536567599693698430,33650680691583862576511,48110946184425621394817,3855534333513405827,4143764709665117573,4143782303461774727,48701314078768254817673,4215848693592888715,191337842972044,200133935994253,472847183615374,481643276637583,468448598136208,481643813508497,472846644647314,481642737669523,32174977212080062010772,508035851195797,516831944218006,516832481088919,4215875087778289049,20771713134087215073809799312283036,3109936301521524854325854934429,4486062474086585758,30992789678531565876379095108883871,93547479530522019664624067250888598668719336363427,38223563444901229499814,295012731618618168333964711,295012141214655424519869864,2535609513438380711120368276905,2535609505025602480425011156395,2386981745581888718978416481712,295011255230437562432755121,899405343495602,27747505070471363116819277444060596,2416732202847186065095292229048,101211411897,111411238347,102284432844,5709469946223156043013043959928746906203985360,104429884881,609134273762771,101557443197612856434628052,220755286208491887171258501043898129778160789870860999839616135404204965041661,2179000561737624267297036572159]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 36862358782499710136961750654551883815480602351294856475923852100344484104520859883973953773341129677793443540874668669615463031703737501460862224588089322407170840578371650387680726275190455382810827802436917559266058303500361505825464630436773772853072851624657718748065810870307083125727604588864928434993951209305541031057454658959784173988978313458592601752638964540035594624212815152595992666509800557294580186999174531860443147232489156395495596369490499666980758550250110068665202110698035090419800182023654490198728544045871552603082062500525485541027719102195124582386192506608874362502019736311527762782788202447924052281691769807516873629359844938619563689462221797426172491163159780527612490903734282789878661413254135760251726226709187493303256280966313297287656502863344673382732163742253782800273237981786768233501552544690256754226805993358816065193851439365038644254688179530325193259564006068715292975012926523397355869261530432246546400884205287204922913178091493031384911596318964222984652096129610484475014290424752310175711497147857631366277997326622587160920235217495621605021529996197970975528055782714036263410767431871800572367571258346180086417288349293096297959741230183972583077924030421538902106887602125950637694364649319644750032493994790398347527517236503957065186037186577445014205832253149337323343188627966312023185965797212161859028439929465084608253705962575246752459080127357605432707666717269044431032316299006618166372270028507476646093309753891455254640550895563031731059249859459175904991911479196663294806573982266566002447491391631964768271880950648474996735036674481031056209444219884323139471656983101189089860482601097351861822996263576664911542207661459475435244692037087891842742271010902143082351611809178750096075048688931769468892673675577675513865651400321600501871409045944275592146516401530547762267917511902562019054567925877880284056401184649505265429026916689270136053930600884146370645710726294150808424392943979743421250466409837643773295781831623049076395879862618075232907667182490590689671243821187843636002312039150520637327321601284377236255832308601719440676755340905458264892980451347542330760336912399372410044181480731473634016020848151992986356870873915426896492736172537049511446924763644526508162722673154371246917546638502610881856950387135387155811161081775248975688676671847936260021528375971868436791169325670518175408513125805403397001209818026615002772486015181825646123108964655141638770329780480772512053436600170652628427454029496192262690348404748252025610575694615891789119535652307975128465685678864112091045920573870920765034365114370096290696488458677537208746361250863333685262955589325150359081847151217540013996816313457514014955298630352670463558553555343381713315004862716147743745836683029937146446312880161413688398794798534064474507121858349300159624632922362924274423535572986035246838624418135394707130574397371142048726860924853605170233226583180077942773756244612582546738638050859902763847273104668228884038485158604442277498758225193724448707013765095674509138433563095721879160609341426213935463264904215754412222402730905676188433794416342767181353657585212)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4060585995976298829747195680267,19798018802064361204413032713819662,4035508973682333199,401547308005922918532522605742806316920798750030014612651997992516,37635699906033354151494,92082574920,2466271571725857736330663040611,32027385062549857801833,2416692306082340262381890442858,2466271571725911845520245134955,1393966071681323238699775541481266995041998,3050424501049752422387882792660,2466271564641623431916009690837,301058098604371898172446434,1916635794394976446887844935023269713549029,28558900489821458297997672529565414,301058541002038669656856360,459410703171527897864083242,3763492480381300654490598872875,2069121502376488532259658396730630276781868,1125515574950397639794460240620939908481007801532684122,3169357424292756897252252850011,8631972789051608322764595488724853165201670619470664570718,152215024104507052174380854883442562918,10385851615283155049269660640614252,393640733710190,1808427303846740725143250027974266124870418042921840578262172998335259507409098751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17767218696960869389504363974689138961466076980025064540589706263101333294618556241422667527520044929120663698158285043180630274782181484228693995847841371357442224958017360631143976992419663422985919643177182505902878629383013471245735586219861739755204244570827717639894670294651572225656630849191972840951939082597251443678006824494307653632244200701058833642198709171264591293877615372317177063052139863412267291109875513809282744452118046087599244857170249460943766034481684688070009639232259103065676313562211180267716372443975057622473789739563981931928153573603445622834011125081002690063236935972745924845449098304731674745775821607834963964126056204530482130746969664618143045370341201695688559465084820770767074826667585016852852625540445979820049358174569101740251267587174063693898686889284927423733787236845988412041657996061940380346560793343980000033399957604266294183980838312278775104745686109089033231176621690414402836991645939675142462471311272005270508464103074636417455844700281980336094707639259119335124179907170488942690391011114909209148295992998051794915654643628072853049352427915856857774592769145895675238447096261383592413802699127386205953489760900058292657748134756542734388898844738695136831584547620698618229790771421942709059107654750292995910952544156892021697448911690030697658764744583156626986015615863819146886074218225246472619997249609884230782810823840031206146817123442087107065266415928230287950965101218062602775218679258208594029357888867938197652571879257476429762783449663602146208799956408980252276917846568420136783838642330351535298739866111615035028145611657108211683257383847759315645945356013025693078161478899915166236475981506853519519361005073387066455874867171330738306778477706830135024365560496437450399019469073468609571287442269857966223944453003116664686418133609768641615166795289786650394645089769935666661606276005479523227991746856010156424876266958406273507858247467702751088535080104602909222567306806076470803121452751946819805305916516918498757727946208426592028497829325586275162809980245424859086263866285891782355282917806039268653605930130019656231438141711188864632135081777693803942014016817227855745168160468377840087664313790500137353708189258874798836603005044333497471648138992009486185519894662895189462735324315966901908209661085499658919864125282510614357057542224123735229356970844190481259643693984590838947701028312061966034812639675839144260910764102891697169657294025462466344171244714236182251119556401772056919129532061902949056242612415394974989220250040425357738519193855316839628270538423253626372159503508343354887624221218350847201755554070384646121853094367365761038349560903925768700468259599728311637518872848609319081846756857984357990754601672441922700573242446484123860274662117437364427418852954426788732259649975509657560248836545334404997455173847322333078)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2416744296976998177242364418054,547623098325020,4060598090105047969224826230813,3981650504696469554,275160580959274943604685319674409392180,295005647258146966304594010,2476113429001218344078231378012,251482546378110312668207197,2535609513437948295185249835103,272039746142385536235870317,113023686766,3496097431305398786334775842927,26615735857470217368373908220725567459778474271611784911420824641648695409,2416686261453242209024809801842,2846466286233032820,94766930037,36750256177291491481718,3793203032468739777818262509689,696982703330798930958641585321491863443579,696982703574227489305465317472948042209411,2109658994280714175353414523016,101553901350693110162790605,4219006047621419924979259283662,4248716608564269051576838265039,3405101791461775568,309522645683396082896181457,3109856503267827194049862637780,4233764126655846613,4630230433353636054,297428516934245611226208473,295010370129103360006691035,3733781915305984529824146790620,309521907705489559727773917,110339332318,101210495199,3119755196439147967406891866336,110874171617,2386957563523451315283724343525,2535609509748563508814213519590,696979375635865440794415236090391373355239,102284237032,2337513710559841927693408278763,114634299628,309522350427347328759077101,20284846161032871924516318848424174,112487012591,115168024816,101209381105,114632464626,309517775202462680950511859,37783526058004213340405,114095855862,85080409446555293239122726224929233145,112486947066,3733781919438559667069225146620,3486308759976618446889656785149,169494257635361510844028435956245076222,26612432974071876165585884099516677,20771693319789193640304440762833160,25962752021863400147132921242687753,2535592584787088904005767174410,261155133526665655663466763,113021458700,102284040461,309522350427347328489658638,3783299521305122741461758974223,3783298311640982981925326919952,2900663432448317714,37339615071783410506006,233964330687431858985564340726730332442,637599460694663143437395305033871549100769546162739485,298635670749404501880969514,20771653708129330552812377542400363,268413411711560619584592238,233956541588431926896805751359567567219,302259202013680962824378740,308312096280054001072413047,93181613401333134115239829275640202555552254433660,2139414292858685480646556490115,147559967137095173201442305608042387845,1911588588438081488895001270663,220753850550859029701467563077493468664293142484322963137408036368053298600333,2139403405146746744934171711887,26947491535489712531118776297387723344711873026722170898903941978717231512,5608032606064057388138644308012431978264154174127048168184922696653213,301051014243997462827768222,30993433484732839216586597277997476,31732021037371931007398,36750112053307322603944,295011697808224134318660009,2179001774795568617424694122922,308312834257920928134240684,30506001942105612290022095569295789,110876400046,92084541872,1911591006289756746950906419633,113022507442,309522645737434884141357491,110338546100,2525631026440058426626016745909,3909566521305733558,3441099793833662903,3909566521306519992,94768896441,309522350517476503427226042,3333000191993846204,4558164037853518269,2535607095586705378292838963646,86177913280,115169991105,91546622402,3060328025496574568637892532675,631622565933907760608991022519300987165124,144237546115305531459219388994568198605,111948765646,101211347407,17607122367230811089945901224565215,309521021829358088429115873,265995560072399538472229346,3377255183991758981856180050403,2139403403818473021456029719017,2149306924869202491183758711287,301056917958749768822233592,20528264756611389824956225522440701,279293744178296237845060095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7881388575281346231503515112826917161325123440706535020050546040606238344794742228529304421055662277217931555949094067669850266200088528125043326976827616607495809874196548419404810819223958964746117880687665524475213227472195858151087900908017331416986599262980913720466543905922716722293115096322267294300998992161430157003624812593170465099415061039684332141678529061035069411518971502006283764914630728370009059197180235132948024617887085362096699219713096213159202357153712227514745123490952076337053344294728729963845589570955523639685329528177592421477645280777949389148520470870401329278886194598456018608419816669142772191009699340425552464556222398014665748099629411508096287576653808704122739206267557936667367466571132547856370335733518655786901138965190914389913675837494453616642441829016837894027611998102041358132388091152331354871455107415395496992282374207700862739498366455433106230218569914597040158393359124858734347154420265084924337851941899619248800459801409944608721827013941557038458887375919986217690021995116055118106886551909293025730938593306852596319027517395562731244451949705965633737514936041772974202858993048824451716935678082688900674908369545836052851494152759376161777871049291014476767660360844493105427712357839974246827280378983269550162557165833402466741360945138151464616341169060736805859256118472762823378302727895587686108423727266236552531021028606521798635299809853431700253323946588449266511166164908678801169475238623748607175883757323912828390943887348508376590952699113976348284203132432292354120600742413451647826156052993924043900555394962455845607463253316880689835197786932654398970399897178093221951739235850259606958843889740987448963898750831486268361658220786274026453492589033245944299665481695810656355294249859143234915138854671914621480785691814955551266460721439866310937478540659020819313070236907363338607139024820347231629741844168138025189600531281002414634939882884553577638582616368880293190541425351524846716602387766656413276188263073117693729111582189295208493562887079291463163697272417265691199899138628825766282459196420846592699299085908181272080145638612814814855890093555403991642838174661157985439798129402895064376875503317879022100949773687620747753310845540765858837450919908890480001391793010570311678750817308128542216659428560983929381466327499780471536732518163719709165496096966912081631558807374654519814760807682607958051502978041137298122460184744531954763624693022193332834367550351613249795992202084098328981156988639074567307506558199617263068658406525306488893146889974545758253504627989401591893963294924370025219145938587502733630966610314316908648108378679502235899581356489096884362566575971381316251896563804307489338360612201166642155124184387584147599278688709831738553603351845326121757499743523530029310248619738601047920590894534928861617454033477804523237349072327423136440987306039486941362135394540130415229635066315467093131923501199024285253099706128000471524804166488524483357862849022122959199549223545817147014720716355238898717805711832473647381752757677313774039289097695654358584240147949896593676298124221327043980984710029676652477592852668997033599479550606483225668124591368329769054943825528222903126822774768288784)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2505882025614262411804075497984,111947717121,115708041730,116243077635,3441099793833466373,543216461879814,268413411801764561581709831,305890702523649436389349896,413470488450011326327757323,3783299521305050677269577538066,538817878432275,309522645665377284733540884,538809288497685,301056917436268435808066071,3367343204000553657863777163801,1225158100005898456216515513644431410600479,12203819410552544619424341401939994259178613068760781166076069121786852151039432989231,4053725690921359920,101210298929,696978715159825763332973810843096483240499,80426164181598482944800659010314967605,24849266278022113213030136466704828050230779488790612448268398752896260683,10036538682142428356381533619134124454213982805,2139419128709628192471013136984,3733769825604958437173826886233,3367337156567550485514051787355,2505891693922505007149987011165,2466237717226872897385677888097,642530211840993306454961979872010243283556,143573906237714960561152654918059432550,646595003361893743310037553986512477655511028644584041,658863766751302283940482779332308317641324,309522350517476507723242093,309521760167592162865584750,2828601454055201391,2079929089491877701312470162034,2047364698541441415170121905175157940034164,16772011605798784251467474087245308204904225397,3060334070716022501935069928057,13738402495404286789200062148796603257789749882,26043881727981985266321210938628737,278081423725371495029709444,3060342529211794655077980969605,393664624466567,3367337155829644656380692011656,372358007887384040822151818,411048357058066173695498892,2047372673909416101696358834950747172674191,3477168178373073552,3477168178370845329,4630195248981482130,516220180421524912612186772,2525703573944166763373861182102,2062682772237552123732215571718512207299374985659616794655948223585088,27585225974511820179247453560249153,8609094984131907308454216425767499300405386056,61151546926529643460121118386640526158,115170384719,44214617548532536998367958494418294905372731022170,3981650504697387878,13114593690276865814831533349039356435049886823456352752478116919903843696750536989568,3723869932510838033847187839874,23523645608241221904271307590293948219032917534311114764411648334920719275,4053699299419364271,110873254832,355465345278290430676633175924186510020782349168233850212929117123,305885389230775280165592005,249905248999749882156299348689385987014,137396408299465830804906770114369660721789988543433,2440168105330947048079276409686427623173692189265890555645019856083938,3733781915305984538622387297251,43392550568424772658319566691424421848169334692107208346278897,18376511022304555741844574881851185563831671797,309521760131528172884663286,3377255183991795019451439520759,37364374882318172052910509983431397845418847309353218954533887]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 37574772046489322156650620290158409774145348285911596269327868604651570522699309600975347518296331148340991258578960130338523021022459619308440588405236115682039559853399698512624147654494226888754485237648768861056480719507205312676016558070561275087376272152856323887345558312096871891785405172580268459607876467490273923258734400516927762469865682787201725034760263584570037355007129637296777156350181387738266982374078281813298543446491964447661852205627095163586137804739412017614428890011260941413072527957601658750499726410752505655637028146465791859582465371861852417334506107767916245462305701320730392279473491103398637102297252577674259023237364997183422930431831190918902175556821616553348266311958908071738404662453529061410427727121932641076100057406390069073489958390757218097254857136236680326553483077010222654342015232649377039050111647970131436576773406861091437520929625932137223492014433574112031530112566686999408487832116222915842377827006675200551297552990590028898108001004800493624120030198139792257286618839568520488556905539481674982860889757235495391017387340959797646569237450198295173745571106956285292942657405903301984923339223661555578062724622490237831186268528219176761790957808459483261366388723209812241850848886893665146735724884706569841741864500972299563266925118693995325675570045099776022817349366516987653061649176334785473882285373718268892374493596771310864682393867176121242644763062786834971664242362211350402771417706104486908992654594587160306434413284969848582880555794672579754273066911022857941068994091063732706884342223124593159843830960981228261968558555118280390951485158654296876132345036353388827834371655657983195989669293113696094404192302535977730554786941716613917594621172271191945562393082020254898574703342721405883278492794543779888451133078796018653291353725866615393962620363199434174974850635432922197346518905605155627149493008254660577544389181616974434677906199693220864578696151914221521200885754266512166534807488128884379818075440811966327920865288281410373534977023725286322515161411057644733616521797912388388183697063159319268376524877212727700098455851906918015788424653172327978747439114008947054543280527311206701746527554948143587377549329333011767427449438652427411953619302202313602518504116374036962892822589107804408558787916198966218872311812435659293348741985555848665449909706758349273263773141844667186550955198869340249750747114937952453923268892743951579472590814340498925818527260561195589065684482088531996749337286229927156815440955132934724407372437421106498327390431534840430509764367923256234508194119707910831080876381231392907005714388229180018183990698201499983950924164509584784069910563930148800979698148847343523198913764593253112375365490722799519243332169899535271492413903229776710925669787194302389993616551087134522021889961185398784398900915260696907811260325453639771548993213932833655203456441894218387057076037163157023496045539101867343247237155445670818791463966451282265819984844194)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [55906898277882268237159280092459702305450119830609,2386991418316611182935186611299,33588541916203553834712629387074675,9655298583894582734454872869575798,30505942512520507894589773817060471,547622561389688,658861771611115520670695318147372310731928,2466273985887391398776219409563,305894982708713084797328540,85078462236202976420017857306657692829,1600904358340168039525543675948562409971938719887131122120573276428357148948798665,30505942512520507606339600282033354,2466273985887697643546584587472,15700595839005427744202406401037645546200767699,1600904358339723175720958314583868876167915478389980393045672032297746166014516449,4053730104537193698,18256308063624138000538945099701477,388074043542374220093332710,82219102192493999659364072259911539739536486702324,16771336546734197440055232848290229072147782906,2912024774710031152149139443429103082902732942610575249184453982559489,16309028360062847708611617916984578,107434872860857602701639371836812190770640634792334207161848213879328195715395989348523350,2228535088417871836494957092185,2525703575124884535462131932506,36601799413621196594524,15700595839004940887106279103445049787653004640,44214751336657546254904701072060018569287255596387,76369170069489886161462139406122566031493900508520,295009779743183624014011754,102285090156,696981374102595169701268721568162486295920,309522645737434879845342577,309521021829358072054553971,30993433484724132335303426693504393,4269795122701573515,3477132993998232972,308309292032646041167404430,393664624663951,305885979526585640750292368,4053593746301656465,1393962083753946938481796895512651570552211,9635092638687257991459280162681668856546631081,17526111601279579430322238547598765,261159709057744482611535279,5709649615979126968417919646937489232439680432,483843653683160694521037670465310956907334219164468044129824737471076419185746887302775969305234822897121,515200353646901213630240488673497396414317981361188466675925855725543066722754873894745351480633786441198,92674391781602897362787859582494255979688886719715480368299777977974784300849477051121849552754002890768580057382965265404858772694887800319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2023602232790113129885869006263897465582103165867309766187708870711824386627575228631496866294081469300059755478835295778938601503826771931468408874994767969197800391825225878519566903934326383214617888865952859317792372620747938798451613994627714030861287169826642696690770314167118145059788542422298386743617317782765685448725940769375376019646942117229386529853157011170985057358763124717540705806119468220298859081867516246093897202181393171923010353652380821423119489062842867655463996721815753527610862552043505101469419457274859612640383431540721719377903581739930504918344275779859970040698252543912912914776635011288558038209255501857246315678985199424660632506851851577453679522842403293967112904256429626372946739631823060592372146712840499522437121431376786146158341647790715889578053258038786820340973731664332134493836469827582329896437096882914622043507343563895983344154397276933222963698321171091301620298249193247752376557093692188558067391902640589945079614796455542588833639413174587760723907191221523727845965597473486803373024731256925177574698381479780642091627434285579914990104692285950464931152318798088834359997124766406434855526355138258857707181073192292924846050357102430491290393524451649268680134027242989357295306843141456809880747792473575262387605081212388811759054098326571845389181572423816062612775269121367237245979432888356704927477772170948266512643781649737861423126398313292768580827905045729763971100116520129634567354277647121308259278794742963958214388786084207141181400682314533997824269697784039603041108731895605611073259902599713499863000374039809946773092792320517341834099831623696616567117197876205121136211315414830144378036584313711062725866161560119281627265242557483251615793906993250099424902516171571598795334767346854547319370027406266552350170097580691086275765753545488916642168483136993825545889866549076146558664645590462594755214809988852008984480467964566022170375076809713472660511911308374570056234286948867993140245131971970620951496361112627836538777182333326800409558929487473610187374598451286939802559116693290522388117064858648324190768393248166249977145287680183033766646060514910659004542309714401467722572993875664995362617030349209417531824283168814599322591463474829745083985431962357920831448498242027247324204070388581370775242371857205264267745418388805807278542456378818157523998839179876232459853883154180067254062645195327616173356727421620060418457102733200322237604341784341716254721345015503930857527776584619909302613930918691256770096826396617575971142219484030951161607717429112026071025381335318246645730178013741905103067189019270961690291678434035337697206009290529057469359125877772221394689301250689169346970144819414978600399006082745598337054371612901215373030191029217025249087370016317610343853136035181321189207860514551968246266904354284152860005134346866472387691723508116996904856608096105014175219073676)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [85075865770822368599975559560033869515,195422895305141992036136612923674848917927790583749504117308331377008201834226,516230216621349077870452496,4110115690790947402684741459730,268405146561409287078223691,327668424646477,368635609627083690170812035342126165101256112269352344244263034723,85080409288095339661941498308821917559,43190138228107594327872169074102488706250721169449658079158206,10385792148216774822712206363860931,15255065550300759433314986623613685945437200329,111409930186,305885979526554850129715147,2535602258555117275268959969229,30505982130228542017157719531495376,3783299521305176830838654836689,18256308055154573659469040882065364,673538884848477163268113273809002971892617171060793307,5517630544678724921492382235320945639004166451518493040607,58492928645972421558100986090490568672,2535602259293131199588933607393,2228535087975149991943422386148,2228519375481486008107172143083,9220166707252735801035119199485911863435147683401217875952,2228535086202532927889262026739,301054408372735064688074741,455773889440793453876879351,15700595844987602821762966568130478438345383930,309522350427347330101256187,1239316125428461232013240932793671505482672442622746623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 54963273052982347145028731024503728052155438900061103977274619743361984787493135677066912231179804708185492760535115586774494137892646057331076625474584914433792305957807383569188105296563936742142956355779286504409973642004800162254238183504981294253865784044565928774460054138592558911032022508106500317577330586867594255057118576680830181889959943466579341047707150139618967792064268563176383365798234047672858930891331260296037526482056648012079366131223283519260595638723052745177075404438613016989532485402277805570313463079205371401731522660927886217904778688649014834672641009875466293076647223189262377235926784592881795561151079549530634337700128644116889737724897777895754339561624633418196390994474472898481865055607297737679371215116848046946933807364039439138077280200162268427689085111157109021076986843884430388262246767700774521057722222219737284986183746685694774385180732760200663192812759802597870895385446082316198318092845219916558993301924690787977721737017404719360039216792576021609769468009482456975001596754750339117657894810005061376989304215050200900414137547749773630154086409121816497931007124792837761064493924498483520123759117740839296345319483173475776741559287766214284803349698850518108722091366351476094682844194136537615270740535924931899425306650107054879166092636469569881454279659590392330947044901920317928923267425612640948193292609820073114709295914326857481757022284766125402784108325207011569139984006598202342619990758432565830623789537347282402528607845568737265706827271317170789587411186573793065961220796297939441641336716990266143111593366513276328524166772327407627720990126743128405440725998690490746976810686188054383253341066890054875883449434539604134555235658867556766856319479600014092553987610206308070312458959419441901967332476558548383843488680223882025582095115263131424670019201293978730103202086065541513299517912851979735187666447597757996236690432332200639461076117251308591368181866639709167872099836661375603971620243646971982607916927835152828035217836301128024035609662372800402896622771173565433612595779000775404586364090489024533599961082996382054593369818424271595913883505920490674486945863860141845047497033945371640641002430933098639120834160797931367012902021625583373148883834949555692415460480455544943193069316238006530288037345121844812323851158242203904330878726945453328221441419219633781401134909408260260675204708838072436829848444700289079101210392838297181715218505187504112581257816272117396738983937387787997362571417608998866497477728559007966093698884225400158514301538860899640418553624706990357269636095117210672569199293690665148181319498375887779379534742149645059957883409760176191975937980045308074516123388528181819013722708046513826155864533092286808198836514996779053027238620287516997351844715431291933937172678304652871400337832464187483890114167313832)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [658851136975565636971691910924628455464968,116242685962,301054408678979835053252620,113020542989,19797543371422103634332423969349662,20528274693979708235415436524560416,368633399008395973289597408859972888888859978972643550886858563617,4732879069216437424078143714161692257453556642073490890807,3763492480381246611295070232633,2060165571225781357523743842363,301051014117843888650166348,1845458155435077005855986887414693465664638287516030586997642457627516200477663335,854888341061520011152530276493108466819181,528176061775805916302382170417901932781679,229719520333741153487626352,2505856629907692962595205685361,263311666407168307608719485170984346258544152224680631576992129147,57370853296658085647631763756515524187125954781325,3496049064678757844438171132046,64474616915991932551652431732943757469,628619994813569410913279474578122854447455074192597151,77050192032,2783002856490740222604595634337,123845689685422095817374711180633731038789043773455159644649243938112907416648907921596643,20284875799048671740443613452083442,2228553230422868340097043964160,696978715159706898119611463301403809292552,35274264416836689207561,165506411576917374084186690055894606093,2535602259293131225977212674318,2466273990020489103136084238607,308313423688925805147922706,2466273985887697764501454627093,15659604969511309119721916924141846,3733733552221550857218802983191,696978715159736631650144885105955707691288,2967264594893384875254834011742410495883514442369991156012,203562980480614381753859173267578507793325348087393944357748215410130856583500,27389162828842967439142294605602756812104342377830426010280799693664035221,5397411977226668240695237446952129756540838294,5296942204769813923716389674084467885874355675475735093658,23855145166762156440168729301133456897179372875330083908036305543127245222,1600902550082733074491373450307722993100376854861485992291966933906766879686992299,696978713618332922894503631139159767916982,224370807186583793491665851946090292303789891336534059022541532392830198391250,93547211785441432194737451414709401635160091402719,295010370147111160102134240,2228535087975149991943422386659,2783006487696372488667006640615,1355848462382493110697730643467762588066284,2505891698350282099383929151981,100364584167914002897106703180253241840,35569466286038946718194,2188929472002876404135522214388,114094940661,3356868829422804477766378747293859574097354584256642337184940854747647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1643416882321896589666285457747250899257835398327693308354321163563899773195168081278159249594985081365419531095424187852830935503639333087286229546900259928880058894684322831157188508461882456961662698737457166099108385587300558615914940315803926646924052167285381821586716824983215043991536377395332372485777829877679280332925308860663248026591766348282078000969153058881800083804995690963302917757531488101415786817270050297868261457645890299014037780033139814326000699268532611067283859219493345668304472742214418055046953662339328469695735770792588143582282191273207155624539846857875197014668889331801363135123151965191629751681302943264693444148445478323648595031018232621627835359227225907939691625949347187191411029509108586208850369863150056768701735604416377436328465251360012888190322009739728256460738466191434514201330334390480626966407164645587181531598458443116047208350536298562435843590990876687490405613470649169681925459343632940889272309619710446719118007398183636914091401727202656980581523960458539819848525738268797279842835719098708480304128338986739865584116663831769867574344519469450874862982718178572552401777350382808527959604245886076250826473621213093601920993892813656318368182941894214679800000232744741960842991761303655040608798743578818164557914943587124735111668201862984449609468872373643691669077475773131786913251649444530153074128839144690940636234172303349766559051976146720882569539912637407346573503371053469131080850098972562351263860018256745552395184841287309155665915582063881572573701421293395360385023780671547908995736421921216420305283291122049262423218809673831018997856301647728089543638791109789635384642703627608486304755595523561357402152247293113017012532045572709627413702915533139069412393500941490522781308682289161368110301072356241959701697006544202083658626658237786052665041350008037085782707163852241574000617425992110934635332644153229815867858392485713449068592456273006568484430324208528055064922912113045345954859507388687542239371497215971893149027649592253322605230164600234038551895692430376598088323444697128127306249424558187210851775905827646882470157856595473869276913862890599382370293074402192220619096355563399229656499335152319540913612685582034164422590001256600533309197315732412857679801617497069738212015935221225502305532739790947285207266144365084164261146760906037335264439903267813279904573851331546313041191107031975358698582649027876326722195490857208600173586772224079430766419435015117592931177940196526710441268873699354310595059975448347764134759911422600479284833266936154439430915471308214896190105930665358207551634296813239091160557544511542823993277403714559486936631486983518301759597797506126082352740493224886962088521935331578697985130413906239985717222059691211087082795742639718618562416496788464895947477891512946856964909894177139542060977445731465597482955370885512815769105455110665728119548079863224744118169352478721906708897116064322028)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [299349152539421877809568583021425830737643859985212195,28558900526089675608296515823444776,28558890615315806407566541582213929,4323598591941190442,37783417958417406108460,4159633288820155353187686032173,696978715159825771800767841024046118478638,9858089164411217491131970223551321512183079730,355469363432558723729332942107623666749505851342123427702610994011,1148890979368570627246405889747279896257378,42186513199007738012716960768879830607912299342483619828081512,2912005018008201776932253202190203620848238443165924155367964994216852,161041044682898224006717446403721653222949383854873972932593172333956683834265,80426164181598483535150519161618834330,42185973751597887160077751101282834086870822673546561656071067,50021243533831901606239617812889136593052796278419600790135744,1355834505488537336435935196566391429309395,301054408534926234663265237,50021243560770665339327199755855700593182809529524606902871003,3356868831231688735238457480320697163241145911187006631604207821136871,357114867989879929771755580124918418779209814063793521060496417791]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 239748402558607817982231550224049393086075085262028661059092567963782131637931188593563474828927014676303317043137729396578180766489287804617418869892600741772877479720470956125310706446221369321365937222430053399838306819749421590809351870742449156348039466275570309816789371650609750490537812074814983111911987320421575209004975155964172080024579467494149344394532693049795711628534788154308517282892626740618474146737861986538793105608932263422814795670622167382979365296908397521994464513688429209942793623180260568467037538811425247351352707040860513329437839337887076462271169985089213774801173065623253237885483207818949808946687381342198354701375204057349577483378026182446683801834211994801930599669368221303631980060281394202600979565755069915381626546539958197095716811549002041975958341681070643950230288714680871946112537116725243111998985933343357721926113572267435742539030393989342685726015917820506302187562051684303946633933944324467492862971374993209281994829597146550451524262783438487976402018960845605310519928666304060529170868183844843045128687089835565035225143969082163902447511090478943341011549139104765498009370889920593885078678643202203479123384865512275929735708875581421405483428768865791318545580020705081331269359279101884436814676824199121202772816501142177189772351634054354064487985231366554042973517487394587940033991532212489127688368571443168466045729645847155626546944803205888079427366791734429992987057282687341621930379108312254383392330407234453672004434310942350162228855519500811775129364705199570752530364323402929577030810420498807674187338651422015672655569581331013116662613959316383445909860008305248590457360916755081749868143330070314900971448562792484760777223992844268902891540584788170106196015444622667200658194866136019410856686624908067198784615981586408470731564435016975698541137552344668047404189042672156248512421517035259497546061293233153867472690974849308554009177595884519531320386833743812677816468546425905028625412787153748417330538987619235363996348430710932828599245282720358721420574108518869361095111159166808324236863251906483663596629127517180310600372073803054832289462515355001988654626542226918921185207362037119681208265445555076301434948805896008679404614523268737827257868039017057260733060920219506177109735210362621578296588099449423106356288711435596074544182692790361013238238740526163347003204926174512385935607295186167797928834022882341704522343775864408593682038960484379986477868451671393191073045350568932234862252585950921782364812957784782202799649255080539245044658145633290584765757957787025365827192132858292204063203816773689608862487749915914270567933632891189642259291164804924470845178327433247415824772713750996829900408299986275780656491935321296866077175267600531791613241708807424640188910)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [79295429775667598486900273818659216851727010112519,2149306924870697941359091393546,6423159130113249105371214504253914245364884599,2466248598445738116050577990777,4630248034129552506,3855518929074496637,1176158104351267937225403544191090550908033,2912019834780536958641518989819370776292424454739582349821668619494537,355471170943628352175105077795593515564069303142996447066063512716,50021464258107945132434652188243437518644031345817591366591639,140245480879952466342168472090707633305,4125695326173930650,3367302095947641991225313731739,2466248598445702087253022090397,6106135773694638875504178894943258683233354568034064934051,115707258020,4268572012277268817378808964261,4100212171067032228439365919910,9220516915199102320636307003103454759391935595938707186877,3837508939079099582,3723878398533872664338930377922,22717170371062338806881139238249667,4017683700299801796,2139420337929748923379275769031,3260977809439728842,78433863750121253229365445259921335499,165508845783009060923389862553092302081,309521760131561166825891075,1911591006289756746950906520836,2505891698054629703074910250249,115708175626,261158970269176840963728651,170161387157154585189711884206973068556,2476164204180790063686679864589,2060181287704392399250813887762,355469362427217700754945089363239038854291521118401887891985049003,229723652836803212342011308,2228553230421985696149980947895,11106996268963234110824239584395507463916496327,696981374102783336584288512231770889921993,1667601507912779754842308065647944859689591656833311419259757840646438833332299233,33207760572051096217060,203564637196380953394365811697546249283501136957968465218840797124235362969087]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 261360692879389179166850216536119949203890383791484337974017590087963847990919981327832286436020311884166572272422256375911601480666111554009317955017197324302788341386079341723892263684020602455514503207160652739339660613458167359584345359804804859667284105844570727328519654954575768649516247959299611312807751161316048061932353571785271390381974609252351551476314091070318830233153365966311701638811135384974587437078394336861803496379529713423961191312032796727151336386333522023620780051076407274611884577552718159876330630035367560762309923953490240025442125673413222683684816892839964757303193308491288511175423617251089379472516158594738151188243933969733027523772732227195350209387830252604263586452080969564161162119171424189643224862426929131180733981803486815614060681833770961417559741133545557318149396365827408780988090075728837787707310346905372457136038271494258958721549581145840719078027929198588924469231577890070750965072015769796260232969868059836603796400912037577650922357293623599173701697144273490784021874677283141494805849627007676229788263315663910175453823311250082328396984288111004186348112464625252918448905291586195753610253015125160980865969210986440315579813577339939859413666106808288669516130870118382714508812895058228285842643713371090114449943594567229057961524992336547925778678561029805067595852309148777199605426446106696465293595464388270381872056723450382514613905052186374030672277953722619894227232836678341381029515302383915024820513710901228288966672642003418645683063755422517648080927315370776450048741556625184504569259680079218612802218490331066519808384081408225350186574752392820723182308150767728705496690938237107210079932693311145532408937218896751906675242508541480823532652380052136360711531304502332053815673283633181179553978356239371581591699602030682103497510025210763088953130115119847031895204088656122320480607134729527324844694628934620052725812201467984157230888734222467463346027871556665320218299599642752646719855774012230444798525094263388301886010366000768478271436945068135634682223132457397257846903886582450930713421979347310279698331175738694459923861583853315224972210227221095739336057047770656846457444258160992497951462905205966657528184630142511634089797516938570885617523314781878301140422596950188611082033943790470766159826299511449776438998552570946969783105089146053983540521194047136915741991817455231765273498634149605559715009560950175232873076618689345477217200493507762663277982718385968003694172005811642471867445838653030744305298990293819955638584837610594965977386331016496231980413224939921470495576653118416340472445316777809790155486051372347748748893619391582254938160931804021666169816194921946714935476869117182489402348936119075586072776103182659002668246138065864302617190541473903321245779193839358127138252008729186263525508704286430879953773612394565788475238189546691744097224056276748478189565)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2466248598445701970702373594691,24849198853463033304051068287347071741578476383869705745871917733227308757,2773168248785530329362929952470,2505848169197843091267099698904,538817876076249,13600283149938443179176971421627091512212617403899344807790890199261554385179262789485,628620725876609398846064469168708798559346029515909002,64474616915991933142380636037341390739,4630261234711537556,3405119383649789845,195422343165430957380086331064729693705279106805030598797581736506042194995104,202660011485722921520725215490762647043984497721139938786851014257763040929784,5296933225303888076009742916982200384509383265560264583166,5397411966592114127473592854693651684113655807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 71563025843956745485019234942927387690883645693748240409733821350250982051938597501696188054053179082857668200658879445013042139854188643209261746135944513865587483588988875227985277840850315413943387137325811874846537023534955119418018780236045611836116436927853674882544204088205716055409378043123740471349296866885656921837190489068028876430969181479706787041793017189223199183024088731970413282785252340721725934639206907569031457693556637046454284261562892844865357231654596217639017364645334517082818489475929224733160094298924261904994544145883157780853552861917565173325889019475013799112122579966592045899325595482028143677235700021594519078393380341089063671363305626529464080812159757783056688009656486801561290167014683558921655309655874393700241811161302105300416164929711315259290574847254931689062675814392939721297892262446710738992779879316050254356726753438305303755796545795622308032294594074026710823988615878209736443157064000606960843292036616379217791824267521073723384553463023040659987318052919026358274644294950194095438251962936282122926320129957750374669532936250400273825714442138929721879935022784836551725934934220933755880911646378918313612525300640117136333629899974812914377992571312545440766188646865168511439524759381008546779169641796398904237911973807643745863190969080923018639981248553156843664336526277353447389123256654439160796103562953597325658971059779179772229376861256833192936167472109353478075981868268775471616836667027629331734901342702455616325902194556472700217237927443089520267628271810301023688499882589175746227136229607524535556831556597949297965372484884862902261753819525594250304741649716454925079896775936583175234044271307633446125562411713358365734119161278391528385887234275734039514670246564922293055407909784169269155233316450123481359691301814987955424493934940143656012434619715158776765822449176812079773524366148856546464711903888658447783657248931917595063934363199409405696399589454411717812635320744373283508946142664843363664432596779923114154567305138447237218511734740788909328487842272495520865663416993918426323391623501774766674282002369274422242031904649751300190046612656838072322685059549010166306370298634995047509251530090001744505986893929961777600346781846084706347898435362023248453176910415652813211948240479890970634156509747591634160625613071951715667512941986153688259610423528081421495980306516083311504217925387921136195730292381421569800505568439656914102774308123110403303419714808850496423841211515794022662489386463772636367982919520597883345938125847126326717470188219898900257230938735669623157952037856728365129624432989131548652495631457913852229667439681383252733324778893786819020937834615171882717437697386279919003818621845615800478537506877778673607026961965418352077831904472187860459484025100177)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [646558097947393959517121202931456294484509281851975932,15659604969511309263837104999999743,696978712888096815043700384670390925535488,85080409377229438570808282338099341570,9679617892537548643416815179381971065837857027,5517633535277922159051535612002056728012396036221158336849,1393966071031929546616231770352971366574421,330785187276498868298474933450482178052238149692127398862709729641,637612614298776346206453193777013321063630217725749613,3387150241382492785279350122862,1225160758461533481173465981180800064432518,2440168105330947048079276409985879429296535139706004701576548736870792,4486062470865824137,551988664084875,649588159116560862010562388431529675095063261749062049,1660191717281054779738118192714372584973244909693700432186131612114131976001825267,148891142650239108781457989439721187839]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 94285218297502182347022336127245444982257754144653506637747156833016901431496448237009976593326689018247880245203297494902424799713971114986732632830531731500509734111184989708336604276093749094331118131764807581219589689431987718320662101021908056641025881893522998939025679116839425558186748572425246853282126084289231334781387472907011270013043413405185473430788300552007370433575598331017683626906163826910011656911171909234501123304585516114749828093352910294687549988115259800750137770134340593419941028033217288891167312151608261607976455900555952802071466658012233081945728429519256486296313393934803127626961685411614138167102893186308713716010047493286897613838167059935311758674958078915973838681549548874379707679128537306224661351906004340889207761238078239159455479571686232177829735703548288605619513148187462054476439842027246115201859910965409780865420460389308379853697751615334529825253215246110040072045991540844008249242832996453123296681114257339981307240702452202981297468603708265019660272238430491728879791901380748125015171404957052484055597602948295935559081058048726925229558597647858415182767036498164903631977810417731088696152553347755415662534371798023864482219247597133295773346119716352995178505049142993672276564355841863468613738094591195912055096040775914560306251448273272608073645510769601302316934216470142043720051136605333057080478907267008343200380952872283655080650409150177905685721946405594993177133181368147463304311544575649234088703807944509044361333845285818364170302885542535816056015743903495860076836152271131169583610318267820352262659352691843815879266703567926377614937094327082632197839802534618929675233580699588907514678874511334339707699765266460976861215064480349704012248326040668702032654441018397203495212334918293866504141962221271390423661032851506981445074293777067874524687694062596971908666072753695356480806434018460310058630782048233832179325271129482443155838263053541861935719103807802230754498871284934948491595564028519145582491081898028032993461133808375427579377209509280529904451305586640346342905341117226280559693272058538623797289585461239325251195560602065619065078583896234156804273623558907334727744478858642601942672797494416338603241207288307685205131266484587642521541959309076594080498596265553277089202642014386519029490871073650694001045168392388930621551750462762911442616695336804098821341017099328335515600074456423939544287185820159129740134360030299178149790874510453778485092151908485965075634053414941341219613451192947909529744592733000069925707468432704032939299843830928280827128938366838676068372985715730221900427258406646649808500352122446576007379475060765259266294601122576273663740478242738891047189777731889829033536750032316490893209138280249168340068908162287157661479879841277)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [601660767648588621869904004870412080120679034131753688,309522350535479910310226650,305886717450398385488669404,3405132584231775042,13175205737852994222299964716545837041079036625231396550102710423773766112863498578855,357114667122612421852930345403889739696293746546219628593221512191]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 231823281412244875691866152691404046467791252358130419250844521993681867037478246279681415701186155714168939980193259137911790684136317095658818078002013783206542847485153160471016260855455721702836473584932922711990186959472986661416454352378471888023181128626991879367734168732113262792632150001839885607413883280766039735056018083556556021470853839053742579011444284067511211280648793212390225162990068092947025132220721196272579753080808987239200259022292023517449606786969863136397110051686712387724868524799878045892223771607107209755361508641123773471562113053697048340600818637573234117070957973520833889605606695506563666979472764214927780998894692845633117101813155651580304354204547574317139519285081487372976809104320099362676593388157711278621706334001188170628625670834087710214625115069528751883443002801567934407669131218377013356287606374710801270499323709639421100486905001624459063420510515788526486143270612987630807848185189774849735815487685005800170537128573855477858225497091698114263313247420628170219521384750791977598631198464642650658454993668715795793876733122134097586373128661651151618953595976348864789863769924666094861211268858447760225081123953085544653406878412255019589386800620795582722581147994141281502708183531842725881686277762034733486701074317707998064942366085276434439715690854226310923898555622104449745430155298643657248846657029900489818615671210053582350899353136643222223486009722068159707025513611729507108343506768411257013815200397152615677286735364980535692538202890816460287688353645278941294900841352196191809606776784438073773329652083945165193543419341788530711683503516626150189482917202153005015119794287431679503997493635468341113357054742171666237351899539710317467511569100939304655522924088507814037703735050740924212245607381314625141792410768103782734163960434950761627121548900758792273477912747022392127239487131993937112473248163930985345978245868312778607421688174562008849108001039832547656888579277262714400731705086068134637854721311958153920032878090260566086660116412479556915604282222824320004562838308786984992076072526125658103621175308571970686035406253532293038793612303142278008433156940634173654970224793129640338912858368328791668867128188181791726759722443416438450215222446872404248087506522361766306040039748348969194514306643486889980429225122290214018102294909368855098269214311934673378155457206355246384268024317393401294103286892196863425209601479533036578010306148576137297490870636378392470297796127481050659614443931403688121178613779573424232089807618969098905340870650313451054002025538924688100163782925703799640267284953969143980671612099703850694409439231477963969386499812577722959287438704754250015218369525177181489253047327943019177651652295241002196313624)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36541644597097397193550852419607645353714680769561,4630248025539619866,2047364698541441415170712255066095569480732,205376111140952779020607747143664020514,4323721752277724199,85080409565408419409273415886410099752,3723878398533872664343494798377,3723869935315049426208776006699,3773395996563116707419159276589,464033369697327,4129922732009881355036944903216,3367343204000643734258934492210,2466237714718043645774659857459,3783299521305050677263940037684,461828554846755164491033653,305894982708768070848752694,3060342538067312797524101573687,253902021312825652406758457,3763492480380868238557358763067,464033369762878,261150115777978264850508864,227301668694507496554769473,301058098532389076026010691,3773395991840173693419876527172,305890112173789270858411080,253902021276796855387794505,2178967920740494672309856382026,2505885651211994240328923130960,212689218214041012613627259220384558162,276872497293144161027927128,92083498074,4630248007016655963,4485992089236024412,301058098586432271553440865,165507141783267514213567019254441716838,165506411458017094789034281427580103785,30992789678532008598214867998977131,29517763210385475906668,301050276302176912354684014,80427705743796209186721612236208450671,4630230441943575664,3763492480381300654496773188721,2069063687855008077195424680242260890791027,2525669720921750189614031711348,3981527350535793783,1203342803647942690460396748613150670859393,124972127893364705967815209285264568880633238727811,696962762638974782829834699979537490390150,5709649634588562268607797672161985380414729355,102823144588,168167706273830821572112055185643941010,508976661703661302822218900,628619994813569410913279514215174440094128969337678999,50021243569759996535167507369532509557140241496370282381716656,90989360890887612697430911022711485025384006823098,85080734143377154207030551772196121789,295012731600610368238529727,277818063068330149456789276096889236674,305894244658814945802497220,241813648884704646470446278,276875892503018377040211144,2069121502376488532259658396730630276263113,23762162853617411599565,56245283817332494392956122732459828840463479175718510394518735,3723878398533908695342758243536,308313424697861878548540625,309522645521213707139394771,2535607095586705494855033203943,1388512246455685037051962092908974464576833,309521317409670403855232322,3369037809536085315,295011108088938316237155653,309518217924320462598319431,1709682968385013881637836440909524742516042,170161711527160271948743985524848078157,3909592909584805198,37340479921228655144273,85080409446555291025315261403993484628,32470161148255189773654,37783490024808610934104,33208156686498232380764,4053593749522492765,4053593714894318942,4486128434318421344,3763492480381300687475947515234,295011108088938300935810408,33798488866542830005615,33798524890939925081456,10884026937243248534600095947478644943449501045,19960208737324494452344765805178232,30992789678531565876357098164432249,30992789678531565876357094137900410,2387020436816935488611519835516,272039746286423743193296256,257530865419563517665389965,291385068013400438760287630,10304702164991478401066422056660369,2535609509748473419240485957011,3367337155829698741366789123476,2535609509748473419229479873942,37635573774458804383128,1393966072005891313583303992896390014184861,251480184870609704674930078,37635663831053085715871,20771713134087215055784415351221666,227318677565578017557153854616320650661,302259497341747723753041318,4558137662456606119,4558172851126021544,93182014901868963050484404236191826450420811476428,1393966072005891313579614427823081800904146,301058541002001273374518739,35274444571820121533920,305890847160848200053206499,82955775460,58490900147502390790198005455852809702,275170723114814719611573815743854816746,6277865082452890727868248249771052059340019328134321581562,20690563672912549609784707042192894,3437809560325717005778100042838186465689216831812657158641185792503295]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 208145874327335736418168362297390576382666553224645342676024970773622068775364406441275513349681620184669476361319667807048389641539539787656285825411514979017032121290482893401646565198452924129534258672681205255520228824991594077276766818470267883202826824777645672880198723676446880463075373189379819954147938898635414389399965979334373869050699679047318103098185087963285681871569132179699101794388529805064250222036998389943609243385070666218738209028161463884767630861664960124222437770547173642438536556557088043589509330766755793538758196545448432033779221155067716771147187302145636966146905761162937167678650235652700872755612009697051913514187213482484848885527583048940210793934822356971568381436633767441190520879081115348168755537464964355314180964734009224130173645747799851960766184823405333461131842011531048118866453744309344482257021920993536704148402536616515734058977014013069116098549666408802052542986993024969825894267801266514583193459460941758636389321749913356414087413611905183775692136412569207092884864410810652972724178563886486518894099561585233172004912431477661781560828405745310169634656263913157007573275850752626806896924473569858011941252613799270348495129734263356083912333035707157388336209400771994706834483329887939278116372090902294300937634859295052136930160119381468131468831125302903371553354025746362497989190807479444525483128384077225279087988569731399440348302100563490137795896432114129439138262245456675370736143342701622466293477129446258873922134242536209721876924374675312099005442531414631642433433690833138731142933952777571201056510089305120749400026310242649901731206320102227578621452808273222762320722919811073511852912733990900175369417845035057263753052427763416294199536833457711571218684049107783370391724027492377153556625005741424671814004666047653578939027960249779072286991885780625023168933669806944127093441451637393425173435784796415473475237411236572260371144240037599888151192711963301267711998798034168667289200668413067333813350899688396550552258739500685317344256743421617552950249197209288937187239925381822052929588998804932925775302652294170888933095946831008122031100770346349547286966123024004358462504464703840728731373538408457772565966951890618976011892523486055379739729013546353533574474363088696393513385051097824565473376743884961160734464976148333403232763180055804622621371482425512730484369873610063470688573767775768500548536289974078546801826879244400260387118114061643293115604922509205475345219254169053968275520961448723999333462569851159843421816347368266019227529471035700090121274152874551668244207403937240353087423214653037557059659890546795084885136693769842177187123824458551705231322208674009268379451835062339426674728618571469201447591412245282002323613466601838101110476161137378487269255994365899143436119885966669897435268394563807885290390312205080123602578275269450563153597188783520173245514704286548627065652446623969829850158800727396675215533503125613790403155677235456830096058348592647138778023742287319691192883179436934100872018892224318064884602015224458233063130131372094737901833972496191928914477695987689772031713411117061244490412882434240904691876813393084600069943554089583090165841136640)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [696975387951878086046353748768245974445600,102822358629,128159419940173977735016038,3367308141019678125708655865447,28558890615315806407443396011273835,1143502278812194767938324858443791855059427739751296623,4558164037853130352,864220971413108,3729330174547209874,472846642589363,225993748123297664182642430146966597306,4269801720039976636,1916598574063458259509621684160089956560578,4558164054496521923,4486062439458418372,2476109802223759482598521220875,20771653708129330787032541903138577,22717170354137377332263135310556946,301058983327531287866421012,27747594227541633876106269963267861,115706867483,3387157494051966750919270117148,3152895787706756894,302259497341747719458074399,757354908202952228583385103450078577350947915413925666,58441194949686898077475,5709682301696516845443603174216382146270605102,163513948826715592325604758328233832243,2535609513438380744113234325303,35274372424054317788984,30992789678531565876357098969739066,85080409446566175637804836508893458235,4594223630059450173,4269832506096922430,421299992220591011485236829238520487986654644524437093858725932863,28558890615315806407566541582217025,27747218134252147846979,3387150244924393752633693908805,265991427100954327112658759,308311653612226236653711176,19797890041791246993900453969014603,16771385552043762138272065225994148315955736407,2228558057861086761056303722328,3033344530493506266464174053412018203774184732849322867819544643710825,2594321892443205482,3723995678507222218809292894064,2079954478262363281442927652721,3723877190198438995841274097522,261155133526670056931209075,2535609513438380717723344646004,3477168185889271669,538817877651318,2179007819424666690570567659383,3050428136091370625695794999160,502932032605588156948688761,85080409278156758284847949072724275067,85080409446555289696609179166680166268,2525689064472805861821340200830,2864621454982066047,1388501613280131897312077593726989168684932,538817877651333,313126546044700558807412616,120903798879048162997317513,85080409327713050205361769213288132492,2535609513438380735317409574812,1388520224582592419022426092566204054908851,4558137662456606644,766340221295467144683664981199401825370029885460459453,419654487516093363934868677498151446848453114474025047290563670014,2525703573944130743374277128191]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 26807491588573820402129802343084457213541502840740960130261527086063269921756497771164962313480767384503910940497677016650597852999739855544471377865708912072771808018460638353773100285938051905871629337632355549343930956628691982345374690918613694678669607938369587506916907153341687650199992527917081914304681244032219769887719901542189077964922632233444018797273972787429602629487244160226091079411914243448626697224509284780953646168118112533516646908101809146647695312023363960499224402705326796124902801364272418871100112543463935712360155272217847898412521447419563917871582530970709629483955204652220852308634942735275044256863835972352372500785084746055006170931662110034199674652646449798664255922205294408653939006932298793366682503875148891144440715332772723842821981108258796771931002479452459695330084730204989347332977503416806449974971812591763688347428717879598748497321701842613661068374721213561114547805224385129582597517625527909753046806013890615378437925257021129713488721052797201593822574234452543610249986806206232500432019177792182540513175691283548285460343220102508827922732774707334682080098535317925373788900673619096756662105511133162905284093984792269511096598851361269943250872521720462117356335133073908665000926942451601625288046319528575054604986683385978842130322354563172393913651547189551192673953420479957493298223420056631850574936615075252423678439976707897355776176898370645816172428056178328760537113770760264494532725585133395139711441901740136158902825934881049429618523269911402042734078812705894097076029196524555106093167440406484397252954733412731577998130172305267400607130486294360008452558689335712495270790913276786269854180105474852080622618981407807653038872626116240743928888606674873044715290395538699728109925734752425865126815595903893458716621048532109869204698578442392485876479512702302093412322529245657208909479400836176716501514497071260857941663261318437952944929410438166563993415917850074310484144634331148234537666625718231561735091236782501472295438983743001758980473732446104209364090244448650923583222777040274304493583558478516354921985534048554833669216763154265279126393047026327832206865664755405808099720148352293351758085413374229197459444778603673517571705755533592532375777486294385897720455298432347385259209811104957678502935972150730077062179247563483663294115761969731977788301041402306279352598667264361184183430927431179183760525542715066959815570478956697695149092897276150896448850887957862279022120990797753999308312745545233246337254779272517969741085868480447422271782713054090668605925478478496957078460199763651790903290358625397668372187596329429162239937565805240917960464755707676095752516916144084998585537487322189572971066249125238955890547661008675721600933369005509156467087189481176242390650215543623915860764708586921392241164554720946966662772260100056665184497805693038349280105301926583550133981824034684200265128815946497444223305823659779422228444198907172951816242203529562807675908357563690720245697480556704619686162876325877021475529178766094802704820334838268052018114347344)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [265995560126508718927523870,295012731618618159744036961,2535609513881156660471224086633,560817236553834,3723878398533872664346716024939,309520579431803472500273261,37635916076618324095096,37635916048028336599163,6253339157256301291765696408642248615353508706810870706303,3260969004756775040,37635663806857926160514,37635807867068273143939,20771713134083672740419935598293128,1393966071762383533127007692584784856625292,2228553225847157128276899803277,2228553225847193157073919127696,152007589652457156501589629229416287683902421381275,1388501613280131897320932553352704697348258,13660991529298020527482375412677485657427278290769101217031923105197372698036019998926,2535592584787088904004961874127,83086567334034467470276515978724126930,10201056660954555071555005802014200553407575329062788149476,401548312415811247080607858838519462043052041182347396964269240551,120583742864049633559964012174037150090784964030788,1128513115656149547521669260328633063972963357056577869,275160580959274943604685319674408874372,2047288269959994078399999547184192278114698,169494825839859850747184156176257069456,28272990831202523395654980737494959489088808704412851626135574354147750364,33207904784020890235361,4053593748449145314,1203318877138132679369183726364640592933347,20771713103860527412232169717477864,20771713129248412454085742837117418,28272990837784541772137210565300033519869573619613993234903498197935272446,309522645683343296409874943]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 551928219627497433685238354258494632703400356342670034540824453392863706151206427193512177747358775603036556032081524245869066296827963042451447279840464039216019246650434582980292360320028354461555854229207410480634094937454896614611990895324496966254060903724205329044599057163140041010952959162174420788599800286763559097295367711366358262887010177825028994285006623524612851925541829129905198764162342595403260901863789574699007469906371551468701214429202473655176764212650447682039735616119667897838455206862856055025597494246595063637716956881234832970635197978135046812192151769545236137126082714639887223805967797603226358959582404191864134521603056539758001527245881857259227422009297780138706352692825092156512638798077904919203398688912228357685937157562224971008232977430127100631172138941121026501642481651868432510310172667795207207771648081102448130286108782816318939878819878719529973155178386767544362282894445832592246594588743700446804214817304241334223525564223572250553654262945671224856451708602106593588364454790536346431927035779830734553693508471244275130916213120293853437906366903810318086682728243794801007493333810501777136323013105593542773335613484270110777063763743991565941855377358506805464966667241354007504799942482536363799940610143949568596870689876300740612673121555135540104016102331220027514600365123378901405283994780060494352020276207064876561644279906681340154538939458084954730991131953945548903152243299088508888061438751866623486398361277940359524928791645514045227031288312395545317702435647531306272981611550572759363449963272170361087737401339900519129503001855042141744590651409467856178934572788945458148548887977231883776377842684611838563840762844583567489719284287100688595820248951982356100155275167642905139472833662547658264002345985908260131289845115966474363927557148379418807643570462944376784347962689127367558982685999478832173363671957505066314519206019383436950422067382182750396447679566501323123432606152554149954608014971832645371442452748052815392664946174841438714125944931799761316562923269638239440412246756304205900876883037025401192519904529631276299083905164490260352153047117628310069648132998135672311404935003601854265825056962809553152821186983250650580928902421242162194590690360717759759479700909102377727643384780334641677577753169062017229647932636099074811027531378136837052345131858900782376595367688968370976219872694760668286241527266166929619449166857734530382056003846052878027533820084626148366510154083752601027435013930054849483990541571526404659328044146456529452149953931570795399244162741176017441328652246581236500323018711796360758825639224809695040359592251221798077660374815841923030305263781714624453560732747917531494298437334918328210790086542480061349553204028476652688529183443849902253085390489936907540517523116616034065574692510906414882127580188049372870512371530068172198283334449620795822617500)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2525686645587860659281306333803,2525686645587860679074663117420,3693384937730355821,1393966071437825365387176421834016080835281,308311358410295443220345559,170161873994446093104884662605880505052,5709671416650001093298491197036747552300446430,231612340889211072662130382096362957835580451519668964671402475616006209876706,35569538438201992590051,231612340983602151387313897972337487801077287859406803860531220134472146563838,3333000207026238208,2535609513290770745133011088129,295011697790203145453449988,20771713126829232270789476226216713,20771713134085296324112199046673187,231612340889211071657426305504686222295848140519926263890957107112436623291188,4594197233455870773,20771713134087657903736380098130744,231612340889211072862997637628736742278325713062314289986677849838855314289531,1388501613280458718327745096029736595764101,1897368296564524953616858922040267373003248550498386229973013725952572323929863111,8544987153392526618548501798537226877471542387599476465798369966290684611609647951313073978553322,309522645683371894986716140,3763492480381300654498920674285,2525680601992122587179212387315,3437804626222819949387921801773975698073753747863595194717326711731199]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 109022697344081213903960283031750946730659507418492165125447315420717291309779808360705344533659320641375996569553725169188902559442160975368442033661398017346125978979865878277687000783379664984275087471132402120358010695032429157354631430226699909234925400573533973705959867780735816653286840230719865736569536636475883930212869399568057791782039765646764064041406221639945228133105220112212201710661050120058695537439189293587858386034080040667088179749913927953716598039561801975817804570692761976481599435588037093402887928764701891391565213623959413327725269637774822953095632603630152842107908922034451875305974851658042749533770738951549842347451677276187650328594807015100405529934687791676422214276095059525975268796443882993750343992831739056441556461686376058897132580193715428372337792994573750272692872440938343226851764612303364507070039207352256028857729184732578775457662432712615209587926120382126478056923917409466404881691146559450179055346895337044882118894053826328182454439791267927518618695342088939281960832846263696461915459834092689011797012422202091981900857706062503075792931859255240598119077292564974198810880011024086254035737546107812803432719360326339957424774190012896119356237345325212973577766688592455236116108084567984524388213256370309430485855386801047573082315847573250489582320492458055523588391397515564693972325384480159935760784056393716816156793976066227438185833768282586300409026314858740199606634351242687857891688284141551791152429720340647952957986487299541686423131826448630689929853956338845938063902147533378225025023000950555700272403197036549218581848452537473198807542363037712546770849308453344601123947147274473816965995562648158785730759465986603620041572667134341289659920901773223156299309210082195623278151832730139181506884992720580377033909921640140521314575218345273254982664092448543243849768332489858193531174849614517234272243270028839065951445680909349202434603592089339455543048669960119259040951708123995806212841744877570407171151492062932501703261236122533477499635234313760204876350406639787304350083410803929284172601295733607681601000982075472635955827437069874728455986589603977582372872544735513683689944821893978083598703187884637862331133790517689626596537081115946764421660608859540879238865891058976390671209606546892901700360094251993389588476171956432545100126163600016496786566840610258740027257632624280724659158855502254580885977070518022617548673764504300256966563923184488897820130845615938853854621823878974319675749331602009089092539922359120759176334408386568097192892598325654781750631457184660203915277946463868965243975259279687594667548840096184199653698903975512287006108568489580744547840329973859390066932408811346613447475740376079472953194369033668952429487055464099245837286609755163728062710709229291766350356665211084)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1524614555018073502150802130059445236610072,696981371668616879535610481117577068819488,295010370147117771401082085,2535609512847940792173610349800,3773381483992360453135567303944,170161873717110042143558576968635266474,170161873717110042143486514976281900468,37635699906023689303483,4090336455013078189851198174653,120899075936034172304504258,22717160465124173262914251029001693,33207904783986798933472,309521760077484973330576869,421300393342020040936746939587116018871953221638674779559130904046,51226667791294145074828852434289596372840036478334541886993906,294999742732520198994540022,5517630546505467853328024665046460585249394914592861795832,295012141214655439283828217,218839925304473509805831675,2179001774795802811204803114494,130939343416618824950044408346765571583]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 404855398268942152940128030650532245844304251504234682438755763591378962965845186872822167091722321796546807682003566876653678079755568069945918643824877807965168823650241504252211038530085931771857538744753702447120045128197802084151665669271025763096458404277789634833049985019146423820202472613923180581671662809616901850898639540930521566258152670473266749567709731205277933883639763539953168092131934617409271688608577626128202469791609018681820284228152577123593687423122620891973603950172481971714990801750384030369136418252324251450923510426292155426970742484990077773975725907681798085799271683006814300070079585792080595554427675380316548086045516525765455993650155275602324967508678230327646249188739402577147290806849326238804439404620973086924770226040954304978363724511381416954387377385587418047381490439397759138440821689460356848491820003917281430587120473713136353430152608496906614283680417048684236718035312658697795114716598924730194163281491928541775146233827421825109076041719022286708244932865523734364683636223804553093488626181916249701981175657847990658862447516089542137795538262192597395029339011704111275623716121537356156126439330692994236008233050754162689130299417780178751593154658291909524588817243371547454464654534305803464396972649315593808725888516624496189260774930154234656141839130090892669638951477301520550154367298696885361317520083678189391167255080040088449563622587417206467557267815993815917938303905383787920947071990828326309225031445047476686922440640971861476669591068052131479046497335502537253876408280042129861556540939807788178238650402627148982145641160769486976820042507398949611514006573638043424749447138065780655865140369228612220189146494177322454262530479961419068657418985469410421217700009908987786884673274853575662766531441900559066339866861703882611770364394730855767896082284009228996442349342312087187246683174132808850426504254700926936326677370496454699263907789385967457782429519043883871410519995265773708991624167136683570783645344568489743435440408262770396885144290854173247245909567105220329071087534525201845818951358190482507819331456457276586142941649914635912096298818862491699275976829419314137556629670466939307230931430401428682744621566144233651156329364051186128399712698948314379915779729127407525443268450913709086429882726333783616337276677077592846709145289735242965676418202192191279348216357639632772826966006509380086865045240339956979285438197955269255683668513842811143872240465953911646498126277209778406098526620707807278311443369015028019506712546729069797143788629164930421881935068911959978644369349026778035457637498701532894189410973832731388234800693399497701294252839748768570551395908303801836566682912418065010038182636039797917901305131690115511293003274829306410450603822261337331344366560679570869304694565590006186503355689561245145050876329671791180005968)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [308309292032646025866491393,3621195402294605315,327668424521222,261151591571659518334744071,413485541479564233077896714,538787542873612,3050424501049752422387882276366,299847991454552811915326991,265987294813891301225674256,2069037098021378679838680594278383458596374,332092512810522,2254150704003746720273533663157820555408926,272040188702045547884983839,10385792154261403776670171677898273,19797969280835569518417393873237540,35569466310229545760293,30506893262560675186564740404753959,464029343233576,464016995137065,3801475731665139242,36011575443127452579373,295006827147071980487456303,3909313615108519474,3909335605877945909,3909313611885721144,295010368921859365391840827,3909388382436472382,3909388382434506305,3909388385120892484,481642735679045,3909335605878339144,4017487970317317706,4017421996933461581,2720464469087762000,543190959208018,3909313615106946644,3909335605876373079,4017688096197523032,3549129003306858074,30108635455094245340764,684574292339903478129209084995948266684024530964815405755631482462,3693384928871462496,327677014586978,48599390091243704706678173774522787633326937683557,538792912631399,538787543922281,464029343168106,538793987552875,4197618765568030318,2416732202847744535641564788337,4197618765567112820,3332927621004277365,3333035391398327927,3909388381899208312,3909388382436079226,3909388378676409980,295010370038993982719669885,309521317409705596817258110,538793986897536,3549056431244457603,4269685152475920006,538792913155720,4269863279803905674,4269929250501572236,4269685155698980495,4197601170159842962,19797929617176841428231210399315605,4197618762345887384,253900693057180352771143321,3404994012745971356,551988125054622,309521021829217316309448353,309521021829358071515526818,393660598138531,2792522055609628325,3404848873453008551,3404862071351162538,3404848875600492205,3404994012746757807,26861179837974454253234,26861179837989486638774,26861179837989486835385,340889142703802,393665700837051,2792563859868563132,3296967015183103678,2720464469087958720,2720363298985621187,297428516934245598341314244,3188794843964257990,1822441184408178196353467168457,3404994014356584140,4629973125887440591,3404994014357370578,4629964329794418389,4629973128034924247,227298716170479831587108571,2900529283439933150,2900529283439539937,2900529283439998692,4630107279459366629,2900458905568949992,1584749446703605406305039693548,2900458905031948015,3332927624225502961,3332804475701966578,3404862067592541940,3188689285478364918,3404862069740025593,3333066162691520251,2416674169685748197033971169022,3333066177724299008,3333066162690602754,3332927624226420485,26612115992504192394536138495112967,3441027209422124808,4629977526081435403,3404862071350638350,3404994014357567249,2900529274313127700,2900384138241259287,2900529274312996634,4017487970315482909,2792522048093435680,3441091004450420513,2720464454055376676,3296967015181268774,2792359320372524841,1862040760768021310176846821165,3441027207811512110,3440890868369667889,4629977527156750132,4629977527157012278,4629977526083008313,4629977526082484028,4629977527155177279,4629977527156225858,4629977523933951812,4629977523935000390,4017487967631128392,543192569821001,543192570935114,551988661925708,543220756854605,3441027209423042384,222465965343991384744146769,295005647204031185825707858,27747218096864454391635,295005056800169633320154964,37783111678449780799317,309521317409705588227323734,229723652944902799149250391,20771604159083880686265386021042010,309517479982482315373721435,309521907705524752689805148,309521907705524744099870557,309517775202445088764475230,309517775130387494726547295,37783219778036588033888,309521317301597208548685665,309521907741557939702282082,20771663611648759644268030440978276,309521907741557948292216677,309513052187373504032683878,309513052259448690256656231,309513052259448694551623528,309513052259431098070611817,309512757039468324679858026,3404994008987875181,4269898481625085806,3981597723841148783,3405062204747036528,3981597727599245169,4630186451814725490,3404994011135358836,27893711073366799955830,3405128185109559159,228505427822304283288057724,3404835679313475455,265987294922175630145369984,265991427100947726281357185,212794558642941571084334978,265991427100947728428840835,251482546378114711788468100,268409573888082164520531845,268409573888073368427509638,262354761052225871796811659,34831632582670418065292,19797929663126354065530604550764430,267204780931709796950390673,552017923553170,552013628585875,552013628651412,4630252431102326677,552017923618710,4522139643713370007,285334240503034159461447576,4269929250501965721,4269929247278512027,4269929250499737501,4269929247280347039,516831403194272,4305958048057800610,4233759698275678115,4269929244057286565,295012584026615990945003430,4269658764196853673,4630221644776748970,4269863279804299180,4269685155697145774,4269863276582680496,4269863276580845490,4269911669321381811,4269924866682533812,4269788517574784949,4269775323435251638,3188794838594631609,2540322667446679482,3188794843963340732,2179001769039697793960267757503,2468265085219911617,3765255598414247876,3765220414042159046,1584734938414475596268090963913,2900529273775863755,3765255604856698830,2139341748600321390945778546642,3693261764239570900,2900384138240997335,2900458905031686106,24794892168196845516765,24794892297952102758367,24794892297952102496225,24795396701105000200163,223678138114639618760292326,214005550966207424289486825,223678138114762767283828716,223678138114762767284746223,280502669871779273676961776,309520136601859309996357617,251482546378114710714726386,20284846138062690803795623184709619,280502669871783671723472884,2540322671742040053,3693261792425687030,3693261768534931448,3981522957050460153,3981509762910926842,2540126954376935421,30107626648766975096831]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 193235791687311850613938764612689580182504011108662679243904635169545073239040848754614843578576899117390052279799295618496194672543372295129580762474280764283257832216292216913339124278863588798001561536592868303673363815371671113980330260682793213915686251521163440671752385194218729605188984189935188074295656457371903473021522174084859472690566083608293723725291349457088474735577338442872757018670387888173154501975386163597052663345479681699303404079880792583609342066973923209845082470574411622561971982358216180417091372147298149936132181439130875632113012906730510435085256304242216013933557744036500887267704505845129457489419491088982225395132261548476795567999196075821270742161524504153252188198969120881367673532784658292080637110167506593993300553180053614053687639728765885328953873776551750493630639035917021866544328171618902047772394944797572479266530243483663594513365573327062759905927751829250337276775114765572992462584241859125398702957219826577667239159518032814521142953447496366222582621726090801397578331482450759089811598824655171318563851390375430632785816221620460498795727187207357847183553549474593495090331985212890859214338433850489070037483998805928187895166978693348583237447333936395884553080820757464061781910601654750370704219072803329089346288217535161000099024545671891541752824203235512958544464086961444816992708146491279750111252559790289096908455681767558997459479694400930698366613640544591966852397818570397875924626457188993631078264997312878205517709754364412158429626681014462798449001083654263489560944068859299819591909788603713070474760216979705093211219634911558014895709782389419839556437154811520874221586293258351469881010189753277609058873196823503650329796457261045255764723617375058604330782868284701232156419842593776764445801051864362242326381088761212966077238680602342896454367593755888895824007820119016255343670127269608588622725854569998875855208570201254260995015154676963011400874589074914642205441830591987474889970281845980812437095801021907510949338408415438881722771778630000455048771717796848770554323605423532350514499098690397845157970304690371934128806421958241186772549645180597276648681698287112485070636778874756990971613297431564833754774235908040140674203157753036889626431485131316798297130112361175028327560372553731307635921975997388195283774617419925556821209070540686244848760695811749699354305925536881871055826104998468381324810551959404830599463965979976055131992346859211741286082114390007002279820785779905225085349590040783167533878328933366850652878669305163126867990131086515924074510880500849074173395560977632542305394320911225779847686793225534821662530899256985695664080221677699501480277520883157673695149719347648539104824329540005955680725219061678988042252110595220682163932943880953860747012090106902873284233314740250223138525437048194965137749002012890861189788847461925265061228081510665425621903738952118680558671438554437384159891090873725601234120350762405546304125574688457502578274081546648905002207607953859760963143144332171614802943786177962844503993962894364326427380942075395547552545513784444008962387621130107808917263615759641503946860825429984209866493769129527854575301558630171009435721629209406891084365646881198716185564581322524187875632635005143092425882817814274992550342377340312228675893043785414479448326067817558294447020977464271875832364143207153314966106024819210721194803792879165509524506738271433256710225955563011822796773585334135185097511690433532520938538997866702885283303109975010786926626859636793338755919892770842453927874810100904700000596442515465424030233976857548275208458082764285987190419417054488547763624943340759950371506716713483390190334357757527953599413998070100014476742652705715587949592774839552284606387746362)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [223678138114762764062603266,26861179736819384498181,27303361114260523235337,280501489100014571170838538,297427631382417280946878475,297428516934219210062247948,297428516826132819005356045,481642737186830,3981663689977640976,3981663682459219986,3981663679237994516,3981663689975412758,3945494130235160600,3945494157615577114,3945494137751353372,4017692487531313182,4017692479480084512,4017692487533475874,4017692479478249508,4017692487533148198,4017692476793894952,268409573888082166668015657,302259497161586142177212458,285334240503047360043431979,227304030166014491901704236,281713661005989285024020527,4143764709392562224,4143764709393020977,33945342142012089972787,3134881389465745461,230931693140413786476230712,230931693140550127529605179,3711348761387055164,288967807336567059718846525,4215751927169660990,3711403721937434688,269622632606906276981487683,269622632606972250363508806,269622632606972247679154249,269622632606972250365343820,309520136673969689182353485,309520136673916904034285646,302267762383909433500448847,3134819809297479761,3711348761386596434,2576369085911152723,4017551754606360660,3441091002302937173,3729294959841917014,3441082206209914967,2416686261009979831313793169497,3188924607005866074,1916593254474117787731016725012141701085276,2416732202846951884514156230750,262354761052225875018037347,262351219097215336421570664,538793986373737,3981454772028717163,3981632903649835117,4629973128036497520,4630239236962793585,3981454775249942642,3981454775251777653,538793985325174,262354761052225875019610235,32174922995128408389758,262354761052221473750300803,262354760872077488655480968,538792911583370,538783247906955,4630239227298986124,4414040056906135693,4414004872534046862,327677015373968,327677014456466,327661982070932,340888605833365,464033908144278,3981393199377561752,3981632892912416922,3981659301863241883,4630186457182517404,4630186459330001053,3981632896133642399,4017696910007613600,4630190858450253985,3981659311526525090,3909584125302159523,3909309213839210662,32025871844267962448039,3909335605341075626,3909388385120827565,3909388385120434352,3909388381897636019,464035518757044,233961733657485314798940380381366466742,2139414292856811978797349845175,3981659314748143800,4629946733313407163,4629973121592473789,4629977519638984896,4629964329795467459,4629964325499451590,4629973125888489673,4629973128035973322,3909335605339502796,3909335602118277326,3909388385118861521,3765255604858534100,3765464512067811542,4017688098882205911,3765460118317054169,3765460114019465435,32173914188804359436510,26861684241140236859617,4197792511221315810,4197726519855429860,4197862859297274086,4269924863460915431,4630212847609854184,4197862857149397226,4197862859296880876,4197862853927254254,4197726517707553008,4197726514485410034,4197832090420263155,4197832096861141236,4197792495115188469,4630212836872173814,4197862857148479736,4197862859295963386,4197726519854119164,4630212839019919613,4269924875272468734,4450068853925099775,543207871756544,543207871953153,543220755544322,4630243625345497347,543220756658436,310712384565024142766684425,233956379140965237546609251368890546443,393666774579468,3981536154948090125,310712679785004512639498514,310712679712929322119510295,310712679785004508343482652,310712679784986916157438241,28188912916191249414439,3909531332636326184,4630177654647830825,3332995813542213930,3333017807532865835,3441165780369029420,3333035391397411118,3333066177723906352,3333035376365025586,3333035391398721844,3333035376365943094,3405128181887940919,4630116081994840376,3909531336394422585,4630107283754334522,4630120480041351483,265991427100934532141824316,265991426992848141084932413,285334240503047353600981310,285334240394947768404556095,2476107382894164710101504375107,2900529273776126276,3333052994590619973,2900379739120744776,2900384137167255883,194651372802360575288457552,3441156977833556305,4017564950893377874,3441104198589954387,3044734649991182676,3296967015181072726,3296967002833041752,3296966987800656218,2468265085220174171,2468130931916421470,3333066177722988896,3909456565845637473,3693384928871070051,393660597942628,402469310052709,402469307431270,402469307627879,309520136673969680592419176,287759176700890805498820969,309519841453954130643532138,4089701713528895851,508035310172524,3765460118314432878,302267467199971058545211759,37783183744840985622896,3188911412866333041,2972668238117615986,3044796222642993523,3044796200899721588,2972668251002780022,3044796222644828535,3044796213784885625,2972595670350182779,4215745300034664829,2337513710559445538330243381631,4215751927169202560,288967807336567059718388097,3188920201175382403,3188920188288907653,3188920182920198535,3188920188289825161,3765464516362779019,3765464505623525773,3765464516363565455,3765464512065976721,4305900887143365010,3765464516360944020,4269872090124401045,4017688111767107990,4305962468384455063,4017666091199183257,4017666091201018267,4017630921591044508,4017666099254081950,4017666099254409632,4017666088514828706,4017666099252246948,4017630922664786341,3188858635233540518,144901349133823219849134191889670355370,3188933395314915756,3441156982128523693,3188933382428441007,3188924613448317360,3188933382429358514,3441165778221545907,3441152570391607733,3441152570391804343,3441152570390690233,3441152553747691963,3441152552137079229,3729418120178448831,4161763684406016449,4161781306925726146,35274102256442300447171,3441134978205759941,3441134978204645831,3441134961561647561,4305931677227497930,3441126189897169355,3441134978205563341,3441134961562565071,3441134959951034833,4305949251964778963,4305949273708509652,4305958076243982805,4305826106662468054,3729365358919301591,4305896475406645721,4305949273708050906,2139414284150363155545570818524,2079920626715704056644019042782,2436561007091750084027724610018,33945288105411482237412,278081128469113808173677031,288960574339203587943447019,261158970269240612908382702,1862017788374426322114429467121,309521021829217317921044980,2535586537648440792181857597943,2188929472002606168336065116665,227302258882196275537263100,279293744088092273029691902,34388856650922219813375]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1764816346016469191516989158428526556768372346604731766922117738807599294434059143986915657749337992731679129269128225395729247438914063736514430895822400579071902972409516496554698965185549155103701942342488278926061901785933265957776825068318581559812101008521638674922178576447287810696573205927298457929779175144798156033167877216716781750790929493588249173964753812234976561231737458818868054799733486306410182959772749752628195099459478739191141506197471597716334542386746100044982466876674228364976543106725022199973871707319655300332076689611160583860317518998586250236974560845095198892143822519692414345021233145747212876306435826867808431718356187427931731422523215230891116268788072781356103967528595980391215080015199327705960107961735228571627355605091611748979633531661243466857873260266562038741311378863932375246977719776641749487437645629520218079850680371574367127701078287234303920035811800614159404084393756487607525260321988117675337820305395925935047046855268213419829120958400282571566984443769599991767696588263173954510969996347310336078564494578132344613318841482386254923305360663908357286843257022392993130406666943570852003021238965497636324834983659773031717467942600434261559977383954960383934019250749738949671078668461878886155791606258403570817487067690653321996936662598283777722266401679696941640779552139838724484735825462051139057489892039178288399139315783312517970419774362471899234431124338124367139448387907249814613134961803132789370317375660927279462871789732700339157398577036328524037194828787311949235652263796246479782428458483090643703314482833901281928323833246711446782612403281432649208553837613265296221370113282114413854391429745964365026103783150571960731900216866762959992739501936666924232292182109994407480789448086451373972899328171625796087151425018235585188955918804785241928589139698226570471804430198953881186692846254000209546939734425455222018956873373071759512312493115951923609964866092304228167417752309316565243797626334765273108076033839253607301208432702028869772575363888929262624242751216863923183125375150682733533415385640951461110663342593671853251238852985201938415137314187712425813943406276062987544142410483715631889620700620582779272097917174691478354862139371872840759739696040215157064782093266260123640347167313837482246174121170007885581704351154213451123168483011810666398415775361879510223891508169847009866925977550273297073000435216638121225121705527495824542288435197980708638392309921673991578338204519918080969581117011140119666845752145287558829321407796242828417871559001291854935818223007899603847288277085343280104498565208839602663784616039372664171186225017743788292702008731065850957193755925246340083780983596956705523326323831625463817695183234718590452744666350108481867491233561527443212400261309748769347126370574259622736198521343426376092889708126904005025332212140617823786334292081454711876468651426260695987572344505496792585134088823551066623575005631495463139101568637908550017638111428581410372720420048039206582505815192996970273188523474933516969622989626138410848312296097708696215843674387693389634060773113633840398198897457003006183260183464973882910205441031862280930113226237036161532406559689203107386748073370782875895123602917987393018173306424511892335067416477100838904043763914544614213208718279386955803028344765133811991930547343792443233153941495291949672252461903523875717919294433010111666743751617825863039183783554705475518118567214627446094087664190036116256338986979332255490688999814767039602609261976211739414302741414184668611295886332354918775485795292514978590587008082967395366686758632861642503804757508368361712462068896959458065988910324825149060668325074246196953043874998647634579554741848480625873732101157904788172385985573609775146936394998918115552785615207132533658480197862298120083525238881029430387516298598116495274)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [34388009956585591945728,19797097653767791632988659221412354,20284826289905448847676945359845892,12982267460147251430062648569313798,222468621639056402794035721,1881862307326966142293371599378,628617437096413976125208966921281306320816194844506644,253896560878381844193491479,253896560878381844193557018,295012731402221048802195997,309521022027578026697701919,297429992673582371053255202,222468621639056406016047653,261155132806010540784630313,2139339328978659500904604514861,214000090081355298722167344,261148049256180663871879732,1584749446704686358186202905144,143569605772624238988365413941470870076,280502668286327467560155712,89161457982718273548535276255307956977545301998147,23761730499256014092868,166828499292906827820227497280958904901,261150115507762287208282694,143567333845580147722294597092966447693,2139339328387931393361793923666,24352170440183073258068,212689055726960237283932125161918970454,170160981231656687144048347234068347481,2060181287704068120257170520667,155969288980203687767849566,261158970233207414619781729,2069063680715243330078709641502123759647331,295012731600467404611926629,2139414284445511014554293713513,2416724939404651450613618489963,227305210361248067991779950,261149820359863701973777010,9857588241515988626917533604753585257411656308,2179035627817570763241108290167,2535596211121753634608466639482,1393962747637560196879402538445858148465277,538787543923326,538787543923327,5296681772118033288355245485938265536045759523322755365506,709458572217716189384286662666130147041048227224533636,1214212565989171554516800363926843030125190,32470161141624292915848,1393942805972002060325963785051956774320784,170159033932141251440337205470414125715,28041321078955369511575,287757109908769475543448218,20771623968550035493797628031810204,2535598631334360073257549314718,2535603468218824695829374122655,20771663611648611601989458031819425,4610297364051237092518865503770811446338466223339220843176,193440528647535644902177453,170161468177813165923924059079623654065,288967954964510066754927282,2367204931050850553443844569779,35273904049691459271348,295010370146974803480033974,3723985993964836054261940632248,32910720952708175346361,4269685152475921083,2139382852079269301783479728831,1039988658739559826838791092635290104183491,2476109802223452991498623007430,309517774391616823043766985,2079954477524385385892320918220,421299389471635987807390049263665697739384066369027740766342789838,20771663609228546569633141534505680,34536322565486465268435,34536232504485276039893,297429992673586770173770456,2347304792507642404501835004638,4269685155698981600,34977260769088261110498,2178967919116730649118830901990,3050356800613450082207563692776,1524572014448781887893434898007230931221225,4522067079435598570,34684058707055683255022,2535552680641041085551484877554,2179035627816958242905461046006,2535552680641041085551486450426,309520136169463166354864891,2139382852079341359376980785918,227316080436573298571631918611824425728,265991427100947724402309889,12982049528298380028404998834240265,19960030464274294592935722260118287,1709681637290838336725945496087432048491281,2535567196014765604528758209302,2178953410826303723212551109402,4449939106989619995,298632867258570470497598238,16771358268306999891045338330023888647910996768,20771623995146403237001125813041955,20771663582629964478425108410546981,309521021757291681923480358,35124870803259837332266,2198842661361722366229431204654,163513948826649093879038051512514001713,152007588950047889452217253181082104753582970288947,2574929984226661089979533958867777042673568854588327824746607098280773,2535523666421370264075031690057,284125609867331494414269260,309521907543375366842170189,309517479982480116350466894,4269801719767415631,35273453658931121896273,30844685631846404897619,309516888839801699788667734,421292557091234100530212038070993314995720664261598442272519175001,646558098125974164287314164720655554110689840617569116,199491209016354275329719133,281707020430324315832630112,2069015164136825738992925865825298149948257,261155133094205713235589988,19797969277208054009418049148828519,43390417005353738539927336311585720140282659401997255275264874,33945288105411483810668,646558098125974164287314164720655554110689840617569135,77098672019196311611650028012490306516617622272880,2337443590205144230533671566193,13738544073474069125600190647202798552849464202,233958488471912458624851263858265832333,697485954417884960794193620253702848099326953652009917,281706577618392367849552830,10385831768338971542009828029905857,20771524916416913422198791711767490,19148654818123022965204587353258949,46807490056940043276438585553979872217626036021554841415203808,151275946439168501609433335517374969476940289457126,2047293590360551665055137327131885772225515,2535598631332954807236491754478,28558900509164714169729300489092079,151276838403610325696546805054590040909421438843896,618761141602789694341240773476189443681684041048273641735390510079]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 342317916534310250116856720250950904351662680019069748370447325589293036656568281714178538743574975518146301368593783683732208062089993831693080751322257158496139778188416201188091778304466352095540057120542557799435820679995616033064841810701029343082348180574008012425210819355454979558891184951764866075962550177822942579726001110738790967928151289438497991394042954564661978174834707335914612762545389308897221771575026853963844871892478309261896865338771799526713074076768264616239262534371139363247841703161123473069369500836421278173737122684265848556730156349047569110169550753803667420808068526813235995109908343498340858283367451829948816836546583884791568727872956741907583659818875596583043354802753022414965986712548832321700574716166168943798095529373918153495139560937730325540734006342901471441934760257495243422285348275886956858754948628402464147300506888494783040467576561392041134472430699530953721549970450763118674814342839096053820636058530996032817551726024687351718110585228672106872884208409421057179492834493473636877707114657020431353910504754177832119797373924156070174101893498575557643721460246276351753316743405262770351107745770566977923256623939441157488084183611813717739308552034314268972717321658514003362847214672967961386913355408909177863352578351853051594142552975115119804172972504713636070780321537409938532137294740101345487516610316830702684390716355263089730831504009257636536988227683055440093087598962591644319323052717289078087180519256229695311856145269875888919325167548243029361812846270080026335155948623891504188656012465462349242773278651567081140918575215055507982225984232160046771602981762221185246256679501547336466216802185868033232475196261141743909336381830908952491755625437611224888764061318663201641763811871302636917659035616687341027830766799338211608912972024978462609802937456991532215107669887158529970899296757243618972906238224610385634946386102564438270157920908698520018115970000773718881039416787244541800917726661961754267174735369566810242989766743502839603201600941494552780133030447537809890444852813903947856903832370177809422998447112594433791965711844941053972505018212888060531856289128976395104833810539968164510522082004836046555653852550410900038374040667884200697331729890086767048995248557380622661517735860430061753529705181867759680055835799586694725815641883211177776247371175124972852062188588233580256613893216592485814793945998139522496367318382299854816860986621958164702787900587853768802885264687575138225421314635029314044891420789200688332656460972586989078199008622900205572068615740547261288477817351381342784007085743345266254232043361007630792234102198027877797364141480519817775466586935948740396506404361132177112410733728806131828364284519764791834977282039342290604179809301514989008272610724730341777411147797240457417514576415301621649379034585675026728336329115174643935481463018991391906914685560020473084759107832891145491917053344478086934699349384044258857138590754630244163072380406536434959912290727599489930699458893460934887535445989543953226676647294788258005814214590491844589900156456990865922598024686548053583622119707059031606168001900397470240438114162155279891925989017717493988548414886204137295218829119136955563629673099920322341163029877081172084733)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [16877005108871725987103547402501157,35274372424055123098663,295012731510465780807548061,3723878399419406515654096600345,3141197484412541467732573148918895929044391521290019158583000183684403,2297877871589615669211180842292,2079954476638653215677201792309,295012731618629163450252622,28558900509164714133691718383451474,1637948778871414236089163714705195340213427519309845475245384434710609954024799592,1393940811561922637386066330777558029450609,2535588955499953958034035719539,80391734061156949948920957538919948027797292465626,36454964027177931062748,11419114137624941900703133083550569778146459108,1897336630689340682989493776160956852726789354472244054105812724738018219662261759]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1317923952063465932612544352506698119678946089449468745779549704827352124293502825900740593834719270206362858259505936607193052186088073009305134127621632942259727514827070693340933008755875211933357074448967889501874961175191409284000559009032976915455206576535395075103767427012780431898712132402560166798452262133359899121032511431729305168885956631708207160340210320853828137371939410018866455711658429359346384076943991439296592422618084267145827855117806355824646632651070240092349466124414934399754664562573715420017114340535791393978533802369688388452061553658105141115808993303484910271768276484796796840900879931857465091541421703906458104411377482751652275457502816720133909615755250394347071822306392653688740025358290767793748136791164256583908920649902103843821356973710572214549892964226159778651109056358343157757550731670688775296418736900164491229683078415218945705234466286519734942396672761426698288906868571970985659195610253941720431747953293360431997494901330163944371681741089445719837886899279844811418094974762142069912976711018242092571805190120412087480433455453597000901436665291971603067885244300784016218813410235661453625982583743034524934375261108336601954798294501819472300997052982635674768531732086531338449866304180259025669548512041896217921804844498727126080068453124206262896280955146458316266470776969972998967885890752267143502333002998351406699272265097885376103407550052831059811322057440447061825459861931545789298706627390252059014797885351097176839528552629603166742136378337143741947195420685879477822029825573027394937518822674751752722277265113134161182993034934226108704722373589938333142257507661805417026042016206641478082647881683424545561728148483329577542894759177209276603969299882136342438600438738322137477475391193349610280267767060357564827917681065243245816556952433897237798154204459948979158765459228468005529943748994626907724459179554288447214907491545158723773004845926081358362190854550972601285810925940343858737753901247445336565150961576873119185498666579107839057645462480979139765368412196239210202154275390095442637520788737978764646453541996443187238253260031446067563916854822291376589434623621391467248604117400055750656309409262453334395122058078527799491561394448111373234652381263756284643194110410719599287698502046378650939834135482787975786746145145230401649504255203910851000905983678766769671800702024490339465861892721527131890854554311076054489350672650433946397733938130235218318799877853195202703405283821755299538211950557971795671305240397240311878727399368256617266344543918865837819304019763159700601166693741359638904580003831316122996106012891095813445360078878966561553047315763361038245178741370867574529278609789466821713139923996708875371658951025891153151796892245160662098279499307485516053397328071993272455998559274263293881984847005376748694847300960797324)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28272518972893664643790365797799711460528356881594520533515275605677719041,27747831922914379166236754385321476,28558900489821163078004112812981765,571739446144317656791004646292803212775188440221236769,28558900489821163078004112812981802,1203363411144443282389293368076417704148528,309517479045548845933936349,3723878398829110705291095981790,2535530924107241687664913039117,1257898213499792208667982184319,299349152717849622122000310037469411433282166980165504,1862040760769246302469631131522,3783299521305050677263134080899,5082114515695573236045849876903052834365381311940867339315193204785031,19148912316904749350100104012775304,295012730825764712262680458,20771663611646397596335467165925259,1862077027363117149589393522576,229723652836768020453736337,227304325025605711818473362,139582773647307166123072249124260756808947792232343,215211524946524076824805272,4364990335613596728830167833987964686400248217827969646497,2535528504486444589916928032674,2535528504485831964019036929955,1465880603761299216141966262181,2179001770810855669714056527782,2179001769039679858728206483367,267203747914057069894877097,1371105903371338161657347155278509101041412430043368642013295248855024063037915110,1148881009915213302163210263351693165969384,6913949772984164329384537809788070824755740655,696981373615767788967370575634322064130032,227305210361177680993730545,309392021583668525467514159590359766664056640120656484137379086335]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 59356025513085257589919980698019360654723248353832729550396651461316523553940868141494757361953077770334151508479193136446452555242393110996512873769223620969101202827220562368331215558541953436000798228882240584465642314564036430072345420384527579891927271780293218525230280896224101154682187578538309630676172309874631706527675210397654798045747903998675828781594900701723453855762335969531154191923497533364589407207167638146397165513023179892901423151455200893512212280252868594014654696451287768666676718113783195807718772464600911930078817457880919960532484547533105209540111787176510670070708049586240405880018876975363144061961043581998730767820410669913065136043252828277797447697456053126441898533165592450720329952124626152001562737601663950090932071694308134183399491213329348754780788724838719789272860435730092528269461126288504541403299683354775769845705407700788737251936570310182083491484657347564154605500707052466700760273097329931929319163505134277619054096036332370320421827182550759444126875723738862043411456635131120929964353078308198168184901188747009848291889010507543945694872220635701707266743035193035714204212175663439269801563984165405707875532002122030306972843924226940462317643323177573425325125475132379201505614353436745288639028596509598511501274981068162724485824197853147048282533935887945214363244942915127404897837675269042010578189901672928962959235894827825364475393853832155295619114256354537496184583054204089002663519398314509129352867771369568826596752615857174230552294468591659294053787093762156314095696207614321008367607600287281836759301284340230368663634627515870312071574746973104266339279848419153234581287067046619771768533751462748226715675130237461631516151044006416247075326735012274462298457734874486620120612862564113505038344774164277994976107367927723330827199132005715900485068845824454675987228278668562664540114091781592970713522197774084514083639867853101204997313387271839774483554106805317811977113260653662016297907689260103763413042736022097926803349920403593257196779015886411436157086136776446043173232463085066789325113388800275503785579395855976916514859809905155483077817095890645182355232662585704839431530359896556147744179015093890210787839537668464478705405704732339821952813029728370433194954848526937128239646314994379678920426494942555529690539029199272225906279777279963357183254799768789757569069048707862225702698079622498333207114879327798598842233969044001643704858206909258868016324181737246002549630882109790184851027335684916052619348870308169802878878463808209802763745917655605882248250772324435141839081595241068439653274375338906221546189087666741685784080914792145883518547469202374237395258406456902638750447967758668563651171018205435044124123143071920371853526662651843241131555994451882913854847733385188995695080095273650523554290932560212471685546900678672123961486790415379744224083181908814526312)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2265004514635143648297930482963120938238003,5709671417315020788933268424736654777213141188,2436553755900015486608018260206,178940502614072778361290996,227304325025605710206943478,11419184925000570179506708031067646754269446460,285334240286808576361906493,18743006656268116523824427928142144,215211524946524076824609095,62868275123024976572203339,3763492480381300654490599145804,227304324917462142935253326,4305947072536494415,309521022045592425207644496,4169488446050004713983294325074,2149291208982562845188321853820,15701118573203650442364221067878255382579692012,2416686253778423729694073831918,85080896402660028639841881043818791410,32945662996669992779074825393907634592054914451960453967462901,1366659066207492733503746379583384257020407,113022583288,696982703330590948569117677810396588458494,2436527156284924602872618500607]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 389706138737049169577285634315830164959424014860543969979543302447568851785596093041049955696320722002621366420712803038724842010754576818345525189639189981487519048184551943776685273515022736031491511531214298565088637994017320414254662476067548490723781949078384094043102191097209420087795080875601381426625175715968920098273311353379779134702648984782225624746405419267070674578153930841133203913963606089254619051343541549490705444417912245355875988725555402124428494490658400670043493837593490768997273324128265417920504690262582640266874141857666157583688428487183225443433694571255900621868327021425301751370903816624427353587634342024303650292678159368019510640339357658268472322880647386808770079334783183449698339040701278639796153651077485767175522677619886055901708081121832155899946276419175599641923639380596479141286367311231784753044474654561794586893048729790298228781743217631027149747885374003294274383274390026373218459293405199166840607738807569801269952398698187558671819557775980118380773123668300492494194883022410388685104538520557130402159415945139637754199755365674194822198504975610005681531046244679149457151924817303457349906359654663658837427560981471677777740475019008366382448448489205208004348105526006831584835282052385228371410786235746177212725353408665622546967243091116927991362084473066420362370117945276562262393103493058778569724095689105927849608318291150236088752769414917706280252131199785057008154014586079386318308113604157854383331610403259126391329763332475706051604488536682946505339024804786630549044387186947466791087639413009402602382863375485898472085831059856256775437011647086441471867061730518710981120160159125949885361619122968603520651310258424226082480196406114052647781463338586409884813156580372209922775025187549152635214213501978645088486567279942038808659502488608251073700209356706847964008352238465970907499863805826389934589011683102210539405469725990287235486654592122325557495950379001797893641974161605621814807608786981125341820976440915808490790538384100577581522897125216440669457955668074771736564172329962309741837669345432245693294447658862927580735521251621878272172476496944215674387260473481640590975582350348221654919810228774010055137001400902654527534847373050952595470757173442222038315594131260397610453652075321696829809837793069859999090614527006657821798116866864427508380480448604882164148001118314752124886581911586722751199544246900843539310373649826252010990313796599698824844197310962871142690547895751278232630285616746931364422466764867081963719879647785319426013334240118597329046136008850989038677551597583496507294236361686059300142930447171817484065135002619939197145886039192375535164776311713218135924529111534205494992043159155638536792520601704912797714865608991898522287555329157743653944349856100524028239206045137796560644815370578642077945716459891234)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [297427631382437072156180992,299349152539421879803572984547778447103779509574910470,2079918205322091903617055212040,1214212565989171578701367990889923564487178,85080409446566175342656931329540637221,143571390723706983691033610798794293800,2476107376105762890976389382757,1862021415593724234675228918374,2476175091301586310109243392615,166173459780890634394043350048433980012,3585247971820225133,303463109778391991545774743,3733781915305984538622388880040,309521907561303985727095501,288967364398536516628857550,2979278173592643714534763244889498934365392711966172498730023240942404,2060145019929479540642561934149,227296650639625908884226889,6277832133989116683014399998231242525263337984267302355796,20365975771641299059039754670261079,170160980676984584779034500592588047195,2535598632218290407782499500894,26947599393363873813593046565256304729377371176090545449067829402159301483,822207279377142393703076369439114132210546,3464754697250837101217389992034617386892966430164546586986657367212922,295012731618618142563156859,1328587320872917871394964495868968494187402,28272532314623523508440870500286664624048301759140793630532247327332713425,1393355174159996103370623866447514118948983291932681750195856932156187440778593256,14936075531768108915131776865653930946984321398893882181845137245054213266388226950142,2416744297419719905258283090943]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 440288699646331216994320676122265191586786651348352758736058679275829023172022654025811747107414918352914275551696023252536675109640487677916888945155088244926219463006095613296141167595286920832056608503549542900724963518795709108381535925857597137295772066366390739788295324297239263432442409200774458793096326448727884545756419968024337471102632812771575266852961330574008576363590216648592435589476470404731086551068581579100832905471943728877412511536032600104748547770920055190528193327791983629625023534464973835714659312340029985242724734196511195566035971370889931727090190973001482923550009212517751906097286765644883135106226238626890753788755798005490579056074275866695627270108573521931106332798192827831369946775642937328897151656473376448939813556698930219462619798012682401600167863918721259815419617616617366040498967230137501552393198170956361458255460902709027947955513118480756305836243372923449523539880119737957319913349164476003836970962807397143360012728754240832628779190536660423110648530053943301265107741621258539151548005495121762812193730001175227351811163270717160178351504820590670621460079823516702895573355985948661021938433152462428826905619734943365223297602995441933052040440682974515166937963139158216915968651265018254044329874016621631295803327940096081588931536327877843797889924335351160269374986391016724496139466386088056008129104318575521011954753417734623885024316426325772126526466361607343877374910855571880166941055416340660809921230573831171865804441284961353578128603956262913582190053804121868948702484351317967788194429089476682852186108360412021758058194326592921817537120483263467316343172554486368191825809560319065750662453315923299069865495646434320143535827345310740146298679020354111532880704541931526972416672386667209086534364462447664539468848547320884251993592835946071680387185159024188029557276629853347075631923639653278216026954809513493370624552070325355225928836702126451509272746269615294959222748651342984439228516294460361441414654152944510278711851260654869854404046474252218380766286993163109990232165530509166623928549504825666178202568471335525264378271930925147998414679464215660831834176732212113052561021198021176034848847051609804500137624482808726455345388280494875797646075796467133648892441933225646514858627037528789384958818229668090801136215479035727220043597009061273583452979696214778896744301891141688444694840895241834891389037264127014476473568319174269555722816246891919433516451544708316315874439692225051490823570869259851396276858411866745555570208286398353482368303840299185989663705471473584879624198796700288085886579374057839669227623298225745410644302892778342179789497881104087232169863419276869622984201969706175405150649344566819008117107312406847705513985834587738751630583317727478449482346576669867348639222992361660458216212871639157264011960367700119902220337732706349)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771049441046023515519247469790305,2535562346734827625166914176157,261155131941134673973363872,3496253383621626832231899874555,696982703249649489134168797501668012836095,250273620558495683493512530,309521906696472113339319676,26122913731888301884798,302263924560206647998694784,29731394652152737632496467910549853772817703574646058488776066,2179001770810855476200010040709,2416724941175538743136236750267,3040770502230462916860770070568091597897171827929100404164,24295778403438251104352458884732095024589715089008549130605558862101169616,1631262735466572576131208015037897760328865768494766498156343653385689,19482031767178800023007,227297536119247087384544737,199944919336299766221553043228156393393520450613323527267229241471890419893747,51428148134853608173933927492055756251152566327725369601181183]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 43206850721684004169629130528805341314663608375577670782123761043963292825030667303997149362168721681355112075850021353391718254973595961113933899846313942852244251845590679801560118057008905683331241500853561825361266210675374620387650459066627370760956472818700288269258976683186994418378954619229225018032397536172818137368254726593872984930936227007071258710436197835316767549301432421803969782427790344794523670224338260002564071644402181567983157220556598136860746331563140997754908308113609070521546499116436875189189109080700766288662470209398445835551605565386372750272612407069181587921274024145377674128612776382287476771001577275501422097011419154600451267958664658763022484465427268699805197885167797063179194762381015954867003811390517532102353556941408853636010128784934954883130137269626968737738149405938504218910545867054077202700366320721030415907544379688987507527362600528882759529436029122557162631328660745707998623320885790652052470614169851556371319917016082616883520473447389381235013821835989130567433032783060643572831546421385005280185986441607199971729608109318850448059220709831308857849067816045053020592227806775967435909605361079080194782120538835429320757812133171320336682629815127792352213573407968007260674500510597533202715768606782758428679640526950156882648516549432156474148436483636442632465780109900770456371740739930672985785739583051680286855356505885350017732632848133750218550485661162868803895149922300082073130817388726445213723655381414123030148071060924438521074167823184336376892404221465365633612140087246369489960732680024929204503614023445791079812973272398904982999836272159704188019840313249273115891261503365007617505761069039435197293440054997658106749714867517410113796373491314453819782231285802373849140835209341067041971067450176565076778874328081676141456019076265068309755883776856509266998880511788963474701330893857408111280632800470484232848462569589010117090488134678041400179762572924317075486522372634896607171204294388552427616115716137889546059110972328470467984119418846441606740984893588213950568098561347635249945915144701335300702307391645527871720147204386194068026147338944253975252002225611348826347332898293281526496685608635408925790485180609483971213741198608370445108141594713102141767488980517173868846395481532662186658993473547036404419053417554413921079136952859239656041477332175282905354641115504934098056053187977623294132717280154572610411832380432279089442491309142953420505955629789996874526273438962712725142759112675692051985012292677222737784056584805850852619577984205971938465483301770529401122807605375904893325344227131035640728702372756588992781946783289006898963075348105983291730314454241152907453735484948105090072679573923763848981975525492910209766781307506807262067456613909047317106780823516203492539937876736768978057423676085409143215331601803408627873)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [395143280257683154815965019562824309797128449475266098,843988009397500809115655217564417222592204,1624356273226525499034433767179,1624356273226471383263620122380,1465890275757773586184419428189,263307447483589488728319670992769385246877084535076268405284226916,1465880602580131108274844878695,2535530924109241540995827779432,199128751888009348403017405725426265568951484651551170034265573284,128619281042344424000567982643467833382310622545829,185962103958874540164174938004311785803324702097733752311035545564,2089613096006193126701560391310754934328002454326067887834060894586860,15416493375809273989673173392967661,68698784500006729324480631754943670841955809019896,104449294189525704914199891331981686137484737535090684790855221662308977001215260810430463]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 26594639312401963883298636646928225325967774979819799633734015935064018519679010240653676783092528310525982705420250890480797706032230138645477360981316113584358076844645751086614967752851623889067609380196062271837852714043823746831006481431040427926899907391540068250264742377716388334111963552091775961583101271257041345025766032319710034389158272855654553936140030711666564504328634916861691898380544932607068523113194770587944059119047988541093586958666931240027662258989897281460651440553429836996604992267466683390455192647697863402152117040023061587375832622192340711158621624974793893686604495372153336068633328286195025585325127862895437533378478188303718133548543095300711258343086248826350457262595155043761760032759417937739429792803226808312554437601388095396696201448502983788401948546556811448075239158906363028282588751338896634314599459639990238327127924801608470273233358717120148718610598736741717435300395709878347686583043750138543567989730549063353693386810510458738078973418452562102927990078653838431513425116042626413321211437362500616899064435159855968192443931991662366267071430981419158605286592786741222307498968075230351521097309374138210579562248865722437086423873974540435706084484651664426292793695657197841632173136672431235213696502641922210115643255963444483331911544915439696710459786464490777225086834080545615040125972765510931693891180013936026262643404827624521814602273546411233284241841472792120009535147449635551419847184566603616224861770581135008664603228910420165964854548441572209700777693531423264089867395255175654466710935077615388047119074189101850637485104241444646431438391389651073828336179297622884201789502896189927644935001571541953319528730269646862305547138488428765223141312033813203939083173531203656449016787851565538731802679036674379541496840564596410163922878551270435077023448428689424970906521819695500052878883873735022373705222202522597917093567437386438346936698426122153997979071561951635108220453982519182506110943680750421535103007872599584964357143420508469919178060286142580507139377016539057377870159399356638386363677116305860708789791111378127350259698781406836187918140791620599778025449440803321168108716879698946450169156762000508862918841144383399197470454682898746139790951606016769560970682109275161436223476400002961001936538541536071403112451342561132455623589702385520020913373759200194959684750743174543070092439997357850480580237795465559985967878543140164356481912775887350356307627929746940098071069557560590742122328226341148960626249958251332044413742382673946767249714780741320832385744059020706080582874110171647862837784498143062814947107730229739189920581789533215816995197861073920846724052750528082916517687717604719370256975834062977876347604233851291292966727459495574625290516228732)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [101555229588330609163978978,696982703574187843784167269321830695422270,696981374021416007640461382470852866132311,2452268259064624104421432535544279818792600824620285249906,9367031742828528622005308426086297375674747273,16771336503528364846031643914795314604437948813,2139414284444898456829077342609,506845536587872390052096520560050741089791093695717255397285382562,24307390202652299819406360282028787123810864984203702687058422,299350615468459355230311560141760688408768074083813879,6735543811396081613467667966744103789863389692,681264600805043728523085176865842515393541458956316253887098604031]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 29152459857087634833791862723629969276153812609507648954653721001649217449823913194526932411445385437172368797818423441814567267321889439604402366383418601954480485089343243180677452943715606146874509492144026369126205133109621988910860244231212669936446412145823290005194108138731900393293067722366219556321147935876041206853434703614673619714888149636793936156745878371503910544344362553866412797330380385608366465842749114670588523522384354333300793842936088052552169610118089466420612973230228105646161284419630794539577192445161167339226696653111579055742195086795065672294426905114592401911593068237020734458432561327542275634113667254472481170002217822867477874976231077044422097310227798940292241823323627988568689141333353576365380280265586644472679346934572148071499838592165622970053489943308040179101489383845634812544780813572207170217828683531872967326743343418702495352268072598167685432072026682580284395970122808757778281684974167116156118527114595951602653020609628992120288684474154056059094470019527560453525929694901130885428487452532788078743684629209861844739330243335906350117049375895741495511810005862120726293253254007427950430937729866943311130880781753757479805137000357697371169246543332278720532074397087179896758806711170556813473819743717385875694623895594892735450128219641273176494736295297489618297267458152912958544098455165031235567037217303561921518757659634333422165646406784216439331092562251638066388951886213346967019311294737072562174253925615959053786040453598605069119534714680011125126252135142274660715228093273255302478344012177732554198965834630457899066970864947321508561924908555542527319372811978824453880230284555524083042229717918995829094763729173161098327650144940573089456151630730098027363555962128624333571770305217382885681550760785567972018524803572619778825088599236328341371404382655025407340100237982017245130558117204656689335396688841649796494978228146770541685069363813489417254046463331591516585180448203033510035359525613968483216093841313044492874334447476708492176147158102676556303264270201079673861708148634356390681011182576521026964169313060780912486337771029921724840247107684774384270745847313888076284922182918143540527160640911667387617586622397796731314490315326818376913530419990283194952834037319359637227333016169403968184507065709046671385809854238081379382607205736349145380680677200758734428644370182234611744363678342714064594812315047450835273474618888082512033418288370361108981681591319197816974804157894389697899810466274523174683555111689037617596853989520419547005719044300772045944493021317952180928549062869591079607667569577889832233394365934578224874829235539779984648891380559800366472772797639323044421835865404852026838644049749258636509797241603339823304054575227318493067810354279668521572)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2967210716268900251659569413264876757083472350064287500989,207357680745416088082430856162779418068797426261893990420455180990,28558900489821163023960917284539075,2188925842863928054217504737989,1862077030608663110708699843291,295009779274655323624327900,25713460976401447441935503212953449669198451127736203693607812,212295199244067913776315426868136156084620760784159384754167827336,3783299521305122719465619835794,2452280241916548580494458887556223259597078983611205110681,27155877354625513442227,36962811947888237634155858762336783189184069227439803813415903,696981373615767788967370575634322064133089,3367337155829698741366790704098,233955243335930953367348563517127805926,2494038627903534374830239384293692073892823171278474229342888824228846,52027071451151547678371431412401252881846875010395731973983231]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 776073376773789671914465870344287364978754404016807375856108946255099764826235527771072248795343833985440743769449732784805658246854703568456161113717064960777524086810861471975763936358666988364318706382766226896864311190261132400583170377402540219313994623866520343172651279200122175413193025210432945017093229079611599022792224503302908836337703706578879413049046298272284044167619602977271678792399877464613823871742456530156362651001730053309059270763307825255584650782896379937974974938795136746934645263407317198905434051986789975099157593877489699098783241954893164382489563394317687038275837522771651578464350691227790875458804589733516776032547203497155522576305253538109491859842980300212430082106753461024982084284002336501551525381504957722030228292943385319543643800991888526543667954237819415488200504755966504279059096097319270584635659382200449654257662123015541452985282234993267725822938610229856391656455117447921030460321132243052155194038405385571507225473909004117699191969024721677316006190751246428820965356341875664463305131725364661063450387552224021446700413588938480313338228611402780527679160126466285739457938988783742316663948045822693871625517723259883407103744378273910702855718900628389033244890644793937902970877560235488028444589972557858516102496496048012811941244247333451613178558600855331938212198518885070460092942226478641650206445165739836467856129517997503946666751756300760853183021487731848887445260093607416051409704324841109382949708867992260683449872612410727886402554194143315676447062263944462335208268974304498373173250761669988257346435859722473171891909062942027392387444929615282585482157366313950630870070904378637722322043049696693139227126306988330054911902924675151498826735912059310038231026663181277422964493038807671150295413752095326712780872101882211407893039288715775969136406001017423670957110256888521071106633843015862855479780992046701022424727679238641692576633695750526056530225198637377277189370827543530801359121086875711317057363990432443345942722414374287816979506349726032944625041464753193301684703118687361539209793714553197122527345244134257254105879387349172509784109310502678619364293508229689915939320717512059937114661323902647479568659395595645870474809653513573148041552767476414776739492133654980920758268522095258521523450433095883937478121502492712288995844862964975704810914292393113888179663803157769111297242497770171417777256972189297099214584886207130889382659603893021207403652278823102766895364068794535736760698776942374753295310726185523878214612165965798277361691196241572898988166758826165392310616665724275430853352232757258186299615018053896681992344898919855080279487075237955337781031344934929493427883956751257725269947094123409746513625245887399912326193689278708504893604041470776458860770346577298577037685262432609621435881580)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [299349152539421877809568701878177597593409516833688629,33913100087572523981766689873873975,85080733846266708632088552369308716096,1862084287411306759111644630082,26774038560525118978765806822116420,210649694196339155191908291751319538377593142932504595429493132360,1862084287410189730055487114314,1881862310573683169057360006220,81488440516912331826547758967668107009205654572113,282921554708838226303339602,3387273556539072474077889088597,8251972706159904779941908111781124901233642585,27747218061667197406298,27155408857102856113244,30506011840789780536712614140759134,10304702164987936518102485066075238,20771505126306263556753721259871337,309521317247553995839917163,1393963412008169172878099115097922611334255,658863765047480833564429114803056401861745,386718883310033793459285473947511754376346042442555261229084789941,1677034467512700373543152785162905922915511,27586226269962689858565979925826747,29075095441968912059580,46605739850488088163846120759225177586350451278546862793968881,84772670804908591281489503530548404936473569938709,1263250444722801724452028678094396886666530,8251972704830270848738650541472343243308715300,51428000841637746670546616342409258311434718086714642706255142,51428148128849754674760254013605312545525841833461619855510823,3451274714273353141439352753825332433548445494069379033377517328977194,275159607076763946997125635692680596782,2198774960039219646396269219120,85080896432399607344208680686349733170,309521906696472116562382132,20771663597138697861373962836725048,34536322565486463110458,3387150241825214643048379272507,170159196122080137613480484889288035646,3763492480676610742041685413184,1862147413749195516107245573081217633111364,11195671072365865904995880461569725013209107781,74901998919,103975590020780489202355529,178940502614059584221760843,28558900526089675536221329599483212,2535598632220308038011507199309,3387157494051966757516339891534,17039163253214016248940709105919130666702753104,4215745322583248209,1181544793663738137769156596524914416602456,144231542195280534396027303168565628250,265987294922151439010516316,30830520495764186554722439661014366,162184964378315543928678748691175361890,295012731618341065364524387,170160332115212391907878313500628929901,2476148492572930182280358284654,2179035620733156281831045221744,3109858921119466423308212686193,24989077542822864854470064651554163,29074789135630457392500,1393962748367875472442148667154574142262649,866419994676602,309521317301526822622416251,79291638120817755065834043360287882895715547532676,20771544757308350255089959535922567,34388009956583444467112,5394994977335126084332739203526752022339293911061308919227,5395033893104598703617467942593711546035294537277879635400,20771623995141681014752196869377481,9946818448224076266951494919852163209087471053,10142403245063541571758180453600719,5709671416650001142848737750096235078928354769,2535598628086219735279078100435,27168253050528675811308881597519126444198865020659686554785743483420888543,265995560072326957819907552,28558900489821162807697973338230241,2911884884724587850317941327790233118787709255734807046529852438531571,19482031696802539785716,4511966221462786700217767136646107265781626678870448623093,17526081796417994928203347501469176,1053669611143396757917007701444640738124002889399324157,1125555034646692644691163291524671100641083638021672447]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 233021240777944806545370139713091161995953542340762774705218715255461885061116445265607962747182609388806059134392747506968692504988208482280228164204446390620468985694769549927374508379481475869739192354488302733115726761484969394744531097934147033912445151111230737469136654196073168389312896389915386721204694464214865355719007062827003577922831116567880189624875088193499544440179042071975454581052213723619788296475668037345539407993352081043837983412143812920252407567151881832843953960222528143340046251853651581239363167621899750998042287202140899172484561070676486406816674376740827901672150438692639778773108590883497941711586983286072838378219010281947495224258977525430169593327105008582881447870010813895966619291505641320388094210109432623366883665194088188826827944797316339860134981446120626015495999041157237535438992258765798674901440150759290443790680768550371798536797774559971924327756845694527928582024049314371624492017134230897307756094573110692108652641260608874784100824118912695667715070710043310654103766316544683391441499929068904488156058763635270020943241110434187673356789771982754729063332108276353087384800307471564782564351858876180431680281228321845936363343783250358117509754301411484524810062251095807727323078829370169152181479669881044804581792396484899758488583415597497659680830837323697310075947945651916017433290489215243651007208698502942738590339835629750144546030742979951511970429458897939922833988835891507768353802787863591339015547410796960087271791254259109166607045507679849214784276629118858037196835636246380671757336472955281020380655346775593279500575440514482381668995566788429241622074688301812129825305463451675328908941914253584678588992777279481136583198244934624973406170212480030245904611857300144198425283764263177559124004490509728779126731658411698624748447713835443358741812916719287091907296690678186504421165662751266454815158449775352562513828870951121723795837530569833752222787211995238888291723901675969167403236349456078586626441910647266958221166178856089443561724558284776211782962515193052344013711294597268438564741359434921326966534825224760844257748567031283928569196596206179586104939749985917484113127853159411932756517199428560113679315131421214318748397460201703753717056319040619289170461255615996876174579195397522699309432246106252478012588043375571722904299090272845023964379194166541771086412750408758429650471942190465941211907533571016476887702087309006924046458916630245900943715540464033615944791258624433796157719110403072409196718176272529072815850823552526597269475828703123222271713832203599590996684088664357811997830840952881267276655549059622097127977251156267615618194419340069716273033835257396525522411731524571053547315600498895076833694896610032200230378514721496461052626366291758298267053617608501249819237529089038379272384776945770534398484532884315150253690631323498469082376361814496835721038328469910472152593506712948765054946253357373251396401274536012601142389890620005570910172793674474770628240708466777763825376426165907400656944993067027474847585211542247855393)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [23964548511849674925088287932212370332480010305631404394268321860232465931,2416724948111604731999782227469,1366659066207492733503746379576787187256846,44195406263058310780991110240728325583433107421335995076398608,5709671412660775642841675329738924394325790225,253901430926938898808393235,170160088815503791401106830765908250137,46773628245196810254692401023944452720708388113947,2535586541190810320817108831772,86599637076337731674655655907313467708191131094558,23964885522705764887602936004410586930353686615671767558280784246307638819,208698694095025348174894472289541934628,83086648750906403705342397664388894251,1257898213499503969488221261394,2535569614457565370476894113398,658570182937877378986816580942228696264553105737731721,24307390199659145759639456074773856007635702382018917682401105,205712377055350414414015728235086873501226097689652952300243210128,1584742191379025358923307438012,13805123934923427866175923793940836248113848541016593009846337984614977522,362208339611475186241736479412736648611245978768986103,25475914764209097524529882198790136,1584742190787900855433954873337,939909246607587399630103313724765270288373785452630015]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 11149280857023866929066666486171021142688014497243501429150685823811486750795332822364498452648945374685357200181349687681422305212387920165949914792433505927574371143662713204493129401177484662560749072192464986475156985252468511035191840817315571810376104498785110199796451361505420127882222642602333554783826167133418955452821636488372431838691612034496762295145185720397870597873245645098840807477855711306618558546603894656011868660485972303815660081115069919185356100617702447280143288668156021731206960528686474259948554668468246832180935642448115534739428933024702073847875978755946974827542297124638814685596459530055560790590804161484013752492688552852446384783718113123493656927127345285996713381138541765111356742023551859472104157777576846160393200428676712672418876503319360579214049548845390524704475310776226500570801990383349015830811411167106631778907796824611092108715232030195058535054198367739286475272102072732509567134037642320396219239791734907321098020471038883954681881338247691872430622995961317343932577103248393325879820991744969991260856769498717962910226541845267184215858257160919194634086877045505768339958262557912523195224376721642408105506105644530482545146950569689976967280119717102538546281353433733893575894784775638372940682532519885368347318082338726467570223200951325062828840219895832522556480378777150477012358564799498811100117093592004522263681248303546073209022986880963351910116816734879446967412754308494014348768988855134535136888030072151959003480084340135164341581934046800765283288127788773264553762145263313030792577516313647007656246038924824343975831261223617090109571384232784324232487781237561311049127179026455798034328124736921910920505801469959209080381698116360438346825568238313298602159482585169865445874529398122484595558438234471590259178763057070703353023699264599949910876296116974394047726242441526054752284913863782845419840121697203750479933873248847591830647707261702922037964893259321711093364425133534843421398241231517919759935025889464289123203449200754001959772124103935777527753475269123603683378769293266483341059077182209542350010153395699562930883081753973759434087167132079741807512397516914527440938675266971672613629064174364469037239984538628646269356590722239024787392223749879589826079794158770218812065400036465810079474941584759977911761288297882800731482197427571584469703658228260438326272334752877431000549698418633861553952648862547180849093380981401500646284194113259458021450780041319393122866702665588421044976439804100351385092449120322874626759933975437322597260574914072265912572279559475490790820769190520301161431866309472331617684025934219151451170696804603855611822847562971761974698284826023283446250810114159056523117112118639002439081309899087376597746599742090189550174480191966134043264253468678787747274455152040132309213416897772013096)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [205712377055338431561912824420406627032048218028861160432551415899,24307390187685427105337660534622601092042706293809233525231708,2060145019929353439854069305480,24307390187685428041990739603415631962113628491545884293091682,3065290430884495566338816054610655836796485479123860935021,34830984026923499442543,170158709324451071824948981446293868916,2823644389938913808736382247583331123976134417894358038948745702768276000045879725,3109852876785534289533020754350,114737691729584465452782662911929695439584364417455,359215184213620003345124097129972582182176255208149426,2823644389938805964012798066871056523808505874844486535266517792132045408830050771,1053644765793957210438111860785511574462281576398475748,206907836801187820140765827065666338127009960502954106335510567137293510476880386550419944,13884681732624870726612023683595775272820539422217487781820728307327794642966676326213460502794748,1053669614800746203701641704498972127035605750457061887]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 725975125316840227726998740044278330653586166868935261841165297558980385917749547263428061274233437010183816611602441394517464367444133924566171847879414258094552144910497498255754966467446285370253207421456086854470120351582339230310498891442293700097465956775928152826596107153100612317618699984720622193774697669314703789176522296398758671284969697042305804686432432892273968822069053125731736632627114433560133036307720838135180222077208763478953856190183593766084270182442847211919200817362288262130288610450272484942831449515890131871387441127754649730545864533446394082017286986962072102043902852227306298364974074417993994048969553018501555319128124747720453318281764721191007694998854057943129441046981400550351008098620545488604059469497651840959237827517305202101398619534191035390837769179612660061220853429051042771424315023946416641278710684738181408710485767374522459479006662652649017911002225652865543478260040263745814208428322413505041095032479851892802344666887438204977678766438774997708534211932560241411196883012206499322127345137183055472790754122106348728661923920485578929602134775597729203409463375702099869074040071805398517506678798148319950173368679891659143442559496241313944405221510853120890205256587497039512605320614445180285660158932758809405293959238547322403679603226744064588569165431052429414305252810503548169555106441308677192568335428710590462585512670015379379052051469686123547196788495796485745619208450193504898666480342360539071019382706005440835487308655629286080105848704837387903516218292069044629698795431567034849271616883594455551643733248063186660349041908036297743430074034339257823795577315007110619894735480686139788695855332203472253533889422587590697537144766382603120937912763064894563150471544656043431017931735852994680137627147460843068335285324077009094293420200881115007423242465369035057591048861305653779658017007261628772503141346400482936334536952171416333804763178380592824644507071655434697814100585282355132007518351589531698563453852389934001189722768056843418585986414744979434890302536660494268835972621725327411516916882839419850484799050413196885443923376966811009589367471306808317466438769859477993114313330093788655814881665946547730055405752713402115321116977645114277832241237849580956182876983547324153750588961714204542447684952051439243919281669955274109966539183438207764190136328794037338594467655789430487669685374605529845890637689866432416607224253064788585249959525098891975651177627693257242523281923165881813043693572002777242669868784941182739200525374369916912484828332556125044689269740717843158497463561116790221022390674020658782337814340923368729845869900684996390221818619536836169557431261638269251377383041120311693167287176118617460110237899267342355665003835794354003117636370367238279712992168710356226184255199005367991538437799297520)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3783443383182509027734415430187,17039163276476479889332722964336480395108307624,281710119789571284071142057,3367337155829680722554127012534,19960030355466986186761991059460823,2535528504486714880661361873624,1871978128940227150820040266610,42074730927477636279323695494895369105060230349575228943786573435842941851,76533489648265296368252285457968991831988950146878379083256737,5575839716222025675783233003989796429482447778,205712176506865927162685835864135905581805941786752296568712942573,205712176188082906861190405405368770798002873063235318081160565759]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 49256874978024023130100035979727685485407090238278454022867170972184848692439373606267519537762026757862467433741542708905977715765844224777010931157594661274247164918383135901955923689867711724397489994008204813067631644173190884245815128097335709385636708243336465335259234346113468377262454777536609513075326356410971143579177611251266964755647653515913211907464819584554728026097637252133375244576320677753259499968732965409446895538670802047067780424120359391337935984250230586544951314545561532827741106448770811883806918007583397730713374826217178123535787168072259546505492224745678759773232290988631075006012192542942204609336601553882671839860832976496354247666274805857944609617568496605515650667524874685139204707345811674948413710086907305261547530129830236022124577277829162407776936051328156589614308018966407663571760024507301523427867420076780901011186256801152203516829971885021603654663580398143270307082028582930633589097421354664465578115372079839724326544817115850397648812109419332929351088725855021634696734193495312290971100913685234311844640859363964778281448640591713716063343312519562707045064429983209920326296214182551200321163563679876436750627013105154255980791496279984855986197264974816888208080088947708483438959205730185099988012022919855054154842423042564244818794720315516046950653891908254432763678534398958629054678925583111243599042320033577316189497520652299608226110951571311085492171902833103296619462011797668913930533921980858295104503836557891976844946325737800623332441256090067830879756473841533163711996331726396247008388108985498905431337021592201840550631208220077811149180965218334248022722173598591198585736563648821434044192447527231467504250055905459783015098316808921492311452931695014310876047242865340363520504588081360049820385161489730339554873621761606889037659073406705219932147278161758623382578371166685615685368719555018572916020855058574698566303863985064777746342429921988718618004943683307400280014014601161156434494594248641539158828324556527244746516593079275017343369686205702283517005947319250922431702633986451439333850641075054406660051742117477008344980163473624531569773446329688473685419294296562265249918088177186140242336883254318020835661192445523913417394828609076530748793233399801799854845980434729875825139835993041603774819687216012756008035974248955030874402565629963809777594418103287283937025355492876644131472963705010641676909046058330962724145451822627228313859368468433239429057872546309347113393780938300718051948074003981359172424340046787856067857119485238930239926082917389702382587855234383393108783594665913398536949829764309407393347026416781147494733044808208096895551082950528648530319232252416164921923274248841739206557977373785487225055388297883732173034345707176228882867875079681663693274576083596278475837519723641887329)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2535598623364970281461831848979,295012731672595384574825492,34388009956585592345625,1034580697397532608596266224913880321643630,3783299521305050683860203852911,3065290430884495566338815811201931133758365315151728039025,37782931523471180518515,37783219707650662978676,1822441188097977417226865103989,3921945176271007095977030374519,83565927869654366254693435583032465133173774312646450940269707,265995558306801545015481486,19797771156017880778713777266513041,295005647204031174551426194,261158970233154638063096980,83085918346450797260202215567088702616,2139382853850444818098602661019,2535598632220019807642335728796,295012141034357510748787870,309521316328595364503639200,3763491271455481050865130689697,286533720598761378215679138,2831084029463771651956413274580257778418432953039653292449974988668188572122698938,309519841453951931620283615,18596551996449538069732,2535603466890064579184571405561,46408074380889206479417902145121236027346931766576,17038967250566775238913589023623702496122787126,2965801487049774427632083849131317661787103150673960582054093454398821,377182886458134060153290605522074959534712563228497256,51428000650067034695522153953236107112446688249751100583630191,85080896363045947382709650666342569329,35126762262324090000756,1862084285050087471287615640949,15497504150216197642629692290258294,2282660126985244854597879846655176681601230434559821333420621829267668357578577285,357111451480930384193044457146950507785423039518109845913837589962,162183422479377574523268365508885370328,34536232504480978458074,2535567194687464722361937253852,10883950697375274071157171193791220498294658533,85080409535697858171204295729114797543,32468539656637070857706,20771663601974991489778396503758315,85080409535697858466352200908467623405,2925353339526261921774441296788285668036445024242414937806921250985471]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1413779851034288550969812992624521927805953030963050585565302625680349337459676762546875449624547621527596708854147269108333814747351329776969419209684897562145042858729896675657964479856161782921374867423055152528846084634002023196293916152501013981161313839364766681276869934854424038263616906178789545100112634525320541638032188591256178595062043891450715147197694528635641627203401608308481549041436126925834948193308502104253519832088193191433175732536448301743171771526778894819158526047624385490481528105885858016343636109678365116886312717227874328868775471770151630943259360992494399985908997884015545452205710358836448670701234027222952348529951984127403952176341087765438105990621668490435755636265739370813131556363362474274803106235584138042004790802820446413982464330330634169269323881269402556412761933069617768666578937354081815761095913785579994996469736315148377114191545405158867050771333663278822217554534805638985875204661556105563500888622159372542586229404154431591323103487019502429689676550947690795729813811287198745436613560418525576787474732257349837592576434363440057080147496396436049678318362800594044827697193922046719899042965857021411314872833902604518219927323117208951063639666157901151375824337836626404571775631423592892288610608251316971261117821488903329333802922277965866819495926458548416247576181937545109536981567380604785979204489395304517105826943666705401314464083372671016496784097949941501136770215324627946978615259620428577125614550003688396093485491534989856917483831156438102768706151224511816910862038251423347999227332817055663426333729490762711281997658042479021036725961246274020047365395808983157110099211868338347644420194134329047249038910205881887350970505451899959547728712353742328423899201796891639536250588716959422540364743191603489076199604475561165017814332347117100020530151297240748062228702964644729409243489369455756500052828183372705941455018211981007292872566661724366568488642965103866958583806367719046680575556714467209761701348296948413575271620856738536891744559305057254197010377306273402176686190053482747469617103357671480706807787533061353881887837879087339865251557263953141637462188126020234035418127519490886088477679372311824468769862610549611613487292500024326394348992662904621648185678322893279554511170435679488574378861971293593328315136994436482184048249688796277265338049449596063440169514154346631974728933181947159101453762389383227511496759661531046875636116866045850643014130317037783591694890870196157948786649234444758217118881427280054107700486403410662931798682913429029794410747547808125051151659387703323323782496365464113675432543953478258030592676849595456755913696158761008010266721573814035945778086933333865592303510633979726346350700862356436594495377818546442672272898481165000752336775954245497237018119461616962233721930302469685580517397161124547474498326595936418494541477977783187033145996890091008435410680670272139654804618)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1393921536620168840063261458843944339658307,19481311094466365249092,1465890276201089980684429841989,1941288267277288304173486986895,5983572038788865088123161797606243761160524830465726404446,43591161661241380302755125636355499904760762972369587635050428,1198462580962195445604309555134,207357881612659637604067793602299363539138495958042836765759854573,20771534832029731627527569276622831,170161468306633891232992272972762732528,207357881612659637604067793600305359266371206496995894343305353206,25312020728437481230469703234002865656548262819656724694783994,2535530924107241698660029323260,1053669612035432011040717379830657215133266714001168383]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 12217207410923546967961211390398900088700193221648989610537534743904115029199351863893855118142788504962921252525178063425605898752681322424810456038735065328539606074729480089344908636080029981319931500095272147340607763365281962988521664067471731345375657713847402181854365022660241738538964979400233785349097531651513646667669187234938318745305891156293219615579726239482732889684781478385115490070998678671774553815326600314104137209872084456475077983338510090807102114434999455675385213279932061522443745933009028446376670177551262449577723160591982096683245078548173528711659437855939111529060043006257365517396022125335111190933902979061571183713280948121881994447393211081658343045506558947812484422120425878022667043673239710954276477883288564890775454658850347793242512923861317336952229571555834009776547306035042995680218773262614761305188566825022482830723311705551278180024766943326633442578539426733147876828663070006352759285736214471575424927954251270555673446845187283680503640523230420113349569323680883666574631854618222976712596888733233824143520751601146959835693344664480247785209619362808934542995456061227157787822771203051099637338264647429180358424148533946381599672373582787660022733766798291269866286492636301589011960313248230370693459732111306024306497550190148626304679296074178983154448702988846820743052854785889839770406481734543935321507061538681979842757533293376157041311439861485341147565247659247757374429709540273520763275739070733076176633016998852689126132638933102527243873916789097877747356046989998715265982748498537518420153841913591851180396112080865002943408611211573450563282171549516416186623231742396573083938659603196502071412839290812928808034510353312203610095653851485404206466711188242004744835017943887774512933913495938864965896016267925349083400808265967154051688630697826970518640334157860724368705029450723743239084002149417073334255776766265209224294303382214766200791363834426956372448476256255275362463808451836621841849648776707066977051254567985201474734003726962231452270608415970314051618910327109247027817034295088756362912171474815410810256870696912596987686427853141779265151522486797507469924247935088909767978176520322826647579951574617500080340509428990688840264991832451416754285716110971675125712597502195518281481893060130786540868609646054148314659605641435117484826087799094049324528040345096578048581389276803442714310423283614419298984982503671083491853890262112663263943798137210529736620377647422094613153474930068556463324631494462546035318298139879124984930406431214216704845210579722922487694970670271833515263935757824983044867682610271388297976610308305936145454466259516111397514573440601672995594400909759678284884180988934821666318154729086369688521020547918119314765459410997277746743745898774)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2139382853850444941243904972834,2030448966096610019133438318628,20771505123888708074341511910152270,251482546378110280455739471,14025979839413892311333002184460507769643478845055066024108438223141296229,2535528504486444453575875582054,309521022099644417903319152,17525824338742845138919611322620018,646566867314204111293068371961937597989994668260677862,20284588605422479766244762825152764,2967210716269078679403881601464311346006766011331977501080,309521022099644417903712666,20771604159091850724716283287853467,170160981271278016495393566037111691680,3383861668302517986741587447839940568190738829090477666898125393582507,162184964378315538614845519551117318572,2452268266372310718820259314762138571297309584167637965247,302264220284781501362624960,34536322565478410049985,2452268259064624104423426539826950628567930809242201184709,357094578018443492975279804627597649930348761735193678257085569506,89161948653564465988483466203699925825209479616998,357094577920348812583096649246781034460041959245473097688094956027,170161143213603510025399855116448651772,17850541007543716963341721175742975]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 906790871827173348369936725088591394611606957607627384084741703827288297472439048239296427642968398341576736638314813624273920923921152362841226137440477668419922830460141314867402363103777427557874447509942948928157894578696750656526158093808876590809554804795146423052022747618791901623275591675032389434919681508560585741853394223032211219008155143070515819739324304184012237129475533913413177987148120113998579005201905829415253657129767035483282352126118374845524249495710564036744994981857462467920329652902524161008283702901652087994573978579733323186198473936780647655663405710322123950697242949890236955670639012325303919371294321658604684705028532878361850419588444396133343359919916728134770399129078523220009770362724664806771622458004359671442500689003662901334008763056393122876326198976586373132506744555727129925215534147313981529370721851766492093291318676289131136085328450685083402390751661303691290166286856806998013375528925791088657399083049999495098051423050710059044237794219223628982276606511441880642910510352026292352255541750560800109129586941789027458121811871467170504207789401650283703377530193097983405967477238856601096590848884117895881987249749721950894190678159669611400381554252222530673901995608026150345682453190684440694642917762552384792374752507346296929058007779234074271091631737932722465612973426602910422637656332648304127092894139450488281218569876401882965608331450563299640368271882390646767265985235990522872360164317070749463521531704611921284265256386029652747974100319109966106713322634830767886374672492661613174469974337736152870236682441537087013679754792077935971468312228664300182358710551568538552696718878733453230928298574151231227450322442659610811864530614711383682924359489467665860851270466791266821951727513650416645125649686246663829229159728026834794310476185211105935092290948368111889666943106696484634738187285935057748736326733810493459744346631485329261397845833144019467111275559940186994449444946910603157299967136584256183325105389750004168346633731616718811583405215224938747305167058417522117040686430931807251918631207217155297148712384555161336877516440306823089652429267425061613431209367409223476712773862392782500321008658655657756385203411652869147334920304592897572514301348831504922785288939970866967315384595786254314600088814349545378237171962411538929634705593306871758287075724493085577506425485573234911815935106843704388746318009742620136256482948811907981083307198274199526860346385506814466369346316044654391790520768686248137338294632998028542321154315902735621953153645261513446144127396552952189816522718806229963717905178401153519329040995739416257123852497801919050515660404202042608445546676962961946824391164560682331662430948817368965634341960370407539907742675063005944573662859733714618422523210219627227985133)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [299349152717849622121756901312766520887070784523688546,454574999820965605759801955,9244779440161534910760419624682398889352559214151657871976,2367151726802740031521340152433,3089885198654833680965308251831976626436242055835293866627,85080896363042316620249683705732291204,116930033214322419607451976279376686899348718508683,28041825482103433353870,16815458861066192632015828911533701126926523030,2535569614163210270363828640447,288960574339203587943062219,11419342834629717435670828586998769538481216208,36541644597097397193550868137414295883355922193105,299349152539421877809568711781697911876451714416040658,338263096562263974339563109594670495836737888747870931,4340533251528541739219791795064274697699823905437695695572,4340551210460661261354850681943499115385569437536783784661,565742903409566132482637105347148644039818410694630102,299349152717849622122000310037468821137471808274520791,299349152717849622121756901306720711125314928617544408,4340362641673406278936732369711642729685241350496358849241,4634637703383895984011652772682950928311530326153786645213,4340326720884915096492960537790982328719394508950968228574,4305953665045813984,25914941254107102733281967951873695173829908423603553303091937,2972677039846906594,25914941316966289359124343184467829477931837583772589205576419,37783165745836175874790,28927161102461859158759,27156814112127991044841,34241048387993196059370,311025472192917746293422384263823250482276670378078846704335543019,291289261668002379443994098229735831758174862195265909875142122220,36012007788691680156397,37783183533699854129902,44193248485388604888122777798696733701886069912888310304955119,37783165730425295493872,3723869933544035845960016648945,261158970233192013135502066,3723874771755891354516119673587,454574852319145377717312244,178940503388830470720084725,273246162682239038474312438,265991426614281858456247032,261150114426746624975330041,243562799136242958030232541830054523325748763180099392826199595770,227304325025471571130571515,421284522401012804116083821973262598489165904954599084905982417661,302808193636343868607200368071704735782624133074442054817561533182,411402656260300042942912853328981992717170828089792520437975571199,268403669200385184256383744,413471373767621662277950209,309521315283707463119887106,3723985993964836027870440348419,19797870205722967851818104183511812,3387146615047755792576671963909,299349152539421877809568711781697911876451714416040710,2535598628087192530390775520007,3367459261470054914375728945928,2139310312397661472357356460809,2139414281789306021509197716234,28559781940611000341638938524408587,146889511131710429369713317867240184588,27748544975167638985794910595898125,19960198763676741543545741379394318,20771386279225018552927245278468881,20771604146999492466574563649805074,252571250047660835529323774009815227155,4745241893438619448709773644251639334591792901790679644530248000297748,85080409565396324542186070927821396757,1203318877138152492454736826637942705249046,691530872677321210459296418401600739629847,249922448552422044208484159472370604824,126291588978356365786490441421923310361,696982701302300468184085237422217180797722,166828499292906827820281540474875927323,696981373615817339213923635121848692038428,16771336503527796889041511400633962336591043357,9679046146374939158731400520604048405415123742,1511898227712927081130034053808294448772873699927118016827091988794634079922903839,299350615468459363206004122731976617860269082254334752,302804980373313443235011917614986959291459332250904751552451926840,25311726477321014548026930460796484869099011759495916408101690,295005646213179894176734016,34536322565486464949058,855424878402372,1214211236355279984688613467906015457237835,4278468282136083506145896520524,111947930445,873017064446798,32468593693245193640784,32765308862096431930194,30937186600775485946848984965084573337419927929875019856370516,21842746636452204698454,43392476766163629040650736113800206061245699878955116254550874,303472260372298475667938140,411420332578786891835943814911997745505798572322724131159163886430,3050387024349236269296121994079,222464193483615634893593441,286547592640418585009412963,24407338781228270947003702235051682603358953496551766527373855877094792037,2535582907033158461037272193895,1267796893830773849479407360873,1198462580962231474401328520043,17606389428134829904078548920490861,20771366446786321243175550312143727,2069015163893347688437581208956023376337776,680641836936118580722173575125834830699377,362052183487934664920113073238602720505490968128199613348051704691,357104622165881784062244985752134474349221493177859399291813583733,1393932835057796240167780424645532648495991,2535598632218290407786259176312,309520136601859292814433145,10304424831359697510227923646307194,295005056259649692946291580,28558900509164714133658722028542845,2535528504485291532071268735872,1671701009962839384135211630050075004391618069716623767723748033649540,2535528504485832034396907985797,223678138060719571755391878,309517479477894426268162951,35130401237668093882648038059563912,162183340676215143111669282402397379476,3451080531076321560921927981068747946932099078737473563954914156698520,84416120086069619604328332739973503899,2452268257602944023015986805786036924704640678601062407068,49618552503083240989666529745252279294826283668437023932898206,84416120086069619604310258960319699871,696982702843496172789981111226475985132450,525619979148196,6130631732987143330545345278175324598313165420246395050928,78742416436952511128935225763088879549318917841278200852044721,20771663611648759716404789316115378,34536322565475725695924,100367099473929917360499226163857218485,28640030157249989430477396732697529,302259497341694917129952186,295010369642523277441129404,3921922203876150990060539534269,309521022099574049157307327,307586873444380713468788440636807217818335061339284589912738889671337033948100,412262447948007033103244229,26946156858497264740444244436016632874253258627584881179301679149003398087,309517479477894423046937544,15255103678543313638742456420062008920461073353,1916614522122050365728239021614737618951114,3496097431895226099179147942859,696981372074324498775601407787229225442252,51428000841638478491844628734114342906372045089401631786458061,93547256457698592356981539955834224057236826643409,10142403245063246333712832389962706,2198811229291168968606778940371,36012007784290412420055,411425153981457832761278852532008122393241435576255915903293152218,295012731402225464567684060,2198845085706867772596064836576,295010368525626168585640929,253896265442083553451727842,5345955096275116910142360772721727248643017370496037575652,2198847497065253061516075752421,65286421910163812320959462,10225780077765292870779139164777660688560818872898835078123,1822429098544362923278727666668,19797810699976127224593879537081326,1214254436833060366877486708486755272645616,696982703574168036743981461126198185712625,230931693194456982004685810,2430801629386281350972446972920930015712873277811703224309593702547950558437858293,170158709265010602108694607722730970106,261155133310233358740511739,2416681411728744586536419089404,35274084231037936360447]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2309401876561022096287185831407405412318237832406591152802258795305481591843648068417695246714061870943492866921793214021140895789242199179658830115285166060530196647227173458374316338145793258805103085354086291799299153636963815605796539540651347919949416925016070064701113119747002886210181945426384288556349904809173956703940356038192875809694825670716066157148919820848187683883652209771715850919559414066057076243692369085076470014477903712016850851263306877372872767222329784133020522831823915048587017797719782358440300392622003682853531710947278803982538466143503569628615523657610858551645981188874282385511755061553067675335814724286727101074600820435945350487977947791227952582262898412948660547909197551963746556698860872288039194876191646799973019226660959324502191992473283392763217107649109574934668421837913131064258724747352692076942843000736054710215946340999719993615418297277899878705847322836049378716445615691544096871783986402893422854605755815190609205804856213498233626489754068745743606123831813823795236765968712904512135635455236850164116680189187736969614769372125756868894932680300803198100375015293008459026539770713782983429707173922916453438070628779512302388674371390285278099112382759288408042307999328524695782837830349792819455921675552723681199375380362887088013446467296756605257704934627584737483587551197100748681856706009212291724717433050355596870855952886649030500442596571346342184703347047550219106446185990807737977803211113659207006897413878041944007693103335068408039927149134388928540658210260443109585030666609041523886702257993658842073696881946877097403631143397695964110219538768124198924029900900925275037999014992739035026120380436342137268456602841945736149040888950020426857614061811453155722943001457267793539785107729552692921573298184611320486423200527230981947697017542761652340027820106989657600023261167211806948699383042096037912636304205139035223247705279854928457346360011224971810372025058391046376978668603743545166295682569199559605781325516180073702744574956203186977496201798630866137661586977677748327026272103678557907054852151412190031028594170857264378777291441949242946416189339689885332983874023607656073510640875874358182451366416196268070636762734541233100409615637910687656073891875677334854409033804658043671482975605502375290913128931222837429736793045386453860917999981448367497891468762743900262993279289986117663883089345076929226862465655215598807875512673381679300256717033642155018541490457954569274243605901393222638665607699158447396055499794419236612130857231294136858608456333688400391035888769606769518423349857111684206910690028324708376856174511767302094539004186664983333899640342118276642454803323278658940657352067045021749768237931754471265800145999627974185745546073163021424708717032473383875428244866079870156092925966295401000799350775945139111987417802524367924300112757469692366983181336997514123709897094861858015496373217921427837705127780776792687763121377683113962663575005808559856118311497569904333428307611657069105066915412053023457443178067239902846211833109668899531246759904790751871559822052486957295215708313361867697491703009907047212766343710058475003937358500526887959332740470386022589976731140965243252013241986741375014640787149824562667617650008316257031304229706334333939071112102213869473791325928344211978740945301610981905435993936196247775430913963313534468444980769197415112425106445500063995636119435002482756418305293222694019495582092060488057594175322431533460283087991375851258581399966)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [299350615468470260217113567472302683270549260519169039,49014062618166307357597137468404249013297767941680977016347896,49014062618165576071560587252210191774024171256610472906546656,14136488680548597471705815882492452122496025252729671575638663793123876331,261146573516760339553345005,220752523892157242968948229225836231925794211724264968778776708510881422073343]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 305466589538816312982423270524588733324869427808594620973623472489468924608691446939882741851033128542006888119880303690115486415962548511004085427645899029353392075814548284804273468847274952880478777453547717966648667841266365462668265538463428595895365958509296977055498085886103198417063329946114372618945326617001463166169603828535797226323948332668950783538259505228318269098377642963616095096073143078342479793841103812804704850077565754732715600275691657431764769490513420335844691686200827785158053318543845994974296210925847201389613192944425569463153430379942963599879689560220195588272029062141474767630055569360005826342813701709575229804784131432256311354722611213014240494414846058943035978957737965931936333741745290955112184933975644502347562783736836831073369887994936950277146163711881734175851138011840621037325740590778543003789434186923837399367299760579455011130247656835665732735288235585622886598918698526997083723367446164393971913970425149026988318823797020390515976756370138794169188857501954953513182924735367224441730758156055700464870603358480259254459927540297202592564599943251644103626223193473592964236004503568804341434494651882895195920266102817414756533196337930247646673279414479678635149354134592243293188358123325789182778481393358167133092948741995126743184749272518870878881091974165577201046090316691883508423380855825481301088200592120114729342649840664974194682884046969699988014479145506770038963586269844079784090786769025819486279794129558079619109120675415958109909023843942335099091933939629921899060140369834299875797452763135671084065475846564328276816758507411150404641474094008428317733736574430998278681201039432235107648576892639422968939850135572611471440189476385980118103894276885481816129503298632817197049005849341134406012762693474679404308187730952677084367550793295976695527743582468619980823525529417127140793562145489743765056236893148319463224372182788469780357328572873753575650470860645740579777861094050389838367649188073071635941757379245390737170977917218425915068157745477106302996898050253511461369451388630348963010742106291992640777265678943061070440992261396119491329923654617081430927840611854717494537721281027098813968660827796533916708036374844456441736445139529504323293189774722323269526110136234209581802793352207441321317876280406035744286305470454262125200691765363678118514404735346539958602174545896314505681872828631321343719772053922279575963172577919343826408464831828360646731832293357867153760380941515876550135241917993498171662706718715944992224350831424720798196566466982398217582843101404340842201946350348868516479441196189991125669879293752219116900072042186580926142401568569211202489291293278125961204325231790178477778147304344691289313287872244375004599176450603615970259947946040811573)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [114741616453826454426903715431179524102084602813968,2535598631334360073257547161207,5709671416650001142848735684060898821847703208,299349153609879430062981826968149442067282584459108055,85080733846266708632088552369308884719,294996496465969952686628593,205708158769412466116252270898780685407735943940754878489218867036,220742806597306318600867289950078203144155069848893823247819931893946470981553,1393330746615699765784828073253250334675523422858362850075852238196414524232097729,3367308141019678125708656041922,2416724943979443842336330506190,696954784917943419850766515666373256732625,220742806502913594571969242348577806996895704204076937953413889282395773427686,127329927444877289659034427501737721724243333367762195572413647692332467084352281002172405,3289320851877082903714479988116004721671895975011287926647205820948479]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 920973444192008709573552107201483406185823376076703665204722106310812227050561895598999207708320364543309116786681690771876080395397379726999014673819083408880912412398461840543858328941610567656262233159250180111598260563279647354949724110728442041282657453901189751386460364365447445294696487017326564784778764869205925598356070901694319823250664480053256553352670550806248224064471105279461600009141605851475084036749567284790592314407905103609090291286835746610936954882609791763652099592449817764785741136112641190456447701124643015081828818482558285215437275641697743073284306654495384907339204537002891586960939277343980964505627548986007268130353055735395894154046183303521639610555919872792413951505986890518077351838998334522831607663474754173661133274712674858147376868786735670247735283552351829712543770821138837751741448094790573658837952006304718699806118987689367118115180070220194346185196605314453186249017189672312264044683373985738783939737149967305712979767736548138726388653053706229355459627906284406556825885410059913054365467329323931373435876251427238284029331771183388858374362062522246566094020990102480895437336646549797980406929356890351378826197873249226607310144646211216386708395821295003330993047556293475836150890776783738769188698421472072487818251423691180723761001676037149194800060833702519699127305142334197390315613400373781182267873153761531475194233223036369828111011692641117597542634075195208456491406492167259515058166120458637876129414100991816069129089052130441295790978178795474956109314172955964757958248714950717034088353462153037483025921829697470300418695580894014735007515123639520838780198270001972179056848774497205001992529044491977993961656000083244067030450516255646427468127095456346928743109803846011004746245624054933915175441172252129197472576727973532680053549992912482261278591385291523720375729217513269042229230580389427443890928456347335613775186788108097261012115254581327000896872963794349291630695236191479032215499705770475159102907904346052559479929538433556255371431593381404460900731754233170838636911928863266499206464680447280766252635821194285580259391474226948775777225008989946192061289762221590897925843883779144314981920399662572622925104395892009573590466483498915185607186960651792684090466213539490960841052768006873820710385987117137991358488523536529160754547551413850232726280292848493409312894943632120391679788497875488553076134874132787045348033659349016423829073444738598386218240851375252206669567939818778924569939136597580400161703372060481203701980706237733569630448358204539441048474776013443631045112839449301721538020628401369723063808113353314535820063953099738652532846039874059304621441417478376431105666819782036982607763333561330337404973114408296167461940296941218481179678147734372818925590923170486805559169)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [294995610878112840958042293,338263096562263974339806518319372796087138912498704583,2979281464401185364516717967552190349358219524168895969265102982045953,249912469606897050685832703600873988384,2178967915869959563756218245556,20088981581250556016674064507335289028713140949196917570953696,8544848622014031617306815558009176808065364933447068325510572662101226507677869893242673856864767]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 30167838831384207688426677759626875114105055155094906963273735748383984726101486921402415738343103251413035475141736196315917989286244926108890702744069801477326646274031120482484197641620884776630762566023238769900474750683683727911973690865084783351395215111706665196033120252581992626346167106064180037650070035959808002099462975346166776787106928308792717275863652014995372032607628210140338128239707215331978396450877857575872236509798768384632018933458368190228827596169659101603412113616310717324961087994991130056359230877729735989325890561599676039796147743725679390522390402396456855388620363800686529819350248007137799765922104585146387687609783487827970215482776132897085777112545049865176420347439618955478705437136849274214675081661195358784817236458663683190353573249632896969810620944224452824745912614549307750514015568728645620264666933381853539329543679204459817825244969721683300782706122270953754230602297379104805977358508433675526440847376455809100595462230373559031132498725501738821575667661621978559512776278166924275645983147943673697699480141732285060086018482614820439240774083866957280888402104017624927144870039957266439968495016033146422901374829915797517460237068777028770353440641189186587091880505303351513964904374702861158646268240314126237025915005787967723994915182634341626969247807923357983049405855601914400673807022230731918095495852759355934057122197752828718095998404282544224361664745822955747745117589919392300431609644657803065246286470622906645385104955499839575488710248949238787498728940937548767643209340467172929074377145881878286754140125905063006778212483659415382115447211494503258259977372367595631158603944841553637711545916632231338767147985833464381653537471525203834262576577253850945920582570043629303185659622596092143467010861418390859976252071988257011163395205417197868220018445170034087831136897239994031333275508783531817632305235209801896677929553607212626108822728725614325268979910257297612602935935569832539016017191092137172422011023757032857645043335206680674089656772204402449948242622162435768181823514908296981871711069049985798668142775739460054065113727166813277168182912123375818133759271557392260260974139737651744168061525494089634735970470959078633741643689269250125694294465694615848675706794031391100391605101544493572330383837486960691442896641266478320183755006084728990718447357648112361818973596659449006878473969338359258058673154046262983106592353229086486321054366792978242681718520555210692094291010663237154347606792601893985695740637609099570928787109417994358158533671194107583798379907573703047725880013595073993967667388924296747831040419835712923762142995142255115795844378081049823099457783347663968683610173981587373540917106660342506589577051094038243361127354010413598803824686339329575634689851902091270921958555332)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2452268257602944023015986481188246640692580414092527166233,362048768106973673148512479287773609605607802902321864267151074077,1881862310573575060661037982632,25110859224781794957177341328199328801319007644104087971455971,46773717464511156690998852275240107744800370254820,1617761369770283130261559788611083491751132110302489078326834105836532,23191558584640610245183573889434389228881499531906378207868103459881665812067609306107,144700081286127573489782914545278473852617078236159]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 33738739841487032385993554846612774752165666515033283728349177989663426896837632015514236136502204291638800305646329505210420692748112447196218008880453384716728762510459597983998346584197939109838605658067313582013263313186060409141729506927487876360002420009181639188620447447875459543425215483799829465077642297486693661491803369480582615707377787846737777405140607992354700103740922313069813473723412074531646110569817686956050257296737724781101431280259437565396391671602833838910810283693209482909760240629835188505135539962020892489129535901794004032196159311492773445197308891173575237564329834230052529303664042100613422275883996373702217981069767479295564695348948289093595917315225419779762663894002793334901951676738116806591049911284213354377189509663260910587789278093307361466080756759849147777504986823229414090761686957861239258667054172107896250756742499515308559988315610667340253812628704017287662826275999875954237562632675683617220449949459562641289228557111707367197264290470009920785046159233128532001179543641899692413712826793477447110631464502699993281329480924830272024831390840975296109235407489133019996436421043900933075639674602584788817752075315426124254822568408441535197850992083115080635866352548468944771130267297332242372694945425458443162620474991136486332035283630233213759084219895970337827049584301739986609523705233872766573004500830985960683949978609753545119262546395945527163770341662365793008211835750266508133076662549734486053146194818368495682444031631074242960474766915197353812369516454753520360037606589198399284802929307298502868165506597240122256933628417204933306821618368457542988467889632246954350061257503188240095082228232474251535816482533565831480700568398646918155657006168168435904718979490863262321061472095391159752538498444850534914223817992796566578499766336726121463266341479779311463284916685427312844199941959193751978440259907171776040384656882746658568178012588268104583974688890459486597050322561615040091596157295078871471603930851916292207245194121480829797225566853011602696596133024822603606438091197592800373095745479937211346654584151405366471725038078676537147385919788350354845448859184090894043383086276531309341102169844868201779691309326388099912906678643333847320995152583791517819264617529104642405072043672818377564372576899466420872779899846541929926130597362835050768263276275794950577591707649025925657999054933245941714903869174280328490507034905203014235941207602425169487318911818065138093540359098169703993706617660153913112479974071310034335408167881143500718558175169898831655273595848518027170782248110900101756182708316922115755305982357074367534823995483723037761767491605949745130326946519823119875387561954497922316692304496560795452666955454039444948289755332261891903248992444357073756232)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [24307390187685426926909916222434362049418630813671200364323919,3065290430884317138594503622962872791876234662872904787093,2076124896555901989499170919960923118261742758524733770899852089517386,181356583113603409152337227,24296223254076790991226355027761409016863033675486238599703584705593369977,1110787995878109743920830162261934053549447,9635065410110130610344713068551730943549531540,573441920101704896664713815393142546557955541372967402119104655729841215874353703984407375265606201140646,17007696032425950549977408833538456432952589410857873721440907537353696707,246849790121113053165005885898226065098473944156273594315837957574,23854134055214890570443271966273213284886938720485850761255034259105211852,93547256348826185686661161265708273141832624137687,152342954603481341079872988,1419776134047800045889755159227629434168546804851747849868021040397866821826660586654798229495608113332228272047496480731953875019263]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 8228705793276085105522565374704297166064837365704618258588576372438824894552062084983258754406064690464198816074957548998449342064215733031656199969616328667455157505939711348303105053388675523615081824781248002806152300495045589440975564838935484359726500987413311255559357110323957591987699129301244556814564891192097610175386280457342919734204966269000186929125903353868638093494181420648418201493467223037466834774512209655531786882836264929467782437912956996574565576471297411037355982118064826715470380212722936999862859978213524513343472111199801011583245234952666342342202133549810091176318481875401490681665492183061443399298501537579355395568413197134501408106873098942255988986601973231600684583353378016621296774975334697754247023400848689814285176335412808386330476136440856848325754644402711373577588379712389846517622985652404960371985003219235249386793757761742992419705888103612587109958809293630946748053684639766105716271501842067090937534716157746014410524208184728743870438951450885875939185460103588547988724305251954014738133459978986324544325151533853584024471772710224155896542349768986896187837754805354580090032023703736083054819956167280224152543318683252609053252054494264203763587141383966561061637447357800486463865900266756822704271528566200273536580117591400522587951675484826271895405237660460752324753605514852772276638487818298580029174888060766324968494072001045809547286746077043042129485446015933390256223766890065145298216184885519305235604400258662386162200615844306457263426021569563427008390125977977533204661314767892719640192725553451406697898664270257124576313344843301437900408486370147314948087287208114989990922690521731443370876719371809109713112214192131476728632118493382865985726911007957652258990909152233107888563223554525728408456176930525171846119789367798651973647340555874820795361324593589126280763720420468769042281583156856988696117880982644738353302349853656851766219762034794325052441642208308860795255180979210494166170201606073360388176783759627744079725545520326382848335038316876852821529038665091266042151667909113721490105508555035482380781671997435915393020574925859478949336278620126266800281112511984681630747422705896239585171907173393280351082771306990940477349831541761203690827254001743372325548322290201257310739573333426731925035868501054721952554033796393691718385072593393427215441720152488180171294292101289932928394472985530274696819309418931231121997792928537601946513901041755335013083512838437007949520089446322494576280487773523031100282310508052197365852156098351084424162507847696955055957101049301899839403590087201582693827809127049950615037551283209378961073836382324925641107983719399452260950092835946507718451534623998662769616040813692346744488068477946481674272528403290274521294022775211998029068483531427545444)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [461828406732355221535450708,14006544980596807131831995575203800998754051734,3114330288192025582061970727831682685752034314782780057371,2452268267468258519074124315175843853952391196630764120044,44193248485379835521426973525863159816001274909438696474699775]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 691349420882710635807555121389135384613101198087472848307441235697955936605070935001402819668093200781787192141636868464991912226440260316267492708712800964955411884115748096229079670671342476072159966397310428781429122183446379924564420444304012150203539544846270472602172056343778432464478665154467872925888760633140921086551776081027230569474498372510249159859287584648291138611112031158931597973815744584143112547500211266605059638307201621288956436422665725082910754834386302061965814264840917595053913356218049057338387452922616476690698385131125143918305712198507437331225832439874370547316057874179277279994427716388365023398916255462458915152617602970098194369011913248356476331142100345069611638895077862329276249020065096506515396235382407457828686768075280830018154095250670353844034686793306230915362160660533620381486432942190669622591496122907967642798239662390313094356908037698655418076417057784166767919391961513087740070181286125361025390090573695515266514120513479147161753665319348409798579321309836168802421746054678920049652026917575692066505707612554433794323223824807764896554248332881023071164696813020132201389120914550511029987919646997389907969530803314163150565682981347530699461525565376192778367137309804007773800306674449258707790343725604753070833777567908589213395316673312565644772913890760048053492887876586082011051281867941540824525028467598975158974843137168497636325775030148238334853321412107599667372912653692202082407644602096543257321880381896823968592847240678941286589475667861125079355166382286887557688741665811732280491596907220475095306146490785862909733269008146044713483845431753869025826770750350769278996828130854262672813237823911965833210124683444841424462678966746593910725617859772237272867551099816436805014376237047080495843274332299773986967610146831658081724952537292942102678069295239104307005651004576037119766715444916754255253417645494804207881828313760273022865809689416338217643527404482167155288036785099387278228929254092834290886537584766141025509056225719200066169541717239540040734712216085422158246892201878545865597387347993259733713523664407837442176871355419721719126278634815535425369507686783468521111547753105228502473454460542788730741215557370432248937771287145399024182875374606465481917811314077738603773710324287882883337133766302768990681160940363978131214473245224024969302647464922918043349881359391840086299568112606871658105880455206552662836650833114063868791595977631026303096363475030866969057160325172446620222281852192692583464333311274925263767596491755264360123354459259756839085128647181723972000733023366037017045702739130102551665399657851115745697815830596541805734630068691066876469541214842278367280783839287958849512286917777486518062172127142096227218012731264653870685509)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [299349152539421877809568662254424638756418505700435978,85080896432358496339493670092348057691,295005056259504555800029276,2452268267468258519074124315175843853657207258256345819505,1248264169649083602390031636325398033091413957668923804,213351479155282403686107757792408136097,25714073998574728725809987981081564513146828951249183851309509,25713460988385760957251887936346118239861590958578911018379728,3316277506731159456437554338351491142829474007551522544008913247168985,21371181040552793140160396562018041557673615528846547615765722859479215506179282987499,8210852084498510311406767958951820815375198019509717362499645669825790921424196993316421775026687]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1895836146568694104515800610649475847465187596631376270073700266167339518393476382298682659236101017878118673329302731144929939877851596181037025437731735527646842223206842528868842352931712193239853733191888844575786923710357428943657937264419618041821226137999019910434377199034531266958672790947657871126490557585767610719484029075135218476810460158415041346690452123289969080554316418934812991286910961253901727512272474145339444872258108483197716443477814623348889453160654923594815085226155602834056547350777945315747410586056946007069699002089356441403046360860864985084673914013114540985855763381290429610820748299409003307478691004263127635294687604255534657424477756264629313457174350263657074350237451077023752984682506626500378956314682712115872819784979499464409593381791970482736488225668079517892986843106527150238675258934356275714701921009432211142224648423370090797920960734462959122901339956016773198961293607857265352953533435799139480457843417166751980409434035654564035004057686430950484163476076386273857346145959530081122472261249587813046975581811636183399456099449799915853485956084415106898935672924140895375283368593102849045194298359816119913355682026725017945878265470339965405525329949623792640495195837210793605611079164905051495066099722291375841589442950634371735667310045640406369594323304850678823949865021234237578592444207328839781966345717705740881229524950997570966194228254707644585844395040636235335391721779831800353091542780918226761221958336694329766534206004935270495363276225173670463065862004858645359484317084177561723313600348487526879211151942757078992640961474881033720394018234050516878729977674114346932061825584365937649266608051064970449186013314113909797031816415471356733432456907681353116656843326233751008258606566468332873877736900816581310630454615373736961218317441386545661114669373284275179001093038923874134760505719234785163923652007717877328194164393206531389370857006376580549498008404857636427042807995708451555427625965327940208355731954489427209769383031251622302067468046000911387509267752016728268295779952085448109211094996799171488087429409103399247833622999123463289276554015798732182988606163717901977218893570315286184490274103255068834000775575343529145723567434235934626671926277042511529347489615373303519062131691520363313447910049824917688214596964224763968993110358625564443765089223965072191782406944518935636772170484837670678252321060720640438590031677602567614954683319932814213306477174829286161124918444719709894722279170660331846635885705531599095630535889314612825919697306030924884258671324565317390836362825475393042195838990146801320458920583304056002507889553401197264405420462463307030489643112188568269147914960256875946382980527827646272804374940001555302703441029093820152616962573018285115131679943402731741251758964706404)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [696982703249649478249851419846925911845401,2159119771468162565584593775207,299349152539421877809568662254424343572480131282135692,17606716251562299090001936396479160,36011359208764097850041,696982703574168036743981425088598631246522,24296722105250441700377535252250247685446641699412684136973438184457857875,3451182563407751486552484736152275098025752338154307619808979519630192,13915538396499546878595737684376691911841948153608553924235605134069361569,17000250143606701528105917579789575099918967006481671426420594031580721683849642666917,51426627540057499824474183673642843935658665672619744687877030,25713951398931460569760361963793803485208674456185388138916789,1725601156438885686448899461955119919353101503748333045487220310830038,210650095930835251604191013658938886153442035876788404291998477275,18596552022834595916766,3981845114580823789503884895618626129747189241697551155120811488288544508425014085785829831594849008880086014,5709649634588562268605379672894707560033905663]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 122499775039761165041502239467338912025606633579973356159692708376565018331115127644732355355479926080462878402035939644631931880501856726163610899712465387491565762143840260025337168221533710379058582715194778643096776010606607282019339071321486790895397675934691066681567029728826937178052800517793594938576384009949770191642441897606299613519152950528454298275527254130539236182205761521027503081825563102328173898609997245248135908092459237761393400459622972195760053539007611634623352660147241937758813815278208584632243158147919863236611822902353248952328964853162109394562566760697512163174829009989292506468886968028019099250398055983653724401394605203244937757730592175785000185531012655720426332409361167225541853265398878469364816209059093604281722593882289593872944452013499161720520733895490533037921592997668158324207400638158069800144668400075123856951421605090586531083679952176100313799796180015565851640649044446234074570030620535438863197516274397961978555916989121805762219684988830642743752850943094520940986295140460009031487385044217179172644517542171237562954883195103835836211002630119548623891842989897005713183024393879378522976504493683257401301562742721852413483728962039391383975162445011310359273146740272822540062076787280990398234426286795570739059172580950445825191540510178277959677516276172342317913189100063880132546116050207685303866648355755055021826423384983515021006925877504800253825098981374689498648147938002955340766868078267200037260645692688201066428859809735837991050293592100581628360422502136354089417767020557430759244660262122049976275760339417935871496971765359841162638637322279153846771166368500305797307661842966878073206059397146295715588029733351944874924881297934091704242389038167029282974500354428193233855326368252521860729627740697183077821192767146559516324581077002823991277742431706869577314599427516817348605933242870300811870313595834401695696685170580129643481753291933239695387460363856409503716675378634501577906494488449849752899692501008626360805100290515722550162862711270471798889770114247885299481565860899358978001309177876620680651380075587042547440089503815617185973342344684834416828900031801878121229880342241177978279526719454856202444521120574889580276551012826688800845577572087604207107791253785529902308229418863168663609009367522254988877995240050081747107975177266164015479467240998356348277998146362198689122374774661277429024380640587351482838606470476840825790287915172740687105620248007902539147014745949365079238521760639515652748433386447021481383419765528126515104618631368575756220917504232521349317048448295181464416025642084436014229106576902906461357403182239185992456622082934108849331835642103211234006984862400170449823771555886875602247073016605289341164438227726907691264792626444741241968532885928357592355333707519152158023414817381731793426760)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [3138850216846994862838354754677084428929754268342275173599,23964588950126782441608482172886691390269036860407984349855984975784340732,210649694686746707734160457685578805579638024918525804889208417653,210650096543857415751000451844769653042313390158773380362105417085,210649694196336162035663008254201832305389474370032264391063661959,210649694515107207157180905549443938538803396353227023204644974000,210649694196324187587372946833867259964633821684181468421755923892,362036716684663904003042059385307442146050405072436950639281860083,159158371533961933746475186257498374685506680130833868285873711337491037566715614194462207]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 49982090577633662007852348840571710977283752850275690720306013980980766712123079072907139092160159237425330651257843651102717865593018640971538676179391136476014139255882254501063131917186787672077224749373240918625322711630655994286103302381100838187989939425003054857217835850450559049600719035917513599624410039816110908901295668286424565763370291909463237032210189319384238152369963149001261771876471956089835052625560426022125954364699838079792127364649146586830921106726340335981582020336467321840468834004960109188244789477061087602747327649263544499152414017521704278065764432434462555245449926098716194733788601214291687488939803699911262510095452610877080951521481813639740300742438291573150873843735343101327353371093456750694248797687591239128335718836996222863019615802607154713638393350784721558642717723501392471787540847844357816424444151949159129470648793682165137801105952739943364521507885349753305882073624113970429439064414307325917148094476238193184291373444896993782908300647410077578595037229349248841194972352625310654553876933741815011653407461921062246738749310871763036378175960034764198269746395576895624730194697940115509245955476218985787833909071106575737722342751235612768185861090697150860270720179561173958249735194496077917847027688098451631735741880211456393312042646577785264106259483638194407636833539259158583956506821397332551160815620314774334558263706458893983809319124679500706316796594524824373140556343890210574260323770769226771993471724357589885060713419561848673955562656380465205496235931604504164737702767844950891798935880366909819058651096542384935893725477733391184293490182471824142979299074192985935394102553435917690684427061291963009538647047398934984502586908693659964956567507585419719144773178483633275005518083673119974912727095631903288556541564428269197260700742533501066532407377856597020555861536889623668228228163849472822775305739450807007022876369098828493736359409999432014190084306314293298850986770813077112048760867795789920988981509971794937806190315182736469748861583203133052473828237340742578687669951756146485027764062078220252161456755664931420096959605116882893214188029766075654741295248865519421816509535915341976524247938645980061268326471507660478454862491026005000273670705768139555394832656330364314628726787194200324305677159255537405566502703227897727068980901589624590721399572350275510173564071302879608254993709847274172594187586291798085408521604755137888865736951196846796077547172103546988353977306901773491870389785989465455221488696337881811237723645364071655805616001740832628899085821442034572297498008164221372148848092207734003934212300060934353276050657410610532367225804768718316688554840699091184627701591184075405449117841629609931389310130908832802071317187908488276518554098208176013577376275215331956046130856520)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [20770930606056988493135633035193976,383160426861069311986780307649668900438812278951145269,24295832334852728777457632537560039978090747350851402331331039998675152745,1563841475632390225906306040905198395669524422104966715508134615871350,15542981603513758988111277211540556447420471423850927480239193271415948583028681764863]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1307360047713314666724150674961674480096113643391483751639614765078712760720982524375103041775608559610872241827658832528980899468765698112219935273468934733992536645281291662935157691457039096673514694127356977978057039574657441336575400202778436512704715402594247597259668048892004288824872316945558068385244532817426379473371744374731161753252451307967696182800602274000168090514022570711232503734947534893897590468324362187817760702637659788931762712310308860210819428261274397245799108705479005408999412427911327912582217447792744343438485653445730344331580202754696131405821338178331885271892696974683360094824952757489839385973056496363172996319277817901137995542454499481282882398646671380396094636829220779931983156899008983307814101149526381073260484231106224801987398487778108561328122658050601128557529253605510374521192941633691347153545311394779042652217488021065342571304745199911001068312797601221850256162532389441912766434740553367422177340523542382763649385523006908022203206187777281829966405009917382687971721956767801947751275182740757183264618750601152089387636662785750182211964820656871460720224993795184014426439882106695285818972590117907300481776336780244089278549504836533335089796580436538131078558994210326007752060149679891725252968274054532501078698713398037154314744693246607292104591245391788308962133859090205993062092837252356805947281014642966169042448085874381532776423859054433352680223694134585543306226671336673683317245429170366839212129026430742070770683282806951351096487339256601601801843463076824190247094767668444229899152924672839746584319070071430750052760458559967099632347866625382260668213458504901078454896469624223153001935453088893021120038491818501913005809998967501925625635933855420368454535674791663512849536580259265766158454328483396802757701233583629924156861319409827492326318753084524999098284088395193216250230092154123447723478853607347704847564477982644567543726240888156084570325035666862713290537249212593448930367123967133639022410484481138535166510552776337515379581024716298716396865993830848574172674240235674763644517745711285805706050396659308638661027328223015148842417216579531534778383825386483355279472897433621112169666968896563053362179176674452034531645347656509661874041177778600903531502632023474696392649168610285019497648891520908020333321582632985670505911571870069593756199805015302048489508675652429281287560842811540300810144946855429571187985480952878662438581129242364609803730775124389218362801262325983725948858220776281878818391888019694542467456540186245368108693609260702941054164112254013909024246851587802862673628406300526942786685200287546785366991293863408942683126933776194060217335484343691372640972522988498814949165560755098714622197638712791123018246447995922052)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [36541644597097397193550862091604534127498405245373]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 446 s48 28672 (Replay.Compact.unpack 446 28672 648417350285846788367465499588496617059364062855954493425674526478506171499715408821637395457859176531763561972123467204892236596396602377062911020934445310764454820418305702030849082339237827261295859208113714895754488365641441116463784349327661414539110108397691945098876159547842336636634104575221305865973304141420746725842031962377432205889867538864081310263180291201642271970800872918972192463564843588302890349143440864106425941985888599935995494594463344887228469939786487430938538901027902732837504682183596564277616795559730676854951288962535518513258908812419271256801103315437294706295649418484842819910253059820914840698496677241675453911585121044055572334228249516394936947471807727415225000937625964887795337612363832716600924933912167215938723485591074014579402781658866999604756645477894775711424210416060664163356334968726624942328980737868449507226470192585240274681945487197718251245510353842451382227374545518003564454240070935865194310329300511324944887831010352651243356874580598586116568505887136851064091308785816695923456845580213359632506170972187745750407913904360181844656183577247699525591200624186927521833324057458504211966827714865474804124787319835037786829021057757880257118158857250112753695331171147829928610619415622014155908055464997920191794074095637098060121073378838498343456968272245075844341342688710052447134489777759453179879412539255022829386827441002132388782562381911545843745985361575150896353995021976068695880979988142973812161748458033386751228576926385913964139401089138519098625682597401686432446133103711677347354233138306821466433581601474403849106702124503761665424160146809657565241742554240065164085667549458922220106987025314480758343766890049901079847469667399988573698112889882948916113574483759982879901861099593640068401069075720941474872077759562459774404503385907053732921925758414281722830176343946848554144775093939915167329427471611998419503317229475158093347980034823789296571551913944586235046637824666791133679583619695810179186344197294511065983720203073718755419261077890379896329394992353947450508374510855108466098025297915248509580438349269620316771597805371990969137655561244517054636443498285681745294465142991497613356644814530379955226691634630470866838758747847981982247134650693593412978932723650751146270226186048828172789091084443932146865602702557316133597026551271549360111136997826116700414538305417873853658642001288689423203748)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 1272602360386596606486528659456 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 29117
  rw [show get s49 29117 = 1272602360386596606486528659456 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have bit1 : assign z 23 = true := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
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
  have bit9 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (1272602360386596606486528659456 : Nat).testBit i → i=12 ∨ i=18 ∨ i=26 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=92 ∨ i=100 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1272602360386596606486528659456 : Nat) < 2^k := lt_of_lt_of_le (show (1272602360386596606486528659456 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1272602360386596606486528659456 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=26 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=92 ∨ i.val=100 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
