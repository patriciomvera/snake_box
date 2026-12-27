import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,393666775060499,464035519238164,14765297685,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,107763146592285,90169885888542,230912744001567,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,420062571368503,420062570451000,3268289863133344099724308058169,55572860986,58794086459,63089053756,63089119293,63089512510,282920816622902522117689407,239714206650432,459650896138305,486040249208898,521224621297731,486039175204932,521223547293765,450852653797446,521227842523207,486039173369928,521223545458761,459651433074762,490438295785547,525622667874380,459651431239757,490437758652494,525622130741327,455251237245008,525626425970769,490437756817490,525622128906323,490441517404244,486042933760085,552014168559702,486042931925079,490440978436184,512434434576473,525629111111770,543221297156187,512434433658972,525628573192285,244120305373278,525630184984671,521231599505504,525629647851617,525629646016610,33021399140,31409672293,31408623718,33021464679,31947067496,31946543209,31945494634,33020809323,33020285036,33019236461,26577834094,26576785519,22281818224,3664450022650534889795930886257,66311590002,67385331827,65774129268,65773604981,65772556406,67385397367,66311000184,66310475897,66309427322,67384742011,67384217724,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,274910391472258,266113224183939,266113223659652,266113222611077,274909317206150,274909316681863,274909315633288,257312835670153,257312834621578,257308539654283,556419732115596,547622564827277,547622564302990,547622563254415,556418657849488,556418657325201,556418656276626,538822176313491,538822175264916,538817880297621,279308438048918,560817778692247,547623101763736,547623101239449,547623100190874,560817241297051,560817240772764,560817239724189,543220759761054,279309511921823,274910928015520,274910927491233,274910926442658,279308974002339,279308972953764,560818852565157,556420268658854,556420268134567,556420267085992,560818315169961,560818314645674,560818313597099,552017925607596,552013630640301,3723878398533908750322635641007,295011697808224143180173496,398064284766398,398065358508228,19797929666750622442888318721102024,468440545136846,3909592922469372111,454574999821002989960433873,468433028944087,3723878398533656513549465063641,3763492480381300689685440237786,16950504684325989337030410764894259761806741725,27585315141255268490995351576252638,36011917996005155180770,28883389355891336869634975299932387,345287726633193,336490555904234,111413072107,102286266604,36750057930947762262256,113023029489,102285611250,112484978931,696956778759917285346620280948422588240118,99063206136,468434102685950,111950074111,102285480192,295011403236843491831714050,3773395998924552176819246731535,696981374102783361978077160749058582122768,101212262771,3733781917667420008022474756468,236619865813851644096680911161841193338,32470161148251430588796,77833392724441974461307453823395322964741824909805,17282603826867026243898903331508731,295005647095979992025797116,696981373615926283982748220930853237166590,4377967286400258559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 54962830123588417446747101943722944274501214207159861203308619695566487942671351196973033468263762041646557638425015744149672462464015463080430764574425484329852560630233575273773250087962093865606089735866511854152804759184729300517658791457125082081481538867516704335399861071584510067120678458986494895886770871109853467498301681791000175003355773616501608807163589273149319243485750795397423629596843892964982949814513466814361864531914350621550382792639781116673876219501977749162891601167891466442610141462949898229957381462110888586804865558669683938680579942867588656361316597375894094879264683612335582743407308101167780453702784569123624871882933824641103581356939015333561626778109364776569343910568327613883485512415973645654570150844751309726546766932043431511050296530795599473214535436608306151854407900874010113103033098987843801450387121906603667175803547887754406868557509632749598248276290284103751764946143827509834016751026140165754269862312467521825004881049114440812176434145872701954048863882447731491292238427363283991699228579688989505507088284754960712886768414198176007597578549636880056079942469014724785158672184878610656395168410863076469738169095085254174260091731638602935605562449635925347976827632802608781294322554898358530030558055045859206575977709580850934486462186857891972536745898350952443548357489991039321931939946354118226668097436939785177125039781920027631904266989170971986387195824828510484056197395296608946303514435482972305521360564054210951715923393836422655038630129227767833344259444375190714513620649072013277623119403428634727964251922747197293064128188814328697825161395813815059787708736755136293988508076278527675002199549234053192440490446773889742581602813327296752728778876963880292363758708624446444994843196374128570604492836026744721371912819525254117617873534456652494898488767641659998398598552944249908553357036332722661483787595503379229612192415443065482207951728344500567591969060588146968641158030844260146688492047764267053211850019574472027863537113237787329092063262068214962247095670641838371102538797891778316887370807488940969516580003116622598935286601046430003653122004677010690794327747157655080391759260642935633372355085411870957475025408501455113746645855389860459720604822402018856096137328784516471920454810247506818724253374557772225693405226400360248116169205905714511082348960997245631930992150482540230797254502004495298304050199947475699256842405243333164711494091028582128436240786804715854605225618531109524602148939240141166157629561991749954397214231203771768685773780602961116134049728300229730964247754849732795506444037343655895525981202851792934573808158790262756343743916666166394647167433681181829314825794543968359925063490314108186049458434396158447186378754094828167664735332734896795083848432563050312928708915538857918168551183492810951599871792962623363754905479331895054931987583390026991318526217775397162202122582846726125208629307196975002841255638026620960166938758210387584889892664737315394135865930816147831798236072912010317548304297182623363441099854936368735018690318394730619103089527014217780403840968453185249371679625460311516192314314940090753805237167663808610025264319138408214460041702987060329037762317330814289790442472245867755548612137183854731186445699313166517234770634019362637980992291358993541530717273942805130484612519582713754897086197283276843129412313697246352556740116092443662163173930228636654619927631629005332919221995653506539379762270307473722838868270961486878105140986884785293828325962125625516452270773789813265865278850033549845441345704851144706)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3525793483219698919142050632213,1938453072505124126963317885607733932200470,250568889313218673551303019961871634970,297431763849446150641554041,2416739461273719718727813075578,101210690183,33207976841616005436048,137390788881926944998404127661442994149247440425643,2828570663971066540,101211738824,3733781915305948501027127825097,3477198968457204426,3763492480381300689685441286859,2069153403848387370242970064074012760347340,3763492480381300689674971222733,409051883999950,30831174205481346995383677681537745,141579090549694680908481199751303205779,32470107067667943396245,4053716909859476374,3909597323735077783,249912470448704741061526454027306046364,3050483746679072898637832459165,25962752021863400039028937999553438,17850630138011716246702509595726758,3909592900726428584,3773395996563080669823899800489,696981372966780231897218115868670189933484,159525534553754731898718516881628861359,1911606726309908463647973577649,80392091237885423575188178439957688264224029709287,350531844590639862194680411483510249519075765131344018766693045247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12345881145286441517199516597922396227039098796707815611579914845648835870090955619254912224256376104556616160519442189891771924765794428890357865051724298497902999244060840899061805255677480591497840792339291281062652152599391934084258659526864251751822149664062163050397250770620628888468681916889389862225334648302791747003096401035328313235307164510369617994191060200440914456205044274281670049125974202896560678789615299347867288205217481106335808633337213574419470390153110197532268946811741323814352035147055043149157770233881049877700343589159186590499036080417723850972197633535410869684135402967598697173179708306252714285350468193647655165022865050207285752759414419170052154129479019391781039856107167860281535577400561746722343905274817438339432449469601071244531892357586612358989649187339480199183163072768902786944838447977259345777693701971831286346060135902613163043813991471330147937242750974941859959990642204438353417855436365947121428014562155109550646410642871659990042843236368287964290763232015830790789050796568309261291921185191042204828809462336883708332445756046171221747156932974602325142983110082814392897032214214995799009626587331769058880660381575242538580498426539499959116784731344491034099409815194643513477104850609465019325961524213683322071676901201543723164912741108305343200545002220987452917664414677343860391975347731076180869019251189728487842921836572440777151470088144693032716684417963078471375950639323526797132463867699700655517142638765439303072907064752514512984698540261980906060025593455409377388938655095589122167184909147116980589976344097073473781352507487611868292442498108794902963678974268520067082600344516231374597545081929719893520589297172611702735473879398622894334767625779406653812424365214174589886964295835127671155689648629855136073491265949677519341974214695373872323753328261874335784073841273934086105775318909215556418084169564841396087752014200551934559071708863274948925632583209653275380510495708454274348954905093502443126878393598729773682352234581695921822364356290527649375889334607334316882473501623605351222141593334477349172536308737057437143449381588883542400875307405578740178518557228638467916368447551091338402782807546196863016389817604537097549943093718548062851704957332532696484827135533686484369880892968545071775331870114938093466386999761937743530020493305783805899082359760635103308024638284553882268187741451993869208067566311721096852140511350965462485180464538547021507420184739328760941546888852705309455172126655769002225552388068627732787069956310965024531527987362439828820228273323760334750293613752808750253458818111700462432412219982549382329227118649013648651846709843656304125610645437486369192535538856622905009297691703738854533654766624639345404552568381447555404386090024990681368207470452400603987167963500381476585494878228082302128744955973)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [77833392855117715816765909124399835110945134154787,3763492480381300689683561157668,36749247256602929566825,3723878398533818623346989601898,10705577402895226992347561985749063910454367447,2228558062140731386156382590173,309521907741522755330184414,3763492480381354750475570648287,2466237714718169757560147809504,2972668251002508514,2109686798245625031410036544741,2468265072335000807,301055737060873274921719017,114097165546,2828570663970149611,3109858921857390249244942472431,2179001770663443881926211048689,295012731510465797989471474,295011255230437562432754931,2179001770368223919152820294901,141578684515252012563519372923641992446,20528215269236653302680787537270018,3603145811899356419,295005647204097169408267524,37340047503121357411594,33207976830610420045069,162183341597344095097311435444065572117,138853539469905245913234529062049234633521312437533,295010370093037180664091937,567352831907109,39195907369,24795162540335207421226,29517817253581004346667,29517817271173190391084,29517817271175069603117,324003336069812544786797870,30108185121534821668143,3711348761659151665,3711348765417248051,336094070185633119124133172,26861305980577678693685,31584104822205691008310,32174472690159508329783,26566410312165588342072,33650104160455031428409,33649960036470056162618,33650104151658132018491,4143711926126646589,43978947499132458472767,3351060798986622273,4215751927441757507,4215778315720824133,4215778316257695047,129756600833352,402469848454473,411265941476682,398071264023883,411266478347596,402469310534989,411265403557198,27452034198080779261263,391706724319651455163307344,33650680691584670012753,31289353326164871091538,33650536567599693698387,33650680691583862576468,4143764709665117526,4143782303461774680,48701314078768254817626,4215848693592888668,472847183615325,481643276637534,468448598136159,481643813508448,472846644647265,481642737669474,52243088967314674128228,508035851195749,516831944217958,516832481088871,4215875087778289001,15701124023041760317585403923822066237494564207,4467713782164788592,1393958758249761290440636549219833219945847,20771713134087215073809799312283004,2047375332365407694500056957029581749097854,4486062474086585752,49017397690675225031283808918534698763958947138551842101040579,89162349996183355510570395538337599206841896441296,730416509667096717439674476565227715845822842647516657,295010370093037178248173043,49017422234556795888655948538560079161349297283538108072891903]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3096823006988904237634315486757166157847765471815362581975848937936948559953354487234530022189106952202546643540871072778572624364982206870017096090689045750922486693837536799135933526023205436980248365470604063978476569563513431435509954035493730054142474926032344245106518284991694266378196824944561656286929625184973058712529551115327909759648748719528143330463179188204164127034516446380226146544931331486783354819145670682818290235171699316400132244598592638583553596152140104778108573794273256933365880779879738316495651731562115321899033318795025440769168039161849033442990770271878921073795065138257825964775692907409335378158989855383904519311939371624071498435973201693114429769555232960273183848093194036610531193194409668873475273267963034374149754436759321881602909901778426853806815037050846641157361410399780754405059237432028522382463934420210544852296537397423212115282802858516658454234088772409227162684216173772480222036797119803527956069666639611361952718979409190256774140636399178605985601742014139153462956792488136397278334742658326686053450393191587685481821156893925928948539569237713287276964906533091661327902168613724813816074092689526862781474965851252693822835894960637337364013618674767513448028522223226822040462050500984481267604789368934207316039938531363223227341404736596689359657671592039886454777266003627489552562471038572116591535746800892669602526129315840332317694375306082671137925890657318267601753047910272944191611254162996209676883230849924182133665972067822391222413190053717830786296167258329330564230695107093851816155169489391858171373861863752946342018579040294296813555750401187106073892201531622908507736699875877681754428529173737942919982706654819492997572828405598016001263916235712609645329675715627209018610909273423323189739725977779204570930314238711417090726786081197063294927524073652518059418298915381363891575630123428698222849854362171110012031138625687870970756949201328048053960013484177944435797594313684120240105409478039076173521316356353577486216236573211534786911240510175718715930425539533578491877279846822893380194826865075346888401749219163056202573396758251843389197238771242097825101297922785537999033788194416619796730267116573254149989706489101692742651591262532416743352981315947394824753811356626027378817691912920694399689596265892493312911211574028849599696844797332411767707430812299921107351944030650667713758723434492623322240061613855250934285376683955620299271345477794486220045185978540518475420135897956629988940955827259776487691454143946125629609805538295135919004459676812057555266189224325381201278089131751450338560528035951467748043815583760575044252223716213940926345779790152400877111763989766720265469011343002208790583975664762829089702069709605384066888612297762455499155641030043882748146713220157923831542096708867485442250436489079240396742479381405521600785800362522420674452894882318137044531469036215398252578266668064062055251089333090652518953732194135925825506606039409709812280774148967245188201039923844311532255492373392884505934337632037916861893095544820573427801372708765696862084225289135260238349420)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [38223563444901229499956,3763488852275532137509664200245,2069153403604909313644324564816465576990262,295012731618618168333964857,2535609505025602480425011156542,2386981745581888718978416481859,2416732202847744546635873949263,19797870205724148533510801257305684,111411238485,102284432982,3773395991840137655824617051735,362048769553844053538640732493340192177827450278452229743215384158,609134273762913,101557443197612856434628194,89161413364885015682697623372111779290427503351444,37635699906033354151574,20203696715578226576055978371225250,32027385062549857801897,2416692306082340262381890442922,2466271571725911845520245135019,1393966071681323238699775541481266995041974,2466271564641497293737410827960,20771713129250330392972684065052348,4169522296563682141103287572158,3773381483992414502928971339456,3050424501049752422387882792641,2466271564641623431916009690818,419653684047074223209553838654693453721373265296306092198428022479,301058098604371898172446416,2535609513438380746304740890321,4486062474087044818,301058541002038669656856276,3763492480381030438512956446422,459410703171527897864083160,3763492480381300654490598872793,9220223589993657557794893181207134115089368179613672150766,2525699947904613748608421697272,11374692338253528000999674354067571808320526082,10385851615283155049269660640614151,393640733710089,3224852227480262411,10883923469466493037533380096158709273676683191,2416750341606096250388237948857,75732865344958376231537308068572196017586814257452423963219913,30506893365320402961585727690512330,36011990053599193241549,547623098324942,218002235469401622465695805461166823375,301058540965972478771533777,295009779797226821958440916,3981650504696469461,275160580959274943604685319674409392087,295009779797226819542521817,2074523491848080884241961497700453662332893,1808427304399109656613870326710225908706435456246398723871547399260093776630061040,691188249542018107818089747063468301328753867206077931378506995711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6978063906758821928090092132227109024410309810697133081537262930297290653901363043366919436367254233978160861267862535664745751665995425373725014982477950652822205947079252083587683453429817956704879396272458100690579125760729446453413297224580461135930837972614625963437329096799131973896743879556567123128751782565192882022403252752249808989980282905444984779266908882454610120461762722606892865305081847633619915461489637994815469962198874541634294105556597739007194473685549265450989379941239450800677187881281483190324107950085439337788351486153806467646755012573877715712251404774478507760501830149049588202657040201802151832030364710261355929058741433000067035029559605296311499397576517792152521863560809667620673187031594066526465529763136467504515393553787996869638642656076544359569706417708497853278659239692101134725753854199861235435321523287392403070815534973015883088386672090469286962750614513461428681682925776589691448259904682490732515374206698231446985596616263707837910561110958074955845429838280323045018418185380616680233383078828887830748762158433542039995239608747270888255358503123130150265813687113018990792830471010517308808450783026880991890963001998649474539670461017249524946337989134659730725583745417999961769317610454429976794530318661167304261716211606333297995104331145029083589494556243550849164597792148073146491944994844219436938648468951052088551880941619414849009996112240488964921854517019567442479672293237438956621369624319986207640978895418617453212312426332535249435868783358481298901424872957034503311031934955437808469584529454962365384233119289290250523356357958127892236734040513318200233308123580615498271817645398923657194003790588967884771048737986772171847315118052187839410763219027978274554271761091872160759605782328379976199726078048142637696572337472751161273501025519494605044020071571098109648118761201984102130240707930221767098989692361595652843114952601851242268266506617185841911317666184127453596175778994149412783254524048457198692910753874744484965388484220156611184428000203330449796318265417686334998836046708635544724817447007976248509037626098196138992140335071047193493210263066846400973852414208662870900959161454969965093555631149365357927040386004274169153035079436715329841266948039075691311533575735501889754331030250719608609781988005686768115629220044557822916286808026756335066666021964320977531944988495319994924566616838501217980830513145996471397330743444471418822320203600127060363587891190877597175442560853970767053081062993892525239415419037039066664190562759923825307318026277188417281915168627334826541970360384471887223003912409361574084684057088171019919830790454986387807348437541097784660022101712473921705974426703584551762579867076632206268810156006090257992701006395247395175864363388892745769618961649056815771988409777858746590351715683625737194247605309944569004642931136834730325036406603544821587399326418435715185700140500135152198476242941)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647258146966304593997,295005647150023187554441294,2416686258943944477469627553873,2476113429001218344078231378007,251482546378110312668207192,272039746142385536235870299,113023686748,468448596138077,2416686261453242209024809801861,2386998669362771676685198956679,36750256177291491481740,110337497229,696982703330798930958641621352487905663120,1709724840527343379986451813412339563960471,23762234893601007638683,27894593875670116112544,696982703574227489305465317472948042209448,2416681425749873643331191478441,4467905097188939947,2109658994280714175353414523056,1388496958548881500465190639003944322734260,1328603939143859013370773937519372616538372,2109686799574367144643660552458,2069121502376488532262019579972065099389207,9679683183549491135212634941889117918527396127,162848036724874963654993481334212958510,101553901350693110162790703,13737890662200313272906749523541115590641064240,1334048457014594013068970945962272371120480,2259616495039457495967058330013653268175231,257530126901150262483523975,3405101791461775752,33207976830610417850764,3109856503562993133419739552141,3370398175929162905848593785724268416046493561164982941106065850014116,1852872468974229681558207261476678900602251086817965097616122201421077745347336662,68359629376127105603034072918010027373098363477715159083727748766953137159465136466691370648601401855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 499542730970835770336417595929097779551262466681626401489840125055860530041604264819117100879523741125926342916877380146379918718105735666074609677375355696892849500742184005207373804368878113785097888459904100804976806858219437526313438384234116449254690268162342369973952771747577637428039309530805901579018770004447659815318343573034454391774791595924268559627140812743291241223523682013630467053119653962620819632962794448482184694408743344507252236721427365065340759777373068621118571710904182439422274211174025014191251940016508515527669407606234669162061242709953532699182776473565937042696525684469323393778461829527271938733166417710702455389625031131699447304843875476293683486108975562601991376962839449181978309744512989923464846385310747988957137767457743351757322280761842941156432779359194126364870447521273150033430940956845760316559137107864985858313784450448644541482854436345389260329203244037742325021201392553699850087345751676293105767818901184999057302408916485056729691887581812848712043805387925059316000494809883601078771124553091471122709758234133817335784232624352441615768692218429812307088063907215919364632407101517959312245939780882728570055230038465656148034498403959960637904135928536988271320253799590366614773046118094205095199524970989748856109731117551632553553047143289602942764812109978433001957749662677771410105245642162401468635915631022126733917558287766356032291963361575008224331982530584022011089621132450571600340890709133495080835354959288339664689314143573355983009050628096293036875048280676174145780428920310420696203539191953626301797503845255614929996930850106630829626427129495467181265899224204316748579755312998463270847288891633411011536758632929162860556840372447119357185755097325260683923560783977014392963176187238393438774227201488814029403945857511292497417223384809207144850717452926853471194777518292399030786927299649058452693263036758847325286309326273736545736286951144937008101916646730201021337075814794945896547196747165815897302951337710074422321886216043679875516910114326720135826572390195981097644296588015217195291884699641904699702059901804968947557990257979689658406666003117649340814858095319677116367123637377907403732676702960084222499584120669307862234027155619826758664975139502564950139038315392797512379177047149554885727173764457071847730562354281567647214874152076695052012598616223916150920933851533325742217681455776076131338246417076137114781574629432666972968413268553124607114227482839268799494614833456355473512786723284438839811980186099531822214896326378379035573798882827693613743484400881036727133711821873763979717919836673737290608199198657110916462183529288702636973620759809168696349109509497822614716463697935125631129438284452051156032835093929047234661036964329564698441430763291709572508537851348361083542304794377984961409194462575056005102098536360625435361139191545741154579989269057404)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655846938,4630230433353636379,637613710826493963261912736579028995509522643483237195,297428516934245611226209100,295010370129103360006691662,3733781915305984529824146791247,44196019524696080702415038744237101907608929954465564579732309,20771713134087215127826616226356054,309521907705489559727774551,110339332965,101210495846,110874172263,396610794333890454909751182697418491604685908333283382383874284496,86178110418,696979375635865440794415236090391373355987,3179181145762974428814895815639,257528946435689700214283227,102284237788,26616099857885025203014373308611221773169168273513870618888422529677007869,37340732028279856667647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 251115521184365701812981433423287493380806662095218526937279871832097643827819956821698134296159274659825459489716216034779469598228295797725633843502815961039510742942173695639101250002628371811690426058165552227947835352899592570801235877407437144014895779474717654857286917548997068253929549200598266481043254750431340405249161610896400686381636351934730920959541582002349543971524579098739310473581229542048824864205759085125145236324873578982119107537998579165347696094994787356732963949444221393087312013738824499639648431760891617009204393758836575802825734257800103605803216542589390381373476193070616174416509193196395959623345238077001770676890133117975656301876214051552540088646652644207086320544410234742488841046915327806853398782325095909769903254070083525210513644876708569098972877870026598621751824643121060691492240645349018957957506597313234213439823457054731068323000544696717283321133499671583713011631956669915339578118669391401774745971045612519250662145095736842566021360781154326582565101404227760747254210136511327643669433100304115552340465731819292219352598569308481179038124701976290335263815333869838520372999256172016085756984207269507577267333845889002653496795754371392708122739818653784883732918399027497985471167059486423597467486434052276685411128260958406928832064242408252497252451910054649327790247701224819605053971754088105179708981747991395594144100218289915315173932635689908595591209088135767839487280792856799023039530077190470474648914623848541793320378820175489483831270106295242919909189620798975059451571802962568203729984748205037841428309773015691327094258784004365078759637079535187698386409443286117130379566532020906041971735476958453480088887744019911098805352716966447971422608413369299783124680601899782443480115019070024044596548967471612059604870321432610256828619358795630866960077242653911400554267388234544541882595102647930900038802540485176328332806147278618363259976814055921464901809740504470687178543397871332715648930806620541227207687109580590808684103654345800920461184555074101710639105214737897784537544955672007420578887488661141899006334834026914017315646722964750121688944971497343151774240770602859034942842931524647637903044592353371381420102345918825390529544864174374317108180112303150616647585168525145623254692769630775441527047753258307026103907612856156673046898153273123499092701587090557951428085500786512453091308696168506544008523511713446666973360298573798426430557207577926190750427764775749765097243362032899000776076382768214491836446845885714554459204081345354205074851356585391528319766863184214032160891313341190512101810475167540665033714572844330946911739312042400926567027345009039228816240027598115259880356127034018090301414941735889481970401838994538725153040468377743894363077198441250619983069775030105)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2337513710559841927693408279600,114634300465,309522350427347328759077938,115168025651,114632465460,309517775202462680950512693,2535609512109710710468713061462,37783526058004213341272,114095856729,85080409446555293239122726224929234012,85080409416844732296273599627350252637,112486948033,3733781919438559667069225147587,212696033321576718561003085986099109077,2525698738978848183778019122392,3525797111177821447951516572899,75531384962498129181355072063979795619582669048610158486363370,5909940410886059517140356269756983452910740214761841106371,169494257635361510844028435956245077444,26616099862829574374350941633048937308296598726036049131961684051825401308,170161711675713076072135289223885757923,33588908374265346747397268000873959,3050507925195465184623451053544,152738340438469467284614626496440655161901146316271,20771415992205140432098727211343350,981848502008532504512528969982612081225528997472542205,33208048925561006497279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2368261656068648261582963778456937481563394758078463748964263747486856684206454538873384645002097170306221455375797461567771621185039235981518254611557035403227528863478643201947262545273639844615747552170500880793497892802804267096977575642221282310796566514013159231414828106675701067000815477718697921842999668917715454849459855702944480297310760405510482261021087246078485870207167443791469942969042068068156170752980369602432843195758130602469280446457177454665920936246662320183823715237715547331076641664342779421517809488470254635615782123808125280867139040123448255049027837101964497147262027329549050014358195556601330060323216374837669535605841639824914850773512230176383973020785615006756169522734071928418792252774224761378952576425797967632195481409375510769955433982614328493218671948875042145611817202208856397493940257440914756149796803647627476245580567255596768006913660649966024327519358623468766834429581575222062155658808043222886926936388591381977722616349320888642213509026084207481885296723356046531003687762094221619080134965324994317286462874108598477778503994418002232497365537965719844947588086178821404846274129302281332958107268943291349341441554387961401863485758930129465642202535415079078106840923598344023300426436197830706940078676183583563044149111971500023621515625634458036240847334731609125888673834820596342023744514400581524653838577070117024491589719183619543686845669294499982833845557538838067269923452639292667291945707700625055287299536787031009685842770555401280370319834008075206494105153593163013315265798704085332705922677089647092339033603915647487854672212680421712100764256250859424205654153556306355619218556756634913851020169998698009342281098950597963622634772403440617010130533187429373175567986060576916989677340287492104848792592568210198988563032874194450146144046061537323889497628247033045082340277445899924270103309427641076102737891899130351894639948422735509121263092583783005225719282688023348770410439403355434797163993175964414326987961098307130768996704503255651257364280030765396579587680123637117301541670029214169214481760431055947968396573907534953695596526761475316460854981967931029256253127329013045804047698967872439993476760021727928827667136501903356642845205642767551013047223344160491222343579753118728757342671642893819211665777437357812963729352233577238301501617756239596283388987142555530622589789075630310592012551744313176144513728264190836728680474296203676719051725150324694620387108130226445536683494378107848465169985872152144032710583240271531436228757407385868121408283463385433693946422840792112150488622026254812710018619247547434677012675530457416631878563215391539269179336604098657784148718818406353689449848671782227862978781912817706431498944511498533618803054839038362892777859100860627948273949194947187935137988118895004973)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882918,421299991484900353821765172672318278195788877068133793828473806467,26612432974071876165585884099518090,44195529033331898708514649192705760357640550102715283369238163,101211872916,3535711512562530955135843835541,2416692303573204730794384957079,5909940418193567703794870860775407616492155313041503821625,20771693319789193640304440762834748,5909940405039562193531358671917683289237792023844529250123,26947666773497544624622674565811385281166959338897679861510332654710562661,2535592584787088904005767176038,261155133526665655663468399,50021856567974881389035372286224850356621911487743500704948168,50021856591931816228163532921419652134507222745943546949410804,8729839986348297741422441698602966192894480238668089008125,2466273990020489083320711028735]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5705724863466187591673498500365009128774078353367003080937271184109672410466641617160166342149730097779148673709339405876145158163253495298563878812455516414256831538736809929021195307641136741731231665879327736102481961146678719014783625615409080370253615310458583327806857823470127492965750632102827901966701116046613592907115716219066265389747937994504183607942540866888673097863580591582933883244494540980868730147761065888454485951924951994855401717818610978990431962886811868237590577547114854056011305898488967533602365497454394050147380515776279653775963427494225670771681634268177830131493663293743836846978028819108526400741368075132378237043994017221088064058072999211654183132233065483639866340392821025085893549367959486478946246300676755900408483794339848032344330764994543954671667348375290934338410638603288733934499464461607702890792530844043438810274538691490406273461091562629829239334525712826934961108023151442517169589316905097252941073118467926010914759795098975667792259062154315887771066055649450354909979252270428781270782502321640659143674393270527840687946804782950914433773867385204738705961442479992845453723351201599392957497985731208287208713865326384923381142012668478359544034485345387497005119385448189028194144547943044241766993709774059393226236330254987302793466000953310907067092931561506889606135534623178439674826537836497681603917986990516804814016699176406515777736132178790310570941153650354315075349392581220164532598077633619305964074726322768524611158035032262363853431273348057857078915371132767326494530161344906034380515247939448714822660832732313564856160267537933294644704134566045298748180386209097185093375128513647915494663743759088535751300905556975332538965362231397233883741318985831185555276060657278248870541175264717286964748911982237327487918728570115874200698452437865860359508871877687848439310843592248506191790279590481486720293274949970611760459719405525567584821517544257947765275746775256570128811298354713254173729807582850119933230831190199844980444029360682353562223153579729115926379633920928079266254571640122775499972531745732889292770581243695403420484042923624863014687307112483072881851096461261509126524843636787162380911769701908586682093695979724228996289685851985243872770935244864240865805921035452529851424237742970021747389458283022272777190358378506483724004053913540468163935327288023418109479180592768677911591359058989559458010055985365047555022050963357802845032977746797464272242764556703183202915303033902515893328361027215092545828737658344320944051619078180897596720600195600823654095112377566884734676263372594052208609670638698723949678403198305431301084494888569283510037704754715989729859379834977652564318427721103388335720189798606326435968126644193008679048607733)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [95841591312,237277583079404843588110059891242180631,113021460504,102284042265,696981373615926288814909220071280999538719,309522350427347328489660448,2047375331797450693488095628601432407679075,111949291622,2047375332365407694500056957029581750149283,721428272099555916540787205286850573191505976940962041,696978713942792046971073328147257774088442,275167477691614204853775309866681639170,168167139277537778100984269539244155315,362053791186159568442466293158132140998438493858597617758967570943]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 230336869474129228392878331778373832777322226551388622653509053491188880240701423029102870752392507443247195047707607596759748811070801085334710547059479622423918160378777120919679013699732272629340775799335214992808285944884889503957881752035324140670298129443477309522104983158492989698338796316517343314830985151916114486764482290301112331561041036546468627848135342384929592580777753994576113455998358118588987334976256443368441601527082452263326753360068660024677038574463213012674779006805112814245548514616132092397433973577526628980763426404779280278886695654072539345562573653695891999326237861245420170449885126983908100865331873407238170389004544031746467347646745515566215466379350307165113524244766712237129941360649441939517424457688181531534116042110344432691917041868266814448917665981475819523063331167238868513025938881028644631048729658991708283733893528573094639958869311190039566102660094362260374356573945234464114039279203647127220573558027670376255900302227458661931856232350026287011154299194421250757763299137087329445658469037498564829299232218604631986914439957332696232455592689462395077479725748720051311246910517362635042665644670386764428337990456895947753038269081490733208850865210551074749705080095498279010423902789018900131278164609879543545659305329890940556186218344596658644086000267886190560516263837289516811697616144545464397357382348919794056784514014877414377047562797007375311111909766780699112098174133183433933139198551572046192156942128253544592963504852989797715674308719989703131613182856456804718125490329170544666045891321178054169541117311177088825705917016080031072551459841073391956959948555142935926717841715914310121597194800877359205872625029005336069994699051278512561491426083362585260440749663719770931261241903120329999242365011463189166043264631659196798351392459024027362244902596700156803593581579983257708400302252197633632904179146487725114042665443768078221175527165267099363495287241190992038675826649813388552229024419920478907243626414353993842829168885571993678090876385582918795730821135645106550566768723401636247482159886957467778713878614240288942195841783542942056223334794271594847993574787112242732312835486429024291890865138538005546966249854326872178031962019840903816283663258681591920811247885738797949753286413179232743571334903259661660558773061335988084180596349933261698130243952618597979948760134252782427598920382968441821084755731341655819107654208934455986895123831252643087322094031903012756104661298699787677082068213730539178540616402561089493287546457912081713939599543878606582386372834606643576458247062945742282898856043229832502463854354273386597886343306854266962494037070952150627173750894591542447230251597499067294858961298165453164237318965443530273066697)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8609116764865172951459556796577227566078403140,167502200840368185860295686196086317682,2900663432448320116,167502200840368185860079440819627008632,77831965416825008830889772740195745966663569384389,298635670749404501880972240,1694939272580378184044334627755816976421191095124139047514131806996954391203421683120066405359,206899580940146137389724268222196546723384598158374032370857231498401783170874782676820991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1057520966114881758792753162082708841883203051392783418550483137231689826334401225208546238918190828341603786617953488846262524439483430753793739777571271932093117297535483122923016628556530917828854169295394442256943421485622078243141070629790903126085761265981931020127805556264462571378263781804077242958144274357124217232493308375280889720295944605395635360863799020688950434715036291938161287738334931126663197586444799641009210157373148793416212513949364538990506366409955981785571514602873169545266688628645177184790388268078851244821406980500637391019157694520781266056518859526778559137251891806747465078297396394058240411359458774664543205450573797127868376275607846425503614840909833761456745251220183655331863927454233318205277713225556437171436560643818489221626510834962693694988284685637583757696499455607487380758814758248534919177074461312901473795390105828425286600517484072392094854259277946688445658658108533230910863688938237595735463617652011767385966056424131091044587793746579414269745959410025881365861221511910799912583076492363162844152696135157013372616960461658511518291475412366862748823551975074469053627171221669750121139291702363127797930684497302689380211304221539745625648522842584394000475132206147283954574753003691449105799594722572441734795263332994184121547339467225050956525771161746438231534653215527819148838096833294855719823795180861634233757828051831668130419920745786508975805219010940533038522133391393222104065049812140914396566027366071981668946502717326657527570729566834299400092828021477436171001375468193724318543915709314317112852375673948713160421565646725459856149330428294231606875228259385156458658430588194079111374178404264113072072870480784296297078827814494850442847087259617550540161406425672558377700206944463267611367423225256756509677426006633233111167225415087613960849526325305719983789460126512458414011034479164031414541922471541720452674321013852978742920975501305155192721436340037007767318780973858410881055379325965860626939078377386926809094362116168782237025624649441803984081365610259850526397592495603712396536364127819588635858102841822462961095240061993298190809592121159351648443459294419611323716457939227157513188378049335364359818222811261295555021236467348361491445019136758663117665969438603910058593425995537284641647044090500033770652437525326627461606861101015179960624265213136713496869430516490741618312450790975095559071293160677578146531754264181082213882267016363892822843768023227653287172352876746569874675968116732327646027670720751205109168011511129498792057089658062076192686495603514712792529232365707298107292306705577105417162031224024124898670770976603154104247878274089566036624827365250781386092206277738755004836646688095438780944239352591384319997)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [17525992690126003298043480203371536,25962910554358576839116590825874450,302259202013680962824381460,308312096280054001072415842,1911588588438081488895001273444,26947491522321658899104927133483089432571050749271999139332262512996525162,2139403405146746744934171714671,45941421001217350274090710968386801791251910533016038561276224644038403286,461828554846755158853526745,3621230590160053466,31732021037371931010267,2139420336602033732033748542685,28640030164507824100883262134854888,36750112053307322606826,295011697808224134318662891,2179001774795568617424694125804,37767629745695074988313591308369413896895558178649271693354226,308312834257920928134243572,30506001942105612290022095569298677,3763488853161065929439659828472,301051014243997454774674681,28272909954656745228777516976565249631135782170298119737573243567367922945,110876402946,113022510339,309522645737434884141360388,3909566521305736453,3441099793833665798,3909566521306522887,309522350517476503427228936,3333000191993849098,4558164037853521163,86177916173,115169993998,91546625295,111948768528,101211350289,309521021829358088429118738,2900667845796963603,279293744178296237845062939,111947719964,115708044573,116243080478,3441099793833469216,543216461882657,305890702523649436389352738,3783299521305050677269577540899,538817878435108,309522645665377284733543717,538809288500518,4053725690921362729,525612734588203,2466237717226872897385677890866,2828601454055204147,2079929089491877701312470164790,26043881727981985266321210938631487,278081423725371495029712194,3060342529211794655077980972355,393664624469316,372358007887384040822154566,411048357058066173695501640,3477168178373076297,3477168178370848074,4630195248981484875,115170387276,3981650504697390413,3060335275214119078536250467663,4053699299419366736,305885389230775280165594450,309521760131528172884665683,547622561391957,30505942512520507606339600282035543,4053730104537195864,2525703575124884535462131934554,36601799413621196596572,295009779743183624014013789,102285092190,309521021829358072054556001,116241769826,37340551996459176797540,4269795122701575526,308309292032646041167406440,393664624665961,516230216621349077870454125,696978714916476474264982386933970236351856,268405146561409287078225265,327668424648051,3377255187534002279944459920756,111409931637,305885979526554850129716598,2535602258555117275268959970679,3763488851832684163550658045305,2228519375481486008107172144512,116242687361,113020544386,19797543371422103634332423969351059,20528274693979708235415436524561813,3763492480381246611295070234006,15659604967093457588579049094686104,301058836167914263832044953,3350812277410801050,301051014117890070554486171,301051013685478532941751709,229719520333741153487627678,2228553230422868340097043965358,2466273990020489103136084239792,4238861454876626951274250380721,17282524576943847496705151156921782,295010370147111160102135223,18256347678913287934654244387071418,37783417958417406109116,301054408534926234663265726,2466248598445738116050577991104,4630248034129552833,4125695326173930946,115707258307,15659842680596105442085650321679818,4017683700299802059,3260977809439729100,309521760131561166825891278,2505891698054629703074910250451,115708175828,170161387157154585189711884206973068757,85075865770817532453831128086229951958,25962752021863695295038106232694231,3763492480381354750471275685336,305894982168248144163710425,229723652836803212342011354,2228553230421985696149980947935,696981374102783336584288512231770889922017,2505848169197843091267099698659,538817876076004,4630261234711537125,3405119383649789414,14686049306118177408229581032957416,3050435380791725033106872870377,1677039787589145493184710281564888775665138,4486062470865823219,551988664083957,309522350535479910310225399,305886717450398385488668153,3405132584231773690,34399838300349620723728113476445694,272040189260608449105831423]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1360540873942436363438751215497225761047291339683488466592942330354940756865989896927450866386460099501889105199192468826991168005012128393574968196011119261549876561049546484690310257317560441271773277393872024413765369532931720177488093726637311022310238035431804957912431883064079288204701144423969336194311686246392751617154923464710009703261831282095669087587572832763219695545492161241049747830043033584529190028460865763505677161423876880978084357866649972873011536799183612018271409396488228948912923741225586152922693101950314830644740246348719340880973288825848447969158794319680643443970932100198326371717868804221999595832942680275019267357143119765210446393510135340842001581592771970820872905799978661748899127836582400482713379331857348752837838811374206671345539514342081792578969153807910039081894606588615969715553387130926076572920693531853492911872180974035017298916790682719458276507898129365291118470247725042257504810553229913962179647883995579489247061057487289354631417290336356502320208486722194841420693788817810831458132357448765261354216169267376232242837526754555087271371069643000198675837674134351566273090290726567471833623295538222028881866301108060386076169130584418226178818498548289140044509897939854658199049061875610872510921679526061881242082016937508382320098832445460441531608813154107143072907312345228442454479636479463040627076862885471942961611919169948720876075634616981414069654482954557729179025103763009788684150263689807989243028715480480671256707961536358792051844926944634042444324397125975737965847376073230902024449590069685176062600728870961330783649736802311941834121038583856781212560343520003407810166237957720203457918933869276030725983801003737121170363214740959878452411979103393969625069289027505433734073067697875858225023502543947205155888608660144182499604441595994205528567922078853292588649014860851633601488485815792956948195473069835364429611876844678731579421996231323887529836363350250843397738503222947499611561525926905376118360945401387526160291268139199849058000432836550086438891307985766415206338498760353347416190532966110400126640356775817125473168834448904560083233234131202291565574737490587070473571154325264265300660219577491480939005353425143881787263609807155996943773083548560551497079683165271926343620223876031192114881193415769420920308269190831077819526985750400136839071238475239983440073471151113740687185555836867423327814152642549391125629347677587547649319617937150042005241520240291698803946012135797915196677837643592513808735769720659647020620019528025604348746662752488728397171177312975837296446409693889242315230455818863882302095367448172662549946201549269455767961069858960253212361706676643601363877130085017038144430159598149101382264484973766762130008870789167537175122049094870829404351612058396916023652744742867155569181333489170620693679110169547461315260149313682620398269499970919019314165737369523013806632013276886923246726821508187385770640636902840532460209321334687222174936632547293899363699061393892663621266991162100802688716175733445147732077819740965394705585037943891248977157071091685771186211900939028779038074452824801366095633366146008377311747861427004461983385286188362045799652911031171721242329262573630066304559711574987121556089266946828968872479297624805082296958112982341108125623524085951604306035018448377239831544)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4630248025539618304,3367340786149004507199608333825,2047364698541441415170712255066095569479170,205376111140952779020607747143664018952,2525669720331436369244125242897,111411504658,464033369695764,32470161110855148250645,2466237714718043645774659855894,3525793482629348993020049106455,461828554846755164491032088,253902021312825652406756890,3763492480380868238557358761500,464033369761309,227301668694507496554767902,301058098532389076026009120,459410703171492704633398817,305890112173789270858409506,253902021276796855387792931,2178967920740494672309856380452,1851340786573205404646491160347910930572838,2228553227175755047148752348712,2505885651211994240328923129390,16771385549384738427408680128539856009919473212,168165922382542031209002784850960852542,276872497293144161027925572,4630248007016654405,3377240671420984715371491239495,4485992089236022856,301058098586432271553439306,165506411458017094789034281427580102221,29517763210385475905102,301050276302176912354682448,4630230441943574097,2525669720921750189614031709778,8609116764865172951459555762766826943852717660,3981527350535792221,268414002115584923433707102,94768244319,696962762638974782829834699979537490388577,5709649634588562268607797672161985380414727782,102823143015,168167706273830821572112055185643939437,508976661703661302822217327,90989360890887612697430911022711485025384006821497,85080734143377154207030551772196120188,295012731600610368238528126,305894244658814945802495616,3733767402735228284338795325058,276875892503018377040209540,2069121502376488532259658396730630276261509,696978714916545807370400921198742957762184,3723878398533908695342758241929,308313424697861878548539018,309522645521213707139393164,308311653612204229507720862,2535607095586705494855033202336,308311653197820287231502079,309521317409670403855230720,85080734133502650473727616095751120643,27666474501114692461457323891500811,3369037809536083724,2179001774795568617424693634829,309518217924320462598317841,3909592909584803602,3733781910583041524623104550675,85080409446555291025315261403993483028,32470161148255189772054,37783490024808610932504,212694735088851355949498863666473084701,2535607091159018465829089355553,4486128434318419747,295011108088938300935808809,2756535063925172010,137391190420599654037205455089185902875449371666221,4053725705950603054,9318321265368873911149021615724841558600435135439221466937,2387020436816935488611519833915,257530865419563517665388360,291385068013400438760286025,10304702164991478401066422056658764,2535609509748473419240485955406,2535609509748473419229479872336,37635573774458804381522,251480184870609704674928472,37635663831053085714265,20771713134087215055784415351220060,302259497341747723753039709,37340551996411657496418,3050424500902124420003460687722,25962603507745050052967617268819821,301058541002001273374517102,35274444571820121532271,4558128829587924849,305890847160848200053204850,3723878398533818651938318460795,3723869934872273547238477408124,696975387951878086046353748768245974443957,1388520223608808888809147902498366238369752,305890848944425402276653020,11285532918920581723215765272898383817645664241,307601010000502277798999257651686138349208446499611070159964130189595883743230,305894982150233745654228991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1284069358028278617647577506405165496903066166954652514663886321418983565478804404217477195649799286547753829524980681773795358001048115888144849922065140276883183613519070476805458046950355502250792062268068760127385499316506789752790653251040642973701698559963562651274027729294497723695093353897554298136087777825054988345613661065627748271328459831611301857451760447186301563520382261618026873937602609392483472234895606298052712254967022876514064338312047086232602915138288777598795386047451840561781167457512310013663193903016181034718225004685598139837560822598487232169752983928122404267221198766405127274278220432060737790655971381195657623040917028982383854279372353534753705660362144358693411908995526983860005425813153894878430761867244967433312463735878356601089621665246431624013569239421896439807829712784596913725504933155144484783378494392042076280726467096791575459639465474991989522737230842936374769657616702456337940467184573770273823393768195272936173297442144074202149913420053914930456235698076183256475358006455714550044809013355734387668977215110869220847190519275922590570044809717868230127191919912072760265335818774344871169188699888372028294407096057157565113690725784852082412620101442295337445768098832132804883415419539384424647917409471811868957799646640044828418112941114543515758015723064346273338640192314370004017248650633867435260861513310190954115943535511290672432930406440301582733465949082683064233551874496176037893220567564981701084560946795785451552385137826423289910512982125675437525226406647435459524495840848484876545337500773640896076258306791564234302718640615733534688740195993270205698215581737459801745554622349137851446982762308646473916199532478979232199154656530682808518345684489551773102016850463471810951807651368489391831739367943317295657212511885585018477906291408223022204010371555750537147752795762137265635394634395079621796023814068987926908592261273002970375553037048004703837373314241932986573653521747031175866758176914305767445727059651357815659135664565580149518612634677573029335796577865541487408346167386634260388586086660591353518513448146058311283187318384645954142695814259252422410898026314258431318227082417026178350921631395328370145534715186485609654685917849958208400267213147089985347602837385037261902929707013879948376417246155008480207991892049655299055789042038061189041623355183094536872854119396566790884266207956218460170758264765073622178945261100517780450669519324136733941137574151077268651624793537665660315643612212852804678734620322848811395522406312485188249023824422219233877727723256503113462086293529993487791544692463506625871095345480801371326398492433741486126317000509684186271381227384854655995248013111377511514497317106660278237930203583324557620560680379333640269074941509717583130965349949855790317075454522110033605915943640985545138434481360723984934376576490387102647759801152039968245712373216367978400299896293210713309214257990798600449134883051597371557967409822649774686245193064455368960850018236391151052899069905006631809830184812316427801375562236768922564929609139699365833820780942879361195695421443671778861129726)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [128159419940173977735014401,15165884363526664913915083203322550568790665220,3367308141019678125708655863813,114096777333,5174360963117194696409208404110017364249684087,628647025971180843874191421048331103921993819273471880544570190046,757354908203164599340677644407125240462948001974659340,92450550317770448442128604820011189468747425130779,757354908202952242540685044139728064698901144265369937,3729330174547208530,757354908203170043858548379422540654456666910266042776,11419337388782537595039123911759029382757001632,225993748123297664182642430146966596003,4269801720039975333,4558164054496520616,20771653705711036570010122649643436,170161387157184811581522937942889998765,13738620298054461264367507024690274775796951472,231612120114247312095476822700106708209569045755394349300618313331197031885258,2535602259293131225973182376397,3477132993998301646,1897366487865418627748278909115900653542744033776458461743985972158157850134850047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 93975913479614983278026485428708200876283425360776028796108964132277268144576325948384166206994419594186618592037838725473427758241623104922057913290827051453300539571379532640184856223775383549682346163994581295248669581332673489771493159378475259711171841034741915994451518934809492028343743912057673733137146261571116638801249453330022761064086883159303132962484121798974706884353254877896242638168278313623080755692236322113698063758935518284351317015013934837392478139854608659604074214362538516384896548387141165068417627628137624966109337302336653732845259666270779418229068498451767679337475162229975324140962252353891550688406718599315476084056226936508903120480086455203906381172483053441894954618726159891769554775682942411922163560564190837649529290602294970504308417601506667888709749630194551523799317418698938808870947530931388701927325269197605920114813413206158866759399688172535686492191195354340826972571842740056678487975109075927779686970613625714731974001028691426362194162165157615034574673132617174032297992927705896915156966798832566257247014169495458434583999922572114123793141467861746851595838805253724235370137253663646915918113718876629730496121871901250209389274298761043511950889778080366403349085261073342736345236581487373759638721363236274395839337591872270793604432282302788454876545188479998208171662113584284218823209529809431184487389093136984483244955578628112256885394514141007030108232491688438435345043180638981758768595056115995351956365176359658525240149240325855821182792916130111249396661491712914684508647398981838802084624812758935740657095509674629543098263988594741956124026251848985267050966211999142075703569593703185405495395409364982573014278784690707885258822765060233930601961761551570935461521436930459482520796235813632062524181402929745528210393101779366092899293184562721824865462790753540564326478659563898347115896142453594394293035460473243136891724781072489418714613200060341434288602294647047280421011821035383751266875058548764444488762011334125157428482154594188125519894871238802341956606456095246356542640739839312827823845022365501224344718078200815188282626900322948167086764107124647804237636801034216538015759680941954952975529957383939640962304327902643420048908278118860443466710525296810488568508900497587433406665443186895887088788978644111345790072945453540132526991121083267293663893950367102082068305074117653221260476324584523326639530067966892091797968119613834909928847603178067299855861402012319164290945822162511937615615723217353469387951049701457886878406497547168416563784889952789669053880172565746908318602950696050456030072420738550558209497960389870295334011329421393688420168130333104276990109956303940114092426168614077442500517562994435722446345607831612755895464444185409129429292575841296195453973516670911244174936993697962528977093909021693)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2476109802223759482598521219666,20771653708129330787032541903137446,22717170354137377332263135310555815,301058983327531287866419881,696978715322035523773821349377396588554925,115706866350,3050424506805154581182138690223,3152895787706755761,302259497341747719458073266,92450550317743191478908002693878832815781136116405,512428528085688,2436527157022794370221465086650,163513948826715592325604758328233831103,2535609513438380744113234324163,35274372443847674571461,1377623212498373719080254356883194757393100,696973397598874853085415211177519138515664,85080409446566175637804836508893457105,4594223630059449043,4269832506096921300,51428221706615113706693948881168495756991311199403445435837141,27747218134252147845847,265991427100954327112657625,82218968202838078491018218778280911803910235237088,2079954478262363281442927651554,3723877190198438995841274096355,261155133526670056931207934,2139353838155034741221621410560,3733781919438559667073520118529,85080409416835059856608916077070035751,2535609513438380717723344644904,29856974738307892383735692444314409,3477168185889270570,1334048453120084124766332600106161297337152,696981374102783347463882910898697907350340,2179007819424666690570567658317,733405280515422020530820740067485416778991522495474537,3050428136091370625695794998122,502932032605588156948687723,2864621454982065006,4594166460014340988,85080734133502651802055275002784918398,5709649635920062280552764076766525960737663875,89527011781601929680512533092348669467931365747676,14875226307609604745114690283408467189805924940931890749519265181259887391169279306734,10151633632257964753967335595082892006427267026009473559546,1137523276327154883832342640188821436458490919785737215]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 70113087339938971414260880337187739000440067478144638215770214514617139933520041867987669863254242055974500912926611843075557914452268000879673516357476964086097529494189785925068239055177181127826105000954886507700975904355683647717332032435748111093348571387721566739765459575418550112185383147441983233130466134686147614243796859329038184388171278880839398916312247886907585346299898638218548655465007371924423729795294601313936421215498813710916805209562625557490857333286139698875816570897067243722605596121359397728748271370844461175000170809984061435919296404298502405458522876332186729627904139574518892758171002004917635414130125532020894545722188907670992825454977722259762659586707407834781042795228710605881792007079987427370501182929977480783323540854154807779420523066462969916211281733259822056852085644676329751897244182671527146040372700285077388163342719444428297934238944460107607937964188878419588848055224404705965347755024465742590139805040287210024121109259683790184079039468668898365354027642837757765135981479070105705255520032142906503110634138975054046537412468540620495673080317174192531249581808546937398119856972194439868535286555641318241319402614152511798067484546649091455236378909513894983414952544015629690582377805573938157152333672212881242163322426576387400776226434041040204214126817004357257359803777929800704093300141628328395787346797573744621723986982920621607692098533412066104864084926081136006047396689326523166737911987621415706105427810180150978207623530412470374091356067716719968053754084185159464483823937877677552270353047259363651093056362393135462746733147769488763096583484809371027159195266586462629309620757277456695374091980725950170914472248022410543786010751643035719664375795575057304283191463647128481054012647847012774460598249299807477268917245431493461717084349387539498962811934434626092824275538039391321867413206351026773557124336086783943298515931142816669664359197518159747837284404013701451995761150857980483737366330334504200128414404098501239584083894631228171267454449887763024810473631441656411093007310903511405341770121209074856599752157669505240089858749882675128582049392014605687787450947223348815639982310768543463320578904734209958884100224553585434289897098327728658901785841318043508473149216635441568070363943734927825830490220835252966317552296284175700756202440685237680778706084870228602154339665073139144685973531046272380630167585233877547858420249583837988696792610139215608085779440887723117218662196579914433568950777295193135258859512698164647079628400399101594658075911406601481853598596937877772399671456854474016979358261954090978454922114772316041091048198426781162611998132293420745485735629937272486677560787687983029795708814546670470217331443623491762141144016159757471833544575813496587967936946269438814735932258191382062030420625066088569292438383801489952767149647497672587161627463855993466543659230221894254804117252072909103761596173856021036)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [151279871043618473493724145106590477321612292140033,85080409327713050205361769213288131588,2535609513438380735317409573900,295012731618618159744035933,3525801946881099906468214352997,2864625854103825538,2535609513881156660471224085638,35274444560822589336715,20690563658404404378528145864535187,3603145814046977172,309520579431803472500272278,37635916048028336598169,3260969004756774042,37635663806857926159516,37635807867068273142941,295005055845188785660636325,2228553225847157128276899802278,2228553225847193157073919126712,2864625854102318297,2535592584787088904004961873114,85080409327709419738482046385229802721,49017127980445708872144510030203212372595929343775089767886052,275160580959274943604685319674408873241,4594166460014341402,421300393807925632531270097750832406892288143629443193485465365833,4053593748449144169,20771713103860527412232169717476718,20771713129248412454085742837116272,51227231833473596175982654693262609356291133475558263354174901,2525686645587860659281306332600,2525686645587860679074663116217,28272990831202523518326462659184073564454299276136692483090483425145138678,11419370060542790068014638480493280597222665727]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 19708057984992960052119250327205031459819379315245134678743252552415440919969029788235614572089149594600385885727244148735382994051313586073854432469516857879932675200439680321037265403863834151559516588759197028933073827684976040005189662307025551818046126976435557007753252460572385064881756095984720044322292221519979456633557077158947702646814502295551403739073190774931930909843452271996551272974053849571615729967731228821385182848098725169685335497001852084615436561061505316831492667223757770667943809140959733536487464468492519609191064839601788018175947609120644124845298394351248608888697068814804061427256105164907144638093703916100878588098749205386147038454987593093725727524687298918239614941883692684704399277021312741119891435235405577694908617000047404782486240433985484337887412157132964001147810884476826788504793776382523495898483774060644504325510713566261935406923650698395421612966993080713054338803790403311622338444662793263721841542809292270545745681470285265063604648455039854320617405153780393667537873689553647437266732731428737650117081267486911902577431526110146017271976317699922385968699231603024750033885716715616820461905914473805654407533068383376832418937210514896080069704265044406695548222259434160654799118756794696415314786058121191377901804312543000354960211829282525136241302011314360613878670105938870741358757699485002834909024003444559034000175435353767621523678614045210012217822772555509343195521867386273083155614288201611943333321258243213659573277777411726087286168955493459511284405435136756996087685303642575536169936816455726331403209276535411631500908080628048656471405314819834461933145872278178204088929590945649837851569085376557459276460483682332855005548429147393565467024729699137070966649117847099371337679895463515050937254485279431263252112022285223922634248167342546779295996367170468037255894117313031833202015119351176602280445908147768024107747930769496577563779573359357192111823913759515172503861500642639080895211098850541775803339740440518049179562115574802820514327659567492737053437648997587487514946991146247656985659345310507718285149228813693774138232389253685253017543487376722499508228112917795849716679451181477469798682199857846339899898186977242545884399439090137034460610115460706186259254744490557204092350035091870424016390832157313285236520147191845544967491059176752277069096288855518892029387025777749188172689630296801471015838050865821706744052342684001424737237218572056865709244808229764480403298141410617318476119285824246557706624358031591186263325999015620000418848147084336977914539423120044298399479798388658147389160426775206382705460878706042688765325195601680109809091931793542962809139897101549151552863875166386575802523645871504606074712134019354110516453016716723353105269200099796676782150867080601017803500133511501781316126804234265707915549401758372584115318926310503471655698364102784179587655055579433930620)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393966071437825365387176421834016080834049,27585225991437814779633172836822530,170161873994446093104884662605880503815,35569538438201992588924,37635880019229707382398,3333000207026237056,295011697790203145453448835,3763492480381300689676313407108,4594197233455869573,3763624253738522689202814824075,58441194852920746946188,162181069709958823165982806009686142605,19797810766472360037661335134023318,2535609512847940792173610348187,3773381483992360453135567302305,308311358410288846150577841,51428270728506546939852247038440573906061025053575313218481846,37635699906023689301715,421300393342020040940538550855556030168620782685231850471465037637,11419370059876471941621568612197234027671727962,225978171401102459143261777304692010845,4594166460014341982,2535609512700132568808746332005,3169321156518168462776132448202,684581324116293346842246032442785494908259367481107123249787056117,93181479640420079090327749365707684781367924764671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14566602934235209416251554161560552173726488053817822121397129961349432057165143331792396727612253586729792912683291454204949972553462502422360814485937561384068158868650061788800284316581582368954193493646905115774318902585022947013376114849493793020121424759691273820270717359049839854869561320355889684169826914503633146501131902933213232299913636975724496557511869564961668987407321960562889643024848781488569007958357292033360809939874173378963265867495972338380633378042121033100667587431966569341028396655484383792966505142399085862860526994132849573216624973470287438896419452580149472494796851508599653639861231840321986990048152687864604020514486374663939330534373357136597789729068429293532193913178581654291227378084054215815781022909183771345203368149615048913895116231694414815443875860230834126760854922202535366214840792702277605313974680152404231760603775538864527955376689479669938865883926682058560600796657233813827650805885622114478821619362725432794108425092227700785483321522590470435424111742893196909320503258523331599191425253997531103980115100896370263240447687714326101027835414286537210207569355799530717831686777109974719374698793880378518959703390482912599342726245845374142579525166755214914014503537790092187238714802023377144719757599805939844426758496131085047307721648624326254640937451443815479873268894886674531149072007828320954671179949629112548866024009045524706077972619693857181164054382693445688077282472980046592671077449576590081423870137914690605268364830456774230227795127034759203441028152490492868514815868371183435688112099250620267596323576831010655564794351692373690472461168955066455339464053666740278369571936617162283694771907158083622504876760942288851270365573289984733621332011417228782259963812498821042137560375267383736450460879220053826264497126813083735249459215098545466326107363243861484312727560226235472555778200001601998745915236783997734576565134728219238395314961631423834452133745364293619809629259264281891453353689130152808278120693993104572481465825547373932882476411043231467195915690990957294464549073093360378195971410988875137600496445465187452406776420503469249324465346082421532438813284163574619479466055876434262409628243033555811215421124170329932797420758574035356334177747674138180889231951868872196621274377127615785977240226723838870362406991677708449822271023875120834282214238669614605328600385686840464010364233421462858476105061961957515303986114104640783177649189377063411545882726607800350687592759637772197558146688807702423690701606415905267401525657101184571690921626475913732548908156817988401858651988348003157263100204902841406300109443167569089704276805931560866228763426647302801823842286875284253370278679167780082064213856533536509158525910433914474172473154417263738240917882270533931287461034414609524320539841342046243304334754787680059929634417111193458571640636962159243313)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3711386148812599374,28883300214535773545686455465160843,6277865072220862521774758368416941729891019160745754636611,4594166460014342468,294999742732520198994538824,673538885071468239826285390473597948883209601197158730,82219102181533841538277561285838346699144595386699,3464723428646804975576930627878246303764699207363814911708928070005076,82219102181533841538277561285838346699144595386709,18256308026141091786465079693554007,18256308026141091786465052044702042,401548312415724454345087260062239223844749944267595992130574659947,295012141214655439283827052,295012731618481803121308014,2416677796463207175065404617076,252568654493521373645191966818897375613,26713858069393739002240,272041074794409155326161282,41967579004537288991093751526395426985440304273482931533748756523844907406,696981374021653712680776631060791145673104,38633507685201783550846772218858590285951855439782373047701207946513362777480791033191075127967617379708369515007]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5019454162342179429883368015044816372927865241461888677734446484431585462959985965472802108103002477188147260172338330155027501852811462856000332554294277744831973392009754590081856378864050155433906700392739772704304101085233362264637276246366700715915619021822676320130408870960199264026315196011014114129174289777941241872575167619866483966340136154819385840580738206287660802715460186126069985870279520225459012668042231649854907767726046502842927494158493764057953281225060688234507944803317481111993932319223247264215814737868510605215582283398371469397476338703405869427240307798606998040151730625333028899067861428866107766064999445267247492863890816503084679624459766390289294541350244233721723241229748728364628308841825932851593641243092062551411114179736025115708115298656141301229069414139434972319844671680882421289895708871056942563626991026666999623798606889553412581201871837586879031371505713521185950819438466053556041444989905234693468032994964156288360356953863725983577447533621756303902128496985125811444140087216079138613298352852844782937574827341408246589567580361072387338042974126061014820500588580755382249504429839961843490498868950915330804792933266931133626426193919681623069901604936710038805610969222508265258474852040173146890048376721544858921889491689853678354001930509053467922615251149500939086335044133991640014022051170834870066847316569540141267310581739882730787970428579336635635856658734035823256628768423279850619264762538555420239925558326013557364540744395376678034606840698289224048205429896152635079927356333667168695436372538807850171785486726696479748057116352295600479456520551048506421066670199867816835122830529126565151239863861661100774244234101300720097040401872534760205335412967681966416096128801021653294361745125908846979759548828813612799224632781662071368442569455014444252875360218966926676560452747904846586904498345040166327391389833794517180356670524725913287659972819885449740163918446006955561407623453138730320613422047762415295326379026853729316543455834410253111786540208762940535710234072922771313222860970991600000224351543551563773187868448739864233056706354376033101868168610189275323107033434726315112374184839888785754440003812833652264852989222038906956518192801099699004994358845119224073975114285407538133223585805317538825860315773294084765913259860487386810074759132462814095905218957764817763798436551396078483237746418980940765107509923071309629825587120960063982014915861788070165610043725496184395751682479736498451343431302302868006957425966788327179988674296257676566740728205678248350650788473017660121417094395331192277038168601268619626793468530564216290154202597672138711316326265374194137988801842282494585058295798529585883957027746793290918505879668893038821382793572343212602813340937241311904400226666361549123209071048561555515336569810841509552)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1239249994932720803746507193856525703910140692605350433,2179001774795802811204803113575,28883389355891336869634971273409128,2254113484646190218856530814700524784464491,3437784876753069934907625071264565453957082560477768093828291015881575,152006206793912006289231765706030704359278681994098,13884861032079616866505631973285457639228532244066399770731071373774083047244532912174579844002685,308309292032646025866490751,625363246827412824518896059680252176159286144578067909011043136404,33797804233626825143189,16950417572040057576789806998971249504626455459,2069068997870655035339776343743965546034094,3621195402294604719,33797804233620110848944,10151935942045171105114812780525994519420824185627960554433,82219101533630897846568310358868115529238789108675,206901948753161168188982107007488915514588117784340291149209559195504295840806628319441918,152006206793912005072287189486930478922443604833279]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 601272588021103455112128072023502123137031771391713301273358038131541258198682020529153131697344854913565970750577754787564253738546814676744056353883767750579492824244334619793303137795277220518345391955858702656911374491936884378347613639979800343746432530086004254911638771610074406721795117457946940960590356039275220762239987751476465253670277113584068734033954762152684800082315552643723370315321577850647921813406922017890501163319889698767803348659175043023291326773263296159007645046786981718757812538063892425251979816688722726170181297520191762325317320965868784693816366849062179784456620584867775100245580820801421983957525265874373106180825132238526639309547127869126644832848800092529509354737416255858959505864705046484608055687975498301027879880969197635809696814432168637494980008976376323881755877967920269323383199366052505396000143196967036011966381950098674106998148426079559102337714329015529757049265625820507812755796300794418653156712460433714104629725773316714489794762405509838052084922429504846342299315716174749914272256093604370315770840200029624201190849776725562830557180030505892261834394896583750808013005706732569678031045969138576855452681351010065838362486141316811883257292458144231467417116662413909403955444189951754618965005206635332702803636765075051451657241392203598393035972772743706679117063478463036532160147490550758814013232859909962494462078851422249863565485719314526901534376730584143472706445291006904685651246024448246746961001705041755129569618022929805539584996984549697488007251754026216329539128928032848085666100189415536194524071707068520785731015492070355923704821806638612227444812173037769245347514974820371880323182603704951656028642139186534243900399760382645839690901704981243701737457496433236712032847401404936589966992018356033805960690502260967532931152320136853370245664731532471757982692699079978215904694910795903477970577848240364301395749400258024952277752555015955056140451005479808928172528456759427969003764772833427677974522062496248410964314259839851488109546578385819365861520512137547089821400192588606566738865564394872708343902936747284810072783899282478171334463646772235172124740573085846171766169667164655399501659745764222611592780973340553205496083639187874184333831699823221436910757726928395233092534060093306399291088102331692636010025442409237675494474805191954828961618167848481707595674616554605134237553726837681998902618367182554636986199013498040898766998103709160194592280590477341476568716773733473528285085935742998821882416185240031425204476850334299322530118933449075006917281346498335871384253722241334509078508402111291538127253822743892996619626680963895656250906350309639599561113164693854190128605072843183908615128933541325832310537413586431742571330911486472)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [327668424520809,2684411477176923243,261151591571659518334743660,265991279761195515935077493,265991279527001735822718070,17850105204286952136353837123187832,169494825770623465445363693231379788930,169495880515330683609313323183099524232,29856974738309073029393002677155061,45941461447720775766134322227220828346833243918008153648486667647640024333,280501931785687406357165330,2416724943979461872136324265367,152214131589349191340581872536205800858,538787542873500,3437784876753069934907628015006493120282848698252417056870462283462047,127827554238112029198172174599779907684299335381075301438737096170383149272170868370454015]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 53859662017205267894185363984215817418741202196588636503326722469278870126063899677032614525068618555659092996184549084998652093705379863726947316775820707228178034531980388981117005052228550887875686784000862293065560369995236506380957112200400574233372080663591194359155263954869926621647221123768579017914468079151059626764151020799418885729112546458136191864868876383700669781082858278803075233279829961903426478703190621009499619823692771116652271179706770135455055886386527193879203233227371833957198666240707926171432739178745180842906960468244292960592408739111790857859836945329334525991428523500000595761206262178801154718396841960058045491910775520399495157185764425418015939765306288829006080451106063305824275952218045046239229525066944768293212719431672533011331462314690858160906291876143503293616198516037343652290421272001310075425375206407104424218934776128105480789486918498498891291912833851362753148971574243221628630105369980201057380696969123135582792674289969674620002663950742810181820368877060068583613432229473468785598029102959750431160130605560768303068718066558026283040964415149508302760152108358873753501244977620412368940644192379009277795093578690407655898515753412763425206655680513276078567094012548776712677448931122096523482771494864386219979383874877910554397975530691249143850104060229544984663594412869551917481110070054295128601194022766798850604016831785572273167468797411258366485000876599309278616257234893129626458466666119047798525565603779417738439746385582225970851067782607880583371591166790192630705227895819447449481380548963816149263548678928208651966498498142320868874310771639613669943712632847263006519146321004698480148309400009350758785388459286404398681067597564445611098979215310667443132250154445280464884719525003014883111452965861223463867439857364136539938411140198825154433168571385160950362616722354367273175521343195217328242993043515096395840072634682434431730207135671272953297945032534738572914700433613998415489140364957145066525860680479538678210507530813843802823135220706410216159400799792301898347859031595023741223856156077107788694106728035295196262271051687938279345654027422537134552183989557580673777332573608444528534859867716895305092369024589592809624195363154683020858767716798398858475462290637300777918107708656839186778926731103869729369612794763482225453928183677285368405286500504944781167111369563856571342926313106491210559162365540836368834975606655741748295662776736328697180903782381849285083250044121688304197608199413973979829272905173532579964364860149543093339507274328812235534170565644415950192490552680385917519437065154904141558502877084936208873384262962565668656630449702481830125806705424141559190157211219300162131890323312411597027066695021343011278615368282300133162095201095296)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [419651474213021232288528451082100275032281317223146417428703098384,69726560971024944197241461406066657000479988760031787620753987030250508113359705863787134170517616173,4053593715431585328,20690415101969076453852086119839299,36602664210315654477471,3050424501049752422387882276750,299847991454552811915327375,265987294813891301225674640,3437784875346778394973145773117228481294167370276113437357836937082838,4594166460014344151,3437784875346876546537741940588174842293435414810744121103682780674034,2069037098021378679838680594260784024795129,76338286759683253751866830837253233813807047544248482908747775]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 560274633056480219985054384970817579336309729730249538724804566666656167560074323283033156868609729136013417072323235366867420529242865897036048507912930700842487913255892607207679540045305313015998270127647650927615583256384379565399224196858931327052288024146298923355392336296402311823491437025569141706913787484920036326411237167709383893375035292583139115131499679701490022736404813745263807758746580178511795175496443660364326181955850519391295973903311260779461621314215786542865882796218399602693687949801884169757243608039305854207276626354154459216006751126535523994064702906500932488137495403738675003403572581097792813633220038582508909456002036775564766652176072727073497605021193834196172030281405151802599392230884923310693527593517763769168561117993620571993218540122373972548338234819837158960667383484802925687605023755680890589001288857891727563874452887484454054863254843141281442903034668757010665294690020637487230314677117871903052299629692018273380232256052704307342100957492985289867714514743525741650038535973426131676613949593917655817025062566054240039204308264336228797743271353589852193669484191878157813316694300198491404474870607678038817269591204963618530625138127785657586946157325161166665497782590465548133305423306040371880348359084414666595421748969915702832259634813153877161048477438785737453784694204311235486980410349509507141672259471985628102433201836647437297062308836685578415815557181039178413214747495823096095149795701137444323473516194268269614828749550778965165900277996332708160417768696335428158055030300320582424336108991755350929223336035130021285226682322585513850181654263615774527906192338420947121408469320265510447141246718607842676916922741691842225993903626269555510784304685035203314945157502706925805131417430925763333397153180356659194704615652633759003645196116965871889007397719794099100124648330899223795408718048393807042213910423133786748733998452423627213133074613972534031081298752532421949039213798780943591369848758512303970145225434681523954766916476777398153388256679709365101213009115800654328174926889796177232906242027225737356439795398722224494328428194370688166940386337468397353118205208086393865192313581975351343082942682044231658927283600485321905738967188666653835592882755124092895605131596153949604929376497139247593483342972545313558170819071717516954444889280003828867709214010752166563374168009935747866753304829696117851156685411763773494403365991407118194033946124386210633349887909517782441271166059236659386298712268799763344593673226349442900142711754486954263277625757812658632833060678757923801266847856210622116686736510339736763796575812522192492441926779240554256910017284443557567897628846063433738926611621822567234894669226420001974898986038520175329108350440269069158056300)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15254164748946138554231537517639790,51226986577313816472166601823435838643712795344296439208622309,6179770400233652087191783473585975665815883175044267784455,230704402030263905041933483998430584272039809875949998337012748077194868308343,370283123323030429238894870460892477483938750636877184134054328730,376352452179728595075951568565484117000184791181886716061179313429870765291977,2047343430893508856515712272018072604031436,34831632655246777530830,3405101791461587408,13738544065498457930364320006780606677332408789,3723965442225992714942181816792,332092512811481,82219101533630897846568310358868115529238789110235,41966769997119626726749317778973793057330562126352011657995386252180732388,7596909630456116818325940299703852326174830725447269734059274998980155569060868086727035666406617675288689151]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 46715810054711168184290882226537384273595384812261277553729812475486293637983643345944820756318757733057186561292244509377911495427985081253835997223268774281733571750217970422297237634228198143485292018421576684084939572368776126801477353356424188436644741001980619048457324121188243403411946986147454488376931796531877544409885058195103101283983613259484052309131532113895506147013420691600671275459647401596948825692290217786863577519056074845638365010366608016798321879450987295439259212103819646096367369391184757209371576596048364167447171709665648983384074271410383250066789482135899000276129114759046204995310912398887842804614856755496956740481456922366931010424917342945470515794498641664993108371150437577329000831214077201205395983878205378939236279448529534435695795160673992872930001565553841451198304752065292110631207563936449853105698853219358208412198050860286527205599863414424758845073177160640540836275672343400627020565407672854224110180259234355405152717811357972012973458215092643298253987366410155807102807905953966746752015872556775936868445854359462135359695315237350194581708058606881525591747638610236369295317560807522716773159564239014913425264052120292551607232662877967655428181915805626800451119962930245494769421112760543447873030328631912972731829473036399534731203825551307117986769610091404468197927573647863169968490874195283043661609763091496093692996469940566612047247048638905089555918307265942011430979171313000864610512396000823433135783522360617845091864225670221950466643150135846656238796571229708253061396281068674795640431694679291408142440551509202452690096549011671700694814201183979797960857116297971716864990401457787541835279525976449381530632404226248766052216866435583032836855389794122715520527354382825238802870877614707336975262733446927502819602501014492361781261428355424451785205015181610246217442761455916539065161178496993600972869714479786956211440539007733408566470448205157021790378112854253344743996123984103814682956804291498952855367025552654018364118866901772274214472544724167846260088857670227497894567399384916602430995679473121375117524513991302639643485629245605279013984892525202831369877767891069036784735396489884623356237767406172636272553702842680292561617955480107672029605846132520584910998675565197656634429854895852322360087167392525729956989373014559513888180054052804327581393593245802170556027049918639292995999838694323284117755379518844177595718029011887852258461119504999980757601228049735516573449517774119689306102217072452507745390251827049293485894716189979440591434100188662077924032746067093540358140957390738311749233960319769461519878756363094469479913602008912780407921814880787149814189601790889281418460636655908397370737788510106156871129018381474963133367584294760)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [272040188702045547884985088,10385792154261403776670171677899522,6253255345616961036033600452665572415519214511151523183475,28162374138762015129743868285522360471383542624516437872500283848291138432,35569466310229545761665,212690840539371939283139993321193487235,30506893262560674916353164030262148,3909313615108520838,9679220397536312097135554843985768891568012167,464029343234952,36011575443127452580747,295006827147071980487457677,3909313615108520848,3909335605877947283,3909313611885722518,295010368921859365391842201,3909388382436473756,3909388382434507679,3909388385120893858,481642735680419,3909335605878340518,4017487970317319080,4017421996933462955,2720464469087763374,543190959209392,3909313615106948018,3909335605876374453,3549129003306859447,30108635455094245342137,30108635386924524420028,5608032602848489328757095657330712566856443883528162327694374948977599,3693384928871463873,327677014588355,5932510064652614169543589343936045582590819270,538792912632776,538787543923658,464029343169483,538793987554252,4197618765568031695,4197618765567114194,3332927621004278739,3333035391398329301,3909388382436080599,3909388378676411353,295010370038993982719671258,261158675986180504375540699,309521317409705596817259484,538793986898910,3549056431244458977,4269685152475921380,538792913157094,4269863279803907048,4269929250501573610,4269685155698981869,4197601170159844336,19797929617176841428231210399316979,4197618762345888758,253900693057180352771144695,3404994012745972730,3404994012746497021,551988125055999]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2743129295669267451040261008937050341354587859958778557072647640734967875046527695052483363122245215636140949309808896843606780551720699397174293137654109890629400136236722363487971179523968767990852347611876606441091579800450222336060129442685120058648779371874943150972989762947022408983555384660383562791194291537095395614570148584061845347546539688445446656174400639420894851500303161678256153464336307689968791795550952501536224626397910097729634157239238602144615432349490624351359933828756810470082890941511763025503842701344606243896688121983223092147068567837295370654462816251964714493193368109579512332536618857372891047675314167700681910299430495923962644623828369752785930366366372021457846610277447615440599440990534265377919134235708204029359517078150085103723489205442900422366234761299690796883373928728465813254904254233540466836025860799985836808898415047714082629322606017112780265150643068901936130013942162996004011477213618026679954397226152886508207172730844512113074689782825124019181298749026045539907592337120842069788749840180913226148016990129405151950960792295452579638686899543229037157323856882006034196817534067968856178573390024181637538455833509260712978955925835560764246734058620839622418530383916708226903715862083044463964781118434344334585294605128120676811274897898750972433505401120672491884987150891573243229994517495277470308554979576971509065517070241690478151757564837127645483997344125491714861083322432991725959948269129328890838732921006636264748727463578921353102138681056794464768709191561647769233658455091257438814185770328511957409538731175557686393073075362422800091331086129324674642044661924453961996485340043400437049374405216193551493866176958211466041825079163779340656302680656255312214954027294350150715632001212537978757185412216763180203413956949526415424785901570844914249610710272757384099607220795196918399867702786067262886390169402805883069170151564013568991577861082994634778173780745500860528809280058018465850268080353790389722248117018427360137503952668645668037297135245025284003997315032160895438980784577560306230942038161031568945174497507365067045390964058537399785489313572227741721604609941079149412297521137537390892885002711942075545983230500309236680276798106835587311294513374348529740826332189245293398385724367295976824791726451659794023155382366058063610820851165653009866422715487148780206196797427795772503039820184216749723279970078741870214116527344822167394369064887630460971704208973750607028747243659981227982116508276512465559599640198128506152537988001854920433564220652241670864135582458127972122344924510805363603697486581992456704314124441736175890833246961030908435758844106382607264496511794974795625668103206071880804631375206941900251627977052253460244795829319887950811532113341570115404833521661515551388969814842503140518534154613543315903611074902072170717002354046279948253413546338703083153318996101855907163515508145962654969784324716993897556265143559211581804)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [309521021829217316309449730,309521021829358071515528195,393660598139908,2792522055609629702,3404848873453009928,3404862071351163915,3404848875600493582,3404994012746759184,340889142705169,2792563859868564498,3296967002833239060,2720464469087960086,2720363298985622553,297428516934245598341315610,3188794843964259356,1822441184408178196353467169823,3404994014356585506,4629973125887441957,3404994014357371944,4629964329794419755,4629973128034925613,227298716170479831587109937,2900529283439934516,2900529283439541303,2900529283440000058,4630107279459367995,2900458905568951358,1584749446703605406305039694914,2900458905031949381,3332927624225504327,3332804475701967944,3404862067592543306,3188689285478366284,3404862069740026959,3333066162691521617,2416674169685748197033971170388,3333066177724300374,3333066162690604120,3332927624226421851,3289422884006002720629903119949560076593349921956212147994575992142945,26612115992504192394536138495114339,3441027209422126180,4629977526081436775,3404862071350639722,3404994014357568621,2900529274313129072,2900384138241260659,2900458905568820341,2900529274312998008,2900659049165962361,4017487970315484284,2792522048093437055,3441091004450421888,4017551756753845377,2720464454055378052,3296967015181270150,2792359320372526217,1862040760768021310176846822541,3441027207811513486,3440890868369669265,4629977527156751508,4629977527157013654,4629977526083009689,4629977527155178652,4629977527156227231,4629977523933953185,4629977523935001763,4017487967631129765,543192569822374,543192570936487,551988661927081,543220756855978,3441027209423043757,222465965343991384744148142,261155133526670053709986991,295005647204031185825709232,27747218096864454393009,295005056800169633320156338,37783111678449780800691,309521317409705588227325108,229723652944902799149251765,20771604159083880686265386021043384,309517479982482315373722809,309521907705524752689806522,309521907705524744099871931,309517775202445088764476604,309517775130387494726548669,37783219778036588035262,309521907741557939702283455,309521907741557948292218048,309513052187373504032685249,309513052259448690256657602,309513052259448694551624899,309513052259431098070613188,309512757039468324679859397,3404994008987876552,3981597723841150153,3981597727599246538,4630186451814726859,3404994011135360205,3405128185109560526,228505427822304283288059091,3404835679313476822,265987294922175630145371351,265991427100947726281358552,212794558642941571084336345,265991427100947728428842202,251482546378114711788469467,268409573888082164520533212,268409573888073368427511005,17525487604537522976166258582240479,27303343170230489758945,34831632582670418066658,267204780931709796950392037,30108635455098540309735,552017923554536,552013628587241,552013628652778,552013626424555,4630252431102328044,552017923620077,552017921391854,285334240503034159461448943,4269929250501967088,4269929250499738866,4269929247280348404,516831403195637,4305958048057801975,4233759698275679480,4269929244057287930,295012584026615990945004795,4269658764196855038,4630221644776750335,4269863279804300545,4269685155697147139,4269863276582681861,4269863279802072327,4269863276580846857,4269911669321383178,286545526587043738820197646,4269924866682535183,286549955228785302863789330,4269788517574786323,4269775323435253012,286549955228785302861954327,286549955228758911361662234,4269801711714319643,4305962459794521372,3188794838594632991,2540322667446680864,3188794843963342114,2179001769039697793960267758885,2468265085219912999,3765255598414249258,3765220414042160428,3765255604856700207,2139341748600321390945778548019,3693261764239572277,2900384138240998712,2900458905031687483,24794892168196845518142,24794892297952102759744,24794892297939217595714,24795396701117885365572,24795396701117885103430,24795396701105000201544,24795396632935279279435,214005550966207424289488206,223678138114762767283830097,223678138114762767284747604,281713661005989285024939351,280502669871779273676963160,309520136601859309996359001,251482546053851139497540954,251482546378114710714727771,2540322671742041436,3693261792425688413,3693261768534932831,3981522957050461536,3981509762910928225,2540126954376936804,30107626648766975098214,223678138114762764062604649,27303361114260523236717,280502669691635288582143342,280501489100014571170839919,297427631382417280946879856,297428516934219210062249329,297428516826132819005357426,481642737188211,3981663689977642357,3981663682459221367,3981663679237995897,3981663689975414139,3945494130235161981,3945494157615578495,3945494137751354753,4017692487531314563,4017692479480085893,4017692479478250887,4017692487533149577,4017692476793896331,268409573888082166668017036,302259497161586142177213837,285332469507516692287602062,227304030166014491901705615,281713661005971689616752018,281713661005989285024021909,4143764709392563606,4215875087505735063,34386910944130993798555,214005550966207424288570782,214005550966207418919861665,33945342142012089974179,3134881389465746853,230931693140550127529606568,4215751927169662377,309520136673969689182354858,309520136673916904034287019,302267762383909433500450220,3711348761386597805,2576369085911154094,4017551754606362031,3441091002302938544,3152834207538494898,3729294959841918387,1709724839472539217797954163102001209884085,2416686261009979831313793170871,3188924607005867448,23761586234516103380409,19797870205722967851824703669190075,538793986375100,3981454772028718526,3981632903649836480,4629973128036498883,3981454775249944004,538793985326533,262354761052221473750302154,538792911584716,538783247908301,4414040056906137038,4413934498418933199,327677014457809,327661982072275,327661982072276,393665163967957,340888605834710,464033908145623,3981393199377563097,3981632892912418267,3981659301863243228,4630186459330002397,3981632896133643743,4017696910007614944,3909584125302160865,3909309213839212004,3909335605341076967,3909557720916966888,3909388385120828907,3909388385120435694,3909388381897637361,464035518758386,4629946733313408501,4629973121592475127,4629977519638986234,4629964329795468797,4630247999499419135]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 264935249899138077480736072132902181731736279890527600103831569833977426599467050445324794104502993831062109098696320456297061127597702967790562711228221017096232871136628111846341402857541008289440851501290816445106561715378786381956356357067302947503884810432601207939688772593991465803158960285956292999761160756251048883224704095678584622365539821277254513332069082722200176791093960628017617561269513285845243193661952046275733577309378969373123228267708358118899734490931822630030798015688754656673648090127941459969223746360575480552540400177261081179207854611603473523494196516111556687002314428207206184764497662238884157350287667072312957124756708865012100117996095635730051500143325180379986540145849332093573058505336775287432981154967703320798538153809238853622817847454003148643489768321511790201685132380584623915943690692402147704419188060495911365733274806501090736234453659910654615742531493112247822071134597610241199797464343874550720425348104974271485104218325733399122235648114745244884954343575568827880622054136910634012358640283504179561160604278163995426526205364766838683791218547446436665974966798599055434092873865262340737818580555336236133538720515115870053280352618868758455582252993951673025653997213774879560880668346522857643049416107607480177417671383563924745410825100363444022598423585193555644741050574667318288633525675353286033798750457940471674669362541368684409680346958271210939895729224355056642606739573679354785271075321309520593956339454661893457196021551624015897122344955897685939403970692313771847350959465430093621512547603250180650787087769305407976372232292920776437032009465967948228111871537514977286321348600068214919197510154502602481075562470820030996208392019173629702924405678729619674063285794931143239819794945710427777327929147791522968163670815248310860048326461696994803319281865559165494069641178083615307455121154750835682869241391297595404769639990859917754378748492298411483067192263644517768300258164351366827004527120094622698176078643425227902564941171550224689328748425588471299334423597425001326395407123452162081075394998649335121610232680834791973634015921820203355718762178678992455958228844628927724737811090435594958059137412462067083638544876007679884656689856436225545829713642937974490901763442645122398330678559197964340565422697605595416330999069125497759774725192893829139934775314219773246799690400753364586386302387418104083629587498341459012094253923659662314454836243964588790354929883920488059911508405331707988710560719420087119987949464968456537594188658676428945112274629053114347129916516426711784053660694423062264127732266020129313432937199368574188369490536351467541798803156278609692595930911209823547041272756793317393119574322161352421553253064456439185768568336814663688119643891144701301225516306557333307889943343243938604347145460448485755420780170129908368306178960590378182863562308577655512508513135689151094165860353491625390918965094524512061409409013981461877873820072203777789172212615494464844436748958568868354347511954344603043730037453521547806493072184198245291068206200374722330418767889407889371913943207277646132415855720445521387598098376202734071414965092981245760915217000417839599971073311958524511695099139586272623407634828034578737662722940418103129738182771239780231735234261359017239966766700484224710495567517650422058636624171490213662803215045832399060188241427484373558411646680488312781243511550762198295869876237670641660944790693599470962313121648326887040254975216922932977421947872476113590188671033936095286027472831755997026451351416272048578029218016539655463764956781572572799293480763810923013647183789608771461970274475580772742339032239146162887072695933221638346548004371539428345088442992586989166989859709297331288246214402771147112895655483157700078792674856545109551026806782)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4629964325499452928,4629973125888491011,4629973128035974660,3909335605339504134,3909335602118278664,3909388385118862859,3765255604858535438,3765464512067812880,3765460114021301778,3765460118317055508,3765460114019466774,4197792511221317143,4197726519855431193,4197862859297275419,4630212847609855516,4197862857149398558,4197862859296882208,4197726517707554338,4197726514485411364,4197832090420264485,4197832096861142566,4630212836872175143,4197862857148481065,4197862859295964715,4197726519854120493,4630212839019920942,4269924875272470063,4305953663701499440,4450068853925101105,543207871757874,543220755545651,4630243625345498676,543220756659765,393666774580790,3981536154948091447,310712679785004512639499836,310712679712929322119511617,310712679785004508343483974,310712679784986916157439563,3909531332636327500,4630177654647832141,3332995813542215246,3441165780369030735,3333035391397412433,3333066177723907667,3333035376365026901,3333035391398723159,3333035376365944409,4630116081994841690,3909531336394423899,4630107283754335836,4630120480041352797,265991427100934532141825630,265991426992848141084933727,285334240503047353600982624,285334240394947768404557409,2476107382894164710101504376421,2900529273776127590,3333052994590621287,2900379739120746090,2900384137167257197,3441156977833557614,4017564951967121007,3441104198589955696,2468265085220175473,2468130931916422772,3333066177722990198,3693384928871071352,393660597943929,402469310054010,3333057393710481019,402469307432572,402469307629181,309520136673969680592420478,287759176700890805498822271,309519841453954130643533440,508035310173825,3765460118314434179,302267467199971058545213060,37783183744840985624197,3188911412866334342,2972668238117617287,3080825021809442440,3044796200899722889,2972668251002781323,3044796222643256972,2972595670350184078,2337513710559445538330243382928,4215751927169203857,288967807336567059718389394,252695900208876776013217429,252695900208876782455668376,3044734633616621210,3188920201175383708,3044734620731457182,3188920188288908960,3188920188289826466,3765464505623527076,3765464516363566758,3765464512065978024,3765323785583476393,4305900887143366314,3765464516360945324,4269872090124402349,4017688111767109294,4305962468384456367,3765398553447906992,4017666091199184562,4017666091201019572,4017688109082427061,4017666099254083255,4017666088514830009,4017666099252248251,4017630924275400380,4017630922664787645,3585298547746291390,3188858635233541823,144901349133823219849134191889670356675,3188933395314917061,3441156982128524998,3188933382428442312,3188933382429359818,3441152570391805644,3441152570390691534,3441152553747693264,3441152552137080530,3729418120178450132,4161781306925268693,4161763684406017751,35274102256442300448472,3441134978205761242,3441134978204647132,3441134961561648862,4305931677227499231,3441126189897170656,3441134978205564642,3441134961562566372,3441134959951036134,4305949273708510951,4305958076243984104,4305826106662469353,3729365358919302890,4305896488559984363,4305896475406647021,2139414284150363155545570819823,12982267467400806311717228552011505,2079920626715704056644019044083,2436561007091750084027724611319,278081128469113808173678330,297427630913880183925653244,14442541505098924770530442886299391,288960574339203587943448323,261158970269240612908384006,1862017788374426322114429468425,2535586537648440792181857599244,227302258882196275537264399,279293744088092273029693201,34388009956585591947027,19797097653767791632988659221413653,20284826289905448847676945359847191,222468621639056402794037018,227299897410698060177751838,253896560878381844193492769,253896560878381844193558308,295012731402221048802197287,261153657138559822728281899,309521022027578026697703213,178940503226575527728791345,215210638998255837792583477,222468621639056406016048952,2139341748600753815682359770940,261155132806010540784631616,2139339328978659500904604516164,261148049256180663871881032,1584749446704686358186202906444,143569605772624238988365413941470871376,280502668286327467560157012,89161457982718273548535276255307956977545301999447,166828499292906827820227497280958906200,2139339328387931393361793924957,24352170440183073259359,170160981231656687144048347234068348770,1676988604602991792820275881153107396804453,155969288980203687767850856,261158970233207414619783019,295012731600467404611927917,2139414284445511014554293714801,2416724939404651450613618491251,227305210361248067991781238,261149820359863701973778298,14929438187508089520926071361912701,2535596211121753634608466640768,733358141779458171601326885926979358917031733554724739,1334005251587331226591496117914216844148612,2535562341126368820440664424331,17525249891035613190644769338834830,86603829616416445103703673678057666146123270373264,267204928253599367701544851,32470161141624292917141,28041321078955369512857,20771623968550035493797628031811483,2535598631334360073257549315997,2535603468218824695829374123934,20771663611648611601989458031820704,562780439680019168405939656049298746367095652793597863,193440528647535644902178732,170161468177813165923924059079623655344,2535598632218290407786259169203,2367204931050850553443844571060,35273904049691459272629,86603829975777224531653655314947952606622786666426,2139382852079269301783479730110,230923870856338766511947714,2476109802223452991498623008709,309517774391616823043768264,2079954477524385385892320919499,51428148128861814917894289134835321236753977615119108199464909,34536322565486465269711,34536232504485276041169,11419342826653051267887532238575831983011676122,3909335605876375517,2347304792507642404501835005923,34977260795473318559717,1290433157317732867077861960576318361452519,2178967919116730649118830903275,4522067079435599852,34684058707055683256304,2535552680641041085551484878836,2535552680641041085551486451704,309520136169463166354866169,2139382852079341359376980787196,265991427100947724402311165,2535567196015576360236375621631]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2631607534278194832792344053541831284141458223835314090282263055704246268811730447993607336666355699336271866217439755706012263796602388716132190261175223786081181972737648144855974778483851146029870053552316275741614330513400276175923864836128476976211633303987446527831619173306687942458338089195418203905472265779956875313801509218689227917730784092516814975040121254600730447474525869123227186963715209967115056397971375879616785124131467228754391481104598974411138694312538767555375760084228193291040098426342574435771149819234357794629261946375260292215469067916154193442661902622772479687100318324758670496012153470516932458497950055717998729178511702891843024989671651081510651290783841254198324795381551144343742581253888728164849769043872842331123978649138830859664511247453780852995356979471527783937736970406635279605887564541713520943003108136547829916870128239819657866256191594650991371545959320780707236764495932835281833305305694901622127877560497991936319229776566176632965091925624399656251610517843975067196804646329669907518541622552154100346761911640921494560620497850860240169060747471045276060329135820651904362320112799001589513201112888528516413704076462104672724175695464014860270838881649006125187150497785343823328518518824721877936818135950253878344038096480059664628741100712498734198726329798716354285920528990438127185291774534596501553629379671969119352164953472138412754890450456106936502269954597998492172494498164599456747197222208434720659934289116552855957020726018562341877858279794749604137007228395235969664638731507622028166462003040626940431015689118061106985813678992773369305067675866947778399963801671057626146754146288492260717863299690122648897025747986105792602901006152475370012987416291578255431644718936355342224252284310068764846004810149399594644965712286543507588296839111120012677480554748515801329995808414819448136228504200048080839033517156034266628983254780996924840203386986767478412341213896069544570468401289791912740364445225732822160256602849014123794002033500900345747348944126951985571331394204572738367276832271607397800380516425620930581025134052485317414790627106241519222372804496026308509273198125968627708690330943948144593676424703066661041184807530870518360033886838744338328742268155131690071404704149184277885552451597501040751119496133238243936488335531404618193869863143526259583189195628744218396376902289430844810318370135164109530922085201253799466794271480196360004790800130739617721447757964713537852303508044004088939163384618701982136049783908432665522667086671125699840793763490100910733318193689623930736013683186799745948687396596252139112533942635509509506693835622664767636128622450666058314743869138260312314241715878194893254586877276859704576398621778922868324220881207256762659892741456793805229798297249813368493995688063106079460561629719499610900224773850902633748451571750836120665636611604192566898427820883462503751073835486222118065625086945222997166808404543964592939158617277484516660398402735846037450861760647667430672711014037810441766032324280741552732163141056847383769236651588754459918642171032792331946701149998804118172210339265323281386038233582930823095232627738088106292690253038679460254272204752994359323773074855857457236644583635224342583351847312770990914557358352193623783983649110596619217887077432036434468276893065287845394004994386324209745806872306984881172073978966329030811008218328386413927992279998969175169522009210794690379016442788279951508531302281802229420115763181165167440324171796405808911164548753463441340188489119837800992555169428831886478993212530810225142478020329492902564983821066813655447839791152464077639866593841149)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2535567196014765604528758210561,32141826166631955991047962882032146194597413660702651394965509,4449939106989621254,298632867258570470497599497,20771623995146403237001125813043212,628647025971180832547509070341111938846191876064329974965519138829,309521021757291681923481614,2535603467923100116571523137553,295005055701117575633977369,2198842661361722366229431205917,20771604179638571621174652308570144,163513948826649093879038051512514002979,2436527155841175675877981110310,309517479477901026290974763,2535523666421370264075031691311,15165454163532203924567893288196569384828420146,309517479982480116350468147,4269801719767416884,35273453658931121897526,6277748302984567391541311080869757752016917566033131356217,78925370670788718931056050912871043128251505590332,2416657242362676021826424553533,24351954225629182443582,281707020430324315832631361,2069015164136825738992925721650736446193730,15253837913429559394656975781249092,13738544065495780246155582180547462574132314182,261155133094205713235591241,5296681761887254163642059793421728234165963325976334188620,33945288105411483811918,9411426315623391379623161394469189977523765327,332092513108048,2337443590205144230533671567441,83085188219319142924822189584050438235,287123064924724094276169424281807765598,13738544073474069125600190647202798552849465453,233958488471912458624851263858265604210,29856974723800044570442618959872115,5787400643513241617985233081961445641275089938498991210701,10393350637225582611476717879383899539570999508,281706577618392367849554133,10385831768338971542009828029907160,2535598631332954807236491755805,35274372424055123100016,85142328420151972753217301883756465773481353429430,25732689792307539728260007371032644088576002533082954845551291697962566123,295006826642594054892437996,96247576857236551110676147442000976859948396883629108525567914108404980705178417600039914914852258290,957903259673054028657677597293435048918614690998305269,285332469507463889959436790,170160332115287353573304142090535879160,2416744296533735573023362302458,1393962748367865553200190918910590076207615]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3516021230620455747331294569170417386600678141053660184307413776248834892890458215995381163531262789285968724171457544749671163701822799343859068681039378145073521426976469065136622918894033043335885821965098830219399455245467335243737387617542728701936374443525967677289857007460729274743383840636401281199227497212468978321125053627136212193903519169850026205915010692372246029113055646228034024804614248673630827926649835762829073458156822257442243698343155013149627556757103180203503440752618281971734879577699349223477967178414741502029791407710814608841621904522401324498220327007265266254622197500964027954719962565337037660929797267575002970000685074691626002006602122686196659153523370615024463520690337506878595505083279050924493000264173521208877420018632990519534188024938868079644146717564274532585003649152780095763250908695859415686247769356891712602461912131995221367190093564279518467352344504572223722216086219749917104662753846281920115571178944930661810703397009964538286103553008576761657486522528118986268754508919950497531486371983448442130692067540735765872917275590132581726047306339477568579824872160389978339551020062102912791325488637210742845291092901163436152758662518449667290866853632297482717193789915171234152777426313306200911455855770451121199688289096065634021776599480123805042677148134678206504536452851611837765949334230919555510007994795414050044150916532330449599671322275261277143296361609508339018169775477462283401348261004732663389824003480094185501169614769319281445664913859977459075008019091189656715207041348274088064193420177604641592167985914185782831258271398288562136741131759959516695632331811114418966283939092573097165397767173935773451393342626433746517176231053548484345103819807808781779971625553044154932911904829479943002900421326900763950875327891355893877292518132099376980021880360401632447301272631476098130259416357067893362590796578409093670867552416189572078323027448954544247032472290420879468182434486680332439252162283459315566994478993754101770802797595512276055653850556389936110508659568490868645549610111611760759868605541380387964569371158002427226107905465571277184271626570398705873306359500591684044738405556324929162688818788064118641647560683801205164641800095741860857094659711128560269165604286723942780869801013780594268137536051152134287164233067757816564970942904148188748847085869994137038507364543726665540181185537700214426834650876740425038337155118268566649996227152807263378483985042471752095716847422841680092942680639247113094796422092273453515277046664887144635518375565795708273214044197416115835766164223036265010789497233340786874015733594287358359925421480533336282936422329900633762786622023307623624522342866399708818971106306597187167382166437599004186600012958968877736592034220632266465437475665080384412596593795264423394047254966341376681017676525378941129255759575433373036361835957004915086488742008905285683053137738204569596043736566939063513944156213485309)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [383446958546452815885056229120112610065520834853683089271112745649,2297877871589615669211180843698,28558900509164714133691718383452886,199944919295826933116352974556600248421867239547852732860494497626743541744432,2535588955499953958034035721010,1916587937562055419905010845448511697208116,124961711658218516564607702924557566777,696981374021534855929304634939154931467076,1198452906013359217077702771533,2254113484646101083546334440602290145608530,28558900489821163078019504096723795,28558900489821163078004110933934932,2535528504486714880682568467285,227302996751809671010337623,26717699180344512083478244547659750866835325571821489291936669,86603829964920094075601389447665867600396072928169,397755486299115418749256618,199038416323719901323058653691517857018539297086331498868305184112199087211445,1637930680615123550530328885593694491307196780349140581747637442895923146383311871]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 32950281978932872681885264255378978338207352147675629345264168630812303722168840501233732637936050499705433506121263518318288564945128452060908774275142157946696151308334592561879477397926160984988811717087351664355454548331950304174234546769274872405491598964734203841047998784396257547111095373223618967448483648975620425460297908773087056382100518875038301566927633177525732547393236161796018242315645053129525202136268045139094523204581701749426189816739808981654812343846625397107219911638680478820610315924089326483274889284093745925147618186340149486897117731442363959671874707135564614949448941263527578671837961927370454656744998166783836784366598705373769634258469860927754245172085997380363412392135333683976863635019487163544547436011054773429677617699705108798222534778865777786323010803071925201783885862967277791068188069997147129651040903422366558291675674978815038831308299437341074824844298761884725285679775345601699027175502661166627826025139285154348601951609919029660530397559140342773578006895467911736415237462807392142064876618564049332202838159406645791286023630153854862627757189696675602176037120197999322663453140405915822046803573455929087365523334546822992212769487984682574033704581460349866593566454666712674230709939890501678143103607877619436915185100536204335993625836530479092069310109206699207659213477365325593660162345890912210372490893745546488112626918956578875370655294067177366639538891448492576116075489295345214412399649891857834552208906895657860734813919707915177672728405705820012139286221934070978382159347359306496055736160660498343299242766506162371308557260962717215890307114041700900252093382338298436229587069798320035588555044431193265427985331743837021380602132375263848903563214605017091605221740801986859221359869607612351735541806888113749732907680158058527189784581809202676621127417972389074321278200576136567215189907924940970025908782270809119073399221146429710686987164955265142300636763987992501054176485245588837240006261943566403188742496951167474710683457541693110779127379240911231880518623125941106495648859914365899164031268459367899030753815056352035774935599901018574225905840758836451430960748820108796173001494074904819923515783039139686828596524669308477867962976482211662933806376045370029301649564824598936054251964539968433396586692828969228706087645284321832918483083963038307563462243623191432839965972724984612620833642991955424333913519103632474621067996007739358316997870161918445819909704393079289707381208699421872810273370150131154202137147198402263441371974980283469620733865819199434574709174594964803686642557765782214259536091894111396576520024105307739907238120749899276823754187011466155500891046521198255679281902842104394473653935255207052722239885011656082689957621938414699658276849385727218504218829026286130428757212237)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309517479045548845933937687,2535530924107241687664913040428,93909866286049974149907647263672397996089828328534,1393950118429958826380440399029102621770848,398124011107294601191851543733306727417746239485265056,1257898213499792208667982185718,1393962748367885433997987246779476648936816,3733781919438559667073521173880,51424371610826487792943363702711357295971379327715544194500091,23965397794604740945577477430701494185952870317353086280031409875236046335]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 30899793436050051952893703207426778903763145579858687459644586682013008445200162654742749509046938262366379581158462875776124400686285079307769392890221242257203856769012056973665351201275117184748644030417422894845068205721154422646836225668348550757574308516360314225325846499306611464405147981705940154960330386297027783399037468289842053733533283647133829075855356971513439983135746680564477618178951593377444391524108329958861354044577169622202261110147125390844001981062846502114514832785465620802241276474337202374127131425868603515951991165250907783368475746854957235460203359258854491656356171562699999923661991492546974410676637192517760025951867877751053211349737178658877418954895095026758572666737022375974807739253383483030604097348942786264559511905892353509112290892832625100437651408813287173980483169812855838118038059689397239328292874867801437960093105155502758197143509332305607563625978884611811711143345743283798208445036082760456206030207700553083992274346194822491572477824461722441557364669520634333900843317530752824200716949706875971958645348923539871325887053737596199225117758585746245345410799543212126347516915094011455174894105755054636650843902916501195072575401406701285929950575077673420438107679555649737540891054018886782794171410651358466079467673135857842363604699086630127589306600838475702289979012843853033023405506398005475333625560717526884287974507506809023070744925921476345589893353764342522790349535918995746766594340421998228328598976835709625533751488001368737166668525142898229260047098479625132708303605933306794473753119990581490488194368374615181350562736809873835019623927362779349061310557011192052507571788116168449694695539223329632849019532771964703093938265428533586617863417455426770926917041187354779260198770607333699699709489792449663393685102884905175384623174555598391883679578643669784122408150330169812081275545419163929798615389536236339592216032935406811201900130908632934132172765859354249948818116196013541526638091867919699742082324023445454519523012677354556279500255700214352491110983648551658310186120825221045036759521487993281205854668443223227861213122433326034067264376393353509117586177406282013704103209343668738363390086915727462556318679997734893707799693834883540158064005702915663483909557906959586690969435744097454987682297183905698038952288004899077201019078480866423875405571733452029451238050755929924216380369771419192544519883538254594551904410833807842303156100786604328592503372243583277590119070144750237787475345917453117204896600812812912277935651725551182540694717669053744044016797125466046182922957151032279850378679430033839269904708744578620960271770810095126708229666117451875287129316208483840722206053381891238755659944605280541041153516936707100916496478756983247645951375326902284057)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [10304702164991035805320445764060748,1862040760769246302469631133262,1862031088180872759231898338895,309391820716242363506225632057819229534797572584747587755976050258,19148912316904749350100104012777043,295012730825764712262682199,253228318989209752806616308317693298274,1862077027363117149589393524330,227304325025605711818475116,10710310713965050365728785441900146,68697178672112576322855961288889438056367640954490,2079954476638653338823041107580,215211524946524076824807041,696982703574217560394462159528968575796870,2535528504486444589916928034439,2535528504485831964019036931720,2179001770810855669714056529638,2179001769039679858728206485223,281388028970314138326760451140354845143374499451913967,267203747914057069894878961,85080734153315734698410127704976279294,1328609252161371889694249463030917960189793,178940502614072778361292643,227304325025605710206945125,186182250858887068709832553,2786536641301138179437971793920804281874070389183182948756501260307343205489330120,215211524946524076824610769,62868275123024976572205013,3763492480381300654491941324759,3138925046461621723228924904265483106993513490388797769692,31137882291636898315231283000195938171284869215769414170986481,295000774993570393043650549,20771663611646398244932978344478710,2149291208982562845188321855480,766336931712368722747204716308551730102024363327244287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 656217814590410775319972983701046503520129050307471067580591971158392962376074921480698869391706923104600373708507328003645573484047650471122484954571086275171758186014514826390838311504251230259791695415756217032093391012076239268178699652266895995989098589201193313641810525660659301252606848911592764921195966374397253822752966725328795371344568157557745422329137353555357534271330984334127255101404999591056192472377724938464081270047946248557377111520258722949333840272276691355699905283495146953623251920346651007071743214930947564094946916291066257239865776254748037625772842170518952850469234512059770391328062082185586135394364631777409061695402438933671420869083847832123277162543437966046168602314637361675314748408288211405185419523918253332427740109116569157284430108424396775992896513803981525852044270575863579718936757246407405431617311747204199161684047659178574140141966203435382986140853061034677544805401623229649135759697125487286367387087657035259627092797083236816031693360131800757798211220544624898207819293779208368104498321031133733542952211003732534759834538007281525102179210225737902749702167612327302028363609141746385388477174787945978986024600856285240623744990925211576361762045660568761028047455629676555335581829491060430462027972973547656476591967771967915662476485341894261195991979225197848517073059608174450099923605325780953836092726684280379495171468087016180991664094600032598858580415129817372220671540355713545284634387298507703762411886176315000437289473805429541126979964479663792261744476806783165613596679112816108215936591082623141437957685808733164918323465112966412847043141731814134874764514396519431202512650719222035502804877593935027415194792457921168191139415375108246179496434754113954857467759672912525460876654475853563737323764859999203633248046162415310775779301210083626973780561651867481916762373480478639220376680176436510738514336062087940322193527584326127307967327383466112970050067366640907702706605949060502291364135501036827712665520219582287939952450047085992081545907033776821078292751948807351331707123340532735164672456510836501149991970907166909200523867265569237912699273047808648122786625137938400252051561630459437543021251987461551573493989303062868357485465661279578618171344787430557544290480115857224826369518209390451903395708819784675080650603325365524147040646042335916035189670069389134388843148761936653908235426726554042562118728376126998465604087584469860616769600154387388507195736884729126762415151702332648464474516548579136125659515600629014073070681463806663106073266660359046014464105835116565114658003348456296888787040530994001156845143421058185748519433352520866855137614778917754441892927989798217140377327788520994668542376503375698506177786282702880228698295020671673080086141484503730672338012459554613160937803160654430446987595781709663810928527517448999949407819652653956434031365502191247950211174316446336)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [128623563351684304423847698988058668094094846773287,2416686253778423729694073833513,696978714916476474264982386881187235285034,3179184777706098137872320186418,5709606065818255174866026295415509058041989172,4209121874843481996410426247287,5002556376946000352811540720803510617968274504895884707967,6130718568842627382186591825248397695566911414311221872773,3525789856442185996880531572944,80427462394490207673849234980856187093,114633656534,2436519902286258062873483036888,297427631382437072156182746,143568631692001724794939685649423026413,34349124630163970049344474530489303849425778657604,85080409446566175342656931329540639067,143571390723706983691033610798794295648,2979278173592496577010485158889148824692586320880988980853297194879423,2476107376105762890976389384640,1862021415593724234675228920257,166173459780890634394043350048433981895,303463109778391991545776603,15253649722360938671041627298875871,27609964678500487368714301213333183016057957961122644972766497939615009258,199939949337492047742173537824206506311208533771169251240705989861445780785663]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1370821373302877036827237453200271543002317164229404051894467223335249931729011853069971127943998891088595015534319071443828595822478774224597012409176344193764460499523297120263153771619099808752425643631395765875676057236060681797671968230680037606492184433900222190487197889066256263886078081441581371904783860796844692266353198083806840118815063589626459574259465902277973002511686262089846915405393276136424214231116703891593618642066903098665690468731740674982789711303180556785452817260038698183478559649568459247394951755265142119412667555474750018563312236030396227179018162604516515359349672650693951159867951997733376952236915452390908046284340250911880670779516336069064027230940308955001746164406061520810212687840871811925708888474576240464860623320791164797552127194884655672220058328104468866105230887432668784279312515655522900908483174012012439548113123123276140494188350973175663000285958070637390783447982137892456388540792339568491139354757306891029650578925488180353278577080495714404844555985971132297525502896021960370156973591178978374859238342914760424880644097690027624275718081362087788623173790179809717948825933088994478498571945911589770658076299642479905042920909133181611362806924710034962182525087142615599825403442980317179983382491567590784021240959297191686600702435562241772566789765162845985141326382612237694985137932929368965846268226993739804581485835251308669949458925867934840170346437758011347251480452945625858292908505422436900466811071307263953255283231739376680275797166956204490573889025866734875185319977971862894083714608994982718069123811427005301172347518825062356724202421073429670132246465302545331901089271082870951279522578690097087927544428266072932589178919191912205652708731309039446462914518053533224177542529557089955376977373687302408530227816720090314540023989092765616012834673067382869209318940688609092461363616570618904905352239962120514148303573823208166871347115568168777140797923882021943290111056628260276028506544479442672375416395580182998913522864495698440107101588613482833038485064520454330775740402049661125409490356464560558430116398266088619931098541480195123372541744362923079533351584394359873854556071647670206549137823382980137772581089179268728861988308936247079398508357301321367220594134694850992088517550974952206112728534507341928174338239235902936541439756102849249923643586063971731231687928817886349609647473380705719020099165944448431143607544235005730084491522944394340718678406622843920740659563207588458069681088471487277606326728488446806989422809002695711645427746575089857523228603981902160002019902432867686777551163491816764536315637255696062073775576193401917922244890540730211400728298120656622472627587833623593342336745778117971839828009011181817679689110127197756569197760609045222119608741653005864894003389039659523317664430131515602036653529)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [309521907561303985727097345,288967364398536516628859394,278081128271184132114958851,85080409585234804917150802399112743500,106350248047708567896282029534594484816,20365975771641299059039754670262931,170160980676984584779034500592588049047,250273620558495683493514015,2535528504485741876639500749602,20771524928510009045533165497109283,309521906696472113339321124,26122913731888301886246,302263924560206647998696232,371185612928087621853062448281319719209120601972296495,2416724941175538743136236751670,19482031767178800024380,227297536119247087384546110,282921259344760264836664135,253228318989209753544558128860113292121,843988009397500809115655253593214241557343,137390788555235932468236178149551065898082968030055,1624356273226525499034433768296,1624356273226471383263620123497,297431911243254758980143978,3923586718493275772034229744485126671588119444918928296816,12008493896336434057122874422872946,2771033325914497370050217536472068182552321315202444446605,15416493375809273989673173392968590,1862006906713001397262152911759,3261431898991581804724888585160167121310317834301197143031,2179001770810855669714056530936,24407109580549008601577402291662990921900900864664840836270066336829099007]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 16369407603954184833543787857444006836923524924258263213137327752519446795950419579863269543372801020242598513324700374219982665147824816258834888328965274647923899444654606097843766405511272361964517244398902242295512494316402583861233161883684650826387011594079188788224911606675988794391104586587511819170995423618366363221741611954404294250560329423351407315462153379394651411126283233774381107600423051282451533520331209976354033331542481522853872011063913841153631714007783575481705922867300605972796389369360948568076027699957269524439434876462132143967372696694427898812835161481151622190916302716674044408849074276343061948330809722427914743325084092756964339841977867782306546674923925833818327684986547872838594017881772350934479611621889231538826293440128066002726093015084456138298008791344755442835217540168493778743156513894255728953666317920285430951715787529697059117041796918618910832299713017533537036612467723694390819371685945572291339966782887699550679666326287246528805745462600660599475914785334784513488535533769233384860377892671142656879479153019425003016209220685257905781176224351490031378360840613917629199852013415118726865440012215431048816467669062316898455403312316267902310347293893267026822683194792083795824771145087321234571641227117431410587716721230791851079740161785641750429535923273357960517444904972187882449740346846889255053097511174118772272990137034328331137756467448829130982564487341034218769309588019360851533304946528108835920015340820626063942014925425295944754953110764370916250449094976443495190057736939369767071455593032584998342617550027872929001947935283381402288339911126773685446003787475487699190388789077919901213583616250604504680582647547523200252305591059289474925491809134170499086512868607839043879123636990593522704523680251869962766247486491728671932052159306245397168893172026212269542535976862188584138956306092620936222622208169821429862356084794364325267071012771205368672248707450337350981903326319441849714528449724122925630053832426918526140760494362087786672668705453246673748755526160577221405356511943376623140376966063195090736028953585080984157055924792437179173060428369967307229899370414094364263352917004881763208236956033309993465539684155377969314815420546388518794997559649573125896520100665280982213576849990656596008061947716703819135155244348170957520223762274899459383957420783895476338439140294785427578124008104092962372394344422088263205450584696646423546546337916588598471432138487378022178275145661130268720333490350407695062645858285375427545053993339713148882887241174337076985510363495045070846174430266169822825852958860647327140831373196250509106975550934072354279713876312838632030365070604462325206592583385346587804815561581375315244809842451274618601138121718114928074571256132249338375797674028076863663945153199933929759432935698425708860167450538228219288349661503646739383092661580556202444)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2305130733324813421168833931754432143795812491526987205721,4152078635727703481775919540800159070577968420753030422207105108954234,2967192755145331133020416390510997600244302028543120002291,25312216875894822383378277887558111986231160487399178413165812,309516889110017677432474879,261155132914114527249059072,297427630913871382464187650,25713313838877169132867803445784923444694514647547133162573115,3163444984615593443094841534134565021845688911745276595519,2354194538798975589677077579650873926796806379669679132108,27155877354625513442768,233955243335930953367348563525986176474,3236911970337727572091485467289452016561200114047433985525,83965946009661510035892941424978299744556473016102668112514559]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1191125286912518987523458333291201982604209707303998348868654465301088674476990855025422565237929850121302314989556240561547138677698960290112871372420629452455173143522128206988114894765070287329967857427057690386385296817231547663615648456565906139418356602325915927287934058235128430813387686569660152619196986292427994385354403921434660150561750175327973527848436671228979231560053429916444510963612722586692770879418692755684019629863258267419525970344556943600290966286573849179157844766676790941961556210379976716689522026715659410946097025463487977020203838063607424257720492860245039352421958902605527593117336482139481043394655216281925393243970949384056882812953673160695915181257073468812436946290147745012951894890093777528572555786457645419919495607690307819530767252792472832928388957199366081731274310667331667251802966443815292317817110495010725050238182835245439291908146690970082667259833875504087593075029820253388088686148014811878593452564169892254935622931513200608335101704467334446545613793566181993861160729213545123569899953879550257812903089852571292919663859495647612799373455237947351584146643432017713072530319336318143197252069821973739063906112769470541275150918607346285240221680201214907965282538164838082883065777616727136437468794406251241839988061907429954435391927570792304195090500164556955348595461027226129588474669611235136232459530608189694067758629574012256021718267275124016955960181489208968496742419961883476952645104146822861234130022295864336460363951146612233093445233613326067031782311468953711989943327680895344509194621152331465612280014256686321169566541631265302668828988325762797303962618356595093786045970253449331751942923034359152364384926470061032578242628245268327334613206897524427667226038579758490520009614114131861877379628877982463542770884427337538673773447780379611877277121889142720021026829355020631060860917569637455201017123543721953650120679573949483594726141647555179093568343655197319382308336979051135307169247665228701630796144584766091343089085794747543796770267158380064670472938671047539726739366032005804775211288165096165180886774821836401462396289820087590191711655296900737393862633640611150346318847217592182798322621574821817254387476713736425620762918946942258872636921931866493662863957545069611485877651827416676759128404087195337941701747743660542268845028170934238152851430322867971385790975978989893636574770612129548251985321076101450737311334975454343462399201150875683902838049258910149720646699413522016514411731294289817332066726632808247509556945673451402397444077417861142522074303075569359050179556452208753566544372548594860206757912590513476128442543228011457033215607627263111641568502265620388996261647927933917188990690002185726703807731373837515310328415826993058876221026653472283723676175996716906316)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [281388028970303238656545947999020758423087995666189844,33913100087572523981766689873874464,85080733846266708632088552369308716585,1862084287410189730055487114800,1725642294253735032949396300599753358421725137996836253360519785893680,17850540996659252407963183596752690,766326699907311701188855170372429553483757161670037312,146231631844632595875175642670782009154,282921554708838226303340391,19229903306032594525466783772102538,2179001771548941640656573321130,45310833001288916152050739774459651247790893879287,1393954106276344124163386473274206493560827,19392330962053210693746513795272701,17525824344789246187447099885113343]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 454808916132517135893527611684554588150388003588774583060544265784985328078570089247733648131816263883740338676241084203133157223791685067295444180389236914164532263659216818707045004417023133738974717759546064623167656117204848112576223154201195433799995657092558602402643711965325359752372855787876553419822159110655317309871386824101451650830293815993606425080989377849830389531066818734452357979167401594549743945756589108882627323139590316020159829232881333825699530734183458109688788625666213327870820439997251869703961425664278997701482580796095771259305584060137072955954776854945591430795640286214000275341741976275197955080823575801847093288554165264384454285674243129248121500897778819401271664949618019271254759214254213961087508085047925214034545522276844268147177620039429031868784596416158063950275879992792988244890658816823271499097234730017895472443899600140158537687114001747830073258693604392969033440586267736792716718063358321520812352065160957524053763275366863434667833439154075513497703154668282113255953703205887084846932087819536790352574988221974017635287471667933173808416647968022321721352294351277247722902387329382469584444312074286070739757535490218488762410222188635800757221189484533545308572066261400597493621695396232421366057540149740153662127782360022507290123825951369295216402920733670964205813042724437221335730827435308393189519259461194759882821590054759267225550133446799464659073717424414962631961083598026446030812914451067473549735120377510525501161393915920658945242901228862617973053711908817670931801146829734394802278844874108760895795923912781200860521501516778952688888860614138602603083117344860608983015746269992097232717702629471275393619891442848407776562547158105633979210016732042909460256996686438424086345233876571341108945045506502112068684325874944646052059351477337212981729446242495112185004776677832150418003945132031129879974265937434561541263587819429036061405895118407110972309700782359209398808133488757502210379162559196660200098452609783180557883649830216948291473890132078457699251304702142962975758422491727548243868041477151098492748366593092811382213727692997089168313318744514500509550975072567320234731078565494587108699909001148003454608514709317432302279624913573502171282331013799422507378673276792795909145414594899835109301226581005807602467209006865595408078551472439914985551378184622669044447868697283333297035621215040826260423791667459683339983647007782018227808531671464111674666698633535235531933730948236722648102836703827007983563281457490811231984319881157085334265825069629659713699018823694492665679190935076945306118168478550666620769396476957963254852558398100106424762194821707789139460803457344242852426920595396724462554763962423484425756006196395245722314478126588967747863669536692303340117372)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1023675710514405512932405553099498145337348,1007320886982410251457752455051406848184330,27747218061667197407345,20770772142470139824442782507389131,20771009875323865203289465878892749,288959394504172196780888270,2367161405736433252528250474703,766334008129285576809480287614196562318130034286055641,19285512621986458039346579542792810294135834826621304455713091,30506011840789780536712614140760389,1125484878598530002393701526003539062490792356303753649,20771505126306263556753721259872707,1712155738701063172695520388660544801868791731437003415978073070391800,309521317247553995839918586,1393963412008169172878099115097922611335678,308311210475892141404475903]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 644172517470204524617011992116786283243680877539417108885483137503002586101404622779084068107714571798597548916534137459493294653142645509131539321622824501537088729958622538017499669647259922129230053661395052286108954191336911793074155712354234183631423088528104836534858645073650251006242701392811770537644238108961487780436623253175729752834297229005623851060919389316453292719423513410196554516371375179739764530720473517329913764121468505342039194919137985576519656671245236855691209297194020027204372607125619785408721253836636555486210433393119105162137403803062427906938540678353416861588484912505470816327159149841957137868628837902740316628934490375785571193124933963884452566398242650401926191227342096249999045597253079026251442744712882874271466152514795933398942011216846321423764451806614021091283072448024506332736099984545690923899760527188910840368262475395216362824122020603288490062621757985321157714942291935410273357666334819207963670081603567081065704871882260033009262040701697520418949792903058622259151557361025886572303015410557262758482702346743313461250986717261071251278883094378397464131151636366709922670847969015144587115434507959246645156891045820427241344444602928328012346908428972857161413403109486806199382937583929594439515723454617183780099768142203053274453322809787543164044613872486128861627441838555516522469411153021108047908544657040333853360507674073953064666917625746719408857766222891028128884228525817269963919536289353202622404627612446612493847271696030940994834954119158389757566356640473722325868900786106226600390046480464247804995538598893401142924359235674350233263902152609071888891717147279511346920703021035781113228955850488364875536573820365683169826807752496604390133347991294320775912871418421328042050189417256100431823912144686340157267791268814356313413860203152151911347091207956226148111296394662504731075550092435651772761933534539922867369345846017501814184946644926992751338793575573306572685094358268957152798453733693644407714543926298237692722806495221901219347641938137443397766633337209701379301002031394085307823955865958053395697603017734643437398897926056570031858255845021516652569299262614921367907624734527013878346397824290922548396596025215205825698848785743903779782723157845607218510821432520328248568176819362707057720109538550897136161541786286990571256912609309746971745775537747386674196770755734218016063160851717028611764979174638570870777119202359775001385409565891352916817377027206049622907651551377538934312941063872635217344753439698937327561301091776864782558457062041782039730362842417986295777706698843917890609130245316515506237814753322099782117650143522580874105982765843026148294456253388238278555130936852510409636973716579120606484586513742065243106878308308977638638538814863733067224650758519575535612613)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2476148492572930182307738702353,29856974733472189069180194777518616,204716121522546432317279392719275905592,236611995357477056886263443175060722363,236621487644028318372981568469512671934,162184964378315542895138662998074643136,84775346932452681655967062449780256655446239531737,19285561679803064179363708814681730149565935400264528637874979,227305210901653616742781743,83085918415786321121067889502779396919,309521317193286483294442365,28558900489821163023976308568281982,2297839172975367025300565152694,1007320886820101421965167302425823148823481,2297839172975367025300565152700,205712176040963335304377137414760518340799115748579095825719907304,6277832133988982715198365256597331125532059459810128352234,1897358339497244190096712064565171553005675236194489870144256536585917708833969151]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 40840965537193143850324242900332122624154531944472308506676998748027228715579271921499443891301824782850345802259346625662529750051293314954179925946596672275710273075373952048181663957467974570361782110795041838987448376482445269456605328170773808441526929680563963809963620233737605541910291376192751634528088079831711308620336677601948478598698586174756701883988570134708261205527008960339741113448360163003840805044632591454778049727723126973102995427727422730516551435197980617664946843442108967149653317955531767639357399909398099574699719525281699493605519573006267095388423472325877648603480871828296585051685645312155949732073063567722506936547395941632212615448188923238485940849865545130545709687264048951788635156309897056065649539763486910579205421519377606994924809614546185381217870271665834274260629703366842828415274156418645776304719531942465951468584053260272794299032775083374959772686683360861985930186644868791078156622050233760872455044892424518208588235259130787701199134405463950483919339617354476004662516004157185943609487541110146129848858192575833126613187496322729944891795944152516971329954437412395120800047649825872669123186270723849082775606938548324209440450331394470035726821473252157903613212001790665446371200510154680464345897101983107558658655427483282039816906569059838053568861115499314817272242114997590533482148118200597765265181458386786998116340596841516007216759122798727985071398598932404557219635708072939132240068566933131139246606177244554864942083164779764595257834178955359271781380351617751434439600345499035764240049181540091700701669156406027711940813980104523862695926200911622956485176468213224242620832550871530227625848086048573869245702640568646378910583643298182425071399557154328092069605747627322912466064606239640096584863103425686959868329284034450464306696847837690356302390773171793695286460032082563383938518793019169090101178106655424843970076878449096285176282516251446400612580732228357322339754136775379603021317406023780774864953312069688651870560860219491181813022798440287313302849677178086655755026839283674286727504995974939673595629627417249569256999734497047486717219242529604769362173618390212733506177773966583317634397068167542931557855960824911771502697669785796654928673311859029100029135790140368878292985113016524381419818411249980964151257741063140084081330847748484353880295389330684590605630895450192327872780824698149493497464575396239987222347419825380959831021828004071666946462512296312723361892758220742530988562581848450768227029487439053149502060750531664615583406593735381513940653835648708889962715777054074519492622924984027594695905778343778942675924132221368141438713956093529887857687005448714889719534335258645930872465461794576892765817701515799704662611239022070012771846330781219332777256889343445458432551998200549773236340827651774758909)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [6277850113384979818692331899274797930913585920587795846147,24106375812580035005989595091705217957132544381612907143779434,28272842459327308934662197197151139691055940855193036751648221048876094576,275159607076763946997125635692680598646,2198774960039219646396269221034,85080896432399607344208680686349735084,20771663541514236550072381660648743,170161467454786049934808116672653579566,20771663597138697861373962836727176,170159196122080137613480484889288037788,18883778110921710470461089684321517535963220530079136387061150,30830530401702795198805484865246624,178940502614059584221763026,1712162320317508888638335299634650583673988414314228819487709737407971,2157004737360675811450245031808331375280903619651827141635237654713849,626974199960664645661118130894745683015354159379040720442387879423]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 47625763966583209625542691630056213053262949173628949134154114512840211979140546266929883459078783328720552333264124350688258642054337002171384015304386272964389585421298877385218148114189017936056732407829414484755966128861974726595897443377122488716892503012377951749383132670461596120976453367619655323695627182717004890178982039862819124189889053922636502347503548915976221708400596030166877206940310649846822422648635318829043823687597959994690619501388944603814488087590834330457723712494627724812199566260507021714683013754182396480537025106935850095221612418274228508634494502370725359871940334105345617055431644364438770117273602847571788825759411497257505497243796262716192961078509211126151243210528672648507998784370784123195005907940883749255211217835553905870328757204372499722981897477509787691123498287449090137291662024460054679412093884705222454716044887849552523918538375730062887155708770930659787976317608770949307857177823031840425892219611515601456159123724251157638348626698349770460855078494140879289233820407954261374264159087097686586479206709596219348667790630192173123248137715057291709718416107453627967066973814956803103040208089567336501883915982574941501264433565976014312528406953937343627582229161712000186907762887757789927506907329314924713734448985731679734950262492480060572574291961800164469192189623031167515505797099725180509545917028290634016714221620910574457481083362067340894481586226799392716141930992805215055142211636890608186224071587979456198562187174945503987925319029114691945800811693620040819616584043067278253621304826474876691816581731986071170921047752103031323763609740310036036444854039904840630984766553905515434597221245945885187926119521918156345486157079291463475040374184855466617572302164891578408258505210416090375327475610477316701194371416632016383799589456910318236676006904838480996677251100093901317634284639483826893901394883993538789867772384501146668221821496850305895667022454627174386258007244016729339712496771107510091009331254213130575873836325696717032211448212266637985718000086841167748787286170903283218409802269870632520852536335511342599909497854479055625315613322971259518275625931950462754479680179844220433432570688626643213701282037065123389266077174739282147905100902456145041969335291615490492982717733641353498921708604499498474940008082296785441262712131877857044368603543413175098180962438783564705784445686530332093851760925382995933698131710711986322607232027979705723425220515443129405018473931566890753771349197745182911864988050073156164158802105496079461994727812985928635319015026361366278940289913538308443263990570709062755198725394442898490060169872829388502563067624537315171682650070471231728982184189803708485836012673915099801737659620991931651170383660493928157019783605403322137378271179866732110870732278391586905809643319045725881128)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1056650345516787314425273733771504416367110359436678700,579254767758266057798389185682928710758785347885564539486448703037,2305148695180872860163706587778919299499474871014614259330,3050424500902124420003460175509,2535598632220308038011507201769,208998565208710543493837750738295693354155210225605765948860684138,10061125052635147214813601842747246,17850105091843567815125831564973949,208997962410781521428045097857133003030390166009735743955005495169,680631866995914133150873128832839021385614,265987294922151439010518928,691536856232048346562072438830242864879507,30830520495764186554722439661016981,162184964378315543928678748691175364509,170160332115212391907878313500628932519,28964152526570973050110250131806120,209003185155587788090879933879311174196637461559212891478262175658,2476148492572930182280358287275,214410315844307261548364459047636082103762611650821570786093329191611180144594,2179035620733156281831045224404,1897352010651476072591101307982443582300786366257055242875693495947290801653471205,2623617184113498452529191680249307868183842465859820812099110593287073471775954938,41525678426529198580785704560311966162912742125116310281667933611810805759]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 9119278731436428007513180696075345171777421920430129825476207741564286770198482292327103175454187805626591850515289913680200891362389672426613505485744385563056795771848759802046816004111933209381466566226348276758486188063888531005507034162897929310421084435398945167231048842896270558309800732868616600454316461263714336732129642540637788300306983518331112311573295882564781196240406222997414701365969896345536331493061443473931664727889231318997577819956252109155044251727389536495305431945947324492991408727851114877594722993122154218078966561178659167486597473042024644343677692495750469127017865729978028459094318147864009118425490761151027005137283388071924724334642996050447597954894895560213646209046032435155542611269047697079819606368201110607229920822238568171809202040026499620734122619473596724213041199598177669851027830594820835714375377054293502291914901030804904995386508203509410987425863889434577132114426194738036945699353699615721357207728120008457428619822188852997913142286211661524639350782455222353074604304691530500348640934805953746260065884067082593053485190084325676114902877641403010501760732200525481137670290011879997063912330206290567929009506391058257315562406644207893034416195413516376801703967643700816101264476663311637346774743618327590296382192003930231140402105827321537732127036968109064645566726578768486133527413877589278622169376805357446384813175230147409382440045465546088993289551531314333116988634534643973362817344098299704228034399429189696623719808399769940841224688517821856761013735305813194337968292395130875466057426134252907631668776715520319612799153466148311933118203395338504752909315108423482017454680120854618033879958255791134721978480199804568998754375851856072930515765433475694693458200049393779477284532460543796389217857855459267100078405330465384098277272860972731748407319038102921263959167955697872171353603328898251597120809613378198364940170084220685575207886241318257334654614062516155589366540210858879190379532260518948769023647402078856690278238376792049229669962698908154379142736711812007732532816329345307959059451390644592384958106668345991509099362668382328229405073154851337736351192930492135165612644676971569557140510119806698716906612481007804920473030144810000516518804403508122249867796966497585713238636081148060105347786818013338728669077143160883598810886657193213230984398723315134111123055499127882347712845849731808006170148524175674181726791664746356919573999661124991910651397145478905240790987039933156557960039686279551223696312374038072123874167036714694859636105406369948614746601601728078410350229738407458273569280091502621674961012638112224855633070725958755600917027260048293831485492719641355410608935970837447691228853822118505581923333554036628275396711194639279229672252285413092468613374798606467719791910861)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3763491271455481086040643917865,3050430553942991833956418377867,29074789135630457395340,29074608980639240214705,1393962748367875472442148667154574142265607,34388009956583444470136,5174360963117194666684139023187884317865040250,20771623995141681014752196869380475,2305130735883065718263142542624792173578841506940459309522,421298585316004947517265671840872573858850749910941167609769515482,27168253050540527126564727411831783139822757656526878253022017190377970154,1307417024586530142936145746412,1197937505223938101509312914254782700902902,3486193907448872413047189723639,380893249014770789598256774359839038961795218396741827015558998695003686066687]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 4302368606777286558381372267673945935915289856085590235451596444424514668115178391875402545792311259236696684397392365230942548702029820225684694662447281566521278639172756685773409838868742285618835439511327041337934241149086490988232526567783607533516846219593905852703927165033201771322742591550484849319669287436228254184407482204605853701733907133048885621100229815550008407704165533757024893617828916657070145440264587224670929763086132348108439351949967244946467835157810334471419610784000517668259439759997518103188994121765472708364143462037301724136532696752387821900214348184691622216735700556622633637858168941017955700388657754703066519958464115704423630488411652375167607424468622000576124107638701696003159455212986694986027925103646155323114564870105635536974438852825700636871488399388276600300034752064694693907636538053011004280484277816210743310348211005090112507698798137887495192742168138767024488519677009781011216161809143452536139281429686960930675154675441188805279247847150003088574044435009833597955116057075666153527771390306972402671805149936462193224090011270356871531966056084683097661347869505543989482610352144510443083079878767584788713841751078406586518105095933527005853240605268475032396600626595994536570915580448776190603216971364023898511505653924127201504846800433252394951192529222595138936344828181838223415956872151258265102890706770736100166522255669744315626081419434526119889113585238103346928542386741222512558088932984685532467412501314384170984285255270359890647014267708367492181422472924561598605100278801540709904819959027229004462709447077409887318567316332788360297240583507590082201365470020076783673227826678250758119395926752085263209092340557439170148833119067880393134144365072681565733091130508530579293911755737721385038329713794236162831004101330654594804668032911010372736609914495828834011163920964067222117240751366602982326200592731102660131988419488215102726312011286533606794107070583739919994163727527184694715701130456783552484535128057283017548786812745538529326559488645050613971902453901611723622222953795211506819424771972836273223113764408248478972206559861044146975330252274284691141306121672427888129858027777513798399350862211193621498966787233568713267264598967910550731580884084128108272683680347360738326510882594517970243442240463605829514993629061684927688541096741410745521590635699122471842830894958461037186771857532729056521295138301468327534886893791033495513399714850378956780627625589699998062703178180522925585267063610259144784934908555197156515368526753935975636776027330384294296842874535094395945095012622562252804282191676825410166597151374957461918068327289158821822927697615558364633467514515342196100099040356246915986433152275875259896163412106803850477404001169318813883727366384353422177384724268443016239956798349)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [261155132914114519732607503,19482031696802539788816,550774934123341640879844088846389790114249791437429265,1608233626903081778135445754012092929315299357761047859220030015994827304312396440,658562872485774552956416907243058142820100073802848964,253901430926938898808396486,2535586541190810320817108835018,343775435119572537077578376753901946139327477505376069375503218799509908904693,2254111490804156874202529509173364601477930,281388028970314138326192513947593176322664889088891705,83086648750906403705342397664388897600,1257898213499503969488221264710,2535569614457565370476894116704,5665069925586703216749051504324589887200713583,2179025949326851566374631725937,3644709474417733114699528559513,362206877976017048600342448856121675887341886475754399,1685195792033912514938997314134536945409315397549320167282976393157589,541915234668680893592484439979600359475023066851170043933603726336872157845950679103354067967]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 13828343929156484518748322898315009293481889054010996547749834623750853237503687710870266757410218843268418756098644837029139007564853287884244039840383295873822035750921986075374053407959771072911509354704208824819641530563141897840149719224169829499519183059106158046754745520481874104071383285595548140833624438814351804370751161093027209524667071013715553964350235061273858761143198183882447911056786085002822638563947460877700941865739092720185940776623444453782978957434827790990142277620033678879149117466551405531165582524747124708389003192133828350755342851469008444671666228470988922940320858096570392670316010255598417767624458022603505938787348376099068572648012657335485833164904921249622224908886631544424553078260867495806168244465199811853584233112190532500963813596094502232042422695733888459675981106451758682773125837214475225167198360838299546025852963203738405718595397800636030557508645752341673886857656754104059288172318454882977627248493326402507856993013693930113381592110715299160907621653516685367096088267734752917798189658325530322179227821745543152550100513344280021467555726703366712007009889549382178220725539025332407635192874733027534048259947988691851683177625797930982636464692698490682651806611021543824566177336509761548033403841355798203403170247347191023380927086861400304996781322205410984140176431504977511737711424493622103778609033381199154278900479513619012338782061494375181784780521235144784097524528539921116461267577969959738043851627878940943400310845960245288563677944836275764645736895226046219896666486851013796784261132967078493961563905771413805526172401422778150862608168803127179325467116899805031993506289050769124626453087416554158662935321226080226656645391588423832650001194596400242719847388037646412788005025437646396685414902503212163603357382918397821389778693410950655567642581032126281826182087132493409851661656026628204884321423749402634401827198255384911582198035436523394189698824690831761247590838120896810709144166174530386780030742934353911099205496562892343604606996620100539540831735979004375523657953240166730387003290836059482558132028032808791452433675986567294037854451958609339403606524120085889262992434842353807057163918025414746023718656378375639218317381294446043623854167438270739383592013610107665662981491077197650846187184123983377915274024102240778018089007925514711066878952671903939750669499941963500676015440578328402749731272014793466236468961489972243105663629156966968513174860306729226150232063904490814052735590538618506395839804938248926937617585158037661401500685884108023132127079589980038169738279996998961062644499345855326647876082995837936378206469437344256536366264028172408979194919944115810779886053464706443049156817582868761479373253157219371370844513016388082309541472789564237354349507189415776896180646557997489895309399786625758637688753304657142194189778813)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [205712376908200905822102141171796275146934965881277104681757334715,362206147002174581657525129785263073958282398768716988,25111079895158022135826272976806476847500812285301924898692344,2060145019929353439854069308667,25111153454943983698491474177463780062341625984779789711596943,13805123929987315928765279705424535128285386839145089789312355279564856780,3451078885772263678357328049680819523045360014944853465563249917451738,3451175971345203129931002831955181058154161016348536939489502406270449,343778195804631280973510996491630378898740528618415813254755759851684025753086,16949590038554973775395217564660008355579715071]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1093911094343109371530915560118950413750691352190151912245353260237624624401405997925235222726696375992504252511329649051031329218624881055621803365593379594007667664552423566866827810650210759656630517986995473115293138311042544784502370101424135262412102007667580814107595516951614461060071121825535373655658549621697456710227124867709610040143486560230402458161235309547291259847682580449288489854825288803443608804979599496450810319936767358217202899259536229125711625116855224773782107532082195776571837364884714015546709656403387258054877368257898423406797661903112207752311005227728768238969618342988110819989100087976404409661378433276460155035207700314108723194193035162655049244819809735321982615167874824916878804317394158777656696197280850901859941953302343016253575496747718131581886327394953359138496538628658658121679409374533023250449856283940280266539432406561410166241720996426323457389982237993756129693913790389452127223583915164493092271333664878511498184784050587463948830319766376311219282822895034400297376248747759009426808043441325340797727464764300221985111197343036653796907634007750581707239248503283661347799749716732656832211447137273089351387603228263080293867905295697789505421521584914571871607886190965561072176449661151821303191154070037069385238705251402205302813958662562783025558065143511781940138704006560165653874043490529982155495352852673463243881841580534018634552754667229037640334063056330539097610310526814069462748101267893426344394005875971879186797108384349853066172603731845710407259355891939447135164744468908433427448535760400782143262956630653234177384128000506232674696629449650956732929622076582941338514930260145262899951508025921854617956748657232369764785791908767471449978720193666840630762834538231946289250625198277772142652669218721980320108989441552848212647382673260888567140851385878627931836555226295241693715823360651746648042020218760929781967368758088683670013187132574457059071535009119332425639041265148869018085667298731797187158312916341364898235372239231045364597801402058182354407708106301252462907724710174941098230893639272704965216493304665784031905470486361200449732857967478935676104927000181817218629915525177729683508634557465579381027133068166000696569003828612397903968938802689100497385647082007726453869839440611419059871132456190769827122259931931600865722576910539748288382220733437769432905161474199695829465359601914497615885507877655795119142302698359963628175711482147186856534075543218404817598017801800323725764383421768236729780328828577285338963596197781868320638280029243116810272548412510527839469742718317051422475188151047261705306022054491190179319642375679590707433820892890497798756936275960949079595082263323746575333850557760934128456315641419483458044043405296956606005423184140491802978264091290852)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [362206147002174596945350912659643956586288188435357292,3065272469760748030855020814761662242396904661065849265832,285335421148453955318242986,43849331374847048894167614927680250656509124566726,98373581988880917456590947895277543159,421298585315837330817483465246989629652756184843982868018280685348,42075580208581774890613520159579833561577210817474705671628712380746325886,281710119789571284071145349,42075580182253701973474223485100326640659602737750931821491434567168581557,23131509788687866091707441689548527234744205708377850494708723928405312827720290426820,9342829212264654658836209840592815138541645832548680097753,19960030355466986186761991059464158,23131502377994154903467638348998894482439631506452368377752261686598440135976273731573,3097890723801869252642487625624460190870910554515400937476412947249128943349424127]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 56334549570076894981921383892270333665730996078135520205038576589705110590269759176288789361895589235863755833876370967014965065334707924531052528664701442600855255678739686087011149995993947804712250907672372961075903357663869409718494034739446528487576148020433018187080357651927616540202265410084728025644889446454033897956266258740322976629256814498702398246733629445709892336791496959282614458549501617758542899550346595984544737763701980327878678192557896217426384453341201651579727648417253451193978464641185451908730531070974299350305551617154923225609478225739526089330485343508433817548587463096435762120193905292039527436556085100528919978635180246925483709822587993864005954805986992691487460554965063802000543855316330957294081579358467868479388696824001233383873980642313515803328743448660556704710937097937711618698844788141072562740145027779953114280109011665354550597947843892215444324622270129697647361543506405965328424303039770184157348287327062065547560039969370435300459584354723289988351540492301357239112384445819731995027278215291480673389966790897531700616469161410862161199145009652773159280933646161587919054167611845246004310321471917549685710742509018095385975291648086264480359808855279746550273175692664370524513262544513976868906646598201472047613036554417974163900450591468444692089766215238082690298968169888712925703598233509530385129517914526654610905096486850290474696035157605734963050394407587825514755252609989706637167086396328011912900611400537240445417654998418043227665949440911477311699946589540972972828027907859141011939606933180938842943886699362672142959211197374160613076705410242592637778162414264024980225423482529373303957844579373955760688827033378104239442810954419879075240748494353973907505375695242317641560060495136332018120355686229837972275686087711879248274617127636392111151062761555001809326042475587819820443577790555381669746552154845284198922324698140078602123019820338481441453763759836659409922563572978403954662477995605094017591417511453732174477238874619766962087608990307926917786828351747098580294964898080612503013319642278110992531707293357155905275647182708143248840102502205116181875275775223596790094209395768001997560517769499997755809063485955163722188986222493622950424244935788143953485660765767885697974369939593377692973160379650104225544632962589618446955156287691054813632240858704015511252431269729978376567451810535717945547396646894707966167296833888723644641782398785759895131061270651578833082358811924579561948666988090722008155915517624192882776262782391651819739350519624446341360436198580024484090618180280446705707879211291926269472921575218007009239778530487330179535375626309401218745674211392315507775167029954778770560348009698451700956024510500108183662607514959172552293670928004638064141021667542422290485386230733575120816)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2535598623364970281461831852272,374178768281341312360231963722481196339575306305298815,265995558306801545015484802,4248764971648666662385050247558,19797771156017880778713777266516359,2139382853850444941245515850120,309521021180690184077533578,5174360963117194696409209141979780315047682445,83085918346450797260202215567088705937,2139382853850444818098602664340,2535598632220019807642335732117,3763491271455481050865130693014,3763488851832612105955277463960,34977260815278487691674,5394665691877166780726670893090215507852292736789407490460,281388029237999305289357521127181514331026703127830942,309519841453951931620286879,18596551996449538072996,2535528505667036179848013308325,2535603466890064579184571408809,2925457011536632909467369822250045512436789333224936814565956065059287,5174322840856977451371709639765039052998992346,84415795537805400529972387965500187106,2179001756641630293380972437990,379083887731760928117555004792778782703351874042670107448085937945381329330687]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 202326615093656964303586952716423338468878777234411965265651260909188703063235307728671723407445156854946746419412064059173541255522993742373816848254335507442304091840395769090924128081926332565411215366772898616932641033413955633825513968030817563344669027305347395419941491091020130572988571310812303712973598791678721024739327724151612903518566568283539424399895128723076937547482282709106383406106464675340324544045888864673772091932548426183739161177873936240570435952879085259586589267899435699969980060014515146896651025294627339966090329427414952526308873242200946333889506957025369253257166376683265865003716675796218096718848821904188711376225320865688990377469532827776636406222222798456075100404640425048751336426185591959940558531268550164905705978099671355894687188442493919208746351172106731097113913109024004757337956761344288865404683435644268314334719980906005633413328477664978530212435991015826896931807179946448030483115965516164778637017434030477012239835998931665182351337553874940620774292973920440568692696262933268308747769639542789374010868714518134080902698599717727127353379389932934218401656974559809390955894153437537630479231594034810307988659914124927963532686409718699198383577742941804394932114874943847742464367958505725993575395798933918999964414657830860621977650674502821075331019575185107856608549863804741912715659033186755671943610615502958926802729131946077463386759607270899668964421159991980237422249035109798965294871105196529692128202803382292655284814326074735611524790029825749829473106670861293653383638372088679037128248252587519816255935261115753645863939696551630812036738518001038453662431737215861054636321896998959367483561679472443462434930106711378784324422581573409960286329852999974811363741391246742582262353707150101473388863750392390252029046941456447739824241210918310182035635963689744416497891877560613065593630145344708243214060870982483119337718146041830448100246089320786297420272809502643597386462828069168511489832267818590996944479325566652934162421160747020166995883296458558589762960191451092247133551481849700885862961734139167354086071768047574979703938018933444827563763420544542570162469240522536843305993961576611605056692345975180469249677033839326656919982400750662128323642489841984843648340177848035116758644719851600357816119746038257216974517802531223045471822698104016603432376566898770211276738950032720630930822663151888010275907724340995109666381978517228318525280543893305212458063270832549456512971868822921349194514293428888069375216577946409719376062495046868090238596046098934373801044369833696830621511894240379990220185362751354072195170630049128992873055365843103374348363861121303870580506812844481015955209672992209105585562292429626849423288834105307578504305237525484850697244711011606683564812164130554292161191294301185206866137352707636029039325875951664155916102203928472)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [6277832110603618429621242254116124261061280614695433986600,1862084285050087471287615644201,278645035032368648057379937806781581416733596527684167052188630803905446568542,43592706479603567269201284382709343676520735616887871095595634,34536232504480978461300,2535567194687464722361937257078,85080409535697858171204295729114800775,32468539656637070860938,85080409535697858466352200908467626636,19481311094466365252336,43591161643280256555219641841359059635869401511715501756277565,1709748772392066084601252692777931713110862,287123064924724095604334960205500670832,281388029237999305289357521127181514331026703127831447,43591161643280256555268643832234966943670067175950626710512626,357099801180097534623865912625901556169379782740754020041970836469,401546703270698015929536821271830191363977149552020469141773378556,170160332214349146885807890975955641342,4305823919716623359]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 293466436522127822559947523342252302677846209004997969976596615165379702169455159371802243772030754596209389906181469471907712048771000590005443203475725904930926895117983983284560063866056624090443399565450841708232582808584863014662499269751999466489769781249030295519944755685954554297754199573642242927323068581305567629127126003090196932430749373813287100199038874252463597191996470069820957672293745327522895909020951894041677375400266811921294227020431683008826498882754802105819799128972083478262287328522097712576352948990842500743683336671806293616825984681266569951259408362117238369720794651947529885992288870164764741443845945818997345438755874648855187107247090701644694469157890592179678477487478382309703666284036998072389713536001720016033132017290208872383362556173456762111141909476368276543874126779777828075543552301825942537396809185361800758232179038030816255353010101860982638556250808409926891477950655943590663225726924542809945027169202412216123570951123578451413008925362330066627829039115753589165889709745538392626134293008306856200957393582334543244387742338882365480709618735132426970384853249242030179435107855798571769154307180723781938495958750769735453742597376619864463550389244312990863992377541987656075802674643609076792728454104208828950855765771938090842188842678775482462048755705348343699457617760344067645301300610057609673440087818544439090745543628684586160672503798619305213880314235565062004219777029338145835798961165134451871773405406181060035784872218865079222104684913057452454758548252522585623784559257591622545645382085542772979271322287413730766443159360433604981694762444252171670455286115335701790142083334313865446927693989918859050466025440908499758371784530397160187401406959991347840676517415335681712072479640316372261168627157299880218049726172315560361341619769562889151986602533045458568463375820351913893607769234805284526997163615243076308191046762079787189947335599378534026545515675281362613372460747040471041439642903618042364347788390770581603194022024506509824384828737534492676956058380986784657561653616031350499733018969960079728385588598477698366618370592945767073551329320485035839074637091899021198379284326555961882470429984999119762408323736783469809280608084424658236744664369746878377305350220834261071455220660496524728512939134256551908093273031810848447209385456816996403810588668408077823993925979710719233396529916670354204429528319334874783456114447741299960510146787507279766673320259162507878164289633474557221780830000362877191412587608497194996614770331362043111801242473658724859866247518709307244346708067833330262191998996061471279545300108230682538134719164931894139172884229338455129145830201438050421445801454113284513847084858781888223719117359312276300831923452822455034379836284608738916045266654243301891938634427932540)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [5321186724033234442775835185643446354930104786128379995327,1198462580962195445604309558465,20771534832029731627527569276626131,2139382853850444941243904976116,3089873216532500265006081914112596183581220624229055227148,20771505123888708074341511910155533,380174944614560638774938859193184476283526452909073690,2535528504486444453575875585307,30108635492477640697123,17525824338742845138919611322623269,2967198744379397814108002123277136375201115110708166681932,78926619512519836645951976913094311436495840503171,20284588605422479766244762825155999,2967192755145331143920086037076946172662201620829973931483,1434183248888836687674655820615620250153118849248118002306671808821160692833068154357339547135]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 198102658127544685407354965508826218319294269571533859585764839464962609195132473015753044391275872691558732772838292343457617904534606904691055918470644146235165397587712305293924812817978349369987273887432304382153774745588333271738795771162364671279742069207229699622955409115064303143196713167800248838122747099058307485640743490512661329884890580235027320006879232821277226664384266207474219559004933137491573826086399360449621721589980533222981481264153865090720047796101275242104869108140311120918786780065739495242751174364602159482658381335181234148036323738634770881598734487029982763833137468936784870439531467941878459127539342370096016104588674923593809315313087025970413490742903270241643031682391692894121795691117190147040305839823935739358403077039076365120688178976475038460919223110968782863289610218392738247207586935989117925583370749635100000616474173179364568415416981144243314512175028449603511783885561387777605769661167924526717879155869127249395328323378263085751207220935736535366229771754145099766594751376987844407721019665921234499751414155013919649719653357607422135617422127793885793172397759283739303400812592040119806766629969320584830286223375878961714648744113200981765225969203890146248402570898891898118393783000703496788385277156584388783120651085898668253147547531082711758475306774804161995220392354669449781622403851809700188788739223693352710933803883446745903539697152227995945773268236312508747895660942148610254480820472609969138324850645156075251843789613188558892242106227856858234276750307425712041791600408656961442306252277928156012294498129431317940370594487212211444312207150635124897637745160742893560821911618874677848373502887682262472157501259600445231574017571985691931309992852080184221876064986805329192986203374963359861451211756691515453655368459220048239184295108704688511445054880341796293091031022486788387469292213689523684057613564201004699609063499471783835696829861480795037181749528957928712304671101978883347768641450594312379895823576373520121763927739515625523465600943240328006636512790793161405800039933989268000202300746812209627754855591793125914683338021705396316894014370748044038852442150599248534575369320449557872955312238513441583380357341189355516256368780245729755326565384394746999214183560783710377474130140862542958505893425456724169441137324605166583487765599378210512013976138568749120426035965444817914883998398161766708240730568554413851626062399707941441408731196059137936143714143059825469571984979414184952528161488986783930420244606582283183271839097438070169771104689045582956500272250938281113691499419897676916688234449080802688953466062062018259614054334305575829885918536119664296620730089158145473481642950900316324151303445182503397198808031056573485976995552799434900914344)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2060182498991701489093278459416,162184964378315538614845519551117321755,34536322565478410053151,170161143213603510025399855116448654910,34349124630165300088646547112743307656575303444200,696982703006042657753380574843540115318505,28041825482103433357036,1277706463496971831854165354222,14026033739559966451463796998947989777074065428627448358228106039494076149,236630168396481928782963299904695985914,281388028970303248626972900589488641758945874957985531,281388028970303248626486122759001001668771140927121149,281388028970303240650469071314809174460481180683888382,338260904042297040912175524189340065082658790781904639,529850250163088592591182151277028373921355483817600768,529852442415544588945559456804277448345884967716415233,69060145372262868610232580870225843256840381687554,34349124630165300088715871754943288951969654400771,281388028970314138326273643586007783004373872502007556,529829423764756627224597748768162166888325386778863365,565751672508712890051126118271495687228448552752670473,529822846650533149537251544040054736468972211613624074,4305962470803564299,386162716688900863547842437082519542462159527629448972,2972677039846909709,27156814112127991047950,37966976568088406007698818422872394077039411971326928585123599,35557771199707321441830338293006362257640196972833638468183824,36012007788691680159505,49618895952701557681740511739982522835565755754165820522129170,658528526840474460537923692999339371107905377868605203,454573966497074688226551572,625317445856059864635145582761919318570839324921044745061358790421,261158970233192013135505174,454574852319145377717315351,421293362816406950877983878252186847556835520443528319496788010779,265991426614281858456250141,261150114426746624975333150,253904972629681872006571807,253896560373899528607065888,6277628576770347997431997753522794089828610083296729261857,268403669200385184256386850,625316842960042151046128578964626136835854404049627143655401875235,625317244988849236533881925656887977083644152135469289271678101284,2139341748600771847676545263397,2535598628087192530390775523110,2297844012811094458693144176423,1267801729533547841065360975656,3525783811222792113375952398121,4278467070700948196155867686698,19960198763676741543545741379397419,20771604146999492466574563649808172,38873021591048567848504082611774766787365669469789351708304146118165554989,13805016090200647424291804887115336784098252302025112154432197008268879662,80427462463834197409725178481660716847,249922448552422044208484159472370607920,374178768281341313024846120071264161320154023533373234,302804980373313441042491928902159347538131973765439893037528540995,3089798387648668922775339359339534180574471432706380162885,295005646213179890418640720,114094040913,111947933522,32468593693245193643860,32765308862096431933270,3776512034034956323158386373192817197691938764126416955224,1584749439177856331954713945947,303472260372298475667941213,6130640691990395875217514049614758259781279870865784334175,222464193483615634893596513,286547592640418585009416035,3763566225299019050816625338215,2979411472317904168333220350495550668174301021781028190839382011438953,2535582907033158461037272196971,1198462580962231474401328523117,9168718846787098684572162750736239,41964613030251370012773959737233974668574248154258450986318763828040591217,30507794482909274384905731513837427,14026033764246351730543617758106963488164691727578654183559986660344227701,14136461715668630451631134376848540751318604178139901679432859778677892982,2535598632218290407786259179383,170161468306616958448945092270352197499,309520136601859292814436220,295005056259649692946294654,28558900509164714133658722028545919,2535528504485291532071268738944,2535528504485832034396907988865,223678138060719571755394946,35130401162714250326662263813990275,282920816586862700989278084,33832327020620519832999479015532423,6277832110603618429619912701552257204857858281820595742600,33945450215193973843849,6056952209848760799521217885454159721260711375568239749003,696975387951878086046796524675807601911694,525619979151248,34536322565475725698962,28640030157249989430477396732700566,302259497341694917129955223,309521022099574049157310361,20771623995146403237001118296860571,559522975822507974100159328433941140901595751688101692879669979044,426769706041897716916348837,85080733895791564791943529023392475046,2198811229291168968606778943400,2198845085706867772596064839600,253896265442083553451730865,295010368489570968790263730,2198847497065253061516075755443,2139382852078620761446905833396,2416724938961929592845931702198,2416686261009979848927722760119,25962752079892577412450068074915768,2139382849865011472601759639484,261155133310233358740514749,2416681411728744586536419092414,170161468306592777276221595897541126085,691518244768239767414420706258429370230729,4282254919961348057069946191760066831148279754,127329684596413622931081718509950285173531581596906037439139377674667230163972451410798546,1897358341926645466982400574126072537569303897338516751399905490299694619627251711]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 32964334588378752872708117551045851547095234628592430048801488277246216043306329538233038488042492110711169000569421685897951013397901431871590046654438813871676176427065144196612308845062611968372051336404704239001385929459215055618105914230332946877571203388759049904337515707371572330609046064988873130886937271602355689559165846667664919047975056364603133898795115979272108635691858905220074265283112363438425262946797090938739568522751309718571705473205301310906036578353388863099124242763075039796902451891419048110161792823857397221314038414193445445468710720971176604449123190087531586229734566995872811655126953232891881043789107381787322444122075818160073105654609303118173078199054673434797654403494287909349943105338628231782258757818287200647441557653601006743884924441917881738112133155706506017584935770808166813203909523619636522988156533526510115097188251444082162840437420932708683771078514374116118434247471135264062596598301382734905728308355103195349134675128847288401583846515207442023434869965801771055219264455559106791944223715343542977611367007108742511268064767189504184170474220515984375029079919308155496949627154350902470500328952431157811505874199204131708814610585549365857654871932836689554054567758591613133668971856159203507645761921629605042659511902267580793361190483507566596737369543776896445676489147190717531804395712841354821161130063372022358841396897536848443694679192298769315904789612192103124081135286738375515387603147859274106086649117357859460752280603132351469932189283062634714621026752310367540963747899041964763008774346521756617291246606736053179997523501771046182683252030205381845684506153217167761416117238454601142110642150219773159495007904291883463726424081242471106862774460933650544383581672524333860589300965022932800885033428214580950635766353039640651725526187059857410489333018388743750108415227388637898677766333541778078709188021985559894972867036244011520784126274566603603462067444030660256695332005420247932705592914908150346491112447256944915165009226945456330647937197641867236362793979326362364174388181873630115863763568526704711870472700861875306880128282947300039168990725971278462210263355445666549440408009726969492864713631349752694410160977803390506452302369829312135956922690215498865834027348003868372775834884118002290939293742733267733956800363473506296770052082004741566132364529062816079089849968500099944261452223963666425538344981358668834515905924021534825045616638750339657609986854398498812973907572198328445947020717583088751764614438759766849306829588571403158021004025823731921365225390034042149268774693732457365373894318786792481807787777518389266915205934916781833821256780588218320440995899990858634440741868958588432667462731198512358694205596757339838835036514506974690460276476595844254772203596591829062907986286308707691368312517764827850817423403946040561510012014079351494637297826422270712495243978334639147709993891926084176506697451714174495477322884595472162766767094568258923846170155599595915449120731639984965156043001071505718189868272066576622461313883884474858360140818777888618326388847626757238506399536780400369079112970683731895901409825931651322960220842966929192633972302966129981539295814515681300209527086386592982710916536849762201)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [212686864880023669134244268087117146325,2476109800747425235229465274655,7847317132555608342754781127698286363026113341847342868770,10618069070441135398666672552786045367008793674755295602979,696962762638935159077170974856112061311269,34349124662841711909037037536651879661646207150378,14136461669589681885367057005062515883249592125322761373627779682954012983,25110785656014175885170912691561181545685595059068746818808223,14136084230336341727346121808094986900096030635337694847227617430563088805,10883787313981751261461803148874539336352033206,20762246051664646876569265908054458555894497272371039474307994921011571142,3367308141019678125708656044487,994167060991268853476626770394206849919112730637026558773382335125095687276886907441408797144,546532717342085274579170554738750493058378606780030824415735033764153765559437429371866772213819615898111]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 207602937369060933109406948813776705379488731898771555051464425071593470632606284502367851018370840871350601440478273590389328756281681922438975504419385857805718806090506050959675365481118068776032920514198192315035748539422140273436085136008502732336062753073042198568276629921932262526049337181162850250484877401004225831441661977584336196243950597639586574622522395273389345794135134012604071892640119956459325584850039745402954503767593834553831649789927191214548589006688700608861716621893047001566787266202355973825470193912029240326595434713507054576799367780063880589748532863146787700876317375838780835729013137318871634051520492975523799640385790387354344385469117676727747869693811750841201741042336419030929496847822073502552919671578209566848720449340234262147217403983508913847866965678841757660263802419470393671386797488482638929414087403285213486118672062975311165753245027368011850905404392068045967461342023433182847635717089296652383013282768704357056645919302445970894484119825070045011342650220568495209467079225981345722954000248260719112374112159366775446853039010518477849521801467073289053575651342679629632347753962147086397064789040974036460181708132688324987947761529627366766883490241415579142600682688172330229167615811374051574336755823141084166671321744697924458865483114770830753238160280946078764092885062183337657792004358200273543574351517207925704767816244788976530785821208388529948565470205664921794681528329501459663102528600974865997911364652702869536944281277306973988118352778288717851433749441140101058070890128060230452046835147563027067283170605122937974065894985752637193608187623432495792984756604168349807320454242845829266656742292004176853351280858209344638508767173568332914576018592143824968072082422292749048063537298407610261811709263722208424018614124589151939979818986067621465126816419202997099432553064200510123253498549800198941893220410784666870698074667107205397163290424289871117716341175659566927703837566541540803231813499372417260927288674216920092637904098558833989863140117528687284311962886043900356221231754654112359734827127290596110337472442115077399368202882599340264565301899851834561309522415670341968351423101337679217427193025391427866695631052301789902320858451930272767261599134619789976701193671158776315752201200208221522181579642370579430332787018911824751258986059853875459333116254112003253204594931059794227186647811089030641784256675944431189575133138672313873338603252817934803377053969737320435960495387727629392866740038138612984765622416033609459437161016925999306948369840241144782301176026674488076178073971772525375735163765787329381163243977696355890044743099677865130406319610278813441130420576686978230276807902358048266478644233612496738559960603311229288169619008128593939197708)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [994182975334833966649175742616272511654546991199342416748351587415595333735399618810657008184,696973396706349784441266505570185579653785,2416724943979443842336330508965,34015000954729020240874053346386944887903093877423422782761388642727520963,2179001769923538232430102604739,2378714467452829827754998730515881276173281212608767224829,3060341320285975038248977525759]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 150578031192477034820876960901085688631908228854239160147345666533214481369542875194228937917079400318599706086310684483007742966417846082436844890387082539844866975182607801728359937414159091609691203766650927353954898011809253102419055145300632244488049682781505144249708087532258049182005291700568348401583388050954328329982489025625567078720407110870688597522066927972283756454580113812649073504875556552918851552277074366054768410390225092802174234672634731264512507599357816969206547866287792545793779464415812280555412970044814542770957834761602766395436874861228351386951435901993482962588722661662158536628283645474666237584328392015010687866760668278988180379125117502496582077054861396510995526257103841355796947288759639528852481506626227878849737708480564234560028314922873437298875215644996663607715308774876209456548402196038940424082170652939859653538336741106733439499288024181563928386244021811867940893031701651425726373895234213425813015397524265159499838741201520757057844812516165524548408901918681381348244436936927223663519380378826628231545647557194466886142812868991697109887918812662796153539113280857636326705922441224808470906314794786127529836211964644491642227536020039025508519865673075477491862492140079956646486523885131385926817523877590729637033074339217754965919507953238815886106161818755061588875987795073523985334456577897638401971073080485633604589548708915599116318312199593553470370639492265836827315101066914369432795862766711004583581309352119697918978548021618531917357239088319329307117515415432779416859679614914251922128591564595946322776687885313823435743806943354168181760980191770732001655189896049564887843927220529055220962006370642649965777196650794003292899322881108815509415300368916792511359130337347394671119118343751725208722544299325046283903244585352828964196254796787733567935703665869124435029797234574571607911306145632368094363486275711730484422869716386020951712213807027001947077602469130905973461915152123439759202649856826142128418396467695720218300819238804671105918911053435097556609065454396869816326960529456588192042810739562729895491344249302303646139916773276359319714320756153568058167867612370603559031730522869775869773655784158766783675519290081301174873882196047988809235131038212079340498675542845405030902592598804384604146570395794297234514383448647298992444084398754501321870855360353971783774727228812476005212611887397963444882229887080447717774009855433313500271487417386625383177697561415612084863190647033901635276786155349945625577274443959911518630943618066610839704724167554979777925563862968461329232869163632417760414665774106312178139035914583228334175896971813837100052106783359306468584040172806600546370482581570753695197330488407283983241504014795292947149201657878093632875166864342386372)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [294995610878112840958045218,249912469606897050685832703601142426848,152332475609761617923697893,2178967915869959563756218248668,281388028970319582844144378601423196998094979816648177,1393960088693780503280221311310179242667510,28272087534745697029724849109208675315832543409706942213655283895848037887]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1164808013327986295601544825970528268825682534313612539267583349558941056037477278619467165681081136796904452913926374651920377706054662964884507616122762460879574803986328673756317969427554330425117782767494432607149443821819378823044253354571520029710927672895473267896767401194746850517325869588533996091681241474145876471254694959911887599415327351421822187706936889491396130527848194134593990273217888566775477998055870831892008860483261602857789576694542909121835246173300863433688835387839416014922927351728188694269146492497880901078536133946240248560843184331821307637514297836004785934091013282822997506010025651452684275169341070164484461602084140700274224206497883185014664746526338989079292970053090909457139696136589446129274231543997887141151577921277521259934212892852351204112903954050300205754291079065257177992428700738840591440818090114516908958620462602622263250255559255734087862564298661658040635592747249782633104904301909407049352624122921423322001043581765304341560532863036394945664989590791310813819143209314867314341474660545222924820855877154176846749057382319765602012443170500461817434834049315339718479542414239597155401491559861700320295351114346764482054028214862904240843374246282181010436844421832147543288691970158044387547327356260119357789303764463494544069258535029119077452115425928847703857360093012583923694306737395620282332410101610341184976818953652199737549810986179448820744469981857363549340617105164807700979231108267351052192733223577044479778923516223094296374123406489327534348504693774077080724409209897641957329608795545718229452533971827495747042105020834912975679560278674587894471178224687862491305726675432259741528081549506271540815090426214639781204914683033879941595138678616971943620026013070999030783081339832203939714560237815729487949975514369141133796555248568767888564074076635586151545325583106510003562148153180984901466927976015246520586538100845962124029883242074615790977316610881304554556088363554642550170978265156102424489588568663342740970510736439502648621944294030744889055601440866623557887117946690196936617857760043584930744948073382155563982286788987745361033048467546777718451466574905926150768796214429975612898108971928987483450508385813817096108641043303093878760936522797067144880903739071118196445674562286010099577952269411231180818045884100847536830986995379008952438998195486576625643404274764984639204610947258584011148353322841085537119082499729160237882681556576543329996044833043635014732853315809403514380847854827409802313031860368575014549181330894284319301769180185333116104103110004088808158178321281073995491548481248661048656387204433265000703615009620621004015624806754923537894200566616081857731252585212043974701193648299357075650208795371093310856524584126369029301241315373115224313726672562059425778961849382187633142144713)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [374178768281341311029705854095551880196769728853864163,51426627686735264488925948569428771322083688004379457278340857,3138832255722310685163197559790033637387483239306118721527,114021425380741377925995213175785791580414895601228247762979813057011668501539404621606374820404162559]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 287369947171394906933157611371829553239489561911402814945148263511942542775053341960247871847417006615869437997946335649640815402077245658858388763634548081498615718387511718905245847278374604653675137673055327678552161355380840622997265646325119679957097713159486607033285016203579406204638963220639916668963489358147897368165750277523875735129736794211571734548151709782562787731323088657510023007424760475422634069819746074252695789237684180569093310998996606216698276694016045171753873420771847987694229946272929571746552473875972999626921217469681597082853162956893805821117256057524274656721108083037595228298485644382538683987094132558929736735048458988330766403535729389810892200112003711098948782928246465968588214961568097581512404685855138483185869409581340332463736716501794771670490542975410203474852101205051956186301435312510253502580960903793170743499574968021416805708188538612353769932781289153350950493330653905665761731627596728610932409119253130838268543605255630457576496180689088527483381105307595149042408029025935088885820757225187225230793141716222145980436588644945726464973086968130249232911713679828059408647666760601060212064016953645267337199883130205439051891763671481371467569059019114924313411172366533329728878480841443136771389693260851467223770327774154458644975130549474254590042037569999827203092020216797393470547595147094098343786888523136309696166481093768860644767788191109009188953690609746050643124088320465087283179841140681301437140545347118306899358847726838760478463546830440250783022070094873087723761824488757149428189431108803716305883828129053713546276338806266875363408628033357988361949689246012864439927248585051479226397858325999076305578531740350659052609579831594106749404378308935335278329754890901602453917683247891340252559120928377512644268967448282571992556073478730288474463191670209879580384723781387660825359053621969755888991073141175146534389848530688635395299249751120166339163245485897411801255370368861646301530832042348956860578685653328324756356057458006066841702511758388985609981723367977130717610492016748792298876172425261121462373025133130721392645719999990225146616937719381200447311535152586679183734975332885483685667072506385166182480527718660862917537659053525735660578985714347112005669206003956425529432035900942023618947690304765282126856443798915895858067499999260090632201626359001923868274153665251922357827016740127454093886431669440349296862797381719262866487359853105543262313135950315962749783241927339433541931208331640309384560127728653308199969096307208466890873182167236737711489524727574575479729695448917389725720792665626098669451426999035240800410548970701072748201258653251602493036650620903175185958328535225843486530820761571977170984411619981312)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [34349124630163969562536920183427164850997852008527,5394947051403465105150529553655040263918486551461858799701,1881862310573575060661037985999,4745253411970447128386641017482892290915830117006477927438287775101192,362206147002174592293052976943338452037886963435598197,45676119174968421756555890392523422875580362813886,3776428225685065219860115348624962240909443947600353063370,5296765570237145266939001021977403947850868713217975284178,17850589306594070024812959448620327466347954492115556072053450888694874350367110336700785499902867590120706929786558448038374,492798257449400846579256549123697265874093909168624476679324205450150879449060907730342369653621528883711]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 994539006527363757154245337466312844901532434112989177245612755938944511342348641718298447033409621358107510690632201676568974318400209023638679223055615154516625392190721951450742584265439075824324457213420478995101424028149536017231818237204113745644325726094862363649661380446684041417565660465885652796802894168646586706047396239119859989849038499957985866292106587144514678192776487490575151361413336917968412713938738732068580627652991046893351781717785301514916526058096944409737259667562834007201102301224971911308447559249158120325569260624376531834981906119830888987646652000120184019911492650427898713174010129245550239102004286528402215628365041595186870475037836414890666502682758613930276658175315743386827485666861304203372378287459191738882559665216036269794467966198265948767885755928196086236167420191105952861356918757552199209444666405069435920721476815554000664141787127870083331364668609361251298483849673747006229782182472564337290731271767275901381419984857184786765085561474095064829836708037176441895185127852753783345222764436306447693979306891246169280675746252567341704906088620224768988928132366408355920843701538397281146518348016465549391223987533826955446310510484439716767934052627908322023953936548284209810241915137305299896183319921090981187341110416559368570468156748212136289678160238122113850486155510738281509570068100820170169501042256462525170136242262434689429782134239046970584163616065791204467087065751351056680188083297233132944918211052606254794313718857704364429169293700467832700173285698576734815012393291844285264364107434840298941858543528910225850004428833528108701650371494306316100448301303301615461641245703582944480654007401340346764474527699832193013131584960708025622820603069781720429092850481745206991724141319687873281590910514554308886224095695779935655698085490715469164429234520932883224807094493245398435756808215104010091301423129467704886077198066609824904554680218853370747980265257954647500878608875809282945652471064934527886969461699932633771533586872312284024345040029003436005060040680729189176841897283377401315149793658471208645031168742227378841652847706955159397241469774434683864005341107530845843659813350337851582389780598434846663507114547897232445454638108751196078136290842573442959088971718895750811260253822189185680033861688184471634289705817671739815869000007240585370957845198208102663832545529794247840579019203397312803697620448150400706747818749296327921150121585270336601169841426446887893191928868051016152352897497748495938953024288758569612638423833866751372283744509819676157502550235203433413920165796800999451329437116630844914380673713623681259770146178587076491693534427608745324296169299671285441044147958771409416006846735989947427857049487013946558864258383640999814195871606929562752547105569152407205708765)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [34349124630163969562536920183427164835603615478764]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 493 s49 29184 (Replay.Compact.unpack 493 29184 1893637356369037128421241782405926978224333191913196333574310214028217052382053070815487503228778795859480112426416732824640190088866610702682932799790125605749888226186657398303072160176900405637082203730802425420117944277507902704665265717922259334125843188602536087759762225824483948746859662443583233194742462449934894304077122949326575907413161575146691437371163481569709881117715121800081416409713852085555721791520116617439265883009996640022897470812430555638735622073304273561584923328967443400904471724028853447864994126701794066630601607108059190255942283814538552716809171336100825157124676180882339878001679964378081325579528139415307587004187805732173273243905297607087229880362402888652210645603813494739291859732558346655028000575413677903301118525158672513144154025315289206766784429220630228268289362747122828880198985426691359696196461519112947056832741528857696728119534534338534055538520818169115466231137621358296531957920888082884357638851273472457285926636921827046398747856059024418873946070890638254672892467899624360215070566637249197045803858323898493045030870951656728573928419623731683176419298766114195574608797397959679683283659597948014284146889626414359713216073715062980743939236626280722018901366839715603362999016493039046510093374480948927256469378979908854207331406102374535421714733683366574193246472246797359340779584911413045812528050461544060901268300686080923010821683606054560210762713680309719095571278346607403910739979726063356186151227360784849553062135077421259172007555977402336255875407505909969917462179163557151743290559504472754433443794441831975428721556137687927919526411466425454895167923997910769748392084165245029300438145070163026083807220681523333598866569074906373837961443293166532165739652650894470117550853087957922619646762094829573541426092190654096551863948469195792936474959314618083060715447834215963967644198306969692646437698178948263115072964883046387841749091829090958900066433788614411567082546323031392495680885292877970187088484922795996946815799923449159202202351966165787351528660058530696105218964915012462048354200395740297636764678756966720139727249347009889784992861611114196630073847406475618862869500338225631220344368042003994673967097585313815528832321848382532197146491926905262487312960383047675878962047552573172599794580152150628133336790603065429754064672489305604526926318365172599667605116546137047802826555795226154992033013627111573501708129366482423631156797078739454972846300305559975945455767311236221154837481490487537056489149200070759822815315357376161215597081465214430423685647495680242012125677855483817898629611645707787843807932381004)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19884714117088082910465245200 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29676
  rw [show get s50 29676 = 19884714117088082910465245200 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have bit2 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 39 = false := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (19884714117088082910465245200 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=28 ∨ i=30 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=78 ∨ i=86 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19884714117088082910465245200 : Nat) < 2^k := lt_of_lt_of_le (show (19884714117088082910465245200 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19884714117088082910465245200 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=28 ∨ i.val=30 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=78 ∨ i.val=86 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
