import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,310099059052551,327691245096968,362875617185801,433244361363466,327692318838795,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,393666775060504,464035519238169,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,278079800105610851337310240,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,138551619981355,107764756484140,138551082979373,103365636231214,244104199245871,138551082061872,244108494344241,389274098044978,420060960624691,389274097127476,525614076891189,420060423622710,384874976874551,525613539889208,420060422705209,525617834987578,525613538971707,406868431835196,420063108370493,406868430917694,543208410681407,402469310664768,420062570451009,3268289863133344099724308058178,55572860995,58794086468,63089053765,58794152006,63089119303,63089512520,282920816622902522117689417,204529834561610,459650896138315,486040249208908,521224621297741,459650894303310,486039175204943,521223547293776,450852653797457,521227842523218,486039173369939,521223545458772,178142092431445,244113327231062,208928418009175,244112790098008,244117085327449,459651433074778,490438295785563,525622667874396,459651431239773,490437758652510,525622130741343,455251237245024,525626425970785,490437756817506,525622128906339,208932176760932,490441517404261,486042931925094,490440980271207,552014705430632,490440978436201,244119770468458,230925093015659,244119233466476,226525972762733,512434434576494,525629111111791,512434433658992,508035313406065,525628573192306,543220759236723,244120844341364,525630184984693,521231601340534,521231599505527,525629647851640,525629646016633,516831405510778,31947657339,33021399164,31409672317,31408623742,33021464703,31947067520,31946543233,31945494658,33020809347,33020285060,33019236485,26577834118,26576785543,22281818248,3664450022650534889795930886281,67385397386,66311000203,66310475916,66309427341,67384742030,67384217743,67383169168,60941766801,60940718226,56645750931,302267762492004626020765844,274910391472277,266113224183958,266113223659671,266113222611096,274909317206169,274909316681882,274909315633307,257312835670172,257312834621597,257308539654302,279308438048927,266113761120416,266113760596129,279307900129442,560817778692259,547623101763748,547623101239461,547623100190886,560817241297063,560817240772776,560817239724201,543220759761066,543216463745195,279309511921836,274910928015533,274910926442670,279308974526639,279308972953776,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818314645686,560818313597111,552017925607608,3723878398533908750322635641018,295011697808224143180173507,398064284766409,398065358508239,468440545136853,30506893365331175986269552153202905,2416735833167861125340178551003,454574999821002989960433885,468433028944099,3723878398533656513547049144548,3763492480381300689685440237797,36011917996005155180777,345287726633200,111413072113,102286266610,25475914766627096899847914417197299,36750057930947762262263,113023029496,102285611257,86176993531,468434102685953,111950074114,102285480195,109798592772,236619865813851644096680911161841193225,295005647095979992025796887,1938453072505124126963317885607733932200219,250568889313218673551303019961871634719,297431763849446150641553719,236971304111765484544889144,3723878398533872666546276143417,3723878398533872686337485443386,249909873983393047769216939650610630972,2416739461273719718727813075261,101210689854,295011107962811134633742657,16771488995229394045218368164736512012200972614,2828570663971066183,112486027592,101211738441,3477198968457204042,20284875877634163164006128634532176,110875087185,94768959826,3723986006510153318635075801428,27747505070471363116819264557584726,27747901236672704834013159349850455,3763492480381300689674971222360,252568979091303194586183087567119716701,16949764273098238051742470418896503136633885026,89161101089118021156007385456974057335741543387526,295010370093037186571702663,30506011840789485334709264214954377,30506972598331164416485742591906190,3909597323735077263,3723985993964926163634930586001,23171650879269461594518,162183666115897748210511163863797764509,3909592900726428063,1911606726309908463647973577121,228513693621092714221638126,162183665868291610893845926274540933616,3289464025237042260592612602922063261257375439420686447386831564575231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 219557747001874812141700829192788833663127493713901443873372406178397250246006587587943793707382885186144751893568195376327566376701071630277830176924321061084151465043298360782115564447936214487289863514781876847047368157113600050466278358070490283374831407222064183260838057364756046524707467188529812532397061863945165346961782008081665900244677334802985500436467939872690820995623478230798289980064099767673167264686536335802924077711283844194110417567147725636730616918997901432031896211476955398710288745767734668722387170957751237095312902715720859369540671502075697918841155578603456533001916836316053350354171393581084809145309600520544900309227010267194818212747467652863378682643379693743181362233364321637395956749963742306498652017469292690533255245820281946823355196422197951196409261633794912460677481720023574340522590092235531915561864744419994723423955667850432515081574265365714775009899001396913944842589900699910504338583210659816674109493850395115554336630308863750705295215557002308036232746756860088042511870160133599995143940494811097971133016021634544020216437473619722171470390580559925869785259280343966899214640862713561247468899176905841647036501273119591057241753898558234540300204596072436904569560674652930615734704885838895711891129934593364669747005469034714692516701202056711044284051452883182989500391457079189957738641920988440159140539952936208006977061827816351009480876335789774739393107472716353183606355593133490812094674926667694914618495610504136385055853614756796887370918335010020529181775839553212394334971939875508358303337117540194648325633584081687343793806922319331530679729471102453529401660113193967053168148485332619605769813712739211172008489702307601246729194835827051388845332935000053835335122963563339193167760006777900371826263950092036814320221086171802153841978763944393650142626111818162547396260192648516160408972760899445377746355395805164055453395534882045831601625880310809338583945638892328511200041849459852391523922911052407572705914017795428365516527838061078959052484158106780178351410758414098037354852840948081187089725319773686270567408550951466894272624270356359579915625416817714406269488612255149246522090219451350451411742071234997393117065720242047091077302615738578702275973055184546898242356775221826092597602845649842941427171468904868454968721566021615669952806577349574787605021095193369219256625479139208782955768827652904583563029267268502154291365612781953399166165486448501775414060546015824335280339600759761059580415767112663472835594040196846185889568809434425781851831286662836016584283491802043517063362653479891685197726481664542958103057618085131068376336544306505827382149624518069064164416368421724629247598829522392195620102951922094873442151497610019445671508750474813414069887913237238775474592865800829655573188926259142598279871848327131066318212088074355482038732140818107221844317652004279090180487952771047410202923613654244193850632729742812470693242290848384242351268212062417801069930190574763455044901784856500222024868005849806469637185529586228908719966459460850657320465657313930044249683443372736217775717747526882539264927196048560670400046974708765816516749061473251631679010331034181831672576038226772779321308865793754148419717644863403160262691300959600781272083700113397624886050564026747831217761620493005258400987378439380691870703030055438136350640514273508936502631621310451448403615086277988161642431222908637192307354564916224140460789891965429918803967666097745209686816873692659779264415220962827063842169546440064284106446138661783302314225916689368972320527266085371901383366497169266759456252618093571885307753672914681363652813121099593256304941491461755230127342033952690501198461960293272615350482627205637518028259114182770690)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2228558062140731386156382589473,309521907741522755330183733,3763492480381354750475570647606,2466237714718169757560147808877,2972668251002507887,2468265072335000179,3855294611787322017,28558900489820572764194748761084578,2466271569364440307728103641764,3098725050708693670,2828570663970149031,37339615071783410504363,3109858921857354220447923507887,2179001770663443881926211048203,295012731510465797989470988,2179001770368223919152820294414,730407739898835033814316032785525241814624098419807102,3603145811899356035,236611995357473429665866564333782471557,25962752096817538851023880478266246,295005647204097169408267160,1875131692302582242991197723417825472475753114038008583755202264759211306001175493,8444842391719345705803343660446275960762835464726417182803288531875664080072926609957794536756223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 187135922967950600735533982094317636958471808093439488097337434680446010932358842925415002732975945087965458113785561893451459115754386232073424216763743645784358213191037746094190054257939828761946979062666929776076179798823797311117351730878662118263562918579373384416517418374223490872695661160375682484000458635884506038579036274683122625219948677852799842204866541870220881286763770475007321241702652862152593158253378348347531749509392267833639589889985809080697264656381306927443235976743805376802035487566336440847156792817810114212327922986143395234120364915730487399334619958823307071268227079918660972866638424939556974590243284282472855486074095929181946510633112047766590325447248291251864290233320525476215993732396209987651763823700086683015959417162463300063658241262960246850101890302140432576303273977010256489019581127716667951391060897555815141600101265401436420148220564062647480222126475645349879908040217651454555222811387401113950212307367074708749324734530845070717358135943713316831260967007175729523096479188459297312545865938454275948628299693814160783639318986973618796751433013785000711051211250134157671899330277338623026339184024359080987051824836190930783117804219459141977622441995699172739509649060496652421996067635353713587111614245854222928929703704556736371310780996210857158112086892700952343735660173281634550085578214520007269504670405897058176288455868061931190213316352805000721094826645061466079661498152966430171012374357488271195954321365445890327535595003561473099499257765046323468847739849647730137884124819659154561477599158617113456526683584230546378450440162561949414611301501392490325340016621609090628168265720269023725491946531712832791032623154342637467672784765847178656382297405407294131503796048158371537319097731000813059374906220779879582435521479040983557764321105168563053320269240670441430937577038763846647776218508214108426668918821472689388926925224671277717356826862655984341223220631754501818030092829411480494223286768136531212180096269763941813520909231962983906964225999407654285962897569694050191750824684824500414225131562406904008397597208100683165961573444450232079223566673264436189608651455753209528799189137139000119150634136773545574983322614352114721360756141223142928807808318862314054623929735059667033197679283311920990240431234334375835854253327748445352857739220647758621742948531365256150409915033948718458534808375849871478140644209991763515394195885491986710543220328386323589504399371234521584023135874164200117279100169879179833530168964907844266550973406234002849002828924621653830099930269357095634831450316615249655957947734382689372705175302574588515817387227751140552746630055659310235144670391605974574412063301531539714013866074129672551601751653799690773915924702773413135944042913893053026521330824029586572478262823875523758770603762897545365480695462104381097775612)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [11285505693006210699722910950109887680681153572,30992789678531565498054730271527985,567352831906869,39195907129,319162319768746440194659386,319167042423459685991584827,24795162540335207420988,29517817253581004346429,29517817271173190390846,29517817271175069602879,30108185121534821667904,30108185147923100734529,39846372388271364215875,3134852824983639109,3711313577287062599,3711348761659151433,3711348765417247819,336094070185633119124132940,26861305980577678693453,31584104822205959607374,31584104822205691008079,27451601799733551109200,32173968282603196322897,32174472690159508329554,353021097515452191935173715,26566410312165588341844,33650104160455031428181,33649960036470056162390,4143711926126646360,3351060798986622042,4215751927441757276,4215778315720823902,4215778316257694816,129756600833121,402469848454242,411265941476451,398071264023652,411266478347365,402469310534758,411265403556967,27452034198080779261032,391706724319651455163307113,31289353326164871091306,33650536567599693698155,33650680691583862576236,48110946184425621394542,48110946202019418051696,3855534333513405554,4143764709665117300,4143782301851161718,4143782303461774456,48701314078768254817402,4215848693592888444,191337842971773,472847183615102,481643276637311,468448598135936,481643813508225,472846644647042,481642737669251,32174977212080062010500,226526510552197,235322603574406,52243088967314674128008,508035851195529,516831944217738,516832481088651,4215875087778288781,20771713134087215073809799312282768,2047375332365407694500056957029581749097618,3109936301521524854325854934163,4486062474086585492,30992789678531565876379095108883605,93547479530522019664624067250888598668719336363161,38223563444901229499548,295012731618618168333964445,2416739460830457272853517997215,2476177509891185314930331718822,2535609505025602480425011156136,2416732202847744546635873948842,727881529562295,27747505066844585657975389919941817,27747505070471363116819277444060346,19797870205724148533510801257305279,49017520290318493097999774412903930128314662516708243917051169,101211411746,111411238197,102284432694,146230333483212245243601832639456515384,5709469946223156043013043959928746906203985226,104429884747,609134273762637,101557443197612856434627918,220755286208491887171258501043898129778156137572875752634060972079493983835600,2179000561737624267297036572114,1053715655224404656260171102906525287379524951521138135,6179767404519511051716234464480784988693660292077326702047,212794558696984766614902240,14720201490731832251157668634328625695224042978,4060585995976298829747195680227,19798018802064361204413032713819622,19797781094602356655150384103200234,11151712096894279737106813166867458809428481527,2179007820014908451136674862585,421300393955117051146455384609787686212778581977911368924573636095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6837307591303393048021934941003155012742471422770473826503428169885227582330401165261254377128664817760678833938812135017058680148229383702547172291716596029802765291303957374948604054014341868446820530714005786382421069237281396210719734813965030158741091445993884914402814909714732056131614980986905299140961219878168079260232820217505875671800045830168907141729603671844135407846574772285432932716671672993228777722993769170916858007818988807333467821292892115551451842749592766181930851045577246396175430082734176875361385948425118131864391356800085940301652544286317064479984144065299033076114713978944777517168744605300386157862490471682754581691025954721902672955794651040426621018705259443895846827256677376653038978242850627933615097967090217914699660852472768511768957551628721554857481596351434636317267542923466829688479778397975817308934823302621375467526617078994126913053613018010830452808216523604195646074738470255560016758614898957616906592134915659344057061750231773589071061598555164442221119152366276365421320366917801416775220304297383901059549981194478198990073862864865686427752939390439880485006300781226769535066790346620676758364393298555917382893237654972949539990518242431112304144998309225387183311644936480307031067814808223506342124487814043582080582798249062773952864784114557741536841387137924878161886159771506662051608198978991865345071129114722444926340143396639525493629039028503367258794250716863383702187265116618743358765472090705413633568224263627180163495025499344852984336261229102344987425037201531278721984583129119209594600658103738627163453755119819956156061577200966369184337891588159063432604472566884478196931930101676763823194111729598250092380359957378123824320730131014639348255574192053247388166479443807077791045772054392792840028562124951611062598157162115127802333380751449260775160912771047330631463629350590656613003082980303652404743487602070329561365846000458509999659276104369127760609328048606325024750453499550764953856155148847095007170717577566317116077923003143902595856205111050641499233216118332249520820832891305279165665672360819694029186117497995160761753690384882031046272557100372918013033577819917797387003488728506168919725673260273093819551345017474038443984269855563824933801085189975288323586321794454526259836680160107873186011150509529621552687733734337596691872207189125343802615228819692427080246861487533276083125447713530384111944325524545338337843042133067911063798567887503434539488949590362973690316975396528188503281522652220623481477525978857059248806021087428005571148486040830329954236390477653385781036916661623411836813330806696114261141106049149020327048745246130005415155863050677040933122021914462259916536247848292127296583667246519033132630964696342699537969171412637672669748481976614952955368299818259905036593385408788573108235433604098156115330522543892595135125381641361424063103134667882733994950576818412844772801879053284109901142777614842445599865198435034879693942482685416135673233979915680750693178722066834362938335892653755157556084747222045737636370208323002468438845777417350319194339337896750041453494404605)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [401547308005922918532522605742805748696412360989853236313333503516,37635699906033354151454,92082574880,49016833681418294042571423607222135981365765549573871340427063,20203696715578226576055978371225402,32027385062549857802044,2416692306082340262381890443069,2466271571725911845520245135166,1393966071681323238699775541481266995042118,2466271564641497293737410828104,4169522296563682141103287572298,3050424501049752422387882792779,2466271564641623431916009690956,301058541002038669656856399,393640733710161,2416750341606096250388237948757,30506893365320402961618717065877334,745383749050159555478813810957275983949677660618397537,19554352559233979247999911381571427,36011990053599193241446,547623098324839,3981650504696469352,295005647258146966304593769,2476113429001218344078231377771,251482546378110312668206956,272039746142385536235870063,113023686512,468448596137841,2416686261453242209024809801586,301058541182182654751971187,278080538119499985328543604,2846466286233032565,94766929782,8608964318364792093695503382267157236914362239,580902482345838609262438974906587894592927962406184478929463318414,36750256177291491481489,110337496978,46773717312046046712997605638513705534516770936727,3356914905961772925892677568052401687612857852798385713156845814224867,309522645467146318597036007,112912420853872128606908587533472096403415660238829,3793203032468739777818262509551,696982703330798930958641585321491863443441,1709724840527343379986451813412339027089400,22717170354137377332263135847421945,1137534236876126803282324196905504900155884910036031487]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1346627970206723032886831633293314713744230198136489706275372262723064215224677252420524471867583050870672053880593352195208289853978285033379385888527295385282350692086733624424559829946228089367982354191880140617395934680554563198027177222784456788562544530800879139703216915523338270757884583967517538726444596550659365780492057946224530810967580403768079561537834137823409051788540889256080956932687600138276827352118056911757492361459605522572988340722170914600052160469426633566556404414872677877999746150994960741941808316864304638092603826145832422477492229777677817267619019401697400174126219276448611846471637550786129640782861362092374681245310288803047100123343604182049338816269414183725819271372933881452816501160929331152541116544298519308972520976572664980026446248548946860349291635175625250430850944018216545226879494494914126685996978936668229538486262807388976321566549821260009684944848892237163587945935754382480074365239546535146675265455063869392831147259220457090470780073406996563934653161074874482175606324109116601604682973311159143875187243895574308552907441674923750617048203147965569606659224706833822808209600464861317313272455751003551923906931884363115092389201437299115082418782916400618262937320626315602793633815487313745339473334272154862377415307475691999632797054980827345516148407850140489117731869592114610739993056884309504341427817525552729012007311343138601109628457087253132130966415030742230604419676752383647376165732164368365117249026000299888560203923881396644385939808509558120307707468016776607236223402863228139099928642869898462144968217422329084173017094121045322023787993782774772106637013192707259625518682817107292157889411592899217788078805614056481830123948781912971269045288785467504644652546876679791578287263496010917852312565160573495932353988284413184536971483021819355505286227195106047899507066222372939943362446657926134116782941435399627452602565525922749582705569646373214746994181508988829855568899199763606688072676518731085395253035281257158341695663665969673117346686000391262847879306100343742639881537823992303857495903045672582553028458057977264534377237711718795221175238024802306814466596557214433697815725783064476744147364935767050649880094949700407745949910091754900708206174093555531696551092046469167879110127269423478111133397272286881590136749669616333509989548850350926170688879090616311414387329349947586515011765923568492318074491248931440780821354029308869721331567080781258063183110456439826726053240591424416334148916353770747584806979275476131491070283562143466616438236616055192758029296196641726553944053315474093289444136491925889983207950408936856438691253061511553541960783031703469863074278466123324305988892420532521663172515094248459608860672414128361984321477373937144443382127396241788792972786680294016413505965158877015257359326848458036735583930619403282773400256560492054644)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1137534236876143166746162554587711680593435369649477635,78432322187941661759443768501097764874,2109658994280714175353414522899,1388496958548881500465190639003944322734103,20771653702083816029053481523877912,5983500205251256596993581983303483396162578981460963301747,2109658994280588074563848149364,2069121502376488532262019579972065099389302,9679683183549491135212634941420743557280864637,101553901350693110162790782,13737890662200313272906749523541115590641064319,20284846161028591721209543445682564,4219006047621419924979259283845,4248716608564269051576838265222,3405101791461775751,22717170371062338806881139237853576,3109856503267827194049862637963,4630230433353636236,297428516934245611226208653,295010370129103360006691215,3733781915305984529824146790800,3289475547184324365242490024760794367168278714273765286461867660220843,20771713134087215127826616226355628,166173703189637101787670385428721015216,309521907705489559727774129,3289510104186711990301615890604429341169106463816817001833084742080981,209168371443811052172974552,1014565276441685338994228146514350531288102287749951818116953304923002925437094429656705735165,2178964293225094007878031776255]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2877330571371611590370871904720871614439973225653011282928072645668815067570369883226120723638962659750435277054849911862938697403582560836423039902176315617856841267773702987082435405730711130085403776255333203413634359664946614724685613417412998998339344442461275427443928435623392565481228867003223850533934816934949366524594648619679198692368681040635890493489543195857888610229012271516735119025772129194776608432618644339090832543827249787835913513281022505767133413816594531097745140409102957756985937220708880964711751128497171531128188111239519036019104753859773961021274158941417763079816583055608099795210374590088368617632184283219398186464941705624839339004231377950996003978574729327555660836879639116134519055411254028049059256423430135857120563421243970483194381966820726476907594829645441606746098650770040772775062151869345576246324016504391532171864326634150007381656217990813866554112886212338364518180259217559734902068663511849896991312180205571565659503716376126703046159596048736650084596833763453924553565757817796009888055096497357203338071621651546192910539142705740564283701523286526491844605722646188774129545925974608042620900631290888052625045213306830918526147626773286708711323100528667042309073343360187417465891884679761889172231198739664222876364300832953017653020879783893467977180285949903456793096425024134027447466244986832459953871401907226935236002149274954647201811913921060217125234216942376212994907929950613645679872248905055159670740835599743000450330170647769338971487062341317094674856874258165134621107450358209340443990019647590102852614084419137674792899800542371426497583760525451019041074812922311727797813444658876623610628795256480683278838422927181920476616069845961532146038724402672832818912126893411598634846687351112931445094952107370753941929760699629228867233893260932268567431636385273899990254060804750930654824799995912249497625844851968344607126691507918509014717218364799626749371924610140305806653302919753238584172418664350086689983949400972247192037224525226993692579225714989776348508589464311837185898325690095782918735387235823503097313966295168775425832773693344358747863733680332161322272521194614920829919018670177856076784550855893795753685746905324254392584639796093298382098145638288484799930728662424961087631107245156711482286485462067236427984516938575842171194048565195755816986054833653511987456402334248947335498836617237353443693209469597692927649247856039962041802351202968400893111295805787467234374892578745405225292506204769735414079726288371940879238391534175870199884725526144502011108718492779241190519230824196138935890937144865677000442515323837325206229655624048659594722238994090672727589750523634518043569862824214546835640258486624013960390404447638226828001819567639040403881073149)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [110339332649,3119755196439147967406891866667,110874171948,3289510104186711945404285591799091693951908402772602638002837021858444,2386957563523451315283724343949,2535609509748563508814213520014,696979375635865440794415236090391373355663,26947666773497544256757895340628005861063200822969291887567019027913579215,2505892906980899719446921648848,2337513710559841927693408279251,5983521163552475221375506932925251645820455492962837404379,114634300124,165508440075380148787892417523900488426,220755286208491882551409718487732332457297208490091491342910166491436954491678,309522350427347328759077663,220755286208491882551409718487732332653321784179612135824323534884419075119959,220755286208496827100066154518008991270877255303552757739305641872607968566191,994193424526506046459381210124962862904556376701695890834203677238635608462901523949837425643,112487013356,115168025581,101209381870,30586745297279186931372672736828399,406488040160034805868588749362421665195846816487772336337923087352,203565078935115321175975588955089082199290431565304300720010150448623491259391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8594909290723502060492522994741158351094978287169270972954398820825513399169850519811889762465954639073922052440895270229962282426062676659108550797884214855679891906946832257157064195875837003867553622538680786408818900940943429890753771229371482697514679352282492797266932922900558573048124915735380198097992060987332304215906968455922111521528781807257040042127746219806616423748018121198747728602176432471505564968527758638859393192804629665428645152115201199292782801134910666920982216379215155696690535918189317707152173789563988749221219524742791485581331886030081133866727385472043530379114200770432341588394686702822681196514221257620072263605777250358739654620336935657516080146943790284075176382345499041770849847691773246210665392020559790138079660943993417011458025439275914123556184624525919034648052181321508737592574077467825401039693270316285185460593279992920579777772022686082390200218906869193591109188984656484965031424711071769848125667338340182074105296196144203704482034548783216999426256984633471415265345579740398942689387765616815003616410703342820079201233038017917636860142769556093134392687297964835822028524633483247031089689479372669091424820329167724843519723266408084019543667025407386421227433232152320263713221924322148497483730169108410810716067228582036652734161810117486598086615001168749124368243591659726461459236637908287029261827416836091516955392211759208143452611530989448192003130122683555780191528369300438479893389304856358853670657463090364630993224498401462495199495166018113668906599331759389061762397413446449325372405217561714214984335488829503820625157622696227609617063875668770684576427478941417396615840472048799704263928234394501147106024696128144655030149998774688562801112960917913328281124558145980191810487685818331477257503320888514953117474637778363076559807757837473797870801917557722959977704573453917075127603652207132249666199779947523890550890081124586529293644922626957084931280772482038746455378561227822791222284541102527882298358715934405571437136129933476580302195770976948414228668933409559570256201159269629831896512595845659529253386447775264162410294895327341741018843435701531306174026773847570034987840331435405497064842163646344486629708061803948988846570969747858287054819200018475686817083464870610168981211598542600254570381447427517172700211974433396434079456730445501663379356646915338264484961571386017993927655862327224281682091523495291939010921900556035218901861188228526899399712558868264254505161455598220918614022147077695565903117098322183162865350749080424153954620801283330572195730652869878439785515472618569997007283707858575703819138890731912098900554351522878236577562686364022196708575066072549535089284952093883381614745380548214086284933492931033591536376086178772936250004871487355250012594917704)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309517775202462680950512681,2535609512109710710468713061562,37783526058004213341433,114095856891,3733752899757895970849162534141,85080409446555293239122726224929234174,85080409416844732296273599627350252799,112486948268,3525797111177821447951516573101,49017520290310089463546983505951788457694421562515756014968238,220755286208496827100556541114444373282603538144175458563667493124948925947333,170161711675713076072135289223885757900,277818063226805817298431785350772956628,170160981320800461591939052975033720282,6277832143126445794399743974076896523640713732190595620331,4799061406977603544010983635978940195028952969507216684153079368654326,82966930727136152651022873265793932388759668411834327395769855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 70039229387868346787039008805624695323656657560447059007610095873795155013232816039170274012999488313165882586779728097835799583035188064479831338314873671425653573304622959926443326068421619565274988983403853258572558609702244524808388084783767690445198046114226370074351517158284983319826118090765576323411224414492708762757326094448660021836581804336085199044874151790816788557043788211834537604080272092445926799340369169028679257665024010226330195128791061827616745727575082639212120442181161442466115592191465158917924489872254336328684670878358007856190624624432401336785719562756793426509230759216742284922555625169884209285094580532844144236302268397882759868718890599948190375924659401573760934835070863481558409557948721649037224738217293103786933375929891323223507194135388041034491178023964414840115811858944478756912062993315942599397377642714261050643489267048373018344902496767116008426814383872053814417629448057493345354199123162284382329821726043211142477884103430586983150115601359002394850813759587077729295873655850190070704109039869041009693152335661591543943834335774959875364030844356941088373954499123361288722155606749135692166376932095485958921617639402163831572901479524902362842195673718503229833907453597957165658963058518260244819038081837127340982427610050748014127744955168538984354064108431417007657381513572515969283587002639787162118095485616195229413102183309765001679505020833978900494741875484618431633679628643834727872348634526246772737838033662400401957520752433448540769219725780636049942563969825646112389619442029050472648055973700749737755662821346065228636147600863399038377770089242854094392887968688422746234634571833902899616568136936175495863452012210553837466064901606424375614830202466953698436505998618564348420448250846270517641518618106261273688219647759396633267186871961312964584397885981646680490679515997470382463285201501912571481070559561950852585883848405007915837405786044489362162663871611510736573415561702916113851323275557156988921332065444414891960307295059160560403480781825764121624581166575813422299080196612359151767861755381328358544603071275602846454354802966056400346899067165152045789945595462678459198724705855147186344838205606629402435618815692973043398948708352654624383896955559366967716677444781051800730449310721732723722022374408151530865169611210369480272180811852444959605850128340165401861941781007924317830645273717799939173807784001032739168475986618093205996080377923743177205518381193291043663110350444513653593977139237755050084990451126951923393438381719016330101469210843627528502384890456920206082584201920460326603998472779903112831259175286485664114025466110042361516166687719644743446662370030553760893134293655943367810071987798207906394778054588312204242913)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882863,3451289535065289530661709171418929351844999496231505654555671297334858,26612432974071876165585884099518033,101211872859,3535711512562530955135843835484,2416692303573204730794384957022,49017520290317396971733638020542806881858002977614035677683395,20771693319789193640304440762834630,49017520290304242966223374508353949157530748614324838703111892,26947666773497544624622674565811385280500235910994994181022258467407732456,25962752021863400147132921242689268,2535592584787088904005767175939,261155133526665655663468292,95841591134,237277583079404843588110059891242180453,113021460326,102284042087,309522350427347328489660270,3783299521305122741461758975855,3783298311640982981925326921584,50021930211580884855902516984976458194721308442454221419782136,2047375331797450693488095628601432407678970,2416724951801295813707712208893,111949291518,696982703330274003277621201394612946411519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1670844979485742917218447625710408183538871461809781337609573629778164505563212235929002686337631889641847058418520191631841533147215076866117896827362414972564484162405788683420184227933137007373442654743801144420751988667223405925476057424182798421033096729758345228538295339737255246286268872766265499646936551957885207875991563332009456265383787387758727291353556321143162113756965803661110902477686364868040374605311793538500293572834982438279732338209678649703715480232201306561458221076279610353575500913529175604595163355309157861359877421158910465530701252515764062343159331444534614972584030959101535938766276681979468156990856694969241057481623887517861649996110016778576945404870643173192326640087453564593855827028154874144123470826962458743630347693144656203681621151714209164987723768293986902922123639329843726947659469484879081413060988309488322656745425883859356160449950481995698325398970006339849992726754821425817505946904824479888168441339940967871186074505413527205717645462937225172455283301857620379274018178545890920370409303292335222836513849858516664657448144679023212098785248722254185313920443211407591592319334180919076255103524734565534952614565602379400132232360414043973457296861330072153424695504964452060043508709062395435602750482364968089021462375344816128823752533324311353950735444046238891321530610317680183131795539650316024475211878141896496497831472265912042976339540701381356980472421138816249930732311248056930641514055379839755784451824915346771884613782457832068369226960349972760483736889177220076155582717010266106831130298893858937093826709676117017523891991190552216829918686329766825117059500074708237540325347341604703795631856605586861988393018850503715238839993579924491669865161436884270456579979133388999367181939221457482755172122795245556827805462434454889852288956085870545840117955515204902236288911040805194565804046426254087790632942266191315962088155472051811914772395864145227754093007411983171873240742258339032098728188902260712958423686653885070592661415356938203226169920476060769556013622965249145289887647399328054738428046168633792053432665415165914422883363573904674901511093436701315898553623465047357195315119069395503541733741068816500236541974420551755526815182417436209785668651168071129335440920717064935528195321860362409307083629989201567482906373139242781214817725951913929935885790605971661408614287718907250375943414185270922912524070677807132143198340764972059207204293298699254926233322625860868295245029354828286927460674215825381212676578207178811476175875529778917516133536484144317526120639690431321741582456251425894560031194525942359358394891268311877359440690074678415767822140983473375783386234720750735612691209885324503006051120629931166416351795681816436459630289651085465217115980968682878735498740157)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [696978713942792046971073328147257774088298,2900663432448319880,37339615071783410508177,233964330687431858985564340726730334669,730407738159316983403507216996373735576197839182176739,30992789678531565876407676505530852,298635670749404501880971749,302259202013680962824380902,308312096280054001072415209,93181613401333134115239829275640202555552254435822,147559967137095173201442305608042390000,1911588588438081488895001272818,26947491522321658899104927133483089431904327321369313458844188325693694456,2139403405146746744934171714042,10884005153854204227629551564664503479918797311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 274758178897732653492992325525373519581831048102217662694559147772422591858651671301343507348550452683182069207463848794419948619662374461203227217009038094040540399963541293614770905234286014875394338125583990690662556889177918918737011820946818789147167156010576389160439749016225997383524412869032850220367622251197638056846430149431124700933470311397789439734716943027560048238026453181900792471597978226608925981839396295237949326456733536210660530066759393122812839174280077701040202343811109829139151780009531925806174545421805572198280617909012854732555114359049072992341742480627953122430095740563374622694788659611441137747381829095963039961740631153333992748596577246145320596869562732962414336468731310858261249973115217631710859482710834485646457639513072804248113300172278582245085270738590540823067831402415842701731347447221757521728636214967514696526975865722845882031276820091088116488412259098425205868360518399200514090626128293078686437443962755558445955379345141554815980446690278240398582120648207115206011637647694461490351297607838257581705351463785421735123721307151237590034355013382433524314102997485493949572462514142975128718803198095173727327924530442078857043689626261043716915909200848514890280461961591969782101552562448516917515936938238504134924090310168333841521257929525517600811142447684882125925068719637498934146764703004246970829061622622689758778782257234808534569868485769756926594125700934873419196301853821827862840858217714262249200302155026403461796588890118009559276118197502390564529246662076749082696601243601157588235715743863086165390259974439130808431390845253244422986404871098223813127907124010151138861188774235221266578286076135025030805539100645614450959808418128371192216464394776930453347114765477642154651609000394166207247928930629573364130998271135650725348584062591903349952431478249071031486204986831403174647933656979293404268298867409856605502004706530420666584447248250714262402058279866855694705486601101202051795117607748743187621365483309502939851215305172661833188987108716230813131893523209549443649684096294809008187920457585483882803495272580081862169346817466490812614312552982124797095304115237700356160249078986328955297013176247765171110725539832774203099754967053655945319122550057511582353404270231560389680022237386228645071515810127686058875064096099556233478183863738808699297262189602211540464875523386532471637830616224931687811029389165329197349319358390171689335478189824852677114053800970624733132624305191774171669666163551156602073531615723752910085052539604039767546142735547850737389602975889017498279511575918702338623623653433266797744167244334688599707806854023250100407560968645634119437884010367586657486126953664063817923108366598278287392788411192679864438155859103633411354690573714112)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3289488712828334049208834997239707667458350263815293987116496338887171,30993433484732839216586597277999625,36750112053307322606091,295011697808224134318662156,2179001774795568617424694125069,49016220656264644697363377523052896233682491579565523830645267,308312834257920928134242837,30506001942105612290022095569297942,2466271564641623431907956597271,231611678348552996039385952737610973360425203154352958324135949101111146258974,110876402207,92084544033,1911591006289756746950906421794,309522645737434884141359651,110338548260,3909566521305735717,3441099793833665062,3909566521306522151,3333000191993848361,4558164037853520426,2535607095586705378292838965803,86177915437,115169993262,3060328025496574568637892534832,631622565933907760608991022519300987167281,144237546115305531459219388994568200762,111948767803,101211349564,17607122367230811089945901224567372,309521021829358088429118029,295010370147111160102134350,2416720114327129981298092450388,2149306924869202491183758713442,301056917958749768822235747,168167545163477209314014555199000486503,279293744178296237845062249,2505882025614262411804075500138,111947719275,115708043884,116243079789,3441099793833468527,543216461881968,268413411801764561581711985,413470488450011326327759476,3783299521305050677269577540219,295009779797257605868331644,309522645665377284733543037,301056917436268435808068223,3367343204000553657863777165953,10883988814982949991525647032566044846329045639,2179007815440115920856705540745,220750868726824579845074718631124096607473765201981379973147291147077042184858,4053725690921362075,101210301084,696978715159825763332973810843096483242654,80426164181598482944800659010314969760,4053699314453062305,220753519374912019639395220309278029173346139048366115812664287913837299638966,2139419128709628192471013139129,3733769825604958437173826888378,3367337156567550485514051789500,2505885649293406934004113482429,2416720115655457686389712921281,642530211840993306454961979872010243285700,730408836248021483981237376480732336155533114813850311,2828601454055203528,2079929089491877701312470164171,2047364698541441415170121905175157940036301,16772011605798784251467474087245308204904227534,13782715402423794739936708293865557347527172847,13738402495404286789200062148796603257789752048,26043881727981985266321210938630903,3060342529211794655077980971768,393664624468730,372358007887384040822153980,3477168178373075709,3477168178370847486,4630195248981484287,516220180421524912612188929,15701102248960151617407992311006613854944764677,2525703573944166763373861184262,3289365285722973438300498031404036432928043356472726897982944267510719,27585225974511820179247453560251328,8609094984131907308454216425767499300405388239,32142463828445855172214864188277598619804422017498462739014624,115170386913,44214617548532536998367958494418294905372731024364,249905248999749882156299366282108904429,2416730996874286876257057121262,3981650504697390063,34125145851398081359767137803800860895873786986284153530390917443450348543]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 93934600965158597339456754532764496350135725844416293633770753651125529372724228869575221033887028520773721480881496295622555189010585240406302897152943063264825499010949860544692600127555565631488714543641310319326450075698698499619662206451023694865897450848210676326402902545603642594475059425716954256510651958881279467791648478700456206794648230094422289954172766055120793549305612940654487645640710994219546690134036539478216386600703811926406639151783835481759538750221012311607556410381123407850167761188612299742556243401242120086602122426939959125448937311499740590393339869537313475453511504895174989155631705080013123776040133477839069313652161337769667859970844547968981359699493534634000721170849866272592421713975214284338437220473487826761845894383041983891096515450501292857794514474651795766968719725047063997244603866642667810376541713408173837447941781770127207284453623489089811631908166220895154040176451426986705789618929476676321504918774899316648221230174476118465856798658581898244279181830605362023937780900955005988065995331424835976686000809525003239666990451598576221631071489428139010377619033736620508362689414667444079527140053859711132519864498618021170004807245861931378536870370690807264520131566211453308975202526477468553310655666447686021309368392063364966281141199529566634343084818183602751789269003431210079464838153793450339332504044254667849867085940090343202846546545654359536723333423583477228567171191410312879602063090011665961901417594794323764507146846165227167437949000517426041471760963630668936860502712988863839434563313684195932390657872252928452974071809273746555184932552469729257439133734573911666695495084341447067083962581784985871657578186645146520853467155449210693410209212424462201826947877216015174972228321684974833581135301947638188695174302963835886696268246882105443337940589586876581096742858434074890462534313304981966945650942962882504373840736748034903383438505367991579443398365554997450849783500619991557626938060963154329513535589071302611162816642340893613642528987193908654436151523242135216985435070298166284543587291337757264980481869729724755276722874089928940620344818030048862351191728391429466205924555046438845025307237175600341355645108035541482050573892850076682339588389197567494155411072267191379165629320286199330461607287553537476666332734122151639649801995191471250753153843045074181547265671758160781890042019931539781641854876739862053914717222379016816569224188331168905928634463535359721042998940572210738516548949050579898858179134459176120457780117735316254245550076895799112849375037853663523787114428236651275928238675559998310617436596584600627004848870233244597667721012695919657376520037612962100092711978362116500513065021541057313743106544846023498878177618766748292012821836822323551434532660386575923589647831051638919194718894186924226998624178197502067108594353806883306738527678861108876162383781530353282213255262030612025289011454525241128530740964202259835045664585928801974122833480787081359920000943108)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [220752525415588420495129130620363932778962901349274159474829729848583342302217,3723869932510838033847187842059,2416716485188577976767338161168,4053699299419366420,110873256981,5296846408818341139373297430597179065672360361750612812840,2505885644570463920013420667945,249905248999749882156299348689385989162,137396408299465830804906770114369660721789988545581,3289411365475548336571455830412499907044698956855208791001687000392771,295009779797257605868332100,18554916981897254793004451798469615983517803589,18376511022304555741844574881851185563831673928,309521760131528172884665417,730385812779793381319320751085843755258959644644779169,2386991418316611182935186613427,3367337155239348846021986362558,33588541916203553834712629387076802,9655298583894582734454872869577925,30505942512520507894589773817062598,658861771611115520670695318147372310734053,2505891698350282044397877732582,14814451207579524333800422583205280225558324086493115594665082655472025435368803771664,30505942512520507606339600282035473,20203716526244156951539152937067797,15700595839005427744202406401037645546200769816,14814451207579523888936617997843915532024520063250953829938115296291442920855729317158,4053730104537195815,18256308063624138000538945099703594,305886274800611404637087019,388074043542374220093334828,82219102192493999659364072259911539739536486704442,18554916967939630531829125529330108263934960958,137392037848919196424077064078554914937879530317122,3289468965166634650549003421114860408868656265934530315200467028288841,16309028360062847708611617916986698,11285505689019094590155524612321889694385317201,121359984292491463342493058510206708347642482200326035139182832791442687125552041785009562,2228535088417871836494957094301,2525703575124884535462131934622,36601799413621196596640,15700595839004940887106279103445049787653006756,44214751336657546254904701072060018569287255598503,11374735899715272073752553848374835146111231403,295009779743183624014013869,102285092271,309522645737434879845344688,309521021829358072054556082,116241769907,30993433484724132335303426693506484,3477132993998235061,308309292032646041167406519,393664624666040,4053593746301658553,162183341597361016073694783592749639099,2416720116394120041085702022589,5709649615979126968417919646937489232439682494,66718356938158016672117165108027145555493268267438508892979542574953131449945952535287923335684924905,546560607759554015121820389174602930399329733500713615967095866702483519570067133645268118454745394914805,230706721340559081302561166377275058161317777176000322419265132300499022915071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 272455346202911474442656283745531705802406015566273173160147391914375243113858530268979129547805366444545897143766349454419950144296350622455899446373438696174479762462955131219290464360091654171602194338625245156554645746589607632263486704930354280278270309149939576740882983207845446773478821950702063258875719088433167640457480487147373744074728759950397495261989703566845496539515401410160591359074800339169125923446345914501461841720937583495268151379153103907759374332957084776381508516702602618497881982119587237891327079613975244310785247851800880342929746669129566720252024600366357482360634871597050658201226095875063489435976880886065276431349773472757424812132185033682402411645369944936021435384615857877506746572509814975329595190359261250588398461388868107523695997322402607535041202250362330183824766753861262377489718335380588375953898438029809085019413523621616614352591178675531136350133366604925080015760006491586767489940999174294875122703863269437547489726739789155748672324156068625019105941798237697422777834854122395263615679685281127231381807211927593421237807463991930049751356776718233844139713929794382458893553488941592504394268806187142624673264539042839868809178845897578750273784342146915467964255105178378323731345553742145714482245812880600120142681998141794287212814559454778452729230289699012109126399744093239988248345346455163948843580724891277018199667070173472747359482168426687772689794948684329982106632193074684021888529745940143118934476432508380641764380847706805894814172034840984508181760172237553258704841221719693696823074851466322487018359198770461721161083869950798815106710854569414374092904561612561971098576045185328330052001615002638645950779433490982187277739100615866551109236214488104970645719020541789985655828208954183352099891018384781962798300591866667585908587506197269304051794245036926312810882528691019114980679875933967994250766037850485660257667678113635940999635031612862671810909770305837913317432331432493349532481624853567389610483975173540780548921387954625710545785530361229502136754775523857245151831316847980694515457888111307854427688442102893528837476643828653050643293273952023616604364341389850914571064447913472422263760318756628659479951590187364115992341611699620051685620053843830772581668416117306472302683293543138899354877454564986851975210190416677164489041340842306088748808164942791657165620872985988204225261903624278626038045054624836590949027247894304065729856215166364649415787864654831981030676541590087399296287432746376449851197432194308215323582851092795496188406086728575450174178978502910253158423561213521621620311927635659192121342736028776534727852148666120208897135818784929339964463456910262330900063052521963180276377089513707997452502359489528686078525674950369117155908698041907586448073963332938451888884013940541290667455489116804937947416584263680084773066482966778172737584685281483519799807816676299614849983772376187919698929)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [85075865770822368599975559560033871572,1808404688425234849726520638508594043885582008329226797544286940198948440659076853,516230216621349077870454547,4110115690790947402684741461781,268405146561409287078225741,327668424648527,368635609627083690170812035342126165101256112269352344244263036773,85080409288095339661941498308821919652,49016882583567067639218265889534317253300230794121759437268971,19797969269950366480689589485348847,30507289520649676335466994892285938,10385792148216774822712206363863031,15255065550300759433314986623613685945437202429,111409932286,295005647150023187557361663]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9667247830641114214305891505501606173018310954119986813923692732590756620125664274420605095664990414139413959917925710990595182991002611106181254349044456562362039881644698947838250922856004513036815089661277778581887094451632305574822340618880398701838255948216465316233015674200593299193869025826010991231221709918983989339801075546338118868843205916524868814709997437973620261684905578746782956939713915050176631935317921765970252391870357676349571908149394792065238382031485272587016399797262164649408682635662188041432878004853662167892035420770613595215317955220934676523915377307433321150699410547407286330528579036347466702470023786982074002218536130695081537074496723613736108749302384386720901372334512221338454232364977629923961908968660363059644135165054207762944557378298263506135497342751954681038125590839926177205663365685714226449768413027113989407086399806878747084668311450393375845372733262243996565205836723205755491543141838184477133019129214724962472097171423038777082487158341339100674446486362526707040877197869089270445043036259400644923582057078954695806696184451300123408262487639816349273095436777452655459594463458153508749522799448857679986238993886795756924782313792680597034921778999265146759029831750872132075053660361417888511444909397796039139794998930291094646856040732445991526309743987177941736053443177606614038885030434219537007094795423432589273667912716509186981610125679744295208906958810726028058494601966893004983639670115971046040654847529958845299551915002146571344561420358824701413580369994335654759481860919460299987318672288437500308093629582465356649848722797899736754275199412362214814024577785753290880793741355503581038136323141165814004523122887649567544806998198945320077845334429239895381405827173455666819286776900295492055144408348043313498357935455256886992229098713129050758188612899452923182266970273593513166440514862898900360015291824172953448960002990197621924645062377007033276806917664556676527791503674134179047060851880389020279318888350534789373236837064963376054687204209859384439028421417577852227138513596349218167265242957947504628883670921798961526829825150745225803678490080858864904829901671105004816954365050423105872101849016674736375901917720696606551011099627953059533243271694484109294990902803872088414113181592548386543436703699096160025868477679621563134623567805685122615570124268897522897108599403804871831937644779395049740085778288377667692041832998118019396345970504694516718611558452526433108329178511364342754867998171036540100355849749269003391702066823660055569470481578577867924164489133454302444287347487612680530914293049985060917957120783158368328270652525082762446334124211156490927502873970016467419255976928368595005438347334293137547097430815680904203777644533014000683191238680130180047975388844)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30505982130228542017157719531497475,3783299521305176830838654838788,18256308055154573659469040882067463,82219102154355119548307795692255827705669748402186,2535602259293131199588933609484,3289483774908296970910701751893946192216626383296371515875062119180396,455773889440793453876881518,15700595844987602821762966568130478438345386097,309522350427347330101258354,658851136975565636971691910924628455467135,116242688128,2466271568036058414288235178114,113020545155,19797543371422103634332423969351828,20528274693979708235415436524562582,368633399008395973289597408859972888888859978972643550886858565783,4732879069216437424078143714161692257453556642073490892973,2060165571225781357523743844527,15659604967093457588579049094686897,2466273990020038672796010555570,2466271564641497324523736410291,2466271564641497278341832091828,2466271564641064912986123675829,3356914906564301039913463869292203917157602870337559085412567313164484,854888341061520011152530276493108466821322,528176061775805916302382170417901932783820,229719520333741153487628493,2505856629907692962595205687502,2178993308330280545306609068239,163754921774399467641309581929768801670591661992518382486051680227456738371802,57370853296658085647631763756515524187125954783468,64474616915991932551652431732943759611,628619994813569410913279474578122854447455074192599293,2783002856490740222604595636479,15118200708748064102594443419990095850183036720733548687002128831498081269387920451885,166173703169757516606619419363525044539,2228553230422868340097043966281,696978715159706898119611463301403809294673,165506411576917374084186690055894608213,2535602259293131225977212676438,2466273990020489103136084240727,308313423688925805147924826,3733733552221550857218802985308,696978715159736631650144885105955707693405,2967264594893384875254834011742410495883514442369991158129,220753519105274697523954878060173089299860523179403755921457461502697139743121,27389418987837253052310245352119535948839000062976855736137109554313439687,15659575252904851782849830404663752,220752525253800759682769487454598036752388961896568474856593563379249904757207,1808404688204500353861741749631303636003557145992116120941534463709561981869042139,696978713618332922894503631139159767919078,224374120200083077566565350746650273711216377827529002615174535795719511779838,2535602258997767126025513445887]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 742961023401128737413611091488313804208179756368085545026409733672256274392172899737730600658578760973766036037270317254848985458001119956127697564044286148518416901945237393174641446682899386947765566049404533533500219762533834590793057744446479461074610594614763232190053770762988024406961510249383209837982474139243298155650433618031006960687811140116163359425631527049486234365811350093284230861067705091017319748916825205771574875344379351578114090192982641659097338720016088733294361629859780935430429192311879042324682396466298972540950123076498269538223306514144524460956695115652488024000041095065490753046170040753504809274624666776382744635826395418432563323670459987235926803230274101899528540841917888310660222842624370257378666468847601695600257135482185455401640948956771905491903603366334309180953873122128707086423613934471660454465367217151136307565953594589841315852933704184035637680478548710193555910473656167252947183780853149046552900138918274942029558377855513071868103910073791200489030523067115084451227868902462392754412990015864015547206275973032008873325403255091135523515221662445717957086135900736758179730959677682061644551475022489827270668876582120414338460073712574148075233070501138755282576092670686543005377231781520816748841235816735896072050664958007418569558418512955634834092373340672056542492725622161854943576319442531766707007424376332073070533665177982018245498379662097801133500341310609227268852538411744283044998560358137717191117218580877466407058345613444207292977130349636663930518723055375959668405303716308476905058912614341874089691579481665626570326142102913207153815339246027501879586260845682110660587222236073905927065230600157753539454194761233113401900593289313513398847184707405620422046479740063186509390420773382711834832457982329551931929555523101779179196768215619742100264891952884513633706335035064281478792127714348923834538603485464846006439269955275442038972770462172658010037742696563668493747079009856720412920363542330510168551311257804551584193887364487289901080055996822096369671634217869594079817729248752701863060607829479322166337362408142139422866161025141874428135905171719387193701196725381045224190503917749509694828024620133657731019358507969753863613340774147821401542797912220272183965775509498075860032672270218933451782992076893210302877998560731691248502589439670752943996149417440558309021686162426478105549354224057436220751695829590477124492735791323139713540598417968039468125091832846363041722454484416857346530080843198896768952868374502060928274254608607688761632861667230827938111661652677161519070837689900347693326071789585195103198184293748670805914928511742985922517883889021259598737755548707360644806892735649429939482317497865370581767147468114076832527449623910619303690699498593567635844653685845886852339218310011580602474665603237581767456306654111619470924058350771650757050159808950855535094891221172002002375180968199262140664818)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547211888898570501185469750921691437586031192585,295010370147111160102136330,2228535087975149991943422388749,162183341399226535834096612126114097687,27894305572724049226271,11107110622447792616764323315537388007411821094,2505891698350282099383929154087,1845483486611124631790340498774012836486253408428084938468249737783663914977471064,35569466286038946720346,730363888783362451948583235328658467701169152082488183,4323598591941192572,18256347678913287934654244387072895,49016907256183186377184170090533831206715282376752809678351269,1148890979368570627246405889747279896259500,42186513199007738012716960768879830607912299342483619828083634,401546504242544907747540163092784931412694848534395613981935184852,220748328439283765375792385173593073250158247393582455192176562999587611388889,80426164181598483535150519161618836442,42185973751597887160077751101282834086870822673546561656073179,225278745924209549779069788216098756613376519928748573375469668300492932525035,50021930136747616519686444378452813893185247488056964646841342,2258274672583465805844463102975]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1708356920539117917815860638856726405782125839261091363034066181288074084491053749571802350461376023836982894125738999063467700156268558759711418548792283194252361122550182444926635483317079823425290824695995814735644418531587580512733070624403857581383520921127805540811911261961532318747283178130567174303075066518576822771708455536997089409034977659646276541875764010780271731711665143857735984445904285728780972298058411225286213008511735907340833433714949013251889635132934636448643985320741314411086269187153636735694931774788443440515462825091965555295191570132858586342965096243663993433649030686330343740581297861204395894516730168060534251862414250420387862110622178548373632595349104857748919866632221657529962390000940936613931113655288513378606310564187225766678745736049549081940744235406208922715964709024761680879150500996697692347568526815515905901709125515525706622292799045593782727147253630319176916835288526742882393592832633965037480589567568654608859761781436089965916256613538864554737924300100651949227545700974792798052880630391013894631532358911653288162089845518666898425395232416748579139255633464142315958970222766235774002029513710562113924933222283391645246916113064072811676787782270573295905516231407728245071465234295423586160846376958414434068175189100864340038016277825911623045866424230911244760136868830514437571336908513850111993206901163000332414375226567591685575843230169401577874396165040178696475492105709623582911682836679627957968231125346711127074549557918846150947968110015574871393572936632301845492751251748139788533789604380529130527810578629112634731291673798794491278681849728615074024713665888418960599692754764326033397762635659244708637239741202892384863771683629622643407582133275149668340706235864908049287883978083662412011591051023714801009281713233596168878804185001972206800605579696381249145962425785754279104441467439208516487542200742260522457823767252488702193520975301734564931141286166841437001361027513581623627920199511668059350290671467934907772779545422880190950730546000123381382405135110835182183508402127089643893873993919814932831998494323061205695244479978752498692915375292638170621015698301088786685915940512131784910421988870134330334184354058773616677437755142567137124383616484824193788817828472878565161425523683204445780418132377469835574512143556735730987750914837553974703864604317670260697198757012958750686654109488336436475938927807201223416837181103565450995078411540874937428077352249682350261734680485514919451564081224107405480813033046955020333067512162888898859134065996597400266994253364472446601520554433145896997936902829833839042642682627744229291904232502152571980404647012151361605365478093371016070206347490177658698287175165368640103279137739929898873679694285847000404766805587939797790197997055030601707319508294005037880)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [301054408534926234663267347,49016907283108796417113473448142473966606432658410361380809753,27499846914578169941275819145254272550651775198176950690967897956411911205,86177197094,79295429775667598486900273818659216851727010114630,2149306924870697941359091395657,1328558072420690926788219520380747638811804,2466248598445738116050577992862,4630248034129554591,2466248599036051936410014198944,1176158104351267937225403544191090550910119,401546504463332020686580722397201709092323083222271176865550216367,49016907283117200185381635214301812653441631353303900145462450,50021464258107945132434652188243437518644031345817591366593725,140245480879952466342168472090707635391,4125695326173932736,3367302095947641991225313733825,2416730996874286876257057123522,5983536130425367766835511132771233948543855438259376762056,3837508939079101661,3723878398533872664338930380001,22717170371062338806881139238251746,4017683700299803875,2139420337929748923379275771110,3260977809439730921,78433863750121253229365445259921337578,165508845783009060923389862553092304160,309521760131561166825893154,1911591006289756746950906522915,2505891698054629703074910252328,261158970269176840963730729,1938413869772337208350387518335600213241133,2060181287704392399250813889842,22717170371062338806881139238251867,3289468962754805272650130785711202699093320926486482238301440726838735,229723652836803212342013392,2228553230421985696149980949973,90989360912665684586058789718990286997430657494500,26947451087342591464249816176734347405741649234969484996186254180312821228,2416730996874232716510878117358,272041074722333990310555119,13661021196500741143645394834379050923553835566203835074114208575269404476884602465791]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7021606918716164769445008083544183403358205465289287876665754378362005756012953868792126120688862109238460687637696302467150534750268222657219480349177463402539125621493807334184955067965347213079190212516664934519644217263536282188431396117489666154408316086537388742537704133315323153593581134219372105628992475320702899173607814139728530503696573044007449941231953623338420834509673043415967257736254497974814667843069921025171401702573670535968507933051735696030611326843961185800281697247900658042714711781525818194197245267942953196030326070176815354283994216432611332451517295312742814632462191145320342954405954108489549017931115882781198177852643020662144667789672224169412211499528952171762632027081394407028152191589123230205832824080840759905756612596279576862020315237384222270600242773277132804099115604401639040400081728537044636715106821188930304243915546898749200314338112969106556262955699045670238079317289008059992767215957473356800410959994625502891606002605374431784388791506728841551838103189886832610480508885740331789919125475602411170741504395783438023998614645419013399678910242454956643613325687752987372280932122184864917355980302109931919064919738895645470683103452273768698771182317898246663491624852087974722127319881932482631272319136104113471056639640396891766604216924764949037147739585264590151825904631672688162252105374331987379966867844741446344223738679764177318612526901990345974336564398180193677353315199756680652274054871103869728238488437280648013333540582406337915783131608540875165916146298578362686424334826699845604631461579478972949222237942396277809920282521094738409606233779397935446144902809637283729041251496460561537269346817195577811299276195621693727746392467364470461142125980583249646268969998426659797743872120614357758684505719922868816271232030226261470767413250681978199585583539875186588527812195713312736734690446864659405684185188400657054375388834104462928973183901665729320357167490952889102667940506679987985037258979112061728572841270608093817160049478631144626114525429367218197874669515503045111031554471727666470310217222760711817488305445905456315805444718500972457700109278469958014301015485908862268998155863735995691587180365561374884288447205597436283278119647338245968632478592401280731186122167411139664093985614754865219283933966590579533169819752513166629365915703483715757341524116817169475371285141228132934583022933095604876392112215581629876605607282354788885051387203313368321098807601774281677326788804896540356748362216864476263017844228697817513985389204767023848218398145111030488805595333986566180466826640942468728396464445864007190840577748949607084215953212945562489003077124339314777906638450504969366034443439716613808622808474419702327454774942946223825561241449389070527922278204951804680991714886074611936054522387479446283607570634733296279779329803784718823583228459002208272514292914356)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6204272363377469660246420330176442505155142848585092181663,2505848169197843091267099700897,628620725876609398846064469168708798559346029515910922,64474616915991933142380636037341392656,4630261234711539473,3405119383649791762,14686049306118177408229581032959764,994180990473809261746659765669797796548327156398191535478532441181537296488551898252549861375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 880987122897595892263557215180623447930575158050415829891319023865227864793656663460688236922481596535244548729164689315702445505771891083344196871412894950862525855823397974301225860942892430139755267935273278876416530716114113604719074121771630584879415190598417940488365849503289750136244875865791057404479238971792024903830453752092353499618487160020997275112929787067465496063411749610866940876269943132334284936300704333566059771570066649223008782277416488547919671942115097604324354220001673276562921825482843146778100214316190237186684663867382989297364163971488012085978846150092175705828971686154730504661441824017414085145496395571538607581400879229202111416826305437622119679865561723201532620761829834435555983326853063163312208365990823773518145661576917194441084126126835327462329426608795946376327328904677827807136107354007402775176689083582654246532165414436409240024667695481719171676143035174868592927029094929854361514472685002658955651724146840526546809640381199632011982909650426322434087260095279049499063256376292600917494530018551268664418654849309443833725284609956298015729976100542351848481343664298976888450190803625754793079838625540584060689953939367515963646596244317447024238815691059817469066771987724238345991891307038503314393579064948145719745334850625058190598860403623377916128611346881917404803169690029514178761581419290717226526305718018168134210681374679053337002267618100279504395409668720084499207419230438331213026522587886835057481528722108463344711359990107283425934441239180315988392823945969244257309791712507872153722041526138319966552847365192634725416284495680610132145352828259763827313837425046486876215254067147771364499097505001004068893527499474099511071742389862095258528178979504512891265445660750939435111950288149610360095806087108608325376055725122616928300991039059650164254841765221889634262606685451832843774388168005730026657301376309014330012560777162121513958039407235491336972896213052984279677520185489979232852655615683864405999973303891342317703387247938084170010662906591602060636223917904368590736525445512317494308122700136131604325474948868013017550968184265554582215796695097030581547422682411275838135114949419289058984195670264548753949671829271129865400516770325313405957524849304539496659918639603824812468311326998918443969939957825671804923856879090411012840965813626883268692638089560161264498535446965052638314717239182234615308708482006701652528009565844936083598091925954386192577754259480216048854375070013981971138443847579496418531417905536769401439619944146297353649357312489545171947571320079085592349971059237359610995399763163323978771721092605992574797099615340590953622920151475282692488611408336015367118528196230542902691019922097927860122318219259173369084325592097104184035857618658902939379210502311295386328274235284331175624484)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [730408831430581343040282459121959036716525822652100682,696978712888096815043700384670390925537355,85080409377229438570808282338099343437,730400430249640710677368736436504697415546063014211767,3387150241382492785279350124728,3289411365475548336571455830412535796687382807664227667542474152521938,4486062470865826003,551988664086741,3289470608259190786718066569080921493700405172598874810572156128375295]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5713777494483553570361670590934705843413836281486045922599809594209001165997252123282230717494657195306388629217273956290959242090180760463623636168065769035639807300144480803044988211806805814535895179004371079730611962706815764230100629732620925792313289818583014659638120670647236144561872268986880001393859192153419415857071238538193255681130079130023410710797597660973410880344056219076526012685951586096636561929384035750273335261115917804291484441628295038099217999390675502778596660573671033429886960221158465147121646049432623367236578898945727809854356377880459426038575685032499829907353706226113947644498809739467908606257912239260800375586237622901917003520217747904714849600789453282325304119250498367805453217832623707813159852044736231186167170632716142729078758545680927239855698447864676509703651146280161125320369378159604105667977771971522111414700228821051275051402391719601508302745856156656990784128075200082841344318686953742624705721277215559161220235862051153110161273874851695510995250147861522701385142894279941552503271934543058024460640081881222461613689391265413348461250301523237388904838800701702690784390141716323871854513129792985342653508838703613154864795675074441564913386399987959147211253611878320365241798388865231860272050817404902568597334802559217454768607746785088267370476949152193868496507603366751607313726879255956757542298506930530935047624557837673093701997320143031312172767179685997628552950508702482502720990488431992854862642949861559673534739903594038817347434674560063534355830977376598254186061222930314906280906015453625297226242810035377997209804134657266604056851919618436866881641590488547716482114643162678851961208019460787457831846802142441228136295393505529021215564035417574315429934985936733317036836084796092510348617668147657221332845600716318329101354566276268334366212906273108486281627874096512084793832300367696225193840990520696650409274709573127604153434866119507340651074444637363354343956525507701108314222392006022541402911394628637675389038763654059129482707640734484281306765804072480900702533877107514210753177817875187159329227396069669148968160878532099364685270922734561171253854246828221667219885779269492020227450520611214688681787434993268542420787418248449159291004109431689407212292463613000681471502912064470470832927726335674205598616850191842376984494741314372497622957210886627223431308317421904949229633288644295587139266214246576131095094911193571533228761041671974928863767321103662401540277487861235633446718888306245305413387053127027716502476015556325684827340620928189303032524493653955887324794800014536464848332220035574767378650050427833964811045976994979667728871390431888622011926929982791657481663365627989107877892858578408684817564369892539878801613521917)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2505885645898683543118743745028,3405132584231776875,89155748142500299310129789468830379358051264279349,34399838300349620723728113476449081,4630248025539621691,35274390528624593089340,4323721752277726013,3723878398533872664343494800190,3723869935315049426208776008512,111411508033,19960169131705718057456368527979333,464033369699142,295010370147080373776560967,3783299521305050677263940039496,461828554846755164491035465,253902021312825652406760267,464033369764684,261150115777978264850510670,227301668694507496554771279,2466271571725911823529207935825,2505885649293406934004113486677,253902021276796855387796310,2178967920740494672309856383831,2228553227175755047148752352089,2505885651211994240328923132767,212689218214041012613627259220384559984,168167139327118250309228221686038016881,110337110898,92083499891,115706934132,4630248007016657781,3377240671420984715371491242871,4485992089236026232,1355847133884812643662615743509768295297917,165506411458017094789034281427580105600,30992789678532008598214867998978946,29517763210385475908483,295005647204103766481154948,4630230441943577477,2525669720921750189614031713158,1377625204962054981138424988636404317827983,17850659854619059009275737274332048,3981527350535795601,124972127893364705967815209285264568880633238729619,268414002115584923433710484,5709649634588562268607797672161985380414731161,102823146394,168167706273830821572112055185643942816,508976661703661302822220706,305894244658814945802498980,3733767402735228284338795328422,2047282288190812301547500559860902143996839,2416735832577565314980130698153,23762162853617411601325,56248814690051804754139469540491529690225484374911371261948847,3723878398533908695342758245296,309522645521213707139396530,2525692693611772204102799373251,2535607095586705494855033205701,766340952224822515263223174179392954397187023105471448,421300393930582154888333323439191995272276466499614940223920681983]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 35184170103897771160952946424425032701689736436101943327810859991852448437265608066403602538774815389316112379805750134649048512248028706092270554108430658907418492881780795367853569108753367177349894368356644539375486216263942240869234335788286381517620434131077826201670445819489682478063757673000150102202635357460059557727543521782602502909634523938840687653934647768827367820391112935073289594678215838077568928314002886889412074795592353211926525595118913568805770789443934477781300418818784213735142190029871986324227138750106100722777103611203597365108137829295563335410860656019940851863088528789491560732166032924122980103272116444276122193556887412401202071434736528398425429050615175727877751786212948650392621407545536323318491470274119184258849759717675879212075980987562957783465955509777319166063210664928125719296731861540764092316921648921603708543389874041141620328226224686684541768999615015994293653539326264221051218763770214686158571003929216663504321630174672186547661674752489288778854986070140617726416543833532551080526621338482831283734967537550862448313020409284483859694697642906152607955841400006359673448347506315365821190382482681561338731086991635133780740813461315192758699444377201989755072685778480788792027470351876765713197415227578741821307071410700775579444525428911233912207472542495839625554820793076880098774788290130943282677311062883367601671930895164607747842402710258555084304356779493469621358345575843145093098498395152753391859184877296413770841284803266758106377573508453700797405037295666079473196305936977652212876229164851863551269570188701446397319112583795790551610801538012180787851647348688074702930748575592449047708530030893555782754506283515091651118518615215088932859635009305482589563321485291245489790284749136936747218016371610132037549378075246528727005503696477258443583890919895826402629180206709816140410173579848500895828985653149573982847897543718792530824399987787475345143015352777997311193119978385564043276541136371206316728150227565405746003328428283776223089580610960508148192018435735864291846555997754420190501538415014635817415004286364541993293657849930006631917337879998471666785294006986551600097307791815917026078702621696170367987819962581486765463472669855691405416387827621326600409974851528279325362887861610787042182527809846294533806301520448984558055538465775766696668469768404292609434104874883440658750990692953223587024328379274435769662611818094466273300590692306796689776766974250404056067151140104389904687212128519715373583150716830132193111499346338516012234660245770609402484949201267021843447987539395487757693659373791213389743206278132972589861608071625475197478820220713278566733555453198941575738662879228989902889255351400285311730454039909081008664446861029322240410105054684165787115069084531579354723560558784694727416115306753538058932863610410039852394471797241350206223010886267380672150750588235734026962557464472807541161614694143034324168667789243390179380830459695869345808)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1388514242407287036383141934386240308655121,309521317409670403855234066,3369037809536087059,2179001774795568617424693638164,295011108088938316237157403,309518217924320462598321181,1709682968385013881637836440909524742517792,1393964742047530683512661645053355975390242,3909592909584806947,37340479921228655146022,3733781910583041524623104554024,85080409446555291025315261403993486377,295010370147117773818082346,33208156686498232382510,4053593749522494511,4053593714894320688,20771693319789194306929554254902324,4486128434318423094,3763492480381300687475947516984,295011108088938300935812158,3723878398533872721521858098239,295011698474836061458314308,30992789678531565876357094137902150,3783299521305122787643125904456,2387020436816935488611519837258,2416716487550481860120755876950,1393964077190173596047091837218573157545049,291385068013400438760289370,2535609509748473419240485958748,2535609509748473419229479875678,37635573774458804384864,37635663831053085717606,20771713134087215055784415351223401,227318677565578017557153854616320652396,302259497341747723753043053,37340551996411657499761,301058541002001273374520434,35274444571820121535603,82955777140,58490900147502390790198005455852811382,3723869934872273547238477411448,696975387951878086046353748768245974447225,102822360186,128159419940173977735017595,114096780412,30993433484724132335303425351332991,105503634560,864220971414657,582745994704002,3729330174547211395,472846642590852,4269801720039978118,4558164054496523399,20771653705711036570010122649646219,4486062439458419852,20771653708129330787032541903139983,22717170354137377332263135310558352,3387157494051966750919270118547,302259497341747719458075796,58441194949686898078869,5709682301696516845443603174216382146270606496,163513948826715592325604758328233833637,2535609513438380744113234326697,35274372424054317790378,1377623212498373719080254356883194757395634,30992789678531565876357098969740467,85080409446566175637804836508893459636,4594223630059451574,3387150244924393752633693910200,265991427100954327112660154,308311653612226236653712571,16771489001211487547457920033072803054536635595,2228558057861086761056303723724,52243088962916358272205,3723995678507222218809292895443,2079954478262363281442927654100,3723877190198438995841274098901,261155133526670056931210454,3733781919438559667073520121047,85080409416835059856608916077070038232,3477168185889273050,696981374102783347463882910898697907352798,2179007819424666690570567660767,3050428136091370625695795000544,502932032605588156948690145,85080409278156758284847949072724276451,85080409446555289696609179166680167652,2525689064472805861821340202214,2864621454982067431,696981374021653717518251031100181190554867,2535609509748563508813944894708,1388501613280131897312077593726989168686328,85080734133502651802055275002784920826,30830530399284500837738250574935291,120903798879048162997318911,10151624649502812646947296510599351873090076685807850239237,2535609513438380735317409576213,2416724952245188805322018010525,295012731618618159744038368,2535607095586705459666366150115,2535609513881156660471224088039,35274444560822589339113,560817236555242,3723878398533872664346716026347,309520579431803472500274669,37635916076618324096500,309522645683349901532935669,37635916048028336600567,6253339164198836114065796440585979859644484017575598568955,3260969004756776444,37635663806857926161918,37635807867068273145343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 180698906616175944134916456669534538689074647735664935040416164033450444240921479732955188048283609022038160515033374749536743708590164411784405784251266200771085117425662072974558826071461176806849892760500449820780919880652422557899676235177385329398632343874177016012721889479420011790588225880801983659057828255724270018353203355289113755065486653473994368901033295519387486200062708789100924011018670388607266611276596235273495254504144557649048728481069709475611477523482743213753651761040643496059344574593821074437498903557998570506438145486880429285722591893944832280630594242889819382888093179772157550900198938799236834891109980880962031516756115794879808486321289853196187388035057954056144356034349676607816843152164760360871769327979801242798567965318382404334884804475763287856860742602470895479934233419877221806492939873278899336893743470719159616050264598663685986431809936727241318046656744239345724657831314686323829030893413745864416966459274215736762877498413079369260921992485056888920065302952500299323085562648901134378995223082425273496680074382325759912187142174278665974485960518584869931643656656943302096278630926798210683716890602948526807358952987975652036217417973511244502857657949432855268712507179877551605712334371718029653596068281489622637504833050823827118893659427679068639409087471823445599264839808365827810675366417010590418082696448232579873198119928182275227769622727827747078582435472751594595943205335729543686162960449867028095542811476785060128960776200267020728100025236475461847164202907799724135780218271794624864474088084930008785495599743441250579237630176942657811201556776070842108339903947583643143020553992358320781482395076122276117944409127064441587005642533374383157818303176711891567751772328339224853899504307252870080381770264034376564868246575693753499552179497553696014789011352178544172643373159157678898402740559121568847392097153554913050218217143469516813644020028138411203368808831673838072921443204850900121702783796822341926449330431427079910657362529634962606687649479240342706351202359749558717690556711509025953986963984877909441608297233070163001195824444654876049870896916320009757788167339261078096139858541009333291432714881227713472339898888310755652211372795454773748161766509341235498926112406163875541440615867745299499942625163723527613731340313200259219674698328125526635980994561300667275050329185669698330788407493414425661993174623870648670554704584478302594916211569323402133955988285274767373111666079731330234606735396802740308639946069029293158220785911046322504492129208591750351749818909445000571159550805733935687307821323317069846596592042549627547115455010808449568769419800374531636215064475440926292324425612069796883231462770395393965303077407850654015909096963519276378647343102996075607913635851830780822294761435803299590404754316981941054837500460458508882395382178318238248563888729898055514443018300502405995880508578336821998050309313501859965709835660779995670943137195835386076619616838493697882351242024079821246954527837885099626927364537392005064601331037051250151619347895234133649956508391812480242297335434067070456282436255016477705510721493155115158662333038239656218689537705076)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771713134083672740419935598294532,1393966071762383533127007692584784856626696,2228553225847157128276899804681,2228553225847193157073919129142,152007589652457156501589629229416287683902421382721,1388501613280131897320932553352704697349704,2535592584787088904004961875535,49017127980445708872144509363479784469910248855700902465058390,169494825839859850747184156176257070753,421300393807925632531270097750165683464385457948955119298162538218,20771713103860527412232169717479151,20771713129248412454085742837118705,2525686645587860659281306334964,2525686645587860679074663118581,3693384937730356982,308311358410295443220346616,170161873994446093104884662605880506109,35569538438201992591103,1450496945381140985135542223981426509758292905240988132250533924291809435929490157571601381145,37635880019229707384603,28272990842724871995521716060764104933645232850897060862373992336248616856,3333000207026239386,2535609513290770745133011089307,20771713126829232270789476226217888,4100212171066924124447533021101,20771713134085296324112199046674368,3451292826074526781699453376265291602670709419132047662705458945800145,4594197233455871954,4053593748449146835,20771713134087657903736380098131925,4697656368816784889271437162857929770598535017385152301781865782643922069146492362348160905939508347689023487]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 28769742803760739864551307635826030507468979008513527225032413223245537483132725440121025889353676623209453536030452136023891344586356090056589618426447409776728298918558080909632442006788928944922599740982143658154173578933333868531183417421707834549790690691592746631018043481056057724087144953679308660291043058359729687931348611481449810017400587162676165672848696707601603363893325895973983698824757444481711682263260719954428130256704649558038659333838459129032536728495708547593872242681506043648410623005425285804864061870979626085974584049991146193334182543894010267127271672503441315688156497178774812374027805832890262384240032898935307298669296613949942198305524469213179692709858460721867330242338610190217470238065831813925341067466363384886426595416302495978573983997905351195012573045049179917376768665639961649765803707533231243591940591984743900758088764854427318373007207570022694814808692020070674223294178648152133812784616416187908540768528002670051193969034916492933191393325318719817387625481917084528906395232579184204806507854496892579831110983372033540589110706802901693713311811517813288365323713325754196219609139125976587169186563725729931089940305098954582985085017158917335134407566669329766550523127383385811436440485701490939737334206541442163253357176064609981577923566578686368601201003433476044902919025216218227883232707854827633025709777108211748800530073219949302972368640203752674129336792210195206476553023210468595141286983341053219053888152372660495426816236272623438770039342232093928978106646907048677906176525861944345420254687729233998305291270495166588532108676787554678823698429651861867517760099699731385759814398596300924708574065999176201293762337893186259952116516923002473245287208868949449993085202704313197339611107443093848161036437081854313208766848859546862758102361947855276308555777926130394933336072215436625669454845095606199799114398326795125568262707951264453555978389109442837366796198696273461629437352246640980368127367149615801345128772093334935444658606498383647883716277006195997361559706114131493698131442706881594787693827040279290623219273289331118510178668593050048973681009539605626842325404307945282598206715187942947267527519228308720413426681294954010098217804650182300285193153606959354398414969682073406381128588633010267032935808695472939953214087605659002053027611408817292418109727177191920379396857879606791555586404214640916700780017941767116971835555443706783763748078197690765031784132197605645792758490306461850868212464529324768443768514821582211419408336567423573656264817232473999967656569276523405226920808121939454138744031050939614685411099329162588436025055407908426841559057052071949916399994524801719706179975991387290213472046928079544555976640066178527362492558120385662972684859156470058097576751160753545343121048722880268102067905568573759733534473876248302850478)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309522645683371894986717319,2594233920774256822,1524614555018073502150802130059445236611256,421300393807925632531269602293722534594842991783911470402525280707,295010370147117771401083338,2535609512847940792173610351053,421300393807925632531269602277106860059650822680585223501727218129,169496610899996178076800921219934108117,421300393807925632531269928970111690678907580115149833141129656792,70000534768745690754024347733569992669870290443582486434261792810762664820122118661603562193292966373,3773381483992360453135567305190,1043089252426756940802003306575995298074979541228215456749177341657113290991587506934562503167]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 218755394212174283839950003684794256199406177421256753024949042021051616818857616088269762343522161722872170850564886865154853649017954097406912570146606328651629527552499785690295772113552868229187532806998325413668977605564204510878321544315269328803571957885963573982963214530026700035313469188542502495306534472585581768422856564886922115239615295023306562925359465139582381201284390986308149193018215980539645655780823994067318503212124727564616991701927123902304233052576340357421990991927824188363175548121397549130349566564997867562764899490321361406076970722323359002162382059309253854750098220689389246075971476653269868947080950654800450100705897982337412906916172469686256862423197022406176536970772766807917599777007237100381623264962628493662783380100862702813883494571794609426121777506848199957026421995270580866658374266354026573259021128848668958289921930618748545539571575593788807414788291149984360662082467578657882558858741766257119676957092724949503170642476157520612690294486360278647022591791027589217230948045490562212973761387581928200568642059578978582938178578046526188917381112428148672417429166800072539845031472402447291298769380734529583788910050500856428002904893370310247395500278284107514921759817208262786376572469304665673793135888425246304489295807732911982708538962015510763191753723450318688306367255604009786842598479435012734517374135829475748398330129892580788655476198627260287287659674113413235972114460576285718838290383804627773990315983854769375257996855907889391821938369246299763324723660859400129689602597700023586309079986995618075106909807498311102693403568154781388720866721291799508946573310436859413641763097904514088511116607754700112125141106336028814864231994021372613728423124026542815116520744483590287587387135923154777951417880866898929121492414546155906165527755587413879391491166936945138255294368233783098834501243449078078887156430887270675158825804602703414219585030940819970701902273234800340590300488003830605961579046035210748842880723045196020563879764755956066534941701181314812343931665019665950807929576882342465943056982910076093551747322433755604034548683378865887509428093759743385629918861805344805176666541378424939277925456449526496230222440906719082316512771420192068757144498083221942590466727944352291005365906286687232203107644962246288548781059207097679644455788052566918059094219510001991516889953234842122558157218579571543094088884581635402420377122563543453456995102791979399795540287469707837258180766025450534721583748271036660138554553367910619679535420312359988881553310714773127805408992760759508930512139631598993694552351665523367090866641858266931040629827266431824801612684487279609648262230476382149273184353512114808665389334020001045004913548163696163566122449928617723162426743602941)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [170161873717110042143558576968635267747,51428270728506546939852246371717146003375344565501125915654824,37635699906023689304746,120899075936034172304505517,22717160465124173262914251029002927,28883300214535773545686455465163440,33207904783986798934707,2535602258997929222614131980981,6253312218858122509459416799942722664848764451755186010809,5983536130425501571270146355957377965115952668418677226170,295012141214655439283829435,295012731618552189046373054,252568654493521373645191966818897377987,26713858069393739004614,76337894800025359273888873720061593059943321926679964513090255,308309292032646025866492628,3621195402294606549,327668424522455,261151591571659518334745304,36602664210315654478556,3050424501049752422387882277598,299847991454552811915328223,265987294813891301225675488,162181069650508682632818692891719678694,2047343430893508856515712272018072604031721,332092512811755,272040188702045547884985068,28162414605010691521764950811553857791133575452131985189068767437336951545,35569466310229545761530,30506893262560675186602127021325051,30506893262560675186564740404755197,9679220397536312097135554548405518147987618558,464029343234815,464016995138304,3801475731665140481,36011575443127452580612,295006827147071980487457542,3909313615108520713,3909335605877947148,3909313611885722383,295010368921859365391842066,3909388382436473621,3909388382434507544,3909388385120893723,481642735680284,3909335605878340383,4017487970317318945,4017421996933462820,2720464469087763239,543190959209257,3909313615106947883,3909335605876374318,4017688096197524271,3549129003306859313,30108635455094245342003,3693384928871463733,327677014588215,89157532381803881578692784655219629939546751843130,464029343169339,309521022117658833593449276,4197618765568031551,2416732202847744535641564789570,4197618765567114053,3332927621004278598,3333035391398329160,3909388381899209545,3909388382436080459,3909388378676411213,295010370038993982719671118,261158675986180504375540559,309521317409705596817259344,3549056431244458835,4269685152475921238,4269863279803906904,4269929250501573466,4269685155698981725,2416724942208124122881864776545,4197601170159844196,4197618762345888615,253900693057180352771144552,3404994012745972587,551988125055853,309521021829217316309449584,309521021829358071515528049,393660598139762,2792522055609629556,3404848873453009782,3404862071351163769,3404848875600493436,3404994012746759038,26861179837974454254465,26861179837989486640005,26861179837989486836616,340889142705033,393665700838282,464034445015947,3296967015183104909,2720464469087959951,2720363298985622418,297428516934245598341315475,3188794843964259221,3404994014356585368,4629973125887441819,3404994014357371806,4629964329794419617,4629973128034925475,227298716170479831587109799,2900529283439934378,2900529283439541165,2900529283439999920,4630107279459367857,2900458905568951220,2900458905031949239,3332927624225504185,3332804475701967802,3404862067592543164,3188689285478366142,3404862069740026817,3333066162691521475,2416674169685748197033971170246,3333066177724300232,3333066162690603978,3332927624226421709,3289422884006002717636016123825615448261288085635926521205535130860499,26612115992504192394536138495114197,7181536916689012798991107872011046213898779607,3441027209422126040,4629977526081436635,3404862071350639582,3404994014357568481,3404862071351426020,2900529274313128935,2900384138241260522,2900529274312997869,4017487970315484144,2792522048093436915,3441091004450421748,4017551756753845237,2720464454055377912,3296967015181270010,2792359320372526077,3441027207811513342,3441161375343197183]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4066273234993365024300962665731809355966513161763911491724955703187029892609983272750308682580760295761612052269085005459813334650311929220117378344088560266312552981933025297046669560822078001471370691875199691306179945469715009089585765170620322043485712740142829974074622038237403146555001392736042163532301738555078713987387254692287270767060478915128443523215484783202964332104359270274921692558584550983362080743747153599271523984318282298741385235832096480739427129664245501853527714527775991397702601956718318193693156905489792524418256305758478316040693187666017097188249122936177305201211180059528224750662332934961024597689355010322015207521105917776272717464232628619215218542064916078319687494912734055049559914924345205414405059026088063323745113753047797195812990719475685212582141792307893200312371199501390151246921145513814519626094443825696345481961876413321435699357105124769560386117257257485622121026692788762115999134423727669913329044968403844527863185159358502604899701436645958224845187488199042568850056473179770103703317436005932328365273917083377558787818541792407394638795381453182239637878963930340084187853474522340430605656412118979206621367388918909431810591336701233230299053429295764458980684867865759885961105061573715526198153213910826449141006173999147358472389235602757067149336908848843818522291784532210761065713131691012871337887504579117825621193540681056812326055064284439308341423875647672159731693234132115472339838452375295701158492067227322046572875012945010456200964507910530620974874763427754951281974221416635107247097770818429566924877673856810059584953634930900254762273852151393914547805660287394036566156799847582245457259791249601910834941115932422579628162300838131253819671459452592182701007583859066306935790064857952710497985527810871156281528709327680682558960900110104653493171584667172500688624986664469560189730138414999825293509521259580100206489297023719142794484738380294389611901689871131437369738830838092486136568878789077468956034270338799989615035608580518573674872905968536758563398049207944204869291920330850544433372643859390595599306430307408297412780799466320106541828429624253212704991152563976894447456818961139910874759839767951129934655207840303258122446780493999515511892726515892462596708998716285346392998337728024868797413412679452925065481185560223213058286046452552917537447752036310236528864667343299174253515255500181563698807956844586852694108542196617677348246158157634298473829975918032534590094131237242473157737329592077340185026962380387510604960063020989549359159247754777896560894631101554052228210648265449384098084037653309764449784995422250173494377323249550994832024068916725734760807547870209966663867405780009456344149568057332378081406491776076147954109479781712893396677206448186897259000536777656467876072514824992923990751610145546437412550329094147569157779377946499927259573614696449251892215489801821618858452425576665017903669793146603329970811788843889516610965352459526603318206250993156707015348018085509246871472761490905755888455201909015770173502658043916545822847413742673112780212943771797570169112934976306895612097727050481290959536185231407537582169825254984250692432492875807953772482782407451891903089861609408421815214779593943065386685155166644375937528281353951468950007973920731831209)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3440890868369669121,4629977527156751364,4629977527157013510,4629977526083009545,4629977526082485260,4629977527155178511,4629977527156227090,4629977523933953044,4629977523935001622,4017487967631129624,543192569822233,543192570936346,551988661926940,543220756855837,3441027209423043616,222465965343991384744148001,295005647204031185825709090,295005647204097173703244835,295005647204066383082699812,295005056800169633320156197,309521022045592442388626470,309521317409705588227324967,229723652944902799149251624,20771604159083880686265386021043243,309517479982482315373722668,309521907705524752689806381,309521907705524744099871790,309517775202462693835422767,309517775202445088764476464,309517775130387494726548529,37783219778036588035122,309521317301597208548686899,309521907741557939702283316,20771663611648759644268030440979510,309521907741557948292217911,309513052187373504032685112,309513052259448690256657465,309513052259448694551624762,309513052259431098070613051,309512757039468324679859260,3404994008987876415,3405062204747037760,3404994011135360066,27893711073366799957060,4630116075552390213,27893711073366799957062,3405128185109560391,228505427822304283288058956,3405128180814593101,3404835679313476688,3405075402644667473,265987294922175630145371218,265991427100947726281358419,212794558642941571084336212,265991427100947728428842069,251482546378114711788469334,268409573888082164520533079,268409573888073368427510872,262354761052225871796812893,295012731618552189046373470,19797929663126354065530604550765664,30108635455098540702818,30108635455098540309604,552017923554405,552013628587110,552013628652647,4522135253719858280,552017923619945,552017921391722,4522104459341282411,4522139643713371244,285334240503034159461448813,4269929250501966958,4269929247278513264,4269929250499738738,4269929247280348276,516831403195509,4305958048057801847,295012584026615990945004664,4269658764196854907,4630221644776750204,4269863279804300414,4269685155697147008,4269845698623716481,4269863276582681731,4269863279802072197,4269863276580846727,4269911669321383048,286549955228785302863789195,4630252435397295244,4269788517574786189,4269775323435252878,286549955228785302861954193,286549955228758911361662100,4269801711714319509,4305962459794521238,2540322667446680727,3188794843963341977,2179001769039697793960267758748,2468265085219912862,3765255598414249121,3765220414042160291,1584734938414475596268090965158,2900529273775865000,3765255604856700075,2139341748600321390945778547887,3693261764239572145,2900384138240998580,2900458905031687351,24794892297952102759609,24794892297939217595579,24794892297952102497469,24795396701117885103295,24795396701105000201409,24795396632935279279300,223678138114639618760293575,223678138114762767283829962,223678138114762767284747469,281713661005989281802796240,280502669871779273676963025,309520136601859309996358866,251482546378114710714727635,280502669871783671723474132,2540322671742041301,3693261792425688278,3693261768534932696,3981522957050461401,2540126954376936668,30107626648766975098078,2900659046481542367,223678138114762764062604514,26861179736819384499429,27303361114260523236585,280502669691635288582143210,280501489100014571170839787,297427631382417280946879724,297428516934219210062249197,297428516826132819005357294,481642737188079,3981663689977642225,3981663682459221235,3981663679237995765,3981663689975414007,3945494130235161849,3945494157615578363,3945494137751354621,4017692487531314431,4017692479480085761,4017692487533477123,4017692479478250757,4017692487533149447,268409573888082166668016904,302259497161586142177213705,285334240503047360043433226,285332469507516692287601931,227304030166014491901705484,4143749286165003534,4143764709392563471,4215875087505734928,34386910944130993798420,4143764709393022229,214005550966207418919861528,33945342142012089974042,3134881389465746716,230931693140413786476231967,230931693140550125918076194,230931693140550127529606437,3711348761387056422,288967807336567059718847783,4215751927169662248,3711403721937435946,269622632606906276981488941,269622632606972250363510064,269622632606972247679155507,309520136673969689182354740,309520136673916904034286901,302267762383909433500450102,3134819809297481016,3711348761386597689,2576369085911153978,4017551754606361915,3441091002302938428,3729294959841918269,3441082206209916222,1709724839472539217797954127073204190920000,2416686261009979831313793170754,3188924607005867331,19797870205722967851824703669189957,262351219097215336421571914,3981454772028718412,3981632903649836366,4629973128036498769,3981454775249943890,3981454775251778901,262354761052225875019611482,32174922995128408391005,262354761052221473750302050,262354760872077488655482215,327677015375209,327677014457707,327661982072173,340888605834606,464033908145519,3981393199377562993,3981632892912418163,3981659301863243124,4630186457182518645,4630186459330002294,3981632896133643640,4017696910007614841,3909584125302160762,3909309213839211901,32025871844267962449278,3909584115639270783,4197832093639916928,3909335605341076867,3909557720916966788,3909388385120828807,3909388385120435594,3909388381897637261,464035518758286,233961733657485314798940380381366467984,3981659314748145041,4629946733313408404,4629973121592475030,4629977519638986137,4629964329795468700,4629964325499452831,4629973125888490914,4629973128035974563,3909335605339504037,3909335602118278567,3909388385118862762,4630177648204594603,3765255604858535342,3765464512067812784,3765460114021301682,4017688098882207155,3765460118317055413,3765460114019466679,32173914188804359437754,26861684241140236860861,4197792511221317054,4197726519855431104,4197862859297275330,4269924863460916675,4197862857149398469,4197862859296882119,4197726517707554249,4197726519855037899,4197726514485411277,4197832090420264398,4197832094176787919,4197814485347745232,4197862857148480978,4197862859295964628,4630212839019920853,4269924875272469974,4197788104585788887,4305953663701499352,4450068853925101017,543207871757786,543207871954395,4450033669553012188,4630243625345498589,310712384565024142766685666,393666774580707,310712679785004512639499752,310712679712929322119511533,310712679785004508343483890,310712679784986916157439479,269622631183768794732412411,37487243142320909958655]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 14366998468645886065272356087930718958602963990772088421450561088039117164436460510233150718956196253605261156302117693666850139502659487926625565273514902586252050347008490784310848744177135059022517271842631097630448683827722433326949270900130756748860605404547065233044744589545050902750798196202942427903066674923704455271143695207208048315375343578452625772063536059699805444470844920408847396014681691267895947524584498192742857007261756497446248548662539051788664051822464770467164880617071645615299563884804845479119022557286853040438699102638344230349513819552607730349539475819068217956427371837142469913772942314184185289597276823629313870504457513167904633679589427284998563717213070479325031218892089371032695684167638127598946531291944895774929361905332994432011115006554762616040447114440635281452910444987094498945117835316602302713030168447417069594874299597599212065576568093367798276756342893382830584187276755505529234877881972564902251540657318424301359167823608666688767016257563019332192844495654536698644918224513230639310954534678841282054756719974171068120586035449041968178820979664031243183493150958435383642090820217324877559684824587371687643924854113743772324569660758926564760246124449512612814112454900212326589467082943192055813631058865417436629263649190194924795326522854570570331459548004669608672214180807220885868675631492908930947669942075280404657885722545611227864727983064164398912256207588871638658957267459384204835425628741316914243902253256302263174321469735118803134970721120882675803205588878001336250450809382912203697181726305156896369698270368823305035962357442166657334613516660228894901118548261192664121209558391179036646845896870176379982575736901852052756888225135762571504672748009157434078605310522299243722400927479447624329327339890167989755319288897847305529765545129952525254874328615264533383405307594028727768351072655425253235185183400569290468597508985524701158219324508031092660449759687849032377071072022560871600144887302212284970732886024816554590253746463037531522315845525521536873922000879611193610600356369642828683429494446574380128226267139715777763493888836536671834521280596389080033109308400446243912543489008547065189855482201424443509317463000666926292751662268735862343299159118588796710086227677765951695314579959955659969428773494788342139590951929624567693261122843610498824732434153350150966564330740300633397109732350888254628525879156749218320631491769449207655253166565197331663983772910342741995744063260317398726630911587508146920265188539937768205000444945462186648759627502853298980559675844526321329330247506493406373176439400866110477927213622319940025949690330610776122329690737589448769893521155755670359189778322601253433801653809070771309695048102268747675218046658090465117048720898532496740658120223446053981311358116301549211460208176634882482816828283092100480039297001008979725904324430495784959258167580275210017914980718424069184615539395136327209963963737989106732795814096022035608034328648301617640766458925548049935156572888674410933807820883155899469383361534288868276556309870422017505288297371418470819445617780325755376496573973255761644667769661246570611395757615587425651154038371225848603644554361028033322704905909883861917165165255022567273391882264522452066837653848296385940235189046742397040225695717205348721968378542840838021839375562321159515058729519575278054188101442316063773536671649275389209968262809567167005132661018418444961440650705880522923383529247051014289017918196225705907848875025618686138075085717045094100198172865625096265135322775040038044146076068342783599071991442422103558476995796978356058947919672361188275303529962186528396403083683915702033698456315207788526533192268138813338438340572914177384221719796624175602323405455855133590978474366643303691353013369789519243459192318146612574050961735421)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28188912916191249415681,3909531332636327426,4630177654647832067,3333017807532867076,3441165780369030661,3333035391397412359,3333066177723907593,3333035376365026827,3333035391398723085,3333035376365944335,3405128181887942160,3909531336394423825,4630107283754335762,4630120480041352723,265991427100934532141825556,265991426992848141084933653,285334240503047353600982550,285334240394947768404557335,2476107382894164710101504376347,3405110588628549148,2900529273776127517,3333052994590621214,2900379739120746017,2900384137167257124,194651372802360575288458793,3441156977833557546,3044734649991183915,3296967015181073965,3296966987800657455,2468265085220175408,2468130931916422707,3333066177722990133,3909456565845638710,3693384924576103992,393660597943865,402469310053946,402469307432507,402469307629116,309520136673969680592420413,287759176700890805498822206,309519841453954130643533375,4089701713528897088,508035310173761,3765460118314434115,302267467199971058545212996,309521022117658833593450053,3188911412866334278,2972668238117617223,3080825021809442376,3044796200899722825,2972668251002781259,3044796222643256908,3044796222644829773,3044796213784886863,2972595670350184017,4215745300034666067,2337513710559445538330243382869,4215751927169203798,288967807336567059718389335,252695900208876776013217370,252695900208841591641128541,3188920201175383647,3044734620731457121,3188920188288908899,3188920188289826405,3765464516362780263,3765464516363566697,3765464512065977963,3765398552374165100,4197814496086474349,4305900887143366254,3765464516360945264,4269872090124402289,4017688111767109234,4305962468384456307,3765398553447906932,4017666091199184502,4017666091201019512,4017688109082427001,4017630921591045754,4017666099254083196,4017666099254410878,4017666088514829952,4017666099252248194,4017630922664787587,3585298547746291332,3188933395314916998,3188933395314261640,3441156982128524937,3188933382428442251,3188933382429359757,3441165778221547150,3441152570391608976,3441152570391805586,3441152553748610708,3441152570390691478,3441152553747693208,3441152552137080474,3729418120178450076,4161781306925268637,4161781306925727390,35274102256442300448415,3441134978205761185,3441134978204647075,3441134961561648805,4305931677227499174,3441126189897170599,3441134961562566313,3441134959951036075,4305949251964780205,4305949273708510894,4305958076243984047,4305958076243525296,4305958061211139761,4305826106662469298,4305896488559984307,4305896475406646965,2416720115655295488616225980086,12982267467400806311717228552011448,2079920626715704056644019044026,2436561007091750084027724611262,33945288105411482238656,2436561007092903031927052713666,288960574339203587943448262,261158970269240612908383945,15701085911414311531430480362024371016589917898,309521021829217317921046221,295005646843743224226004687,34388009956585591946961,19797097653767791632988659221413587,20284826289905448847676945359847125,2416681425306701353005884522200,2416686256582472994663268237020,2416686261009979802729712336607,253896560878381844193492706,253896560878381844193558245,295012731402221048802197224,2416720110342200856425818767084,309521022027578026697703150,2436561009454662734114180316913,19960169120815644304629995424497397,2416637897188288872130819276537,2416674167324060552440883068669,2416681425306701353009106534144,2139341748600753815682359770884,2416720111817868307143875116808,261148049256180663871880972,1584749446704686358186202906384,143569605772624238988365413941470871316,23761730499256014094101,166828499292906827820227497280958906134,261150115507762287208283927,1328605927793189341508736762010716063973150,2139339328387931393361793924899,24352170440183073259301,212689055726960237283932125161918971687,2060181287704068120257170521897,2416720115655295504017710268204,1328608592659095868902732495505557891366703,2139414284445511014554293714739,2416724939404651450613618491189,295005647204031194415644471,2416720106505422160305064263483,2179035627817570763241108291390,2535596211121753634608466640705,1393962747637560196879402538445858148466500,5983509159139565583361313800300498904364818166257723981639,1214212565989171554516800363926843030126409,295010370147111142921224011,11419310150239202230341628751456386148339695443,1393958758574121378102185306403631326183254,28041321078955369512794,287757109908769475543449437,2535598631334360073257549315935,2535603468218824695829374123872,20771663611648611601989458031820642,5983425371980065509804008708207302645129842207712715816808,2416652397213709832247992663917,295010368057190227169263473,288967954964510066754928498,2367204931050850553443844570995,35273904049691459272564,295010370146974803480035190,3723985993964836054261940633464,32910720952708175347577,2139382852079269301783479730045,1328589312199912555283122620810004052000641,309517774391616823043768196,2079954477524385385892320919431,34536322565486465269641,34536232504485276041099,11419342826653051267887532238575831983011676052,2436561009454662738513300832151,34977260795473318559641,1290433157317732867077861960576318361452443,34977260769088261111709,2178967919116730649118830903201,3050356800613450082207563693987,148219307371725046228176305033757540261,1524572014448781887893434898007230931222438,4522067079435599783,34684058707055683256235,2535552680641041085551484878767,2179035627816958242905461047219,2535552680641041085551486451639,309520136169463166354866104,1393950783449644545547652123200559959687100,1214212565989171578701220236793348524654526,227316080436573298571631918611824426944,265991427100947724402311105,1709681637290838336725945496087432048492483,12008147239274920401097422868594637,2535567196014765604528758210513,2178953410826303723212551110613,49015533912663684799210758592673613245134448704620331428036569,4449939106989621210,16771488997880953274722662273822327665559748572,20771623995146403237001125813043167,20771663582629964478425108410548193,309521021757291681923481570,2535603467923100116571523137509,2535603467923172352289665990631,35124870803259837333483,2198842661361722366229431205871,20771604179638571621174652308570098,163513948826649093879038051512514002933,152007588950047889452217253181082104753582970290167,309521021829358072322965498,2535523666421370264075031691262,37635879984043184373759]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 687232642403673209460565727844236963222612172964717524147878495801108280005743904376066095351708588673832672845558025453568900835587360941213886667992998054529431635600323401876534364012383962679529003311295099088192094382323300019218736368239309640124327972237245540470927476782761294415429710387652321520559272902159853043460336393981812595246002946142952431256900850423728662818022736089100223550965306813513744680275095273045741092903020785281031489563783851956591448747625959244400654128849941742344519106126370389709052197150192289771735527654305875719794676519220776469233098576935087742211567020381838006230643768454713957023677988304121071095590817278028514640305637658257401991278851433739574889361446513974366847282262695980797772649906272350436791055988295980977887188038772006000210069577240891077848780721555092654682366425563426679038035504431532915402290872712195733759201154239642670122380690442124045303247275644283759897005341363298333054590757676431093106440374983096118502773817037156335757900098645511757799727373802201116577092119074492987354229726622241643026447163441062051689019586830518286047720788414301275660889108248921827953336608696955825054984554127924238197488099799545019743613636249106397863970770624782722272971254150002752606448471070822305680557692150261482748094798992950221848618742124253587577443048289626631272758356563635909182555957398576666308215986006247915160533023023405254652557447836396265724244169533817393440679631549952042813260356040845190090267505702650920330594793567858814536771995326368531000102200728362524152393794852581684082347974030624208465680874000969903885234937278459410207402451387227494516877451965731457484633960345196865682932782261320954838369379212292316667557041829229766334843200522486766061896334978050810726426417579388158102717547929909641244988747605924253017489125999882044775271512506779335345686154812519706720237366470413138412264308255317117677801310486421745798250106998657251883741984783857538112639937001747296549578037455846173419259405587956148530106930252930641396518462465655130429403508175571372638543920547874603624562604218886588813487666482224705381375749922146846211575651665059869042238745604262572558032470252393419982832185404976299170228837484403785542211011240274621106911183770218929854344130317609821473561268384644598062019349357960309324226687578657500033225595813416790418632705935700788944570042636436770623501515280651802990948185871024068311536840577297682735034236153034917142551308535683798209192989816154706234277925534522331140058435061336845834001279083808698150542641426797683430881080621296406251204747615515712628156731841669342120929756602785791555687880790578078926389727793384965527294331395511821120498068648318234517234337807468385880916022171846742553347723387150202906743733975865990255998554170337957255905027862527937845555744011828787538800938218567231605841106319104802872625558961605751872673585018661434717986501112641691476753386753382898171211104239842046839446874873526624093219742716704786575731114366017419388579681132126069252027346667650412135809166649926791365341402761048589976401090575062352072328757000379262683430332924220782011740419544533106869257230416347665320686203404800904650938986527413270250342232607176624454871817764922122750633991051107039766305809180269577808121827195025098807210510839268697199153174311860719329915904910098521382002028876333666337461990096580164652481116150964521608660501623049766103233407719774160451854397103507343101777812935669739764181226944866889856776179255104844674953482181639961536071771218396452276595008991170034084380234572950003871842399610804388939164810883892632)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [37044827386399963758593,309521907543375366842171394,309517479982480116350468099,4269801719767416836,30993413601521029019040276230553605,35273453658931121897479,2535588959633141468272687071244,30844685631846404898830,2535596210235463229143098605585,51428000925446827134068064988198461818546174716451815319748628,730408831564565501931284909643502273791128566697115671,281707020430324315832631322,16949894938203172989397693819824498339688857631,162181069323673166053659118329983287329,261155133094205713235591204,5983509159138316725278033281258537835678915402444590104615,33945288105411483811881,730408831564565501931284909643502273791128566697115692,89161011298054852355902864227270163083941684789293,332092513108014,340888605999151,281706577618392367849553968,19148654818123022965204587353260084,16877005108871725987103547402502197,35274372424055123099703,3723878399419406515654096601144,17850550866327872476104103329415229,1393940811561922637386066330777558029451329,2535588955499953958034035720262,766323777662349509022188151624091960906973532580757720,5082351475583956037000741523357857599619484468830466075143938432057601,28272842512000329678166329700933600855387397357680453495618194397960356135,27747831922914379166236754385322282,85080409416855611595542364773040046379,2535528504486714880682568466732,2416686259681814106274100822318,397755486299115418749255983,2535596210825668976289243873584,2535530924107241687664913039675,696982703249530646889806961069730915402044,5983260715185180733728658401691500027709661996630730686788,30992789678531565876372490521919813,5983353503001131598093129317234159519086013912476019147080,421298181398896961931242544960801099179194635706791732157371466105,1393962748367885433997987246779476648935840,28272869498274265933829886854173981019454828033510459762171345881785057702,421298183581170612124268279263087265841234913179876242146820964853,5983413366108196671876658940164907578038499019472979444217,1393943472208711604429482033033910143566335]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 797039417860239734015267440132289082576688010578953965214397322820307641262150346533839654720915878835337900116551472584562496715968601614296173381888526224888573425844201340640829727397965903382285789517413833600358351142812870068812021822313348521643795660518603202382238568853012983698413797359020500982242997430666686205896677041192230585973192512840408068915926432190650533146329429743982754433919212770302705878789778323277512960272835759714268052586353293454483531103599835975603301201935871594028912789587470149403996397420996400255559952019960680356649740356659813822828642647583039251841482090102016713194219154598393624867806421785318289114576010920539048715919603611899997134660189001577124900849757333116588359053427769847090608341610568611061169541867879397486048701251319063901015964025206864924770729240158397570836235418271769408228589985558671561365778252532315494737616177298155059385942077554991213825138296199153907948293297421077852864620360288532464432590437386814319793699766578125754235195200784217063893940441119429298805105833583384990910685061392462358389050371733564482619812942013692657435814377147996441229689319447286215448774937840048393850170467643718053854710260092127023830113317094429822358024430234424381250197645168542606441872640614630109130949030127994440414389044617871641611059245281884299125828757338647708241133485116542318019395867698506784268362719569189882964877946402180827402480939789957440780902202537876297084619915985370642577265765980326265908313787588598372565113998037608830688325851217492684405296153472575240663757573831894718224650540954584575204489578890598376639470374507802688373932546668835028019082155687276835282209701608058029215697111326901749037029893588449340530051843662825542186245976865933301345766449402420726377164290042963139646011429043802188553563219893695573442628270777216359720250816497152450960029483827389807123967628437431584846248006010229482241134421546208320529775943870373891059084387772510796958679842301164223091283439613528145170121889557061682865842601491070118097931739288498836155398378214643817092790559483271395251004595347226359352848272935348671175263313746524244790929922074289575606191233852751602604961981806322885721291028592997744181009260140463148149480805381382833805971420952360510887724997629705072335969062811426968201728094366660141274645067676917790079572291252806252966785351065890944315305556637968052160942881968794882649787328826408826432317818493223674208678465418054450190668259401813199837794411263631927845973781259566970352537489177150842117258312164469585377081671262089261301136565771771268655331616049312638677559149517845268691106987460391627702409347589283255382315651776893995467329471998263237967910192981768506930083841138432779164929017265206611063075775599087211556319892576842473202865884088551497993870563269416497458583617445727117711819552710010681460817413480915686935084982935307668832253)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3783299521305050677263134081743,401540879542614049964906664703898405584125202505527423524307288786,5082351468552694745248293976908086354380744151220793949038364508898041,295012730825764712262681377,460790289940904384180535125144974886072917803555612327112407073572,20771663611646397596335467165926181,253228318989209752806616308317693297451,1862077027363117149589393523504,229723652836768020453737265,227304325025605711818474290,139582773647307166123072249124260756808947792233278,114634507071,215211524946524076824806208,2535528504486444589916928033601,2535528504485831964019036930882,2179001770810855669714056528711,2179001769039679858728206484296,5983140978374985287770234571527799180466646704762250478445,9087321781888836123760673639515052,1328609252161371889694249463030917960188848,178940502614072778361291698,401528826060363869913853938799164895213903050302610341372000355278,340166208277996493492486730952030340326793316685254312534269807367800673092583,401529830470285126094229921023614737846791750026660083278079738859,2534490069650331931581373206265689195102107557013969649367105219150834,401536057355206629681547646126722559851876523563260991600316531702,227300783142687962636895223,75532071325930356426779534213345456309538830567340854055879672,460792704099986824752627233231714666147299947831244269822870864895]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 14781919157571754947000204489785173252301544555940201266443486668749656516247239790854193909568814163268605391369627462428786934013775257215443799637779140325237684102426934055136144646942473492157575809426202430056032727761432216240556940892049370175018278368801593267384823616113658178855648857228315205547429945939992608660044374158779411325965908031465597083127463561506945821488310523080701253296389090033863647206077331426741765864498159202189134372642485423874762135114572982900494322992030035257226512373265269691676118746344194112270693835672690674058886156232704535159739723800790791246725617471853770829338286658282553270196916575220007347496682133303214971082083266847624201896628159013359044952193166959961144751421949977981860839947867428333473149537499124580471236098684845846689821584298763947213620162636090037324313212583597859556554824413678154788631671787639120379798591194472403238216890828422784103702719876892411416684224014618537393660598279325752438942829214162351115582929404452277706082638015097155450269272824200961676852096233600464931237641960733883570773029791139175783870832942866597028736978839863006327549715971795302748820420753360323341517276793718722020100128987392474997611097042286052252212418097684368698811385064470343596304446523520034965152583756843386447672799701859102240087145375184575406186028061171539320614202564665528205954782705364446055883820795439178768773173361492640383597789502906075207710091043745047549141747712569331780865277773294937175392845370626199051094593586123671036911614065430847934765075645512070684709267067660434951988108198184659432317353001076855520321079096388735833929124789667598757101444218880070775559911523053505916562489983024239761381169363804146169661118628707697507958489260659111592898974009192743345410270964073440633637113660450461281013466904116216084329366181174973680639733388060608560216496931973435278002828502655336725195382031574875382491396867841855247297270838041191894722238132837348849394921921688913063196260164617777330532449088731887626776058452137778626524013848374102562210872274363293428730103464952930482705873221571269151580619052215946151988152055245051536097062008805930797150026168749934792753624654281826117577282487660535798688511235108106343556705361537745217402185908388972094264320926785145811538849469101186805115835254059251068976275397527722873694446312641207742002337364927785562470254080601168240539001796576283787303720233149217441807142092465182666230479357019478686842070064066475064932396788776958925742179848852244238230406108851779925765382830201549442281393890585642029470100445739819107138697629018239844988466994854651698097248424545710108811224764840802831686097965910262904488790430289660668458126519010064423024528490222443903945971584434431991190142116147286563642782663211747509901809857444025792972198637737606666636556369)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2416686261009979758746025739328,4305947072536495169,4169488446050004713983294325978,401544092535847452722091696220620481295599445746846903480789583071,23192418309251679329918289896758081897495998694002942391390863502916234245030367806690,49014749274945298490585203652448262114194378605332871608944080,401534249868665910817592543957904857691212996277590723372566070756,220753186999071296021553817772301984666160786756004408170837126041500895299065,93547078084425383852335255648439584049073537566207]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 727869436072128690761700414305341120713521854091424130324917963740048062083100205026790210500864799230577781820653190779959435554068014464265073709474371246844610413218993464954123527225184904715304460496797990117514069530879765944752674626991123957790175847280494502651761463134918256976609494772250998854191709045962675735821483361622686161316761984408501825006738368500267800422670367136894221364065024510420185559891132164744568692923255917133203518761816911987769980915488529937435153224982495193262079248651150513303821216372905274994705002306776650407051522091360775638716965953600957065460188920570738985508098855375097766149194981372276623659492408713394589501756438922941178611851389537191671421124385399762971298430090469437225630674642349147370222716733967707598908298505622764164294870666585957415074808900698726498261276524346178990980815420508850689147935071035039238256500602295273611441067374642870884540915973543278058628706059084050916820633250613666150424792217018979685258663022398372793782852082256964650914726731104523904898847300471677467214816147094737811559056495740754517825907890700468314089914572564587992388187028800287161630771611950264145504425692832325197427337236971158561734879270478893482603555948890084217430510992463096962206687211815220545643363613075676986083840896765645730326167285506687237762939049152917683026827763964490651266467978075669769554540049275397248784684686708735222160527262100008164841425361351561148617879381149301332480773953740327253659818959167260689591666917950697733788840196967224805110370649626305310205416354411039458065528211697101201611831646403398452304160207013372689872431025185591995318252963450874460387097377087570522220622735455469063572490783336398450614751076584497420800164199135755266620403012569511271276285458258528151219677622578475626007925078220375265111813749940202932219666873854514342531891616274837643940908010075285451717942562965569353284458268179011643514901454924384676914366228711494907433308094469005803658807065307052387466154099144409019773744935054068338556276282310243744078815507260991588843803886372804377165448481541114209150920415666551694149896203201663932560071318630175149227087339084304543247291426031916892856894300566757862620102975259270275405142853193251547532990126492331681650779626228144900071108110476226542568893414896725694531355701121390047906462960064944745435066867085074981962400961410745483984071987567475176358100875444836931362900972229392362567612109593086108810581866556679157221507387903440738874344474882065782909293828264029250656967174317049950999258298120651733221202221863735007562617637201882209426480950518932691365027109718551208113395879135448780179937567315203651943827035762714237296805570912344332765796304494076135246041491503140)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3525789856442185996880531572455,1366659066207492733503746379583384257021683,113022584582,696982703330590948569117677810396588459789,2436519902286258062873483036431,297427631382437072156182293,19797711691369352425676134310365120,730363888783362453942587636855009903403622090028763126,143571390723706983691033610798794295289,2476107376105762890976389384186,2476175091301586310109243394043,288967364398536516628858876,278081128271184132114958333,1393958758249236348248521238638777567299583]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 49556604499106673190624985398586736662651079437486613346295174435775928300107426452273150672850090601169254342257552214619510249372592496412761500090463746087649098987545697813844318044752407543648498321029864900457165357134574062792191379410373091208347157070854677300724867323761952358046751186979768917535008804478622437879331842704858978875862960368207291054103512301249346413101697427635995243053422793822534990159577834817273057359945321619826448184227569501516425964031989593445310583639152826147555293233447886033930241262704474959214714996954333256670209307486270512904999288667691878708986063119992197146213954071358080040246225515677710635224003234057451163707097228197219667684588209619585657696189396446187834469849394849060500002910136545355468068719207930775991634406773514566110750099452202131446551822230498120634006398155767841707545995431089426324188295334797390681210538716762492678236105897438163101835401734059513437857495691983895879628662905364853795366240283056542848313989332459059369341842245829614691949010009936610814964461833907205280955996042076735355719727784651484410011480812774443749118611298124315501966904905904602008236859250709145824522302732193440978011135128892552586914269472087989192732006504309829467028246232336558502917236841281871670690686967817096529703303319669321833277924865077203013727546775453024720700895511580542461902981034705762143923399139618687855923231047848038367156554088899540216486362718086173605449207326583218678766511300794395559797394297836163512452780510292781426377226458547094350429956104711208085107975904686924717308964264366819925546215630806487897164144496767901066852076909322074549672421568836801276998302051199580464997849950239918491290146990522771041321794681634145081670866678199498066259715898407607099554254995663882037337398904106012169883967856193512389889240877089712007701623886514581310864065221288127853997505371676903100973474105672486299128446589661477244906874950230288617170912617233985608417102764695810097070516455566110082062502859116218381184633448336097670190885163452983658739434037441196947631687394311329954757265311623103973769202057184350534310398767269791119690627529407010100699474231967515644016566209868299730169289620123838260930409406364394891096266446744030340987183262416095598587510357810131905806365570940182930124720955442220201887357846956939941109913165295295111933628364260461626018860569766330373360159897916737351431710081007428154719929899510930899443352806458342037194664002001361773417987739685537175831189089340637600414884252256614398541328114614409562262086378139469966556552451318135240392191595895102652286164359765353373951476302765086084084111859249947147046963935080351963468081776056611373566351864548743875668592341959449991351189060950990390765969288206966820975012804097948839825300587225637303877648697366140799277473491344733940142643173)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [170160980676984584779034500592588048385,2535598632218290407782499502083,295012731618618142563158020,20771604154242273945240761915131913,261155131941134673973364748,250273620558495683493513230,269621304405304169116256271,26122913731888301885457,2476175088940403068671198906386,49015239670535452383684121911536974694806666448200642496907284,2416724941175538743136236750934,5983233776786823022781757639764494437370315065243172489363,288967364488604090190809255,227297536119247087384545455,401535254008772170835561434059882941930276443017379022572429592886,1465880602580131108274844879161,15416493375809273989673173392968008,49013890894847879477397426726872101525895577743205602586675636,9367031742828528622005308426086297375674747327,2139414284444898456829077342659,26946102933662595781395831795870909512558226075071931559176324583384500685,506864418943617898269905145921125960415658580810547126192531130836,401527419303005156310464664224602812929504141154009990785147488753,730364986381592087040657907810856582846835175209912818,6735543811396081613467667966744103789863389687,45720457145030238039633982069119480311791204272246419781198100108918802940,5149634044693823292419041571525356816407478101786084854271]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 56560146365206080578185562094923884608153193090275845757564953608410160287927400491470448956177273444616016800685329346658187505293751825071510159756281593900910088814612260750814969323715064085409368348901610348811397737823994684263630160301652217402814566673920304475989445866742855909957559119636251171853519249850252289201500395994908171921074957633008161297401927626632761766893859474375902865015055710316396440702579474157851971538274199975176943622515799054095908649348042003584125397040905370848343730551861782698856536651170303183866643961679870901034106599898033941403184921870049911806084810506384659996688854715373533431564751640249875445620303949763434076276889458197700922315760669137553072764950865609763732682481755027347630797477388851480210709831434745341624049086911826337849870688007474267678422156117662776087796687072315567042098148725669769690420561468621741002711957962226035768200688330368108930548855955753354070034091050011190691492285010324551426297671288405391667551106221839553234869200545900372058384711830231063566876302711343158789599602706753130138172296103143790459179154451808835396004562187476184758145175245042250937760999218798036426275384460511756087942519533175145677757157779478606944747494060201386668180625065904324907930452112700505630702902487421114274902994546241931833992769816749547429801292443334147843424780889268940606544934610802496547401371685830839508369813347040359959680120114367423755721234611176285212763673705712025616775046506720770585402316447377655358413065733642735592078134463311292345287478798314994710725675541440862881556579079232476526729234913208305521425725879498875257249686918144026021370059205603472825649707852889136710463657834305032506050603280648303508063621141117814755274031649267666534852898356634892808862012965094509422517110855818132863220090478707957726583343575175989247872476353535535277510465641328243213260726068087859410670243150442366193545002152712378765826377921471363539863520988342835369731718348386978032907848306611353656106998818655638361321489090170451425449862135177306359662864794651789221043076218055115709305379823288663527998477547985707568656215896272007347107563002970817643310994104228253355440036411251564353280811309037312382462153881913661902556002012754781913692816770972747256836608056769723614969876875002507220657341998638408541136481223777793017136528352283995085238365590026675336729016133053940151422370134480872971445524360058178908835945228796786293033472688364354860219667725523950833800721747579887804604444495534650683390204444689583728889119374196893340639232795015335922959208807986102132202651144533469158591974311121416439438269436072836910410271719636624989638082932116949708923822032377537752890195591392785062039088280222094010690512670770499307088044941564057022470864876748548987160760158095890370349222825151382479192126968354356920522701906469514824)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1881855053772030354344215726679,49014700220123311613999477561463966280239578246958040138467947,1862077030608663110708699843190,49014773794883818952757110062036224291091427765830589786704506,170158709047117440191325819968521390717,3783299521305122719465619835518,295005055863324144141748971,5983140976913305206362794837486880641490409954762285271791,1862084287411306759111644629745,17850540996659252407963183596751603,1393958758249513658903037152668758491843325,146231631844632595875175642670782008063,1328601277361274943375280975225508856384303,282921554708838226303339312,19229903306032594525466783772101426,162182367160177920495033859589253155650,3387273556539072474077889088325,10883787332593458498582362922605499913063779148,27748544975168081707646068865157966,309519841453954113463634767,170160980676950726591331397030329764703,170160980914683580316710243717727800173,288959394504172196780886894,766337663667699888710277699584054315069275414387903346,421298184071940378486093891000583750025110482399556434073769364356,30506011840789780536712614140758918,20771505126306263556753721259871113,309521317247553995839916939,1393963412008169172878099115097922611334031,3060294170850303987673142152080,2476148492572930182307738700694,3451284598552083508554866427602420676445776402284632950100479636687779,309521907597321788165475239,1677034467512700373543152785162905922915241,236621487644028318372981568469512670125,162184964378315542895138662998074641327,1393958759547865181777098548338891479763893,295005647204097143637691318,2535598632220308038005600963511,309521021252756573402254264,309521907705419173802724281,11196302674321869036727676087028776665946311635,95842257876,2198774960039219646396269218774,20771663609223527397759881367964632,20771663597138697861373962836724700,34536322565486463110110,170159196122080137613480484889288035297,25475964356764217491936660864551906,106350248156693229353967225722731285479,1862147413749195516107245573081217633111019,11195671072365865904995880461569725013209107436,178940502614059584221760494,3289416291140843554341740040539309328328339055232894016926801134668788,28558900526089675536221329599482869,93546988843340275389030909641097106570318193413115,5811920541472662228214468061613099883701943121882567461887]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 49388335422200355429573878712286520409405258140060437993393243142507954525545408287776370279757403033289486111153460920009549778521411924584638920136132990903345142497605476022057639479724593314879295176327575009424794280839269981878349775518288670429799759226369205528010679312199881647469131733334135906814371966012155652133471860417198623669280163059709869489671072746941905748457667684357374197151342909377025371281546538281412872671892301086852265122558766888960191179818223964428911878005845482936750341384473877702225973715383690207705859156858216633175639337926624266603573816277777372294393041383536795677171364608248475481156815652769014713376032059485678483685036802001913023166879237107519987228502875982328351557216709603227566118414981586865027024921634771660181279930863467924884280342753052981420544652254099298195441268270718563012538528075510708725923815914704694189038778918747824570813580288348428811784600928745825323475888750792163664963415240137234668000397598088875821305050268013916817918249205546040881824370632765553498264144137015344471550963661949906914428063945982274837349258701943706841990014711088158537330341327303991033075678994640932913615450169966724082002863807386257025720606740045671291601054227472296134776861194015361216380367537707437285867001348979933434619969546292323044236073788552014636447428225605190535441592473484294105371624636367222152205955100013529649947039523137431294058681957391778420800609333559843549316295591244389389622963206307894190436163955335324028186123079742268919437440816207793024673276498236017024695380927706843686923226099935820156783246493080507562399938786750792871678755430963609751228760782609228967615533530323826949557542675223831990875363949540449071761203320173019314125855159088267306101592066272698932926739742152366241665650864580760139243512749225379057843520755331585009622024730481122139575546499133057019692308716828138657513904453085131035342980997549689741204695935257952704495049075919057734225093518937436965803016377780485596432664054369678667064531882400624008227012687375039821858713967679769988641868406478221731151702757277595585257289396629876123760596930271521581356137471062663240635001138886549436501092246054543840625749777746124776400128097324415358992326007444695588121069749246632377023234572647463361720207342259318414335580178873164778336933197467824257206533843119874138744538555768029271220575251461278711348486906740895065469240644469156978837876775346984737448017767451019574100255200457773833739614394145991293576359210867062170965788590375340597703483121942610246594967559864894437303002382829104497141323938247592546719124241475072090473340687270376256947691196292647261914073767862931701225367288666330745700082167532136623921599139411788440607480167213932725587710963929632043764432371319312538890356441636398353260084458544171279410533159144206587208182533481195163396041290847209794125995513738291949465102713244312257282476673080974472237061580764)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [401528624506538359687913425833170307328484931616761222348333960391,18912213473147713489888231403000613318029200594,696978715322273232442685178436080498789598,3387157494051966757516339891446,17039163253214016248940709105919130666702753058,1393942807676100869717550140517532410891635,1181544793663738137769156596524914416602490,309512756606876443808943484,144231542195280534396027303168565628299,401528624408434692156608496546959941394057431949513397827522842067,93545918293216596827508197420268712624887538699733,680631866995914133150873128832839021383138,1897358342589550207767137685452914826982495867484840632074530481213300333150260717,2535596213187861024043818700270,2178967920002462755581871410671,6277832145685099777130859513151042139301868332523272588791,8544942326663589268957080629490565523828526419117998165065623263934226749532162771344507638697471]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 39474310527017421750776333498904804752327498114538095826378399845932373519388308673012245227066391958283535793993031332699650415477921632496387161863365665074504788718521407311756499567089062005478917921520082556012472037996375673415640537573792919868367938470573208018699552962649129833299272460523331720255206235614211790681453907756519261725935921146388692861218911630507355152676990953721302126129638181220035753798142568123025517322396123027235441127614554896899587615422889676797871035756739572615278837640506584893251120642867000884518131757610121248255343834266938607586458606563477516345177335930392749568127026972152763047742406163828139219961530280531111421333441222161381798694530739596267614335503992683601707058412574849756771955810337397015568961930342153030051250575237496839329510329040115314321136347414538180914497672819724905702946253425897811169884416218316738701753633276869471915332062377535537552440945135482208680458325031361307404964320054587173570838374119458157518363197635196519127557079675233249089477649006527335868500580641260830908742438929360212657479915171994739610250453781482690891233655914660227396926148791934735797425860704916511266240904031374068540478916638129741354043418483197399265354929461352303284292376001961548421447757879967861407091618737454199808677600941836573573406629323286812774431357245657931093554979270166347096763499634008354451953161069673977038728899961465965390290696897413429037264979958934301772249610968733479063731574921236642323610440805888237062325694971290425934354611485530513460309354369484595758472115659394581521536182836758275150088066012725500722763798546329344681791944706153250629865723990412699762064777103687283143494750948607199371006128703889118850806620934676922825550294285964847231776817738985989609746778325558118860441451501508975302211408526727004506540765756743402777674489510224440561954248554739277299069819509565657657250534131290450811292073275668244938237422848276054365254817249641829314873588347260971602564507934882742137864314913157159488512477233465754776520209224194556900581633386001214966448116642155657396303020812084577602953258053551060378755711956071299755800047593822066859791256165302357507409261299161938055125733526762783636212608673797965117035312211296954724811028278420704356471076234683605078682211568405075628325286259476638398173178283637173304192211707314908288541225970574211616968966920730599087356622191253037479873353543675878981644661971787699543220073010729268415912326335842394526854267450044419183460082766349143404151089819724574271627955292299986699981284803286265659866151316274573657864477566201241786326932310583120033999276205888821046265619896081521144916488160029920356898228416599206626924607633531408409077264948885856693199375481481505964628879770708929208686133183733846404)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [265987294922151439010516512,30830520495764186554722439661014569,36454765969963087646311,295012731618341065364524663,1393958759872304449242652847511661540986552,28964152526570973050110250131803833,401528625070496718726560525709042013319798711188457219311899561706,2476148492572930182280358285035,2535567196015630330859840884502,2179035620733156281831045222167,4060590835221856577763650653982,30830520495763301056847157573111590,19797810745915307919499652599009063,401550720640244780419828779823946571346418020044920514397948399473,3109858921119466423308212686706,29074789135630457393013,29074608980639240212361,3549146580727156618,2178967913803419855137935216526,2416744295646994915355721093011,8144346949857485582187953574941324406286251679289218078600979464295131884659329215581006464602111]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 769455419765188588994435700876069215690361896122304460129161703000781337730321941237572213561524221989413123023045469084632264287647440840434459827182925498851869176536292507839986719263663374470310612714267750890360087775750256687066005475725092206953595052163611489365493108749729661737057753867781895981787663839501012600460119013078486767471892501104613392877344931778490360762458748243256552917859385076008571970973147164485295644333763255250901128219595906134602585016844665117916148107658935060516837617021544921866774627331843321315903068368588314262392875876801121693628067595336609871810878392458009742065996076592307734786543393483622130123508026507195007467626984501290188082693531657923826701095522009745737142704116059861390607949542728365011201874776238186584511160511909898941065086968142168415606373703052784715992123290955861597063227635137062983912403653021808937446546518177114127230243205625310787421778640861517919366137135994837937595973212577241298233376221269316143954110650800416879051696844177003909488432133261759841371081558232142214903239475627212932278182967794666196559550080416742947771711013492019393405825680858928162304265494683830184899639178251260031138728474874056051230360581608596276847449790123518827496115692605884534883285385119194757505882716898979233002717906829312209280859421431556661944851848136609910945942970863218988220790437092657145401783598996038930828791426718929447088175186663976479320278671173737000419427909886852064757651096325752249746956679902985135504726433176949626255400122110444015539156741117622166009333978982622394218351570829997134170625932615188474854670639102239927801112816170618190298576098367509703421798686200507424519073895732826399010617353585662322897275127013705581802054157656095936094656754876047805822054662138159420391250773825337356033666434662787482615304010608345070174731528070892258503307044109630230103350995657896729736749379133992246299280487712165050303388525324673662960113587575961942486202923815116111459809142058198160491815539755125517707152222160107148814039946763194185748167622352120594696461855120254899426958376624061226787985143335541700530004222020668911981308609677167472619877431751634065715215165928684725215736711876940992123432034882411464048852661635716589984947956667782767205884728727055071108190189976364765459983042732736987587401145925171247168671682241020629911073603978731925944388957880217444029946904909139489838942633862487863182168473677014259568678223324034628653768189245975054813885539333348181600701804793216222819373475272405950649434675794691552429726249058174471637598425491584237217006404894303850546267936745890514315754142251590259115422261888559495117716095033187724179357033050809904706765617577052619691064684188803105718823590717349640435765810091963849221598779211660649221889669489854712905352921515435810325833282529628242051673469)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [49014724659232750507398496783846647907675757946587684618686475,1393962748367875472442148667154574142263312,866419994677265,49014651099446788944733295583189344692834944247109819805782038,309521317301526822622416920,79291638120817755065834043360287882895715547533475,20771544757308350255089959535923526,49016220374880635614924254530545146609438969835970935814410575,680631866995914133150873128832839021547858,49016637213667751136693728000936531493536914133012169754202537,34388009956583444468170,49017005344876538530114176555608986128949530604286242785612253,49017005383792308002733461284348053088473226604912459356328426,5174360963117194666684139170815886702287147500,20771623995141681014752196869378541,162182367803913998020988964557069242866,1043084776214035341743191560965247496540688654460202943323843142758807647471872805972717654527]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 51649135176377187975936296574658560506270612108211920214806845345566795870347936468205640626386474787721392734477896226009950066646492051083649964392504023774610332885955174207738754015605559195453510073578576709000107378958787188747190263237460702012153162060611945232255710018028866695514490000018787613408114285573483177744735680151349647453505286673396927557655470969143108201180178246861098008928004884003304166713013780960519210035196924416273095897034852800586311702246392501600715603392310497173992448123378607537296799323876782279102249325196104100293339518449519521296108111764676718940542487334029717280302584260660910899538563829131515712363161752618215226376653540235016953270764230234862242201838002577720627765317999705617909707239106040059816643306854843199648195423917219381909923506055832025308351344711887441045854855635162194653706609453384261488830750101112473886930212952791503062963541712378422289190519532812246169536483791779940040650881410956591907148793688088398562576301301681211486272707295733522735603889721033946169359486868452927763228992465323622604870916621310143176835157106770732369487333423798232548845818300926632664154437346347666480067545620060735582632786900369306224264940989583650448453396301881950055577688576426412385403729421703089902011861621052428770751834329416177870257269979801534908784424620543841854520095794030895201222334983500824660346718970357938572410276116085988701100470475796384517859755294834408783789511653101250134741519663615591648045150163393364451854641815174270336864162916874672689218637477989687999859679981711966726266383952717769118084462953577105145617367550994659348498369422755993061900269220526162077122102649009023481667677390077381022281022566184589669659141076234908864904234278799295308809411259005081550558340396203064401280339086508925514045367149799650272662896010570422049391469679653264879814626282472235088715222580037094406138214827027486487287303775875414475470662781634738102634168767304388339995709966232861898772564945879278548103385858279814803591207167055048885782457313537897821334686205320660609919254157056988774276006500195941608514817248974476100837591428889283201218204590734118036329922590821882182723263747337947053811585434428193984024778440116360307941060187351318989375181668873839193284270041106468695323191893758753266036324916969816059527050505901371455476850265502466768290885482164877941368824000690801817824510920227925343967134115337153435550465242182414382672893998120238120421723743101185182831837253666709741269989609543484448316129042316301512954596770029643708439205180314773284960332963934831142321741880227752398926875321025342301352931165002493225266507402471141751290269936293395076093334268030197162225311870234326633349786352959401126481628614057116035950616534045338913736143112641900426272511609450574578612977444)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [9946818448224076266951494919852163209087472198,17850679612090334842163211281519175,5983140986048047311499793076013909540300915849230845268626,3451278016533290175539726078227591653163171325116079564199492462400153,89161234305506837662134279584452889567556744598172,19482031696802539786909,5983413366109088723465330428570467137835124440467923096222,5983509147079500789930306093445379768291265296574016180895,2416724948111604731999782228651,1366659066207492733503746379576787187258028,49017005296950241404446456247500160561969299202340632195060398,253901430926938898808394416,46773628245196810254692401023944452720708388115126,2535586541190810320817108832953,2254133424364339878267344867978261186827003,86599637076337731674655655907313467708191131095805,49014553031707717944135779160740600592324415710866711312388984,7181536932641046921678070412270321456357725049,49014651111422333361022714094950338212112167310170531062928283,41965907165286463451097702825314875295260207923711315537734528305677816732,49014087153063294713922838223244346898332595614173567497327542,26947343138935144444710665546118675344749832230429315661405398905572119483,208698694233674632574857093867522315196,2254111490804156874202529509173364601476032,12749876325093588273426451826836401232558956869935195565518224920816799499488233542602,170160332352998438664468166226475537355,1808405592498077823842589101253876588303279120311980556094390062920676754888119265,4477402098037367627684675410340688096144377705375055478747576921571837806134031229216617878947980776403686380,199034661274902152554681229844449839186256956294131606888719977171197725561855]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 103097949076550885227809946600842332834291852534706290011796854342705915590103834036206682394463935792307808671271594397716216530751555504519294140087327931592938884563161331046393131291822579828025612625412459376302233507131920815825344355465464463086335622028851362085027223590363716104453609915137185801747639115333639685000980930198874758677544013048263851225845066201173016286076367452794929617014935938943421404952590074378758998048859572993491427970480938709834374627058860949344118326135279311676207931202493276661975938434838812893486715512097318615052993498494844993201656331323797896025620502233364411803273356560124346260077720394485374223966470676022902458515892951840706199216227824448949993373400505400468194846445297913812945284764099662615079358547993847875601923391768791730295717701997678853244882720807649394778898782615980071271378983404291714801818762865863570910754609887367248098590363575869853028012635835294549702706977594195057622435917338449709221995214976301333020766180043674329450892455116160127677661558451454409514903028575484975481539468107027207000079190860239582861907649768003972970548912901662157934060845334914120642251347526417890378965915317056079475936038741760541092047478580111344604540523822721552344599547194978412144603349098523731462400365552764586826453802782773014839786518583045260577690409883562014172035209054351796084953178304045681709526675103780300860422958356827247173812253797634690049255157361556672673373096469925279909024139657003453834411575682291317688305357388709260032433154784195568977257788801465800496647408176098460683545412154754904799361826546961956195620322000961235032148471876050502782713096834886914213239877172810812755073995998084771949091384877567729216797840176926071688315425771138336998860176978258730371239496678857072519810246380078665395088386916498773354867996900367546411080543461928444323701975249560159954647385770373322162564857345414550007915567523438292255292824587517543895212780688060645838820592934212641061989447448167632315389135935713673244007808775112247524065651660871346953833739439812609794183349916302641057585829149121940445754105991148850642646168860049600590539042149148043921962572703115630340977212343627961214584897093934491410225485629446236327875211686377356950968365106152954508116904994783394948060043243637258308372089279115143664990614068879684259294921199633545648553235862930592151970262557290765249633153199387047694973669609183424688680441848274498122365709991573912456599433548346297348415238580588171215950146674935485436811110352711370221871242053223593291175175837344154844433301023920534286945930879993778329348137663225019995308813518147316818465805407232253191930333493168480673789416015528707991282225956196592625492514032134296593084757565796453484770434922136162301516095648477063257795133874803222648392132394365)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [730363888961790196260771553619997977186913364977702006,83086648750906403705342397664388895869,2535569614457565370476894114984,5665069925586703216749051504324589887200711863,49014577548643217560162864374849904446508448378529325198628233,401528223360514565021908897681588084848898020676512947402818803133,1584742191379025358923307439553,26946102933661792189732147548785262327808010548280622545700146293374539256,5983224799880041583661746401209235204910162497891843266045,25475914764209097524529882198791678,1584742190787900855433954874879]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 23821729060491393372695328781600672000238130583541579861617976159320466833794344727059465397113238343548583488693420123837724969024106502639022883700188442602231616235508624361144226623409655498007003384271169573358646539092855004695879483482268443858472080184959793239278080845910885699842588305275436278611026148264156012881699135752262495950795800851404868858972873353454720614321353101734893136586559660331511847736981188307625805617925772910338465920531017834589789347037520109613492400705133915199924086157404800718988113695830160823673041337685549593360341953398209286532327025181238300339059382318573349909400505665308604411185062802759079095880657268137453695963764820506806588212508547025434877319393338541572551494387723656121200606892873279782942443151377268114043677488421682145032659360222285890315544590868894093952557537150251535514801504623062546023263383074701178451819033379368874194005702383629328523855478782106053672388691662608373072392237427681737712252842306434718741491042294285653480018385502027605443598424015166719708962825903633289556159223005896819678398610273737593522863658042264570484014374507674296160719160846879084940076183539199232435844943331611800599048279108919605560184623910879295241368420617087963845497419644599196962042079553830348723370286823449638907827704873486590645818319871517687783112516106682175220440171187621205997766417673174360196025530547364258570604674650116936676220474055430581979918775080433523767958605162481660511792278939812617831799655107203707785301801549624052433967695489619779249927656075200916896226525707741746351715526083001071879386912820021838076674188602082085523747078709501517862878538735951466027048185889175339844606428370792534929602261810951780347102117849128074907408097216685818217462041310202721849110870418258255622182943284370347226299955244802097325424070374389874628698464695158293530188463240869346406871793064113468538498212804976344676948961727121401044169420549968458319069989963180875219568740719222475291049311070490268294824648265005205380988359597399546169954333245328743446074545796046163216222575651126630725593577498051586020109782233565093267766660946078378764910521850094054796208738191803538021305867114191564680671162858728187533009598564934081178523082504714204128071295057863913947035063324921306968052174256355368077097033495663555771912408953409397786195077103378908746710248213893026331321301070872299225373974524704626947955335053995387057636670306649987230394403541262272545773072111657608786831269426547180379606703467169117614849196149519217032946778744014075861908574030259030007044636759697022300047366258337788405921982203120547453720813127591995582130900169781925667875729896038929994702898154346961881777524883738217121890002718207803843104412919117912038)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [401528223360505574959783838223358589975336335784274655970991887958,49014577539662288883705425285450245147110220843820076906337879,345593963269851684233700450608055194450960990950178141630709024177507688601208,2060145019929353439854069307031,49014577539662289820358504354243276017181143041556727674197924,5983236769942354704215246552519200804276241906421622986679,170160981231630088857735585705618855867,114737691729584465452782662911929695439584364419009,730373755525269560261248021207517082998656824316090306,3783443383182509027734415431659,3451278016533290007923026296020997770218965230551012605899900973570031,42076335152913257421819038891585169991838457323537984031134550574861211646,17039163276476479889332722964336480395108308991]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 64015070473582740970708086210365262321042672576768317904267680370319187863253112109828330912519441306973779237276574134726389589033024499749140269894468130615463840169075380671680039400006124312040617656757906201495083973200449933236043433051238149229012031599690331723526832925331019063710986357571058915658523522457865610038459770473201032652811350359307724829136099577712898758575578228902578537796990196546879557493420785766509181426266935682890522091783384154594191830831846163706204655088395575219769904299630041355597566708282025362831865547175442408308753672571507989327726168434557604195548171949307228257810083266854814280291333136126941846350986968264491482359880932383534090136531562553665160896857262655801983370255326309233798440110736677600550607167873677711849592844912362826163783422644610542402878518502450603759506049393363790680491020184454619122693381701535759780192336913162100300505830799907664778879438793602128519652088868637974778600805354709100261997236465233538679448067162474982267677778393891047290529662856363788059257573176847364305233590280469874659687343174007600952808401245108960855164263760303155599854445809532489683221449827854305744734361909969932282084483292654500705663297342422521347968485136947082638966189584551776038556747107321950158396019485084085638214840054401345852181746997065536026304378776383521453975171512144938101393052870574221502431644500743823701404869941119027172239743237399776775117659955586313222270131434181604257396065619182842945923922682070424264203405618826521080093465092894160357502342015111459512046142528772274276160281644934135437615678554489473263598703259796285018889544466568737596010907240342877973064335064485954154230341982655185084727304507989056706775558594557264608872961682502561643319213509424493319847752000747925957688562070429079825816225973874047146363016940259370608058978932388454366772143105191749921402299323947827747956097545625780987441476852842452499823469743205347748978116306748496881955343516467118087460442671550419087168173752948295647217530323302286648673192575361937373611590811739783318815104099273812030371755031020237854424444653217063165113319205274436852799751309286799087220557593900178302049382168336841813618573190700709243293425073459426722438637038001747330451313638147214941774649303282266921651073451278471774280859897141507479700868745614185526967264931245257546756483439217256944205782075997692774120467500097366328260927108717268254982784135621853164969389544029904129108471384764610019352196628669555827827649102782722347355880167284266391035110278912048425461831657391185512548538054206565708484841172260505433829237475914086677839795521093934748837771537788401438429146763152184928545736889052883162336902654477918804828679273344564408040950056448190100746969072966289169423219361858981025788372824587762670230856331502)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [281710119789571284071143424,2535598632220019807639113586754,163514841252623290139991638827531556933,2535528504486714880661361875014,19797503751292970560923337295419601,626986251015085691798519362217431054710466046144227415406435457242,76536407594604354227390161888466900376956429903305676845308128,401528223336042526854643388053746699251582758289880015349442238742,401528223335985653978991640219848723952211359156123210513767815477,37163385012167982819826026596328836321731497277970078900115778,401547707582452755623831472526195947192462298271672804286042560945,401540074626742525420022648206257326670100317807452336020074879486,17850659805048082296096177764456959]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 24935579388888701515765672327229419565738418476437379084327268050410777638831703143606372978499666398043653892374437002704180796099200856543301305079366918370568454595073805785990562640968726302667505891878959043936720912908269049715167042437794240017352758321138781322506825224856858687824597701844333696652998037880065291960625827334175761032661786691002512990885692832738752458442650254523022751587596590631810155953940400162293977847120546351215381146670276990714387621266614093879069762372208722525548014311174531821852808578766460733275129135234778850385655941649091502683862007441030407895073047803450678364394828971977743196170138485104260423258038924367965875096368593471239453669889971269386432702225170313794701643224119607288604749647287851845865249208729661423412401787121259247993046630924379666584063021299308771751646214182101165845121060374809620883886501519182733691200151212366697482907529590407561867852607990225399319072573377893544081336962127080079248479613848739612134229731012677630569150982898498284689780755472910728326479642611324159384538402672163161301594186316947520723635776849504802401224361188249882541252917817908702816891595242180093360639372271920615921742494808761631829724228359936733719032594751883921131114990031573327030069783025855605800157413223654798753718969710263592677479112812623945171606112666495851967059905950839030476392100120006677756444667531166000177807593051525691079906629118167444656061097381970119483668460649573166521711440789852802313038130261618945487037342119807194585986483826016779864316239273451834203892543868870082784353259291164978859242929129438267625551705856239929406236557718231204132770854156966414085593615468044985112588812371817358604407064030275387258843738929890699152771915700931646027321048527056863254938903788606859116054015077837557381759281065132401150006656574744503313093433133777900060777494762852845712728245918835594062977660865525807231381733680664779756438165456700538482059597375504833218101823337954352412352849719911298054171663523530250178937636489040046683024585355482674877724740062985180501905263404521481340380346153143913790931889107420092886331487541049004804624359390311953578544993905012821977407241595988906237132774220884357766675959782594874133146997452493117283894218912454592547267125097410453693826840464074839095875585043747013242048567389222330416099392528602687256735344244743261170481769906555101666474311409568485082977989281094343433851817145542854601581125202031096124625746270696681389891312307424717015671987371793095530954747668187534341716329925377885483204280037883046384163217027402825893355640069245821572109592159301002641354646459148017089037427684623925094579746410327976998234563936260979304485911483763934555427792367714910495167777389209082136013763646)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1034580697397532608596266224913880321645187,5983236769942354704215246309110476101238121742449490090630,1822441188097977417226865105543,265995558306801545015483018,19797771156017880778713777266514573,295005647204031174551427726,295005056259517751550958223,1137492581225130849258161073989790210276900096083155604,309521021180690184077531798,5174360963117194696409209141979780315047680665,2139382853850444818098602662556,2535598632220019807642335730333,2535598632219443346886810163870,34977260815278487689888,2831105750639887766005255291057235133048426163885550632900453361513151668937120437,309519841453951931620285151,294996496537965968166378230,5174322840856977451371709639765039052998990621,17038967250566775238913589023623702496122788643,309521020099766891289860946,24795396738501280455507,87048562294651247594199914,401546704692853877486724941700275515711410639144435008666558094242,34536232504480978459570,2535567194687464722361937255348,730409567712768916040561104438254665990005277121862595,295010368525626155699166149,85080409535697858466352200908467624903,3289470592188535280890996205023960413727011053157534248474487586118617,3289470592188608867615355946972364202714633104624876566250501031156728,44194719869700010857291549359207913221577415012478561362140159]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1785753718847282367888701759439404815099377501365568874691462513658639780450731706321115430831236872646403496571324549159196232939783761941952523745770017914570580964206303763265427604356670301902381953152246109571349989451702184857742406362724499209638137820586100970706323019130184174303737722578704591165874331339956172766696151276429616077490568878261621854101720551797463229472100255164320446305869602602202250799638109231061306353953521817904200951273727918468135578720466258893872385975548378373819276950310536156595151440624979941246761221551875006201045506082854650534891483369113001683020683154232714461858748438811485104868859597708231560051920039194662619921779395916194685675114229019431909451429829150901041440658881018508881552994871630525288353201976263902547964012040788542744861474539071082221512244228435011046255918985135672051976336753957865475957984197928388952672248607318089819279562890152131372557056744978355699175983679097346309114798793533281506208187423582879336022312892632885923278157636601875271915253119162938469987752799008113571462559001123356195897942203240130882496360457692932158180210462426073747458692329204950007646640537301566612984435716058687507124899003858807583763824343608921222182756397745659058191096093078066102500981763686008384807864161437252269955304169979279758690383593993844536247714997276165576947095180146517213410076374991916738865294148114251579553724643144344616793536889194587447020131135802159595866440374685917896432585356729494933340494240564742101983011580627830618618181241209352710244178626889274076780607686736485630867047919679396109564651019719998680381717480426055787404361809324236683380826487323653146001379318155313250581900006128086721423834884034847400244034168043522691241147679928904885247042454264336150989890900612157042859777428232778737488921294959712791216672048210501872475746952218356967704425315484584090450339132901028841083251034889224744610011896700052912800910789296218189003230589353827979566103014405832367131116168918383773091345576379710419311755541057348788121291216421488496754555215705388212068311312806332669989627237802530725945934742298484835900508407722367789426033545771556093537705496330529218663510257533147651821877725498391155024130591058388760303740126680826629553672420279694801082265292415181785571316403380897208703244723383836656563789212229152482212937607756423323264996708784693664865628748282526801151113219389081758276227427110360077912793461053723309796262666179272711253108785793552097908190433834842696883423366620216835809775370781943750994163787787507003416958173980718616279043537966578749774409902896197848817086777792988464981502288984092190595121180612297949357817186440215736017148278534430197373936965113160465714309589702437603581300102716674266534329050854428468750023819650754655487525280558417977644289025179352831189732561541732347670421369178346348410408)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [19797493838104496564069657558309895,19481311094466365250568,287123064924724095604334960205500668987,1941288267277288304173486988348,28884498559839123862979032716598354,658865095573719212306296994030896693796052,20771534832029731627527569276624086,170161468306633891232992272972762733783,20771505123888708074341511910153438,20771534851374907582130056791612645,170160413363811540364402269794306055398,2535528504486444453575875583207,30108635492477640695023,17525824338742845138919611322621169,730408832813407233048999805569502497059436811032026384,20284588605422479766244762825153838,5983224797320941689458540384524326489447624721050098031964,309521022099644417903713630,20771604159091850724716283287854431,170160981271278016495393566037111692644,286545675079834017578114406,162184964378315538614845519551117319527,5983140985682671902167067346462988333302508777028505394559,302264220284781501362625934,34536322565478410050959,1339498958115557432478834268451795490364826,49013890894847879477413761609955740799575080977228339769597370,89161948653564465988483466203699925825209479618015,3289470587970322923690612791487375456770626066456133215618283482996218,6277664507058599964072139248440208345513376882592550903295]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 3008627880515239555909081869393806299774122231907987268692226085657349997043444248724990590799013262742283497963384055045515688743761740571327077097683564682456141680194770354180082042281980563163269695716237128713576956312542486739907502364460043426694126513305580106047180151885160613703750089300217560949848563040234865254101911356529966528392095212917177389577333416871830874992756244265037572465515890186836553201582904922197551934924473584766466015553691522631920754528826904579422024680390970780306424918440640954985629520096504345436407441443398643717350763540310069232178406657739099602206017374866966766562747912935803447355902789107112806541811916679381247039595674037905785216509230137452735302608647082973407864081046591948147613120571042828216027538741486287038492441889967478914821466640705221438495879306958187292571213569379043679419528374038950825826026337610594328012534864094716837464869086101288798340910731419023723666007930036653474071216467982850296907903264746528349359336464480444820665026054936283727606915081775495610127065744442198576518260102326473199735487163769700115799754430438497614425759638557044480896418928093059425752852719329302882359524170939654302925550880097979286414313580116493883644905121838954238525556094763436562867097659447450440068764119727833432987307085727674264524886612400835356238643432177868654718261424859771950865315228781834349210111110316150592743813631114179317410161240452118312042648789756614578918248611594922651749429681244096161334156615272259333478735660491676957179938417001174210865945649037929144482051265641647397235002478672149431743718981350571328793382963230222762283435737243758590840757987194795186383043386981803878323188621736503615485124935487761510521677702030202661590588957159015672643684485377131603113924901418667838317443912930976345551262268970176833952317360110248565248362201319477965606840226774702871386281444987303962239505033446997869929523930861268649272233844472604648442985852790991476875106737112786833933389778173098132766970909601454096643198001727014554480260221288951320183475908203957978827837218655709113665635031494116837938350638254088144746953262217260406795276521840440695186051917115808952278650139743901582650148946889294796966324257000005543220843535517134535555072620089177407902149017275495008973962413701006468568341955914195047785539837466806238580079468590473266892618611525781736526516154249037629618221310307008315659117918677020613367199645299788296252503902141732996733088836741847055770593928449391665215948514519839960615042094858798238731458282234910350287998755826343228815530618970485555205395238121240130048428998169658912876031868370590588765864382134079909424946185227747549562296476310359629216812892346739207797298594392737709467094541420564043615764399072781706296052070639054754881329548189643288871532107884350124)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [730363888961790196260771553619999157850596076620963455,454574999820965605759803008,3783299521305050712449117707905,85080896363042316620249683705732292226,957898874543285571738128473933401007071237837364944521,28041825482103433354892,16815458861066192632015828911533701126926524052,3763491271455571158033459764886,3367452007324336988888010219167,3289322497582041580842864728565955716322271353738595047778274110955204,3387157494051966750932156604105,236630168396481928782963299904695983822,288960574339203587943063248,11419342834629717435670828586998769538481217237,16714448743360997212434284463808214,89155748142500299310129805186637029887692505702103,730363888783362451948583364088930548839977006513315544,730371197763420072290138714253234399079299323630542553,5983392441790548470341824057601551801912533673005149675226,5983392443982800926338178434907079050986958202489048489691,730398966294551140176091443174910137216346719846489820,5983140978374985287770234571527794344763368246245551660765,5983140978374985287768240567205505827543779088095601123038,5983392420964150138376457473199042935705500642908110937823,5983392414020723896052423328730415008704821264784070041316,4305962470803562214,4305953665045815015,5983248754257074288065938733062238714780786236195445759720,2972677039846907625,49014773794884184328139217539388181287031244746875372013444842,37783165745836175875821,295005056800081646619352814,295012141034357511824367343,401541078962939360035858822033731549563808397006995905754480336624,36012007788691680157425,49017005012597193574610401278493496640488174497606631175053042,3723869933544035845960016649971,3723874771755891354516119674613,454574852319145377717313270,2416637897188451127073810571000,3451274720703410446195750010665292470948506996495940257726915265781500,302267466641313578116734717,297431761831604795537121022,265991426614281858456248063,261150114426746624975331072,253904972629681872006569729,253896560373899528607063810,227304325025471571130572547,421298182600463260630697020589039359452428375392338930401995742981,268403669200385184256384774,413471373767621662277951239,309521315283707463119888136,3723985993964926137249604329225,28558900489820425064035816133418762,730363888783362451948583364088930548839977006513315596,19797771083476427995244874611613453,4278467070700948196155867684622,421298586002598867689422919209680769879104369726057053498475372303,3367459261469784698387616653072,28559781940611000341638938524409617,18093177169400029696838260629397266,27748544975167638985794910595899155,20771386279225018552927245278469910,28884458940920835214720812751183639,85080409565396324542186070927821397784,691530872677321210459296418401600739630873,126291588978356365786490441421923311387,166828499292906827820281540474875928348,9679046146374939158731400520604048405415124765,1808393823419054820903567757993780671503599269955418839001312877890715199973449502,730364986381592095016350470401072512298336183380434719,3289416298372751368390051975805169000814411788524785462423759670894381,401528423614762899025471742942588753560617536585907020516676755247,295005646213179892297686836,3289480466220902079719887216235286425736793149930972342473287157768012,59621786596798494793549,4278468282136083506145896521550,4090301396164705704361229639503,111947931472,686224414293849740079512561309847308149136047971190662829904682834,4169529558678970041954773589844,873017064447829,59769360522993985806167,295010368579662763821948760,295010665294831615060238169,5983473232139692447702399934687015496623241632469498814299,309521019667412536605335389,1584749439177856331954713943904,411425156335314100424630302535477542268737174427308849480033984354,222464193483615634893594468,286547592640418585009413990,1238086335987229891461845376872,30831134517649564064307393183244139,1198462580962231474401328521069,17606389428134829904078548920491887,26947343097796123950424368936094935494128470688937766259269034328424275825,170160981271255042772750129798134521715,249919852403992775761147759165726056308,401547307809553953810338861531720395139540444295526391446447611766,10385792185696870026214208710008696,19229903342308632714966078421950329,401546703859197255344046208385511650431428808346385062210577194875,549954797872882535423000510619183611535228,11419097784793466888600653375239019559299604350,295005056259649692946292608,297428516934245581159391105,2535528504485291532071268736899,3289317558456972695669379161468075848008796969085697834477863932878727,2535528504485832034396907986824,20771604154251276929176833787715468,223678138060719571755392909,2535596210826101321869578100622,162183340676215143111669282402397380506,3451274701819485191776605422316233995470343603080324332142635579432862,33945450215193973841823,49014062621149961701306548979692391951254843575309132387114912,4129922732009881355041239883681,696982702843496172789981111226475985133476,525619979149222,6130631732987143330545345278175324598313165420246395051954,78745947309671821490118572571120580399080923040471061719474099,20771663611648759716404789316116404,1434212593024582044855484655523209285483414648807813464831448598478930818554140458599290855355,295010369642523277441130429,309521022099574049157308351,20771623995146403237001118296858561,412262447948007033103245250,1017766367095005093505966152298068630227190537221988294,15255103678543313638742456420062008920461074375,309521021252760979771416520,2198811229291168968606778941385,36012007784290412421069,50222797116877176538379165489633763889398324970821642269319120,295012731402225464567685074,2198845085706867772596064837590,2270526135761755632660531070170253995204572,253896265442083553451728861,295010368489570968790261726,2198847497065253061516075753439,1822429098544362923278727667680,2416724938961929592845931700194,2430928277425609911729121161401504976805360930629639061467627869097101315551682533,2156256384372692548474198232056319850110950,4248764971648702724182182485991,261155133310233358740512744,2416681411728744586536419090409,170161468306592777276221595897541124080,730364986381602992027459915141398577708616361645268977,2416712852949801880201820659699,14814406682799715076474908451680375823469083495859683329688114950851967830922040532991]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 5914296306141249894694038196923365472986934012158384166761937819420492115791443275717860610996782883829597047011950473452753525069574729935092286590422309590680860839721016752989786771747418464474516610941573739894569651415151017670448030602016766312176254602110155441973597836582872341897272863699512457415841961184342606154346714786912303883187976604626489978093439532175631288483338967178605044057278933167389914310980974053632793523900222317738474341193006465719458895410761613152573293377245475490633644921219671089254053781071549400489795855002109245652653272973580476999052076079128385344525556519296189523266659495728505167955752078527227430866779090007971626504090875365321927596726456294497280590570922325706508055406406621546570062036968670036794346747344739664621819707575358229523001979629007152577098230350782906654312487636959074703173340885338344134536015483726511613833915250267982175281971677617232600456154750887588527753177713826375178569008272017918242546827596190072777212027142242446332632540594782640017389326686148290106858600107425886465637405462142091073936359457331639860127769326225125003490387216141699754146574694431781727726960238082933532263576556088876772016788238313006981828393799098142903694432198758135763431496555879312763407564288609879922640160773693693894218542676564431132686063880881669072491683769633972322350528393033259336359619238889635329755561647753916940448814452901181313036277660392884772794852343488042604265636841610948624292637863721092741962055315213063215496609912671405732012690094555336436621414873449862076862988976524039881415664070814791243165200587853677089238059042056217152909714959558652367228501212817021001879665226103291388042955728280931797132147163897073064539903169122647286236882003166762476801160360921960084892415095250784233904338536597440897679804227900884832141638800238824281490603221912774593999945665888773110610315652814013252660093423674845645653846726098098661834207202904805365430006331402797163059435431942519363616184411446099902022048454146839189596344836112206076906589395111871602096998911615707680846763727509953638663638159600212811912496705969572583844374937734824322656376282781783817024196148121887688517240496384933138775156253111071963964713369027697089094034282403170424844038882650529878208759116489538526019886405335428101707063003323530791778895285910695322684917424540301653803292433890177044701041560614831908524020819743442070451688874946872787868336999029970250558516374513918673232925669291003300349136840974360625213055304654264239598302340291146921587800636215654746533080153734666568501666748766014551815223638861442172669841172613403190310372041672765470005327249338036024693447831314079774591035801219539833196818690961109127905256732612548511235517280796620339306207269587923809788783489720329269955025897870547539678766963660398031772618845627202147139320967567314512167735406947395573020738648694237667914598044721210930965812523225614094051693049470501543394789380687610996830783401469878946554509560463172461472651675185850278590410717612531120039351895465115348479801529866792934378664720193306246614032528398262001504723664704471330826570521228916665962339590249610012516530720724938782649442875068995429158760160778574055389147552887957618815183580326371557887503970918615478148336812519024511426138435144587417844235263906265731232541635815038292872044137731509803605019767291793973242877366678003521712)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [30911659965154407676517465891823632,49013890960706066437246648569778062398110355444993286639870126,2476109800747425235229465272591,49013890954715371225827277508061158268806311347423619146211685,49016907031669860470882414053183961168578025734054558447526247,89161234305506837662134279584452889567556744601962,18554916981897254793003240806308420325017870702,649561485373487827235755832063880149168137998030135666,114741616453826454426903715431179524102084602814937,121356219874929346758217106254844686815720634150447974028796112821798964179699924126294527]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1415590304352547271669550752665315727956249449583449450676188220213507714110383801275884561906870259915632579602458125169829861920099593570623939050439157246611759150513032916187799092140615313561580308480095014766114275674380914215300978443804326817812503604626831302627921058938403907382473411414109268273232159520911244322908182775703041539975750538528130226515802314269731187158770094665721628018289634978448670330008141422923376332394015819101398333763620294840859813873175882242630240372602480489601275644581844804041809839858112767788005259600119759357020050209222902962232993959698445154422539059575588200511213846882579845160838429114989949519234367628434489011598207389482213632456407914616108299254965056190579165562136277286629205043503497508581406875067465942313204622219906682791870885798840746170163107024631149138603969146287143259248795136000038712775710630050950682261936013778340087766892642968585215201969343773735306216798895879325837313786983365592752926081282118553812061614039726165773441376687665934942562143514468871224861484646470096953988704683379612611703963343182360380916137890141518691368554510345110130615317667349556325027307253056439977871688713680678515273431182308270057042173696907559433295110117965190067728782803841664470124763181130241865666117812846550196491709273926132751160549713525278208219157407815822325562327493147510972088694033801464514779462384530951653319670944757692093972521185177469473893038819355928794448285754335084597796696896106354020377017352109905561294360390092462878183699720901424018239173323463493413800148035546245564371803681382874403942931960299009060118933460202903803038580844873213782414902828366832931428416627350739121955747819761131983139567375793906321123645960387148778787330459807399281863570928574290179228053413127240881513198660717677456947379814879006164846230305435160800806280525151405211733539887993777237591764192225431852936911150544766450523785941490248001982046700611369371203082128046403156643524867135708358228255894971994917084724521159123643755837084137191635241275844518291046213764909306834768559691050109138172684216960417876156843275031880990876815463859224932315532329037003815980914399178822569500964947230740414998134485117493784763150068436156758960567813791486227993947326077677927451377184261707565494439137034845518458881517887847554386916435885328017827115435743176909216000363395029651062003495132941703077637698898694574997597543652339685000056196019856014879121533813610836831349489064798357044455639866645863175611773462219910191551894376795655339033156309869994500116245126485513565442041682868898673615658763859332590277525045941084308740258285688226974830316399824149533149631559451128805930842205033356791901295396420541518799472721617233160822400909721965373301461893389247125880773)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5983140985682493474422755158223929991420378124749682139862,76738991254134387790758515300460893542837784266149418697384694,2416724943979443842336330507032,696954784917943419850766515666373256733477,24990275915936674039195353844704062,401522598390708856374330048106449783003245265467319840982255952816,2179001769923538232430102602674,220742696142360387630387098865488797452283766297573622181764205285291080442806,1808324166798580333738985165525316232600904747468910091939458018451793122687345631,10225540625337032608325421800015378396097296563167589721067,294995610878112840958043118,46042877415642322080198397859205334264919926399989,994182978977604955306717914893061965998466507637169168609829425378998043010041955277087597567]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 37417884741099182340219774634015702792237817466990168005114759505332794511524108423313135584034101433065817696915304885655586457987881675280334856204542301177989894475677361129789512971644886959289953152335289566608754021859532268589854870212640759864680762711459744967974678584359581908668625489872400720317459035443233491256968190351885224778588829191271378592806855539702512352819543581620037638012518132621141192313975362785937462537341456594961074370173415980854862545082032461937422155261627144670435728296429810339674531126238839010261253182117945716935900505974501065644152343659740716773269204753754822305977719525777394341161010000579349935436914222001860331004686374311905346625055474078824142992662974741452599849696205976624903321008558723946869893672376123490895071126583515781102197574638080343085837315840012722112868220897827833047264813259041627867686495643370520696711897626066761564192976229314929431914249902641443698784496282299262469113388954042894460085262014902465919671798854976424476604205608493471282373484195778675094218138420488399332147857968502411373099264590199698439559776665644181141292750519320006332144198296203833115017877672760305108423081098937242894950216610711029907963716554143003978918838537310222041327682537292997038936741513486692489077010207999029930778826989937165180996209853712307396047668235397412807869087998443049066924388181435726636281494171798712803421511844003479651343780439280006064138925532640998316647839202063484690066438066280055098903871306665541473335556229953639447880581958871290972143073832668982959305279324084912323566099875522763640931319732700771023045405294799337268727234770045788561614774328989707938807984769281104630763085494778164376016847723660168963978209510615560591236104342014530549985519295910636645377548212486900620756870933387110784888297187044167045091094249595137797338538336424985114647558232860559968419815425788887216022569910358620328973121733911383281462057552380159969329276935530928241951913573523089685350655619430879737727686227852764214777728742601528765998682661000370932099797723145979195893255497761446495167643248452273693500378754942648084611658793907444989021140782653670699778642909266419334806775332953469769485459133662494443691912898805767409899916792034980012151552181520501960313855238202549931870812134877476849640431246979348410482299579055047648038402523996255018857204629930658852765899284538859576386465008205662014697804610144559258917538875285162577450587426398118373285486594599108763675499415339019502683789891162708012496514698039825734500836166910759000508793160956893535664924069881559221728148707583472270275560394007873521105278786494025765482888481463914505596055745753375888754272185838822107725286403067990563014590589327026400972738129838567478942726100148737885669474623674296376660963733955691144)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [5983200852077937232202810351435257440908905245748022895648,251480184870600885228037183,341070833975163026469904451427386586971967051651343798623072072361043116516456,1709663027287422631483229213035055180244075,249912469606897050685832703600873989246,153687694546300332817540309091810437919383089574950958303670543953514585295944106516243597,14814458536848087463221897032519343043766109857936779456906849679467082121584109315242,49013890897841034830651115903028650279059732737113143544014128,49014675619366308056849892318178654284644279010693497292744131,3451274714274603774531198996138874697797356770728058381929693972096453,5040518369665793692715454110888896775879976395,26947383644673719936927197918300965146987247930566518916119523473167377902,15543174389206671169645496697111190230112471651088446558615214509478656975972875265526,1823231503049735477575894515556513376242929544404852667244464415640042272790308351]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 42092937445855579643673132367457858578771439304610857838695225967818225590013195095454944214245498735893069838818892860609437468866347392564913743883260033148214673047629634241027216634713132046645167199949757955563050656961260112521316973305315972715094525419231157941673404007640649492124357612360555563775071724883240243071637934678961566562534131995096916248520023836006583481141525445946845578386652714545391254993900000164494447130065515431370931235349527041137190648186583012269707787330261156338087751007904763846327375905507856081620830612767278313948287278579694199604542058574484054623127183541622835729452403159701859097683895912513712146399373168307472006769885899813629775809742172437854290031743363020454396385910441743049950450044126099679081614903620418974867233557364859929245046013101296001576312670726377015502764206981573699589105781748268498671265757016131585901502267239663775915098152343039025148230652126271572460280505471742695690751206825608550073444165356051827394336342654355239541187684680267343052381477389930430549294104491905122483470831186674737764559934039061864186199755246427200246464534962422416779649203966816542751803408625576032850331153733527396469485334104467124757883317473008793079440128011545036148958208102729963066371174339732172030323085383674099492381833611879561968395654289669611433593886755231226650655605403802079768408812543237615996541054018863155627772297989211355891670184536758705250751050225010863532781474629979299271180037584671484707703319631650349818215896537606290750530400083051999261534634508612645981576518773003861503624527402277431243316608597150260057768969517994823253056912461009708175207703285701956588678766796911190190891575558163617454115874507360125231979373967350607623133147622824722411180866363566847505689122834280499078994171062918904832872145080533293828677136627946799965690753415166364067259307508288561359407485713388747466998421731815442354094482450398272749759927221798635161918781287580853635552041155443922410490043027839439962813145020543181901884798411392540130252183191700567978100750153040643268694843125301318238121322693397697698677310675835249582159295878776137778475504188821670851887155444632381233288813814984491263888399058373778503217727655803212432713122136991619176801096867510393780042072586381209973326771676508440211316674099904679241971518476195072593639674840364694442254057973880202261726262231674008485562150837175550388703949889819181753823318535984064557191229230905229659962119371319463376371953001223321622534170754025730063429234411634098875764566789266663290761015421572985328340735146588922492447785503747458092392603905829622603202710613307940207944076649894468294451067874725347594852078914062074526551945008535766714918330138131319492994365827817087748406093787072360348)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [220749653952051222991515418520465611143227698359762206444041420501727071266395,5983140976913305206362794512889096402697779606953394595653,401547307392616368815858673775248481749776285972311851543218775881,1881862310573575060661037983562,49014675631350987036816703516314533558718403743026918820570955,279811905220483191107787495941193787232,49014675700193560161651554575380903918986199100899965324912550,49014577539662288705277680973262006104486145363682043745429419,32142537337362426976446340773314110972987433174480480442607550,121356584125359304836461081363186210018734123337573729900303270506160470450813073204078591]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 39735783324880575973638468972601070206337841089439353068380977616423748552084620668699419663079174401231868212997292411744142281036793171267099121416125038299884867217117832476203401659610527988017567643147940927173895653039514247154017310375991013073199111747817170903780813713892052858599954599082055879753405286031797113364369369980752264967182929128759807939699647223724031031697781648184939898849055526433825580065908030013390386234889443490438640303009878242183467210321438413469927126145975535111646224133988720658328204077208262149737542621098634587799133058775800800882070931151679710306929176302006202738746803486767671577224505369569450690045465004585572387422966971348239783680230557178214284502270990609892409819623422799448762648293296406891578483729007048956040947087866800402513622693922775032806059385813748734276635001776578414842304230066479449726554700063954977286458409411224415254110602969818942830411035054678559444180633501034002930397694719598691761334132590251444542194594499434012791616399011516029931886600071348380580801732268921426163029086067690121390045157819014010322423635366878941893065612884927062889417023761474940436604228229011298892866147584221927304944938225717926037964513280073452625030677781699455585072529892354814717296059577720272288468633971463085880830904842187634867092203405510613383982851272794070520412118554446038853275359686152311750412314481704408797463013854604908714286191647916996227647377747396499568698956277867745800419588914988759284182857697577852162276404950518157913687110087996994947062305658054103319652384980014352198256987506274437937599008266987742241931758381646971416621370245427936659104687657871014467168586172834843253971314246968448007158346312478150184139845649033331483814969935893686102047361749230193555103555715108509342367273570766232545617103619587368324453744269722618085661654149613975307199351979324831248890407849357458732257607419962695644638113697700204451487828719244026843395522488434572528662397613600961263037426981369206331852733441293534845347015917743096842456539874589463470828168514857555423392216254166691672070315553501881182081193286178735373879862207221875811690500485699837276290065228356560026915352676906245859313999559618331654177616706132882586698538561464446137332814552393185821093304911133135611856783447323153632007817666347713870718907931852937243187407529924215962543647165682903744609445031505153065451354338272710511440997313850496089317510700407005640246981863026838399820336706484564474499004424866749701385672252065571730479544563483912068028176606109741519373096607498258354418738745428456013404620372283977733946846141189742493458145999016212203509208982949654108662603811529864845932102960660999429055748234297840702208389220676627637761092696763571509)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [309517479982376745077565681,461828406732355221535451438,14006544980596807131831995575203800998754052449,3289475529707303687860342834977888718717703541631522463884398085892463,19797493857447309840083888473270773,730363888783362451948583314561657275719943797797710326,3289324143488921891411212268216517138571508229710775794381464967473661,49017005177233892811873176713918090794423437888524793152104959]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1325236671119168981398223149249931127462682883763168896789485051448259888228124155871725283529345187976378719050590861135103365980194854006890258751639642622108751547721600588895668833396294466157958342562894200083135360931839863109223986591782109977334283902548923012756157486540749286169123398456162060222420332439385154566092165278986803865661831631471370860148618992634318471847147436395663759365213211917919582062752693999368994926287789520870576969395948481261786489929695726489190044105310018425638399842683420297778940238562094422916987326961279040511740897131137282412309971502956369199120253681013914585137050338339388608791085243813107824540979510785775622859219262338880418414007476288644402225883995741496858214535172754524443357088066309008995710349088386810762963982022867622911720766446048096763609243944716675195875059379955711050096209841162546595650930142857147723927605021212722601526341475230706086100561050748132800475194999762578528784857898145135633947026836198384848079831157623842623129766302733374604521398433744372162424679484003511364400037856102905943591284865541028026662901543179192559094889084997906942414975551496201750523612141801294182259278025385457755101431068307930281354987905276477047776502497287626441793448288226798238650341343969853032407265430353931629281956423921160597036619866042811918543776960565670821778670628099515783432485732661295273134556437331720825425613940742446758181129227259987884902470430657409091437037024509455063456105678406284386533159902642077117749687072668903097471368493415256746947963595433916443155345095194060498029236356979495526164454129176866051482944447263792378328033472644760289146354276401310759905558510591946328970765305048763774656803892040547378334567402130416554871251634987439317479908580236728065934434077943423330702835147902777340040135641699581219825157286509679905831797326316622205572607764274873189332831659346330217910604036522040301243219427937217327844776096605846750650254479691652350536697039074121168074169097656111949199572663898573490974569446895704772808173278072617686779873941615346565785811897289436099165842893739165512713997849340069414480244888373860258710738316188868571489441879616513401980935630312345223089100539033233183328139357202076574775801812130447749453229211914521723718581200064693278994006402216463032672831434077006089355001911768041125808068775639224703521321604227321663848706009891377691713026770705039094259419926240338485121554024138373997424899311701139344813428529661806328968338008826907566737874856973542441185502820040168135015676746776757189616206108907597358935550981799589421824664990712368063437307369423593778733484281539228924759714897621370527517163520325227578677214564435906244327167350071436554394643609681370309629907785774169548118882429840628117758168402963469848979018834908817333982653091213641)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [85080896432358496339493670092348058168,295005056259504555800029753,3289416298373315362666954683521572672110244787360580685808275638610687,5983140986778619702420932346876693615662406451117213248426,49014749274945298490585201658443939820841455737716204959591403,49014749188143793246228215540490690236155974634311059367160822,3316474968081997424858340510112742918590487873458205691258360098614270,3109858921119466429905282460671]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 316630073062418684682588814394049374529739262920875203191042993162776938212412376353476786141409462292575946610391540335797434757512912543170643793868306869441604884979313772133051787695505645614800900488416087072890269737025719355156083439138276324888096475239443303118009960166245321268031488393329416433930429236403517346724793697056168847120215232739019332861296917808297149113563312593767500884121819924690761743355172536551821750427357653698076525317027901715490383622012929029350019221377607098156623855494106647827253761878335563170464806604910840725310860243707893018453149107330140381763521207607086194098666486639411267705296231141338707095652723291176553992402664075404547226290108927342060944387513693842488208177323297015487331826125460547571594107976620404617185183010528377963430042329636067306451232141853334246507351168837005226821141914264167879622467730900756369068587371880046366785992439444489382799932165930168793497609266937674461023598259199837493424893901596483641451478487250140515639902968406764109631812033180305238215491548127407907739418498688823006104550409792167113797316364249629974350144342514854592633246193214575797182499948189687131866709728172970836321329074564579815316865573382520011760124646523286265047890794574523488534528358759173581619681249660492268866920198124688932500517577401995822825073140718784468759060493256635881154634997888410020733867653475588877470907662194754265646699440566489026806213750817940856565959006885003296889628576648112849446183488734709442064298867015407914106260928599136911425827943530537375404277987922984106654216622882538049286005049882510342527438024272550939371813505614461931117424337994970312296846234012038551375646067654642519877124190013412698900436779429896594585745650889340488749581639749751606930674393481204899040700805093335469946004885664224970472924273055857524292310889632727245894473715197936330625494205599791355198985755116433528260360237334158264123138935537798104158770258869278433999076747643042560525474702996302254246312872292336749783659803495454615590572409728948366692764963005146173662172929622813898617214067087014663495700508969311190981404017224875091996421771150860776901228532694307448983848600539267461113907682810621808651477321861685326159805106908037113612957404953739349180350622193428560034542491215692702092444629875729215598344284500142273381722443051344428557323737530170449428443476682814520447549144963861971259614815385312954447820978494294608713661021458874603900813840330324803944125152387893511980225255186632229315080699049345735482721154611860019991506315672125859426635567555960512719556678156568655976415456202867425161483189730232364182852208894664657473132495711807286426578716696130409877207644699895903560829366376679849553475187286567821641498538597561783957814682121652)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [696982703249649478249851419846925911845931,3783299521305104727055732304971,730363888783362451948583314561656980536005423379410032,162183422202011298793354463290598517942,36011359208764097850551,461828554846790351815929078,1099418914305411901283685788933,401528825937752251100389569944700617211401053271278665738142248222,26947383646330474605454412444549000480833599283782586644985575031301565733,3451274714274603774531198996138876027593279840050467988643594327649582,28272936911311599942884305472323110252503946430060014295614546888369007955,26946116411990223932135990250354582409842225338559175612671317401342995926,17000250165318160726803357875507012704406575612421335791136871144393474322565180059098,401528825937752251100344968454303555965117981834733369015130287615]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 51850568340522299638162350700458208184235069336817973510558603213874793999842997656067813775754626808341377876493942121609390285470126222141776134426510865481904434832180240679819476063492249327242216470319268915455857544676779195617951890579967346097293004175341644351907664608655439308613597993658356516679481655663814547002895393097822618187466074100595360690532408587751282384472798203267340624460381403418181685952086263534600588571425462737835090635138316835735245164286681871969334440939868876647809071803612809656286484109159565960451147405237979407284517447465061630638873062736094159010997605267279222509173629177780609956797113245054552250613839950747816112426672599142606613887618025029502893980596887220283180474032950334613494319851573528587484421271253006487770518360129694033717731081163791528802296071470518699133214947852648266196526135670899644552369108276855082539599969401689412530076629348026469504579459845926980100803819075538921892250202419556676802613927041176338865892854850390706091601269957365128998760339095775107948434849968542648423592663467757469611607976645629714211124812926206843838126940257286944713189307730377130062902608131193985256002729396529407710033000558405217714947773138148863003267687747324185590131077630139850301175976620371965264441709795527060639712643803219604848980581715254462287203016387868789939036695776961990818543826934462141671807478239329532174799821028344783549451417487273360498955777194763604905035931726832803288911154353892749934297039724489545678305506168570434606884493978670864148081816728750596273034307418328029324006235953969462443242531281691692721380954790621453664419100851615257214649271207958698002246378104802158240181580770943012864912539250166565831345522455319855560437192720932660061020044216076525487214517446935705072708837433292208045324198601382327657315013380192538678338881120602375272310970144681397520639634324816168569198337428938956643735663436964621127174015121937335487907277842384682900359860701927240556703406857113626056499433403144097433455634603569751774734819460789382867588165270247193761341505895074806049079848132375019767795323403303861330971780576765871815284804476973849495761779047943178614166322288615117625484775928251508359762179313114311037426258088444229426019833714132386177410754819726889165374491921902679654458572286988943787191496546404435979166967336181952206166653604181747711826993545882144306513582313711550371219162820284027285856696454643099402498301239721914521204719856374587271079366089632633496222014756656788750833512955333927653799946292761997749388991642436453131619508280628602217071341578837821516843966372910646195498255753683068018624184547097178517285604548962323636619717352771316903704295767737505028599338105321802762575400236462359917263251174076330764595508422005820592265854272)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [5983245749409351096581114038722026764438683983824768364408,26947343102732437049371599996750727664295158140253201390171796165678755729,114741616453826458240016529167690725410757301170088,401528826060432712487201802882939206747305332979198729270591909882,220742806597314550342332143797717034754348462974370799942403495485410795483135]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1533109000700321476585218659341383001718365645123737730590659224447687493866339202340295285458350636658576239805098587574287372511137920069551635581792838490627319845953681797200831726199768007661348280867044804798800226133934104960760412765376225578000497036099402126452450267977088208141099384757264294507830282152320131581785589332853939937960153495100171511672132124465144694428523479813931621143945169030580429154521263462604039307531037885544727373199122832753448470814040064522504094284200320937666462975783728425568322294662126078059837713547500476663117545480069668249141271495629401872022564345693522175285454711618786290362889617539755910439674803268073954625051025917509772229758313242244444023020360197835799968059718604331441819036279994270691881791652065847344276876305010328240615883694055967520238780855528851537862627840261644470433590958930586863323304055191291357864134986179614917805483944934040967845571312730666372504338445220551291491298780187267391856644363981091716023039350913305142442417211362507326870404803914631595747421052876874470038927984855966657506060655244444762228495990164010260505606590889234815909571807609362671680851393149509114427738308028906566212930461962030542099191700639283747664099113163675508397479934271821196525234274460006392990272727597354245709184982877589985314998006525913038332366532936952411430302968876189281541385187230660401261103712486404767290665714069884470155256457264138656421594394019022028491372915235066088282747967111592965915924829442089548961837267226642273253275130555175617266460843546162297522275977186821828758208257995162488107705990034899623365270647247125037996635797211842772482225368237648048899074809269696643171129240277832032914302478167714067623632016653413708725947505219176093709250421359297480203058920543379234307008706880363515450665539344532588012243837967889890045831783050469476520142069329412382957263304021330195491907539528133125331060249793279581680026328079829500816723472646129530954695964360349926408419535872348829584479182143267578964746881553890624248792454321783651138374316345058841614640996259559528068190294691744404661136826245897743250369996697673030319939791048068093196923165495986004825690338343748168464879210381611561117980875255261894353521304149226894881420690973101388006383722882911086250216749783836957725414803090677478118650073965883323661555068375604106545489100273183505725132252465603784467690088027006203789301202111239744529736014246185340761293136534954058903586768855723789009521129428571877082546216483148686593548456110900669975887404044896321397053451429931063350075851676720114517632348780030037964463522096420206267824606025560882883206185088945964467552239238182514210750918507268319075880792666507183865874918759662397452976471401954916947123361897580158891128)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5983245749408459066773172813796365335707778049364529148214,28272842487315549841421103432995457566349957598839273766554022110183387457,170160980835414313440000089880857571653,49014749274955165098508151080106195954830318014538645575725452,49014749274946396088684165662596973845834020316420709980467615,49017005117360919138745772674711344688168585394456914089636292,401547305921516449922456497479716499067486357670131392526248473045,49017005380771379836268031432550903483282271171802647872565741,8144334746042648030835518158218045605798763347631609099551517005707256035006183613381920797651455]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1534669595375340148175518360454758284096484394584671862373928655677547279214806073761758305780584025935621718127463772732723801866761260682074154246198201035298294410773716296571068685742293783997835098298880405093385517393734533969742209488721616790629057685215936286286384585916976401343604534998723369571272117273125646993281143776782651819346818518143999824752963896412350097246509702908871440751469989833433637556810151853031183505376103054655361522708884400882616863988266907772061477654922376686768484735026372955134475981144511822336620441194662916228424657751090863142533546343791270436550275176064748783551783334015360344503009828231981099104655832646621295986891081175641979361008952753774741383264153885694177259743829246785054463827514534251437651721033154727376216894256947155891946602362625999652935925986902326345503235138499300920221193554025610480901212881405992467787400785379672637646370905715070959433123015102161743903231460768100613898469480802178041203213692084375772613992304586242310395531234552055698875131287587446376926874857794001886337908358337594552400459395839855009704781141547452461156639412379825058242832308963131308517841602020060018178216717905982879104400151746421233248839149500547121738916423165957526328737936659231863579834661653110202382622813861187969855137275125365441329310568750781056971997951469164350367113908030199485535499716082663366040692515230300329351639954800334177217670355181315615916526013339780446952283372762927831128453414602074112072339587586277007883681562483379832274778165053565745195899266214030277657241486923159374168983972710489457306858616927296118451318761547918528439342336011629958871664565426641953425646510280064714665139896167581475844717977224066609165820522295337184590849484459520583662011845513139948174906857621678574743134570458607685563770391819147842256223095992474344682825952153188643430326734084970333985569378969024321466880455935039426221927223831728603916202597087020885808282809929393494984873694170874996092675850596456936543163013647537533776034582226220086685856393221924314418237947384105370534285789663276268274168504236250251958467332950809135876681374984011473839394137462990351121016934008463137755433085592601898690834112375490790149508414028393890093057266653722653447710092786665652480712511934898346103215580355953521256634651552249257859033678812007839239515409391966553941966840803299680256559153357552870979201754006946084322391853905890965417284847605500037301681566729720746462302048064688932318720551794969917997002348853658305945178719735123891205378979566880591385575146458895928992098700759167318024237165779598508504396966280383178162465889271644166121456003940346880946271626591356486713771566745512313994870024813843635588458212676283082361538107197938990430809051738561)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [730376678394560063176081978065311275378867175860630094,730375582268332064998893325301686738166602433911223162,730373755391285401370245570695645842812827863995544552,5983140978740360697102960301078715552942439001159534801900,226183370381072074711394868035778356074730307913530133150025916204262374142975]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1454812473342775597923933485241656116961093345260428330515360925833368803222098389257737025976680647249757660946558053621504149219089253196204237451264722655105032700228654005251286301752034875501392107544096053751362114006060203645654432901110130186199786339930976519924680902362623815849488645619601097892762245829883588815325974385574985889268882425099602392571296096026068390546344234672406254694627889279110183723844216327077534423061073831438432829968805790675888030256304534920023995885810195536906798973991072552202522109489489655531674646851966702192828402548307644315145723903053501537579003524823158193250721107925588534791920890523578071500679400298058898990530637794856090697420541063642108337046049176622837697039579442187868556527778605557552504181184430107910142248249272900586287358907982475867386104218048449519909822301465657374875337953823148680131408105088356592811270193156726321933971486037416736509151700320482977515642562853116829636825236554838347278295875513790344656661974040821914792955294746646237746140640680251786428342347480465317512053306402217181752695785056829566059453180607421308021244234008369857723051608722468350717641328940860325572131419128392114085015049262324751184400468089865522905329657431370830889667500036864480706434982251174251802502827664745360547515262894118757987110429564932953477482462150622440255401932029062223661325267971632864929501300465372801579581118238996412825423005117720785161245147625936157141960798710689202980074643120553894805613849060137511468410643564803822911599434975301334272545989306044630240701930286182048883758533556471675738343013340979646972525898683303701975868407246669598479283522724064823633848181050520524786146381645717914920193838012784157989836692330353309576190708771583604069274687900440903139731162900167621231091566224815751810803467369045647808191143502303796866602986145723232345249955419875499445392772298919389244256492616440763010999482985552703658810759572048454551602862103041472352319081662064875559944117458072442239462206982857132505470495092847681893924502001479620394793643103039348914069197194224018005239116015738745798383260792882250028019249819053914141567344873416120882405596596067195014032781774564325291524390841747688123599795903780382478773818598750007613441713413808402466969960022215283743092401015988845877923533206510393984741552833092971711047483722471535981726650198180169677828509709859029799287137327146358390527570657395250339768911503132282894394765757507824195960863994532037448630089069851791372159759817815871690276358568635003493914290466201137670493561528115109907631753630402565841980102831001584673563020955536975870458100605691993583030746751654565153214035399934472257057765133913827140773835079303365214697449659556249390544317506301179070916)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [89155748142500299310129799140827268131834988753946]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 27 s50 29696 (Replay.Compact.unpack 27 29696 1448939360387602009155411482910660673180164190568032533548685294352302162267695792546750928064721894907512186815214676725869538784541232532612698033)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149273332760011886696253239742359913423645454425310103867392 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29722
  rw [show get s51 29722 = 28269553036454149273332760011886696253239742359913423645454425310103867392 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have bit8 : assign z 46 = true := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553036454149273332760011886696253239742359913423645454425310103867392 : Nat).testBit i → i=12 ∨ i=18 ∨ i=26 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=93 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149273332760011886696253239742359913423645454425310103867392 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149273332760011886696253239742359913423645454425310103867392 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149273332760011886696253239742359913423645454425310103867392 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=26 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=93 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
