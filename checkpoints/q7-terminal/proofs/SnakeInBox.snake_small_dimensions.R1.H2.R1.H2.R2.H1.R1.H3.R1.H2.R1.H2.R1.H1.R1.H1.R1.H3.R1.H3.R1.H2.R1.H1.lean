import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
def a0 : List Nat := [39464374272,28589718409218,81366276542467,151735020720132,81367350284293,151736094461958,151742536912903,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464035519238168,46981746714,62014132251,49129426972,62014328861,389272487235615,406864673280032,371679226531873,512417789546530,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,420063108370482,406868430917683,420062571368500,402469310664757,420062570450998,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,459650896138303,486040249208896,521224621297729,459650894303298,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,178142092431433,208928418009162,459651433074763,490438295785548,525622667874381,459651431239758,490437758652495,525622130741328,455251237245009,525626425970770,490437756817491,525622128906324,208931637792853,490441517404246,486042933760087,552014168559704,486042931925081,490440978436186,244119770468443,230925093015644,244119232548957,525629111111774,512434433658975,525628573192288,525630184984673,521231601340514,521231599505507,525629647851620,33021464677,31947067494,31946543207,31945494632,33020809321,33020285034,33019236459,26577834092,26576785517,22281818222,3664450022650534889795930886255,66311590000,67385331825,65774129266,65773604979,65772556404,67385397365,66311000182,66310475895,66309427320,67384742009,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,556419732115584,547622564827265,547622564302978,547622563254403,556418657849476,556418657325189,556418656276614,538822175264903,538817880297608,279308438048905,266113760596106,279307900129419,560817778692236,547623101763725,547623101239438,547623100190863,560817241297040,560817240772753,560817239724178,543220759761043,543216463745172,279309511921813,274910928015510,274910926442647,279308974002328,279308972953753,560818852565146,556420268658843,556420268134556,556420267085981,560818315169950,560818314645663,560818313597088,552017925607585,552013630640290,30506011840789780536712618436202659,295011697808224143180173484,398064284766386,398065358508216,305892473645230301950415035,468440545136833,470623461281986,468433028944072,16950504684325989337030410764894259761806741708,27585315141255268490995351576252621,28883389355891336869634975299932366,345287726633172,252565733509590738456048842822395793624,111413072089,102286266586,36750057930947762262238,113023029471,99063206115,111950074084,102285480165,111412809959,3773395998924552176819246731496,696981374102783361978077160749058582122729,101212262635,3733781917667420008022474756332,295005647095979992025796845,297431763849446150641553646,101210689775,2828570663971066096,101211738354,3733781915305948501027127824627,3477198968457203956,20284875877634163164006128634532090,3763492480381300689685441286395,2069153403848387370242970064074012760346876,110875087101,94768959742,3763492480381300689674971222271,409051883999488,111412285697,3773395996563080669823899799810,696982703574168056091517481936670884892934,1911606726309908463647973576968,3458977827935523081,4179440331810156906986159477002,309521907741522755330183435,309521907741311623594217741,2466237714718169757560147808526,2972668251002507536,2468265072334999826,114097164563,2828570663970148628,379621450422038109478523161,295012731510465797989470490,295011255230437562432753947,2179001770368223919152820293917,20528215269236653302680787537269025,295005647204097169408266530,30506011840789780536686226666983715,30992789678531565498054730271527206,39195906346,319167042423477280056840491,24795162540335207420204,29517817253581004345645,29517817271173190390062,30107896891158669955375,30108185121534821667120,30108185147923100733745,39846372423459494400307,3134852824983638325,3711348761659150647,3711348765417247033,336089347386791491111817530,336094070185633119124132155,31584104822205959606588,31584104822205691007293,340930363831959589640278334,32174472690159777059135,26566410312165588341057,33650104160455031427394,33649960036470056161603,33650104160454225039684,43388579648772437709126,4143711926126645576,3351060798986621258,4215751927441756492,4215778316257694030,129756600832335,402469848453456,411265941475665,398071264022866,411266478346579,402469310533972,411265403556181,27452034198080779260246,33650680691584670011735,31289353326164871090520,33650680691583862575449,48110946184425621393755,48110946202019418050909,3855534333513404767,4143764709665116513,4143782301851160931,4143782303461773669,48701314078768254816615,4215848693592887657,191337842970986,200133935993195,468448598135148,481643813507437,472846644646254,481642737668463,32174977212080062009712,52243088967314674127218,508035851194739,516831944216948,516832481087861,4215875087778287991,20771713134087215073809799312281978,2047375332365407694500056957029581749096828,30992789678531565876379095108882813,2436561010782828160068721873283,295012731618618168333963653,2416739460830457272853517996423,2535609505025602480425011155337,2386981745581888718978416480654,2416732202847744546635873948048,27747505066844585657975389919941009,101211410834,111411237267,4060585995976298829747195679124,19798018802064361204413032713818519,37635699906033354150297,20203696715578226576055978371223964,2416692306082340262381890441629,2466271564641623431916009689504,30830530399283615123786943664918946,393640733708708,3224852227480261030,547623098323367,4060598090105047969224826229160,2476113429001218344078231376298,251482546378110312668205483,113023685036,2416686261453242209024809800109,36750256177291491479982,309522645467146318597034419,9087618921352024811394728581337527,23762234893601007636923,102823268797,696982703574227489305465317472948042207679,3405101791461773764,4233764126655844805,4630230433353634246,88066000787961100660617647260485692011685762961870,297428516934245611226206671,309521907705489559727772112,110339330513,110874169810,2535609509748563508814213517779,86178107860,2337513710559841927693408276951,309522350427347328759075288,112487010777,114632462810,309517775202462680950510043,37783526058004213338589,114095854046,112486945247,3733781919438559667069225144801,169494257635361510844028435956245074403,2069153403604909313643881680776333404279268,3773381491076774974126438879717,26612432974071876165585884099514860,101211869677,3535711512562530955135843832302,2416692303573204730794384953840,20771693319789193640304440762831347,2535592584787088904005767172596,261155133526665655663464949,95841587703,113021456888,309522350427347328489656825,3783299521305122741461758972410,3783298311640982981925326918139,111949287932,2047375332365407694500056957029581750145533,1372178030014700628131129244921356817404415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 200103888096010444978772090737374393146497554345778249925143664600293547826826074399278903875566335754768199048288442090261510608757389390451181882594372179815546193813584157381741289706870557810366820355939883027844061686104380142000445911505198129045232652158710370802839840221408989847311326354076448536070197925120705465653828020082310087085975219465686493878127491219816498808374858201422291406862789360502081671247741842763659795855537692323185699665574650257362970759271383175292113794762704762437367422189987146435509682939378814655436122764191783079985368347946983600793796332542954833271578990963272252056741102587316218865171552401040344823143595710494793494820335691642463862077692219143121386578291577566900015316703412107218855071772155075154042245145521119115764561670182905019336327806166886281465114880280563863037775163202493043482722637455908508268239693443355118439851005393247917134016775212621867828620691176619916210476460954505880760806628349397753008120070493335524359962588750564701781309396084103123087522256186212158005784114717224682604481972531322046361259330052760980180365415474134659358544245891893230163280814763752425478884153117260024616375723406451184262130367239273562881947560412969540481644104224455291428967609135658769844840630209517068164372781068346660899481741115092152948575164007615718740086321278654345021643587356109632586773840407693192862618390458997895050594802970168032489126042953350909683060496901884749894426149298239742395055951115852289900178587957531600785273849613865616529092478601691135654013172910998721959816779689950730774732946016950279775399945561981689052532401061580096978140123047580830396505080482394285082409137923861022298244487759525185860238043533244504999709601737509523768029656992873142643921562186265000002697060426172694127589368493075539358176696667318935120213603689993632727698140557790105018595184630203966924082085313032085871533718112236919959023486659070470362133268200790658686920014359265800136718382010425770674713579734499235401970548046307478511695753179502300155606046372478282370284591666997157645407735497537381657624953952859293821700955387065997313184092307319436716967909535356796576616260788885775757875775054047690468698679650855427527772479304441884874204957777097663745961264227580787007490168807980727434602031539408991398639176465047671740867973019521256822492280236626803690950167428918851062665859899796128770672904928794982578476243815229786149301910986830488967051460631239304949339835513256440568380061409588558972937422704159155473929070488710347045358184736212920962905084507718880899914648225574922595152945537115247346142883692009748803148104083686736900642516059605545374806093151276489685300743594624408236148841949552001972148559462819119355346691111431236913015870799208323941172605536976890405568239797814795187202459043328390251857871488256237537503233558781596434401161734402373217860712434287643600920148715355823193467667756054984973624623942371011779053335036591554396778841275087932374557072788369586559046611355188080597942843356144860741062643622376053590980529498460393321665137368513930854463684214800566865919105793546270659721613873329912260536793475776094241294945442381087900088284586940243088545215244810585849762187528657496003142222040454023394959937301200783284386364984063300362102031647540735253646160696290488957332201631675440362889706701122406340699000920259727845391506935087272144083284642452413090616955755958503203012553229413752510571306557970408498052019141954111626398382454632470257372215950437454385096037825334066645832673182638112395345475537000882747543330156411135774312497835162480585620727639252824164868705718269205824361883087697052299952335285832690686652809384786319785766082304837620332663166933282644556794702328224845664589195712377216623016824962356895345432116811238623329153033569713358468254735815721171832269351045810257080308825692587120879270462311221591563008806115451390143626370759538719532058565900961383461399794463738302497491555558998923269157826243839616802887601931926363110662025761302053176740741077940482355640144428043814016452858799353921263965168082172888611482022605608730173926839643279362)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [167502200840368185860295686196086313472,2900663432448315906,37339615071783410504198,3477194569871135239,30992789678531565876407676505526792,28558900526089675608296530588996105,298635670749404501880967690,301055294393100497089925643,268413411711560619584590349,17525992690126003298043480203366929,302259202013680962824376850,308312096280054001072411157,147559967137095173201442305608042385943,1911588588438081488895001268761,2828579462211572250,2139403405146746744934171709980,301051014243997462827766301,128983229165868832938474230240881707756110817661479,3621230590160048680,2139420336602033732033748537899,15745023092865869587409724491828464783437992500,36750112053307322602038,295011697808224134318658103,2179001774795568617424694121029,308312834257920928134238791,30830500685095895032009041818554953,301051014243997454774669898,110876398155,1911591006289756746950906417745,113022505554,91545834067,1911605513251928095719755813461,2525631026440058426626016744022,3909566521305731672,79295429557859628966097119335723319337217660686944,3441099793833661025,86177124962,3909566521306518115,2535607095586705494845100036708,3458898668467163749,94768894566,309522350517476503427224167,3333000191993844329,4558164037853516394,2535607095586705378292838961771,111948763756,101211345517,309521021829358088429113966,2900667845796958831,111946928752,301056917958749768822231665,20528264756611389824956225522438774,1176144145753431295097907438469287382356604,279293744178296237845058174,111947715199,116243075712,4288379048182891887775764714113,680641835962463888170527536750125757371011,3441099793833464453,543216461877894,268413411711560621195203208,413470488450011326327755403,3783299521305050677269577536140,1377628527707426860614413902442561497010832,5575817928178087145992442089390659275862708881,309522645665377284733538962,538809288495763,1822466579672259847426824639126,680641836124752875560683749268301346640535,301056917436268435808064153,114634429082,102283252379,2822658050524519784743469716124,696981374102783336583550101968687838139037,3367343204000553657863777161887,2179007815440115920856705536673,4053725690921357986,2139419128709628192471013135014,1355828522015276652745439192563917984010932,3367337156567550485514051785398,642530211840993306454961979872010243281593,80427705743798627038721155850341847739,2828601454055199421,2079929089491877701312470160064,12901137835038651030234585723998916,393664624464581,55909083881604746206737262311732885529618213638864,5174301060790273095877996888073192743452938961,3477168178373071570,3477168178370843347,20771099036025932394994484458197718,4630195248981480151,18256080245173125262425025298731737,409032554287834,6824839341016204370939607215787699153641280219,1916638458125018507984374061391177277510367,94767059680,27585225974511820179247453560247009,18255753396360871402765121683362531,115170382564,1050917573835961764136852264755159160722157,116241896174,4053699299419362031,305885389230775280165589745,309521760131528172884660978,2466271568035752169513573978868,3377255183991795019451439518453,85078462236196931347891602451451220729,673538885160910845210970912489533541127965465553015561,2386991418316611182935186608907,3367337155239348846021986358028,547622561387277,2466273985887391398776219407120,305894982708713084797326097,696975390548343466654173791035206272684818,2466273985887697643546584584984,4053730104537191193,631625224633317956241957517086888827425566,631628547703307418531639776604539528287007,2525703575124884535462131929889,261159709220025824889738018,102285087524,3377255188124370147898277368613,696981374102783342631869197443093026706216,309522645737434879845339945,309521021829358072054551339,1881896164038803480619021931309,4269795122701570863,308309292032646041167401777,393664624661298,195422895305141992036136612923674848917927790584224908154046969637182028256143,268405146561409287078220688,327668424643474,2525699940082239386080355619731,77103094172332775426450737187856454548,4053730089504805794,45200380361210776541299313262430305455712102617894114208027594,3387157494937428491864644457419,15255065550300759433314986623613685945437197264,680641836124752875561421619031249728705491,1225160094902656701037130306925262658474969,305885979526554850129712090,24849198874864435314514955272971728498115575762422040463594083059006575597,5069032781182985712043330243813522596712866466336853577697903604175868,2535602258555117275268959966205,30830530399283615339979525578429438,30830500677841897176270915827012607]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 84898301478102357330204825930232399846258412163890722497924168003181131981442956271542603473767796123490940887221845395481347535547954109107802940272802975428242906627385704810804627331936457742947095083115320694763762267173459697809011176816700825403444230672976129062049718207530851752007407265594914148593206506407909912439610639349900666956758412216051120381638595654629709663871606103903862794920781424181117154626079939994530902989519885179816219390759903022333381087730088042392172520311203123213225559156392799632617115827620294186689308366902024478993922677831125342054324990765185095993308910945421600911130801563378864315927150019555938049738434675058960371355513296051906441939966145224592369538227298744831490679704714958980398516436127209202110634538091526313280128541264489101495285002955264695055154163152985488759771977583898176095366446539481991899108002553081478953495524368445028365851150342214553954382830216474044927148786004259599503941198844687768817967447701070126329693771338932069400970082871232686688303272651425614623606230927454959143281059750184644442994927103416235947084513835287635163062624912441846265662611456418582827194794751732767772828647048928298359219335910729020839891546349399977284288253328543947654723222591890073675885242955426847908850820188787904991265133895118905315822705179032195560053174436475330670512087425938574617402272906453524637455037835979083906752995021217963856716916038303765160686524320774085806002642034435766771671215163712932567083963273664586403264527855605148204075793598851435989638676294541500315104437255411848672393765719430210353914296784252442275666591039066907614608641914514109184996510571473495700481171255829258180602276901884736618399335310822622105067681033903831293149303724222626073920263586291378550191685516710209937041682715939668306596310462060288912909194355955609336301635408404021245995750003854241128080389391117581377394006567748573497348132640421211837985643822947891003094478414303198197961453008150196676107012202297526942889248780416832411882491061238621564313458484019293550193515116237376848762936376340727080013578276783484241789755191434939739244819096090912924278480814788223670955846962956010805923550666347278002700082209454096273932008747997709956116111473652814452102034927452306606924667200231846503286369140537661893720406411923249534197413547911263498260359174525191066788336489026894335488093128965797387533813752365557507004456690157874087804218631579123758767456012861407521516477185931003370567893282853300329801171671842796044634768250824956792831736666601515540439077184922276923688500344956155505389275989395896989746107352500728187626182092500520892510355221957142978506960819306717100210365375537263708499134637431726095999483711881443843377436961591911095410251041006733155534406605893622756444628579579932671453480095600681198810107804458876125998809988328674605504268766871286236091419957281232086346773481368052548366719410188905990295273090058556023706433595849063476471371627393888695303184601790556489641923664517228951576393101341842577213459157305411491247174994994751125837401101392833340241763246325357842788295658884806715156373869033955457623780038484011281622196461438898124202709883963194703107165193664899766701266185)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3033349470823950333331312761195275311274662860102574590463042514457617,2535602259293131199588933604370,203564637007577397354301688670751276490431104751456374438233770200313738171476,2228519375481486008107172140123,301054408372735064688071782,309522350427347330101253226,2466271568036058535243105211502,116242682991,301054408678979835053249649,19797543371422103634332423969346690,20528274693979708235415436524557444,301054407381907957998195845,15659604967093457588579049094681764,301058836167914263832040613,301051014117890070554481850,301051014117843888650163387,301051013685478532941747388,1845458154551168182907852350821319798513261165754862222651497392562427284343264455,229719520333741153487623368,1050898300030359705318177883607021543953612,15117822723560956043121637051497218517805777347760797627019960756188821937989609624785,1845444585165710684916000234792144944632734037558148664865107928566418492365247749,35274264416836689204486,165506411576917374084186690055894603018,115168154891,30830530399284500837703067544491279,2466273990020489103136084235537,1372170044828900630214494799638537179632916,2466273985887697764501454624026,20203399551929437460196598840464678,370278904448449576281895252247173915346140111812191111221590234414,408130330277129522549246171200316501002573943684059681477540582711,27499469450638845650198872105709947737781899873237333359448596678001169748,61873220743949962313673022915920154164000803320137282275120479,27499267237867574193494066357799898447448085789261356627970719926351861113,1355848462382493110697730643467762588063102,11107110603837383503385668898249786633925465473,2505891698350282099383929148802,6106108829813464540641921679928448392470830848378948687250,35569466286038946715028,114094937493,3773371812585659403318149387671,1012765404690796829343510233937731362887064,2456345078130338049196224714151,1050894312021853799330722224496501861553582,84415795379336984914649524455013488066,2525631025554398333770639775175,15254194488525728526929091183089097,37783417958417406105035,261151148903849342881535437,301054408534926234663261647,233345855052712871863293394,2756535063923332563,355469362525309389819187473415890885547330696648795445893060138493,1792716119601075703913057785343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1445943581505243463054799647844728589745425384310103401669830120434339785960351643781581361600366909369976876054559640828916734312395084389813181715942008075853079406774296048687424953794352156817433791640077806966331305249819655441121608407220065630179475231684228983295090432758393429932247038606130108290055660392086158752548025063420499429110002330777500734843641241907533977096102792465350049905622139375670757236945570193214304293581121779208159324275113568469805633524683142048681441818610652714917357548520465984863955932843325382004861345601216697399735299536615798925870261787404054809361278988146703193943531727167466767437289743193025549195519116358427856075774208448387734052642581438220568401706600609816188679793092405759494637673047268192043310019901710439527230730796608899514562280528728339481688445805577958497325534494245980589647266504155528624238481730080600507587855074429298903086917978209796291470989657139854277858661072429108330287177199501721393537868682212674012455241153252353534785376364694512326171368357549542441792474721073977329317231268915272119136084401644591777210574748150883145009477646209285896249796224960388550532254079336217888448117195910749307745422975569465414430276469492455758630933752858349057336062254300278569505374890688931413433366573409600128967983194814369509073333129033290385197559177008748566658814071237997161214696846360861744940753365217104709843594676710229491696889956625556676443315364840399172992031435750188710549156309686959839734393500920846682489365675672567542353853411340580396793776856543949778421319220139182329936184153687663981846603321931353621649585910979147641099133534911072112612211296207997182857000057423685807541108256524301176829522232203230582215262770569189079919534461073824043598735545328733300396226576112342047507191040366489675403305455288740425682264592827522185995851304571387664452399153390646842366815164412240432793202267818216832389719700150296052626440986471315985097964214838058016790883575684746079787322007657912746244676403707428851890114400218894080058807685966419523727101651863368185128018718651179517152527191045098099859471717442116017727971109779732369696525834082014526275675052156737291401486448597315246630336442511184115404761455685582067076812675818815869750561107303965041937444774801360604824424129300166578286067612757490331189735984218824273967298565288345290843530600995347692629021067296777194291733836973401543465065300556599020208527540823291361793480615631340894207237456076744169757828594693447240255295281173727811566349824461765119553553348855642544684747245369342278056429929888303643040122711593599680778732258174766623115189781484834477382937195082478844742137486639368729040971344587643774963615302747756274220873096085950128379240140302562925321574658608309811394557181347262967175351049301902551922956261923070686042986271570837977075667349506029062597682886344127509008756070357202465791107729092211916008442751611042771003484962801589526)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11683816842826925920105752699246128,229722176664692030702523953,2228553221272238479611954763315,2228553221272238479611954763318,2466248598445738116050577987128,4630248034129548857,3855518929074492988,101209511485,17525913461963341441844470649493056,3367337155091774904431989626433,5296762596449052908140438819713109760270355670035656480328,4125695326173926985,261150558553991390600926794,2466237713389445674113899206220,3242734684593886797,222468621638926662837900878,2466248598445702087253022086736,15659842680596105442085650321675864,18256308055159443653868521228506715,3724034349964639044084047812192,4017683700299798177,1911594632919551361721002006180,3260977809439725221,78433863750121253229365445259921331878,3733767407458171298334319974055,355469362427217700754945247286160790428388829418870877436653115132,165508845783009060923389862553092298525,309521760131561166825887519,1911591006289756746950906517280,2505891698054629703074910246693,16949922185389086792063238585050590917808756588,2476164204180790063686679861101,2278068411781136887206225057648,1355828523638107132124878572594401634293620,4610657745507829485746144518462246731017576941681878560570047659120509,355469362525306396298503411884385736096155156958645732352240949185,8311237261181211256196228956509733835165588484257448687158049928467319567256615680908531083810807,6275569971313274391738931525265051986440219573483839327246192096910470292581720050031054117165139735798388735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 576074383626319144233738718253485356252579932905332641854428480437459958104305060809135715059598917189231540011090643793475639460171527924949197902004434405121694890353113087003109806260340855581265467235210114078846873717407064248609022232394423003068765759665606715219286875232011092763669608685221436561623412577328720346068764128261025515680337467667877508225582300360537228978822035583437892472855491640340696597123582926863468352180194165655905582151383471227117556961796179551176519534294613630483590247178639048879118812956016496965574192329332722861292583755298795655296019823386501749916137267988535467717678410577388240345175275892742992630883067823142577384886257940766097334846863723798478092399333851200924426098612769555505054066924439136882976218271037354653490007217179834506134874582059000146582945083412392130286956433834175852115352835100433080828350353570629604000471776930852258707546851943750898872558564828353934917390463285310989168909751421757026609786791417721412984210025380837914676868170698389818703430311286927918679256964751993795755640046718839294317971674183306211633905545172471081106223656124208528211597538579157978537286152169963185016350395610006944670881824558166457553627698074350677012196876946377418714604600959611203085328279476446566991331541340652667582673402764057746398075008549629394246623876252781241475818104839282167304348954054386841788164123140059663884621192375336246836034353377696352216965526844471542947746287334426730025022919721169233133300813326345675049976570698222955843808487544425672326284736447508979712819697721113819989180403464627984883027691885036214185371283631533738727082903135204825708571105650797839780100221854322612990596983437354117296464059178571447936698637267379944679168514202781583685893858137530859167592769015045290770886120177526031899800061897764954467909288776979156794415016644787703660901445698518566317164842920166949337857610763811776453896092735092534833925545049969715451477367883858083662128420154422787505122610406752216507147535601803319801220551563401100183850431391527644226629770771819839879736576478933766636810042766485463231095055332515861684158017602025347655511068005383517683297365779539237207372428610491802665636668650284339903510111770570624367188829799218774245540708170100612724661020167298102021341549237750647462754052651619217701963802524766386844990275646818682707631523494588509653152907610907433998709999135413847075877782452028333345135419623892395725197960005440429538399698012078371130291287353429027964723171636910668196291144972654169784626494849360951071192392082704792303531325307755200358506333098653319836221607924749511938137101704574888503639807325223843807309535537074827055062169887195668215806220691225831499170312001653858787106503571609855124661812802045547138750846795417216341259026081396801870871868065664131297083929266967613783505655464038400200034251247245328258172386810365)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [43392256155666223236687648931026247986551317897992577701156893,3763492480381354750471275681824,2535573240645719407059767662625,23123214745060572502395818968094754,305894982168248144163706915,229723652836803212342007885,2228553230421985696149980944466,111947454547,1355848462382493078051862744572649542555734,45200429401053103545657130112961405084961835564164428207528247,2812828269813671312264406636856,76735526989318314931107187564606903554707871373639,1388477017370140831454962389445131918678358,76513319255,165504545258454903142846656840391891290,3441161375345219931,17444427290770282246794436575795555,205375867702510263550828125266090531177,4630261234711533935,3405119383649786224,3050432971794649077610860648817,43392256167639940775930403814139486899787645607278719042623935,24738770933315786318447902281587237187987686886865081247785452494538447335,6106108829815025625485555012180801115323396261385652017640,90988112011034896458234594375530182163222978271730,2601898165649143763781255368383119758308294363588846831544754068134392,93547211769113194601980583546057139805767990024703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 563230920692761191131153350719937702424363219894516751195347764351111346143863332466581207488301008338810716388395630524238062600098124988313604819540196698760377693345977690645422522491273874926241421532265112569881381880050007047075170350487405929249420467135429455334277409372632344787308794782657593432601941761813279720058900571886258358344790522710959944001258301898627110211432697755464596963402832765169258105626071538126184036328706413579761637738672262985882504697692286757472634283025273050486634695648175928828011913353241576591928391485228226427208230480339751230086137607945539926270234768659457827052272350122562488693120205476717742299675813940472882246238400441569515329031973109946071063081839886553020344612136705874160412410023774952557848306871794727545097186997199370994772967758184729896760075899381114436142874267883071861554173955135320148729531547355505108467632819125008150916314062950786641805259332715745902076522405917873088078108479068576054285447828852956703149654428586577669000146013038667708535347204936884862839437906315232254311654691600655802294876461802102340246235174965414139506808844469878158835597306685288056000557763883217081072473606849205314149587464963785429050433816570589911702073765545450114864628199181808243034210282297400459596979369631205519090775701291057041221269975456689373509503429897128466706577931844169699584336553587598886204634690574606647634686065642160924130034827831644181133535661801837793017846477462593188199854610731194844029887119162709458542543721070171239461967771249405290039507019375095606395755104109576669163870252430594061464732044473503461888028163073126483398796836001520972329653364850664321046028798850692649934177130714726114618518772977947032145373495525414754046532285365073586503018105615371281934642361263516342137270543777896560533505510379643683931488408735572932709787995741777196194563074480839405862566820212711290512259729181886988462007642044589395609658321705726997060564178759448035857485816615942519478981525605522953131401406263981183088577238088585282944711914490973548649672817999501277024141993399461851637625779496561045523678617773902555531828918815647226879824357341570271800077573079680380681572877304735286277805854564488888831797162637133925380384774076352353092413538919620374023567098807907383227344748995130798059066781457750431572813146181646236871815766564219188925204364654027254942970177888808198132055634510564800471406520017705166768714195584651126298977715466406104995392189912658550122228840946499767994013036992603039581609659476943390269257880319366697379906992655602183362814608852406502557038955806824965340470287884757695405659151239977184626298989733554123587105447311502815979358194777797481917235808785008544601753002323398457552508173217370680571127483604698303396101354885739167423658204611030078392478180706143799541805208845671226739247117503328)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [17525150808678607002202561069619795,2505823989944013423082502363746,2198814856068718034052647426660,15659604969511309263837104999996006,4928972646105916370276074297643590596913465366175847455543,12668217218896464473995370571171145005161388860,1911569244591769803108526267224,5517633535277922159051535612160533605960467782025997491088,33208048899174875044756,2756535063923334037,4486062470865820566,551988664081304,43593123530927368913029439927505528780213687522916037181184963,5517600610569036210560298448616914164640809215889454046200,6964426062567852359196106706575326621859929022320794278911]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6310154550814947866625865791349943313884282048329379032463906800900245676775184308386217977589104916830134477738880088722279368875623359533063712340144064145112744945431309852737384741110359284776830277565988103574740904504814402202202010492843593707878143668343428995818268224246411424398064222209955730178629098994105176179421855644788050379338276021778962629018203404444763280542194138221770665556248255344597609731227040490800204895519130228585351791649049744393272523368500509669520245011016859342231309249247872225380070664136548884472023844887304867314971626325974611490349152412208383006985425242152341769082579029711614366243482789720069250652822914498014236937613561103415331664748766635439953662881999139234149266826809263398018606352435088615874548891794654951440151449307528657340689234491607249221672014218355072714957369233341134124033313388027883414878796478293981551098289435786461939063689187185167483216509118515034875588043179587985072207562580700524533309554198147097369775734644663692529565747272271037031372318961764287083588698034747321783879559290481256648426820065528777360693066027495741409506058904386779032522867682424563231920379919820549723482159571823005720713533869475834971924096229764049902245175250842381351166639959118536157846215756736853162252967291817191698429643180998601009445899628003768671337847455230449388573258426710905803021241056273460401433173245270135644413457480658122632732903390730789634895470337815892067990609901330572373834605423308184887135777636404342976127925227987230263778906281084407826959172633117124412360529024167167629414133497672249941134508913505049715814175360582999762944065981909045105335731793923393601228108813097559316067143120028880971724755564122097399639747688191023612886516274243276083268631494782485749133592695177415792450764851603990734788412525703291278232690699328765262174712426659904718167013722487645593082824269200507287471619669969860315811383808406720181002262247440718352415401104700553804271218478055844020266993019389492371355021796884870964287318439280285675411596199746317311616220391466271826689669330621000810522957860979840397686993846240665180744674836997534948711597380048580395535595746337210321230077002146367776567944083064232149057068016674056084174634291231654652563310428568398986063400080532155085405312594395168996729252799579096098847571372578915822974407389545739658551453139214497037548672228841266525156784337196185515023112172185329709270320760568506010826125698912822030415454557643417848448085587514436020173257202859898257242773998866954991588950034941652546736497879373679066160473780376573663262086335309726545504918408198515538046437611006409770591410036232209047865244126293736703931798552703411443790894905026543521493767012183051300146654839109197228)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3387186512698874105117072891162,305886717450398385488665884,3405132584231771496,48234728267627761797102700863522013681119379234303]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6573792390201138462095123323976957431683137487133850726833430938288427550521471781649515404164874706252381069068227893583802371184038341704140327860506797453733332474025385585567497190417839287296375344419718853119517381925685656550951565707559623208974046075667604891094962422352148811493402122130436972177879564053026089416364373859565271627944504112256269498577920217192632359160182203648910922241397775094640146358830681676688989513097645163450902257817659609537283945615866171821393322159716608092214828078921118749513006129209020584311516539985730927478629875923412375850295469947783626270546034432606853451772480687794284685147860382541051230948235841634355925648677795224553463574460958401346687788045990546150700094762569395431633976521181747665128725024922959086832040083426561469495308572653166217959832411914940409559720365349442117281119595830240224390013781039044978006774097544955989514630918933507591427152679551593878895387859300513327732720445508781182028533439179566564055257576561136104306649568719000431554800604443990153115974972976678993272376813277198633335091879165450212302112535964340871464316440466541090897443779828672783299780131182400979875417912903042913623132032971795746321599629635252033032540161250067099825789734612011069648229176641166999122841213651497403275226187376246321771532215713685444322260732179379124221932483730008475535244707565972617671940196629134388457733688157978018674009327081484160361961565317061174256730421342767470864316634921550488424240257752529709337673730944804621718195880379666830454261186504413675288078895850421934003947323125131153129447126927412576019250422171041537858886994642414430405267424757594865943882783320553391197817328167008361603973286508495752998317635867161797154417942168444373938727199062913378441910543053921717209780059488230939282145384610197933787536234580720888294630547914229850390167904609644698593686240791809054648607529581880799814462404324277871004776495580746192626228514749487380717402251241971938523588794345204674787917795510664203044180186217113430912953377652300284467489181248643971643851503366912501848558298272067604619492785685451151899248446814774377875894075352883829893623348053707362236949432547478986878959015975773909391226872443153842923996484706047084465027933562569060778969902815272004945114005918240976442524175429872067247532963989390408404353095384032834892860480075915585561564663557701763934032877781627828549450497536242397232031981017678476392858410292618259601861845700882662736771697163536389467112567939198906806439174964667593406159284438303503418552244007272718086214673985255006958566736859526412907700402859204420500767352923756668333512089810717885274055527973701230661565128552552296495864988740945965536177142511163129678969393409101676490)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5174235707965496381101383884674032473605316096,281805747016070815818368521879325122051,2505862676308110854167966260741,3525928884092087371734522666573,4630248025539616476,309522350157060982103776994,2466237714718043650172706365156,35274390528624593084263,111411502952,3773395996563116707419159273321,696981374102783342633197795423546388782954,3405119387944755055,3367343204000643734258934488945,3367337155829680722565669724018,2466237714718043645774659854195,1563828310189394914056948899207446774303009354572267403733974724550516,301058541290275644221693814,3525793482629348993020049104759,461828554846755164491030392,305894982708768070848749433,253902021222753659859345274,253902021312825652406755195,3763492480381300654490599137148,464033369759613,227301668694507496554766210,301058098532389076026007428,2069121502376488532259658396724028643090309,5296762594986168297883645222516367760308430833718051118985,1838047456422754415043608173284863370329947439630187257518362646280103034727079935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11614942979786441483513908180775214697347895087647450403405628325374191738086123585203618102834268841784797992110845694249306869761028923265689625844366006213823181003995542355671064315068028902964911108609299336049127413299361862612292851821426694991019911747203861541754747145556315107416021936957949864790658697085309091807040025765886256324131462147649519639942118528646199894624783312219713455649223476218230699899903910918439502612333352836240332707100970432510728600741882907718743147366576177537196341367148336515872074951529488443053018568554682785945859246159714057481074417676058834737478281709311474820050920620304201902821398733662796218279856702505961728272343594217754686970915878863388943939448873791496609790406159865945102049402132241307017106962927583044452227125542729923444284355608145872678289666254477696112895296196892913121618845518790730542105316595597536886896913675700087946671634558173033704129206999145880139599694412635567050944565019261286877434648819933894548734625914953278128153761276047155947721520987926182048419178210520707617196200043257343325444585069924015159327121558923871938555354137923902148714392202167791175492917596733092584596626662926373186165385979729260782285328464643157440418647041988234848262955458352175626012709833382803030549576497783622119794341872205890796535602362834515244172068878816335949043089237477531363781633957804907622187749879893205434855681122152706285037629359039721106019279998736415810590336331305576264371323554449998695042195620056708927305429975147561237179394833227756467321519718492780826708780790568913586497623332123000395453603902817032916172879472238860618546980937654202234018799770597904361284221026660110886549344506724040535553298436986829000105865277726684303306808856267103724272164553201538922064487598045012252869009636589855486983369343997502555801823351161057000013922348942269771670300558257174756963395730421737816068035002344182551525769650114979353629062846252503346117398318651044611525666382365740369623999220059707593033976580362998349929477707122673372787624568362237157435955210404989036575424215679346423723100462019791966260058208939512881586978511447944843721999305563731655638731179593715398259640202864329298287718482792680904085691992325107851498902230629088792103278024682313311619351900189919516277409483261483788280174887625144359043699739720240362792145998517039652595710008798376379607055865806972557063185572920406700482138044465291478220982050596295528197033561445593894742253690979839175079249759022504658057909314155686254303496113940732673254035529990706275730918418903317318320436070184318870015778350029659581562108169984345842432624146803521995324261678605121576876091707079231058622856608101294187186546893005881582105156837824739700175453502283950201475762871606390710748542873125277801691299268997269761409655883231923200)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3763492480381300654490330505221,261151591625707115132002310,15659604967093457588403105756782601,114093629475,253902021276796855387791403,1225160094983875471135156084039174276522082,3367337155829698736959615803522,1851340786573205404646491160347910930571395,2228553227175755047148752347356,4540037459091300713,631625224633317973171051116414000811090283,6081588883619761650443043049056552113454119390628345454959,27499159271362590199395163996011025602109971994757716090944075183375425921,50021930184643584408707873835277821003889806907685313492427146,4630248007016653211,50021930184643580973892197012392030452048965651230309254308267,43391079190099312109293913916881966098953835277848937974899198,368616323599600073393976945104261581293946300056970501718693552639]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 18877439143005021557081446757089794588281877047373396860555404617646833033642162073929953200974983842658796861691625528071188367737685635451049358461118196416208748905282835934998070859753306578805621891903473624621379454730147979849238332270589307983736409620399210099952470398063487764311540743983932384060545930178268835832990843720755316287260827981411187297967340616760970193653280304011495394744339585226597225845453016917333961811231215726001946794767427324115682730528031217648984705733358353293954678895075113284550946927236104722884079695531321018297496450825693846920978897048507712117286712550896830831468946226470707246133683179729771016223192492607129932070968391847607754505404209346554414568638744027646519092448497079902672752176008701297439823142040848055249946906023666032008810376973884779700952707926786469918240607475687271913251621503007015100718346245037354260945383886873486946371170555862273244643459602932812792427487894288431513084169119167744351978393832454293752426542770683862532173645565830567360923326987653223988492045557984043820836940695606841217238634253234336690062869964977137361187576350222791850697097753761396776522668541656260076239233637220245709567288334389627050774176615210837370535874260377928273057418677656515099377278209243410635304035386521568817238786294668195634971749428554459872595455188620977114918190856865273999013092518179914579646551671174092258803183534565089301516132311570933881863273935395204910396063896473362337488642178349456836685323730936114101601250775111082275896578839395379545411016746243531648641669788604194801012545149185245665118719850466713983927420515551353586512456687773817337077415985617563466547482935374992871842270824314510460346940163554895883841020683601259931696108674890054091496391112633335313465450602919078621773450539626909407287797729598959907490576166049295368825783851897432190079087523982608634900078640825617243192936359644667656880990307936602890552568691140574662917781751862036424003187329549087964263676409064263482102158215220361374279960976001879696987414952358497416988330467384982653873837084551188126357160203507295022122551298567242484451337170019420783368776701444068488128960728880546281728773470401154369346753356902186934826571589946496402820218774704781291088607977451334397064238881118115446955521304040679597671957667975271842140112633837914250787230676022799080363632987386705167376355910707437005424396333108811503450109719407409356900475247578911121989646412285763058682324603773732261910645687968046772761090088520294477410806134219723620201064089505135302555923606828598611166048518820289517288167693202744420299384025399430885757756466277597268418421770674376029162553404235463560993625595249263351548204358805165396180913790704178424872017813218866278223950319595484679111395344688230601622047310812810240)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5296762596447669935214548140720052593024713853373983662630,3377240671420984715371491238559,4485992089236021920,301058098586432271553438370,165506411458017094789034281427580101378,29517763210385475904386,5296762584388898644919343398529492123232631770091884815249,36749247195020614607764,301050276302176912354681750,5296762584388898628583795295234235227853402894816124249033,11106947252349146091672405387051568729456321501,37430338214933704039904493590646024722723728260866092767588608201389127008037841413364517230198700224754852471807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7626356699893232587151842034257536410994522431564752389860511875998368112113406990622252711189286425586219507914118753870983218661114506463393640698532230989332803428412705383388088007183792758197896792047321869910424897263788957499919778297332476012590442289049269446935537591914660597719632740092534495705116833112335968613268908252686119214323610782408725057347040979786029813305146727168047876677427129415897682783898585011383493195584175478783139099419873585939783821837416745320008237502552948370072282169782576501748868687154890776305504858379318776441191693372448765825606077867465488946192695566642021159827718279248668969195494060101056390112161227487348304570768780314158852987666595351435214159519313716946180808537410313959968444668161517280064784907542669436186064399066895359695077499328727441661202536167837154537042724268022099489011656881623044420575536882427617830569152978731443688414648115982263082624237960225590343517639140597605530115255242832150890080369078172674555048705226038447530820806555786723187493827433974833498603427226606633418989544405714893674376351994028154871770024138207786761033460612592260059386417986092191826661415812420029084527995690293656934008567097199642948239628776125024729147319711615441643531171626299051591750153287345483699426251438427430720897165698203850780604825228681374958874205055144875800440904422297011898355142667568512024000513407385924465090592623262582554693424989952209585131123381689199738429841592007264367775985383140197614960277253838229695295402497706439472396124887679636001660398355489997333234232809421039709555429625625388476661048975375763623868083982193979545890061481390603762927409986099779765005951022483375482541668388988219478163579955532097931857757140536794380083746536907880700310764085628428009746112203539594137049561970933511663533173718925238210529861730156426752231759485912853735952119679010522704889599021608996186474933666045033383620549209150896826894309444193343693679936512116861165994482996728590491252270789605042192367527319988000649160041713596723751276958326492617037362367718861287535623994541435959911210384767957348862621949154071996981259170299873924671988947204204038691427399338864585890338445421530435345460112109082987514322116416889515181778894016139782717665704292688445502780812286982539713745746762903109321049029055089247563412335451151078159139269839431171989004340035914740672541381900084943147222311422574925114327223261287460356706851254814992644993533949399157618255709833380984698415151135172226673052982158469955995957386880982185810209840212625373456132676011538941159448639426419468388673842295969533376848848601856068427762374089257624647723276269028307312867255486989055192406149657689370054837602041930698938010086914398609446320955658749471808213002752012532077880676548)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [646577463914660477122045324125272854962553803812021287,4120019211105230444888230470696,4630230441943573545,3981527350535791659,268414002115584923433706540,94768243757,102823142446,696981374102783336587683127520880899269680,1377619885859215059415203963987053088023606,295012731600610368238527544,305894244658814945802495034,20771455583313855962950521874850882,2416744296976547823874281350212,2416744296976998188235064910918,16949617261147654023172676473187294627121243219,241813648884704646470444117,2900654636356609111,105505989720,308313424697861878548538457,309522645521213707139392603,2535607095586705494855033201757,309521317409670403855230046,2069142770024421090913625362110526580728927,275160580959274943605189786606227825761,225985878875227516833148444811163477092,696981374102832885625458265680313627583589,85080734133502650473727616095751119975,226643759113131562415362009980934693998,3369037809536083055,20528235079903912113953252200719475,309518217924320462598317173,2828601454054286454,37783490024808610931832,2535607091159018465829089354876,4486128434318419070,3763492480381300687475947512960,30830530399284500837685474016797825,30830500685096632955806379701871747,4594096082678391940,10884026937243248534613395312752691284942169226,1137490388838973866107058302700786323071342179619054741,2387020436816935488611519833239,291385068013400438760285336,199393368086580535796344335724540634267,10304702164991478401066422056658078,308304272806542645945902240,1039985999877959671762599480688991164867748,2535609509748473419240485954726,3367337155829698741366789121191,37635573774458804380843,308304272806542645945902254,162184477164676966329528653120705012930,6253339162737869792708722122925412033779748978780770608361,4594096082678392042,251480184870609704674927851,37635663831053085713644,20771713134087215055784415351219439,4594166460012504304,302259497341747723753039089,2900667843649479933,37340551996411657495809,51428270743479997838819843187676236007865879743506146632541458,35274444571820121531668,170161143768255052534732516515558237503,170161873984538946456008863840242541889,20690563672912253272605957026686282,102822356300,15165884363526664913933218418854405305583412562,114096776559,5174360963117194696409208404110017364249683313,92450550317769116130641984527142827951039674197432,2738454670557750713,3729330174547207610,3459098780657952189,4269801720039974347,1916598574063458242582298936233043015181775,2535602258996902140193845061074,4558164054496519635,20771653705711036570010122649642455,23041728506159402222755218484405720,170161387157184811581522937942889997785,23041728497696921485452814261462490,318456518366499024610844639528162209099759543413526709762583409411487611790822,63437034716415681082088611995233748489053304726291827635610314053275694808046901530632788022807202508950293063167]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 403399411962980681699061679453889553500778506612932235796141784155015159875409173471003866294262387570267947893481348205547117463901464410194172099941833051830713762829402195106648500838226379742559875973643176852732755019846148043128518439548067640952100973811107704453300929118872761528946195475887081711539729628207994414473256117109946557562584196951108122636955754766390426370023903891245418845430623978080391891194512364511212691799000587810191795681586157002518591340637007054691076017295501432766582893007719569139295468147574254014469123845945518053988510004815879334653873700122843421781111216220512595015789480809703907888831226663173665549973665086724730651007141936672710811258941105068820274150609585348503381857554179247297425914551340046776829742403978630444393239332978151282625446849784652899031799482383116057477410655092226643752481618522858535548418989151983584961176958359214796161870368251498817266392693227977187584424302512252927056239196119058846446879120778957766718210208096868769363127498176360178770201040308080211944171642749400314849615638270759763764615214110837812902488897343945217712741110884896933164032940510436054662495948756777559102607029696208922686626677182009357225856132885040167775093915141813135023587087087286680536642502257267377667342050497737658084396934799176394937184290695774199622324015333039721652173171570515076551553980501495957674980921926868081663055808985279588721649610175919650553489567650738902329939446051921995413892959183413452223238923239604554184679925181100937887551796345914222683699798183858710451636385557319144827594188725402216591096498040076446236850825565456779866298855985177751554762758798008750804067750669109524523748703069080443572967045570818542716820639514763084600069129632431017517024252135185389118858008662679974247633194820872516979638104684244405540296705855566433240142348374515135359174303770523889631390411698706932591674980912640604837217755472697698178186691953064937292391005675966831295262313474073538360940840785835096267688067048639661880213566697170699713859712358869700789167339851796802882122189302942369706891682601473180031754341659366786285834978548478253241089467741820156996920048547843985818259854856738440245303349702894160287019498006800224511988632638973562314157758851869578926078869911593373277991005563753792773078031803112916028635204247951249826786745777536939804554304881780224644195678319893561356935153988041869007304719737136548423839484575046453402011557880956444451994691109997011508869069367699156250875808581335055030015850961418365900027926037620518862636789325920396398425529389143851202817834097113990655913205129122673462387064180066653031171749346257929184641305526120384257381379250296616840955568237523848907402183250125049064813039282651515531269177208052403243000234798133231486265684155273668192920283551132826385500247727124277524497645731250257207091481185909807322789844440886986727311810429369457419629869771267718292781480560938440049849552787700270073660534511983548344482707062765889514940823171231326026799884745374876036793781092129225870678797596828927575261388501232964862945)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4209277832177764939280869238312,20771653708129330787032541903136337,27666325922917665504982516741219986,301058983327531287866418836,1393964741804221002479084519859043618006692,3050424506805154581182138689189,3152895787706754727,302259497341747719458072339,1377620552744614977594467077408466500462358,58441194949686898075415,3603101826064492312,512428528084763,2436527157022794370221465085748,163513948826715592325604758328233830201,2535609513438380744113234323261,35274372424054317786942,35274372443847674570559,115707783042,82218789905788782762706350968488053650607574001543,11285467568080964962075900414740935732596713453,11285489356786677784007641040092790576164513779,18466410986466946747511967977772481083840538616,28558900526089675608296530587428857,233954513109726622583165178580992698362,4594223630059448316,4269832506096920573,766340221563206817309468222900529770442064324280854526,227305210955826584711997439]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15889799922078161115261170003426946641750781333267846888163171890108773867763458256775559861914532236280869763433001766175591062466077696177298622909571080971985666995125900478154236634079246257582284861593879955294006246727673922512183036148631109641558618659663963261626274299214132265538416086833340929262139567950547319590912721277625043723282478195080315862216174123725543962532065567951140793723809894769966429006978787424796942783758589745237588901176713551476060007929457263960820920550292112643571069368352251626331064900100494098449402604449194596933436600711200224296665195097218456898330779843929414597973446121228974717312620571059358302044957322702327031189978503314559024806977175687399391619144141677953168505341161598506413471560463280015558544234676329642929456026355637528179240408846918856213158050581036100543815664072680159389026784588738816795129894648839906127624689185911059093232800797034251712663125242025507012135627814772722387074405468102742622338691617585558030706625440038695625636139115503193804057265319784061964962677869665341298178442007152605309724042942652547033687860473381930568928785319627651985022201708388606187636308326478241463629737666939692583129932674513660687090238545163107314634629812807006161991455791231849838981763549676677805326521238690577163017204186641911788587756236042135583495054804875371586155172069778125873332772833926473508654744843359110893433882325763884439587706919743995086327145899075393968359918580306803948144417892773047151834829513791293558073931336260426812415385012687759060207927037901388214866358234233006041296843070294543619166925938137278290888927284549282587713227821154701514381764779664348327176181432973082113046660645024274419481001884951568214827745670586147058090653988824960074503609741818477515108673199204476650016229631950960604039050450025341329758745473014829908268778238121649187955504516356520665091275365672494999046947089080709321694129724958180950639388249688181952304698770286407058592473543086196814689109020667556703062357064845472826969082126043167897785452780788870860725204452546409039895890361574484242398803232557176027430026077432771256249660432794256271682566759239138928831381863189992323684265217270083936072607604193823352122764969384188632296767192334715011935136016569539401235226186622133792521530070390677733169448729806047521981431178197736534489477247993341061146749683205040585871336201093209424755506600998501268197657741164945741441421567856963623357591870523493902469053253947921841405261936741075556275224233599476802610797712139610173905841385209172264243047293718980147396426012218614319037785647743193518011382608927730654616951901123083127797328624156976924200066086874815307864361275758923006662917987799444510219030571416249051160642878346678800110657245614719243479679724696906855344255365502204993365710403014004648647207647627057337158599106461722487262025196)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [27747218134252147845120,3387150244924393752633693906946,265991427100954327112656900,308311653612226236653709317,646563943641716515466281634623074967278503597472655366,2079954478262363281442927650823,261155133526670056931207176,2139353838155034741221621409802,29856974738307892383735692444313612,3477168185889269773,2179007819424666690570567657486,2864621454982064143,2535609509748563508813944891408,2535609513438380735317409572888,1328619227943772035129683944087328678750261,308313424697795897379825727,295012731618618159744034880,19797969284462345950088678071248961,24340010744287881665600222415857784,1388520222635203666710819136786669698164875,2535607095586705459666366146701,20771713134086034446171294494173329,3377255186353266526451082471571,2535609513881156660471224084635,35274444560822589335990,631625224633337783838457141342288332073435,3179141250915274771736566311388,37635916048028336597471,249905248999749882156749770229071653344,1388520222635203666710819190838661319633377,3260969004756773346,295005056854177621121870314,11419370061872342770523724790532232415134263807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2213648640350179218241223899624751957761383203624943366338291008926889006606955667126740354150942038941661604394477015241494413530980964438574491783976353227492762034750884962166821806766829616593153908424449097425119442515697088133387701559076531548601690603581685403406432728890721841029240398347283124690285868237455893404906580022545353738844124230285509537771023122519389505521863079675421816075707072510853369605747584954802759407676837603318507203431729170802258788001632965117871129765804516153396406516128457497026760569171736989101044347348424594540204361134390075955489613010292784280307343720315683074078826043744475057640054457161748668894569717343175697040471882623431634513645278013596399806244585273376545284482832956197002363970895093328922301856133769038368463309751925008010761744008990401839537974739373569363082669491835671512736442714375054967077174872285368441843060116088501543865311444004577740755710328742085432625786450236225964405353493484983873678667596105631714817949566314803611778947402941546139234620788149604084962947655021941063863941311625810816692628789923707005332963297666948156520022012071235611839075493995934869471097534074484763171057020620505688676072790441251346608076193549820550822258557717460802478901948545343242983542594631170345152295178056935618767205997899054778037468023066701265503441425288825335557634819893632243212836760932406380267170124034668722000382061998160960847746927445669790818930863355533738744124753213374502052552833180083072013926491547610038118761260358013150195665999606990139224941982499032310061328825582052367794791499599331204913083040781710272847291606336289559640922091222291146699757049815192013502554286507240143310020145447042033750457257971036410820740658215164750757238320512847447149434140188497677458504649477366944984737360450052192872872638521514112892682349205498490813391677654512033365507577207636376472869600333390183083310265463377680901747577069973149018740668357643489784092600899604321764303231673981639553558373239063716806208727773967158581431472488244410400921763795290382304505338633093431576526098270500293763925071016222508797348432556889614688923585202489875530101382393647344110588509774628317755059395166125484991665778341347539436091820777640958850984086299454702914266412677168537545645739171953932527311487613080728216635898622119601969190456028183010802229908870686213182886949064620669624016149122606463757255944515398976511402813249908193738166882462744824359002630190647368503774425786420226206121292347413746251336040574106952650436856009124681502102358768325154380640651779072209513875091198357512994216084444214182011181404635434104987689817764253203264114676881789127665130744128040471189308477237903941307874374709575677283575334202502381637238121619530205641004094196538409830438911155977027050099369859729225512531981065761257944025199885353902468797705751238010435067086460672496809731814033461193)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37635663806857926158855,1393966071762452872272037522319671197084239,20771713134083672740419935598291537,1393966071762383533127007692584784856623701,169497097489648885096535539152354683516,36011359356102146697861,2228553225847157128276899801734,2228553225847193157073919126152,8544987143942413681136131544825972345046829760142707139351572014592055632532332973303733634607769,370281917236675045944190789607358473382248862379893996909956606632,30830530399283614835536776303389378,41525516543454031741221571468863558953422530574655747078279141074633894607,16772022499487229543104469770582475816322149072,2535592584787088904004961872593,20771713129248412454085742837115623,2525686645587860679074663115499,3693384937730353900,308311358410295443220343533,27585225991437814779633172836821742,27585225991437814761618774327339759,170161873994446093104884662605880503028,35569538438201992588022,37635880019229707381496,5709671415985387214280922161650049456648628985,3333000207026236155,295011697790203145453447934,3763492480381300689676313406207,4594197233455868672,20771713134087657903736380098128642,309522645683371894986713860,3763624253738522689202814823173,2416724947079145512409830959888,4120019209924458653791001520913,421300393807925632531269727517633318091471634046643275121213745938,2535609512847940792173610347285,3405132584229153563,37635699906023689300765,1393966071762264641311226637231107669404467,4594166460012505947,4090336455013078189851198171997,1239234649656232314649227126607506184886287383811468142,6277865079528772252573092461979456320835411511199123778531,10201056660955447155814770251587031072225768401285667236857,170161873974610034566848384088258063359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4450825152360546621088603516617977386431358402795411479034332715455000121544073003282028651867949727903244907171225350950375714440579752969968307644333925730113774208211059140714373499133729505856519885381030108602245354194440262768093789170271397187740194730108200192112428746172198987758774526685773455763604414640575847727434451816831747864346291641608651949645468267474199576071991056021301637808942774070472756376561296716537469626056736746025730095729045139415349777744106932757781900486526011853691777719761304240951928344151878446714921274741943229741946104386884828346805519019362431678927650519518767415341141030447895236365302153053173131630568422330507065411899880295241865354573655951907964314551736536063282166858395566338669632495600291148405098864055762698373590227593745479110648709759509277081296529333378895180342104840860080028181269948590286801336712366139661690746081428921582953550520977869729788932100940496885965849545754694683080057432417043081908729106876389627341931998063021620160081325057226845620476122120675807787664717919515389692852071330277810772906551504650778899229816338401318090054940532595657783939144514759934058741550286765764559359007376128970509217045998321835070392884252587246174051165380552031151765605117227411049363104784413583884746194312402174917021305859061012398716309026594417217881312532494410914349596691240735076975651786083750337299871975815629703548273380244954189935569782808460228615954291802424901855844524305741112493895283387466112335082920114794393227157985685571975272476745224399681473315058458197675909999448361749334138395144678993007623960861021141096368215739806251594014040365415902811111814867565937369891501620187876487440054002808978397803784384831395621526326701982528383452275296632823622025903086056329453753599333418933180511717046722958148759085117421262824060553178469564389473734704294769572497694340913236556743465335705626815387779590359654738192311557555981526987116772869898504285918334444859169626389637290058358068498679538658715617288190054346800691082308672788992033985060033901153954177714726122189000474274555545307362484604699182718041597716396346777030057737546463928740723699194489482337280514117601799898748969819122312359964420935124546237712817362722923228079312416801672563714707947626243766306949432789049951017915762939825205987035743264227937304241037416940924322559188573665276082625579835344336135068209148486827589824072176508044762162254055006428222912057051283913042690528490639640723737262593721586989073676108723467360058259030651571211045218531885712272010070881883502897449819504308309707543679082129919629921359361133514292570945265188333692437037337657515698444910588866298157827334413947200295938846015837214342640907651974523239465178911209216092193535659596654463328522124925655352687802545565175795123132502409011593002457612670802336074855873470428714136304263659268721644635417536055256965)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28883300214535773545686455465159847,1137490388571315917745805659114979001291262270352567466,3367337157157936372267916504235,3525801946881099906468215401644,3644784443315543669867396902066,3763488852275532122107911187708,309521760077484973330574590,51428270671633305778498599282208239670984036719138457388231956,696981374021653712680776631060793294466326,5517630535910651772382718169798828264806402659116595948827,646581850069996413185494242270774689969099618323180828,401548312415724454345087260062239223844749944267595992130574658861,295012141214655439283825966,295012731618552189046369585,16949894967452760922329291900006122343737732405,252568654493521373645191966818897374522,26713858069393739001149,696981374021653712680776631060791145671999,28162414590201150358682656623058957854053603551344999483904288691578908015,2179001774795802811204803112355,28883389355891336869634971273407908,28162333710361148906763275911775092336850563428164416406494093167107943935]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 24640227078570504362928172481919625517914561525345165602963585431714550312789974304540310976565921247619300090184213150379016331188819532220245348716237725443926373042028482090911754424363988084524828622102722475298711948360715428756052748130732551369380843340355497656636423699151044409580411961295828110276367742251755477822227901465896133599962679981139320326996116256154156712075893536768040520410685038186937195034062172352410341310361017897859263340781726650880624891792968966303958981943818570997609621232879572961154627454679716570671471443615244831499171473648549002529011686695894275584709462796337026051086637892865454195958049189837986900822287914490402144811004377807837170795711798354947600874463334465167052857168497647166904721089313272723581161136260590414737383159922922183604629836743814310923482272250340584008832058973164479692691814323270611524594546001833963589621750154136657065314744415998310480704609950786754560135079728083108334810125372224328358846877473706156017132102185368390141928822553723357760435489601961821587846578819389879286275511144156952809762947381012550615996954737831909573642517835882407935816523760436153632512900234564343393557975611818538883698891686526989680286809517131835390270802484980293467514532559621173703117642746452217059684020330671646447618240198141988615559326202325423388058328409250767397551452213349868637705161092436662378107730191095794979161305109101837797337887995374109467099024074587265961029575007767183125830506345781061323560900169154090694746431974453646252796647246598056249224281762120766392443307082343811069414849149452242032302942480719871406662644880235660737959232616621527916438682749098512617612464059639935304816728928308394170831719835965448481279900738274062954711037117793751412820725367477615495337140864716613869537201441416248981034997061709308894992332902109564111955415562199778906519477015558670270154862252982759977615981651190615859887005364054044337538890364812357111825504497545046285442183209909476704352151912760674322773095231690109009222459856299210968749817825435152162670328561845119830124334110415565290373177015514881735605246213657472914226951360445530056574980980821325894429325757722252874568901896486745804813937088483882281072504764672106151830994099018809234271763616991337177107307163870727893725292375103103044793406865034949347156758169342163953355715366010781788934811599735278242999064147998546993143043293007211991050589405475434702376634001080734359035025570054374905500241145610923990824924081282097108025414573216757382064408270152683785686852350534290071822256587283220092577016616653746573852186521355708868719251091410535391839299277457576244118643178409300830805683562574760847110134426270722168976709652862871017525621823969529325248619039709430345285656327359956228490308696418560245826732556)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1072655101268941443005573813787960853540363,308309292032646025866489357,3621195402294603300,327668424519230,2684411477176921664,261151591571659518334742081,29856974738309073029393002677153378,538787542871731,36602664210315654475509,3387150242710658358597712031485,265987294813891301225672446,2069037098021378679838680594260784024792891,696981374021653712680776576962610640596869,15254164748946138554231537517637518,51226986577313816472286380550274209461570817047874374344028052,304686203490216315744726950,34831632655246777528232,3405101791461584809,151273493030491694141312339676225566779430545272753,332092512808882,433248119992243,15603949495577304652188486662719715136524196602636816993815730359683119829657952890879]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3028301139284615335035831639299934861903386471449073157332896690440970124512836021738881298284655009001703850178256614693301047120398585683558732509714283572011831872581185755951948710442160701446611559373819919157232522387360809142750999741942138116240662814769443953440510813467562043827300982185974881343315922585381114397722765149052326328531725610530124200457078742397771573672101001515277691057032395353317300330341355799425770077513522802317938813221916625949513148346687905749785085572143449444316452821605110170518885571737083820214776652802468464126013994590918978852159121251626113717886787960506950307439073688462592112847514968189977857923722005393368221086308870357849164140060584200972160195223232670956067216899295881412771212567027993636687597356493454852794021565766788703675275283604845400888039745534199220279749167281989325751561673190399831561378010024183262154922698967585975448274572503492597534811826944731578342021582319188348453901886519937097329647911940033900716660861001143254569280137854668514312292327623900264672319070448117755438442581914549216604076117835737804898607837841173195537630167790081146193953984169075320311134486075855270723019576783949743736350660868584392716251235040441179337606736187739284395788935689022143278662270605590287410902968960765749583919726846787800919881566010729357345946251490570982932245269042848873313883870048194988437457192510150112652517843345789065073691255791493341612827981831318361047173601859380220703289078849323971920767213682151033203181930640499613864710585567083194127037329226281347438341834124461926826188192692047929730163858046501022161056751870654879586576572377156806100476784883984514825749365262315261809307345745652615904306668011334742933975242822690476658793814869798917209056405718263248330832140347578469487432011120825653545375449499945061591121486453718457815694149517900274866658095028340019044237779852750330993504353208633918897816954942066972809637328386961425891930921707939990287539602894355787727919706413488978870155241640705311065197744670726863425437330486576803462420256870225912318438774959672478597548738454178357791503103866724673219433474287767550132282918134124207453836414296309047551292657288174445926629634902757932813128761309217789227263974203230546332073283625429714575666730666375671047099499118212868960827345834661059144410795182005410286441143706817103150289611701358616080715880373870177630946352163707323081600086336101565791473422818659613544829644873500837534491069534728653167332916782158428437087331726006233784482938714180770611425234983168585698230651991060165423750507221071662535866496523659545632624562616028301436458475630565958451969055274095228234001021394714400582844539830017094934161135133531227701996338899637403103923881671837686327425405009980287709256666204868827763395833265648539792341632245753064046104420349)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37192869922289237241949,37192617700917553016927,272040188702045547884982368,6253255345616961155812327291036390273540918089086658588774,3723878398533872701730648797288,4594096082678394985,28162374138762015129743868285522480250110380995334295894203861783426543734,35569466310229545758839,19797870205722820133627166364708985,464029343232122,3909335605877944445,3909313611885719680,3909388382434504835,3909388385120891014,481642735677575,4017487970317316233,4017421996933460108,2720464469087760527,543190959206545,3909335605876371604,4017688096197521557,3549129003306856599,30108635455094245339289,30108635386924524417180,309521022117658833593446557,538793987551390,4197618765568028833,4197618765567111332,3332927621004275877,3333035391398326439,3909388382436077737,3909388378676408491,261158675986180504375537836,2436561007091605847881825431725,309521317409705596817256622,538793986896048,4269685152475918515,538792913154229,4269863279803904183,4269929250501570745,4269685155698979004,4197601170159841471,4197618762345885890,253900693057180352771141827,3404994012745969862,3404994012746494153,551988125053131,309521021829217316309446862,309521021829358071515525327,393660598137040,2792522055609626834,2792522055609692373,3404848873453007063,3404862071351161050,3404848875600490717,3404994012746756319,26861179837989486637283,340889142702308,2792563859868561637,3296967002833236199,2720464469087957225,2720363298985619692,280499716879306876570185968,297428516934245598341312753,3188794843964256499,1822441184408178196353467166966,3404994014356582649,4629973125887439100,3404994014357369087,4629964329794416898,4629973128034922756,2900529283439931655,2900529283439538442,2900529283439997197,2900458905568948496,2900458905568555282,1584749446703605406305039692054,2900458905031946521,3332927624225501467,3332804475701965084,3404862067592540446,3188689285478363424,3404862069740024099,3333066162691518757,2416674169685748197033971167528,3333066177724297514,3333066162690601260,3332927624226418991,26612115992504192394536138495111473,3441027209422123314,4629977526081433909,3404862071350636856,3404994014357565755,3404862071351423294,2900529274313126209,2900384138241257796,2900458905568817478,2900529274312995145,2900659049165959498,4017487970315481421,2792522048093434192,3441091004450419025,4017551756753842514,2720464454055375189,3296967015181267287,2792359320372523354,1862040760768021310176846819678,3441027207811510623,3440890868369666402,4629977527156748645,4629977527157010791,4629977526083006826,4629977526082482541,4629977527155175792,4629977527156224371,4629977523933950325,4629977523934998903,4017487967631126905,543192569819514,543192570933627,551988661924221,543220756853118,3441027209423040897,222465965343991384744145282,261155133346521670568653187,261155133526670053709984132,295005647204031185825706373,295005647204097173703242118,27747218096864454390151,295005056800169633320153480,37783111678449780797833,309521317409705588227322250,229723652944902799149248907,20771604159083880686265386021040526,309517479982482315373719951,309521907705524752689803664,309521907705524744099869073,309517775202462693835420050,309517775202445088764473747,309517775130387494726545812,37783219778036588032405,309521317301597208548684182,309521907741557939702280599,20771663611648759644268030440976793,309521907741557948292215194,309513052187373504032682395,309513052259448690256654748,309513052259448694551622045,309513052259431098070610334,309512757039468324679856543,3404994008987873698,4269898481625084323,3981597723841147300,3405062204747035045,3404994011135357351,3404994011135881641,27893711073366799954347,3404835679313473966,3404848875601015216,265987294922175630145368497,265991427100947726281355698,212794558642941571084333491,265991427100947728428839348,251482546378114711788466613,268409573888082164520530358,268409573888073368427508151,17525487604537522976166258582237625,34831632582670418063802,19797929663126354065530604550762940,30108635455098540700094,267204780931709796950389185,267204780931648221076173252,552017923551685,552013628584390,552013628649927,552013626421704,4630252431102325193,4522135253719855562,4522100060757832139,552017923617228,285334240503034159461446093,4269929250501964238,4269929250499736016,4269929247280345554,516831403192787,4305958048057799125,4233759698275676630,295012584026615990945001943,4269658764196852186,4630221644776747483,4269863279804297693,4269685155697144287,4269924872050848224,4269863276582679010,4269863279802069476,4269863276580844006,4269911669321380327,4269788524017234408,286545526587043738820194796,4269924866682532333,286549955228785302863786480,4269788517574783473,4269775323435250162,286549955228785302861951477,286549955228758911361659384,4269828108046447097,4305962459794518522,3188794838594630141,2540322667446678014,3188867424617247231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 142639237385256449904354085185739994981227060451292541586133119754098541054967479125214193329062417920802056926265655268980554355861790060004803201461660869470602250968093573170670931559263751662829956571545095000910804755479809557061488799749536521956723172580599966474719187785933676465881879683559675805717172446411184963941290006158869918265770481820508872964432983643284700162389446795788502224209026208028988981997835100670977721883942912176214217448392153065015616319485177986453297004713365195769846887511584449277903884963923173897028544418508707163712291376326694798133593445043614488715704387263131424045254196709096209350475526648600172990663119588182867616696745792366338621130845222950167126200491222972955211188991051585766195037586355840758533209598442596499122695125643537103592180211931966687921475863872151665610027585978765656646317729772089525878711622553817673055413078323119183991188487128018875337918541908858550076906261743841924921789066380179700756989357725950706063487118797194645041830307802836579135419330687129801310072655722986236460246978974888408793638670040368938295240732873659999687328679417085954483342844856946153405039619621549182899878861442601464164150947392521228924002141844012215774204266836894013505038227268736833886751069942191554962414184490558026759547455196084956615754521479029656199844230196878053922855689892356112967392134955707651225213746483123882182619842342745647965208769570635302028632995652519948339311158950799385846358991668531055786715462553457058967231635350443359285171180306979668569930817548302022703863277955106283812153023719922447962860604796441246271550461277667202443589773754991252774777738205640886139253389234492444900885343373742774601773533064391067745914539302362057317452275636808203384247546465508980807163113805152816927828843712861077183724844272375179435646518107352225810983923272950011840727894451056286849255327254984555487577460554594706002768348974488740174151824351847665939944116352588163825239230864401824867569056356660754229515630296920051582374384374666388624037066175981068248999500254646041761556315247890231588835439359211114309791124157599476719151695100678417810243045555621974343845788968922421470478250702167889942800825888966402268527179039016754039293248960448596317793124174089249490243741644105811385961964986846020297101959635321122248863733883658880984441270717006796381453017174598304050772939115468437647910012872427080725896672570442757475336305940400846889404191943283268789265042033477425288183542339078473992309238574676732527154423257360603356198902203444038666512094684260249677980160684799939082406485824703420351337931705238488765400118151015835220037222251102059719151565269892522086258901317199270192812715836089044337032251492042235978358909412999839212144920566347111402084574953381134151305345752187880609742372925161913845802838608829467807248665230566483419607238065577748718933673932071181208251375441767916979391702817286030900628506053798190696725884177691960288833690843276070797745431948648336370308773985246694650726173024103355707774144176649836250624277925204720157552280331721132809107151458440564184569845897243549672975067351934867082807396365857448888411772464974920112503611491876479662617036513296060096964366734449699864445885026065625927002457476513036952739635465038140680463160043325372993669859726538772765294490374105510565516304243679880447013307295336459848063269419177255738854226062296750147688165617185520419584597963908628305334063470941649724896186175512181781764816314459183281763885354675956962857649649037394607711024745862336796474961)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3188794843963339264,2179001769039697793960267756035,2468265085219910149,3765255598414246408,3765220414042157578,2900529274312733197,3765255604856697360,2139341748600321390945778545172,3693261764239569430,2900384138240995865,2900458905031684636,24794892297952102756894,24794892297939217592864,24794892297952102494754,24795396701117885100580,24795396701105000198694,24795396632935279276585,223678138114639618760290860,214005550966207424289485359,280502669871779273676960304,309520136601859309996356145,251482546053851139497538098,251482546378114710714724915,280502669871783671723471412,2540322671742038581,3693261792425685558,3693261792426209847,3693261768534929977,30107626648762680128059,30107626648766975488573,3981522957050458686,2540126954376933953,30107626648766975095363,135596509685301224903184765609305322055,280502669871783687829598792,280501489100014571170837065,268413411711666180753928778,297427631382417280946877003,297428516934219210062246476,297428516826132819005354573,481642737185358,3981663689977639504,3981663682459218514,3981663689975411284,3945494130235159126,3945494157615641176,3945494157615575642,4017692487531311708,4017692479480083038,4017692479478248032,4017692487533146722,268409573888082166668014179,268409573779986977370616420,302259497161586142177210981,285334240503047360043430502,285332469507516692287599207,227304030166014491901702760,281713661005971689616749163,281713661005989285024019054,4143749286165000816,4143764709392560753,4215875087505732210,34386910944130993795702,4143764709393019511,214005550966207418919858810,33945342142012089971324,3134881389465743998,230931693140550127529603713,288967807336567059718845058,4215751927169659523,3711403721937433221,269622632606972250365342344,309520136673969689182352009,309520136673916904034284170,302267762383909433500447371,3711348761386594956,2576369085911151245,4017551754606359182,3441091002302935695,3152834207538492049,3729294959841915538,3441082206209913491,4017542958513336980,86238320838236439354591455693865199818165680747160,23761586234516103377561,228505427822304281140048542,228496573277049315358847651,228505427714204695943623336,32173914188804359369388,19797870205722967851824703669187246,262354761052225875018035891,262351219097215336421569208,3981632903649833658,4629973128036496061,3981454775249941182,538793985323711,262354761052225875019608772,32174922995128408388295,262354761052221473750299340,262354760872077488655479505,180149575989614603318112982,538792911581912,4630239227298984665,4413934498418930394,327661982069468,393665163965149,340888605831902,464033908142815,267204779508510738827096803,3981659301863240420,3981641709677196005,4630186459329999590,3981632903652061928,3981632896133640938,4017696910007612139,4630190858450252524,3909584125302158061,3909562118963475182,3909557720916964079,3909388385120432882,464035518755571,3981659314748142324,4629946733313405687,4629973121592472313,4629977519638983420,4629964329795465983,4629964325499450114,4629973125888488197,4629973128035971846,3909335602118275848,3909388385118860043,3765255604858532622,3765464512067810064,3765460114021298962,4017688098882204435,3765460118317052693,3765460114019463959,26861684241140236858138,4197726519855428380,4197862859297272606,4269924863460913951,4630212847609852704,4197862857149395746,4197862859296879396,4197862853927252774,4197726517707551528,4197726519855035178,4197726514485408556,4197832090420261677,4197832094176785198,4197792495115186991,4197814485347742512,4197862857148478258,4197862859295961908,4197726517706634038,4197726519854117688,4630212839019918137,4269924880103912250,4269924875272467259,4305962474826904380,4305953663701496637,4450068862515032894,543207871755071,543207871951680,4450046872281363265,543220755542850,543207870640963,4630243625345495876,543220756656965,310712679785004512639497034,310712679784986916157436751,3909531332636324688,4630177654647829329,3441165780369027922,3333035391397409620,3333066177723904854,3333035376365024088,3333035391398720346,3333035376365941596,3405128181887939421,4630190850398171998,265991427100934532141822815,265991426992848141084930912,285334240503047353600979809,2476107382894164710101504373605,2900529273776124774,2900529283439801191,2900379739120743274,2900529272702120813,2900384137167254384,2900458903957943155,4017564951967118196,4017564950893376373,3044734649991181174,3296966987800654712,2468265085220172665,2468130931916419964,3333066177722987390,3909456565845635967,3693384928871068545,3693384937729438594,393660597941123,3224940212033041284,402469310051205,3333057393710478214,402469307429767,402469307626376,309520136673969680592417673,287759176700890805498819466,309519841453954130643530635,508035310171020,3765460118316266382,302267467199971058545210255,37783183744840985621392,3188911412866331537,2972668238117614482,3080825021809439635,3044796222642992020,3044796200899720085,2972668251002778519,3044796222643254168,3044796222644827033,3044796213784884123,2972595670350181277,2337513710559445538330243380127,288967806904151114130174881,4215751927169201058,288967807336567059718386595,252695900208876776013214630,3044734633616618408,3188920201175380906,3044734620731454380,3188920201174725550,3188920188288906160,3188920188289823666,3765464516362777524,3765442532841108405,3765464516363563959,3765464512065975225,3765398552374162362,3765464516360942524,4017688111767106493,4305962468384453566,4630190855229027263,3765398553447904192,4017666091199181762,4017666091201016772,4017688109082424261,4017630921591043014,4017666099254080456,4017666099254408138,4017666088514827212,4017666099252245454,4017630924275397583,4017630922664784848,3188858635233539025,144901349133823219849134191889670353877,3188933395314914263,3188933395314258905,4630120477893866458,3441156982128522203,3188933382428439517,3188924613448315870,3188933382429357024,3441165778221544417,3405110591312245730,3441152570391606244,3441152570391802854,3441152553748607976,3441152570390688746,3441152553747690476,3729418120178447342,4161781306925265903,4161763684406014961,4161781306925724658,35274102256442300445683,3441134978205758453,3441134978204644343,3441134961561646073,4305931677227496442,3441134961562563580,3441134959951033342,4233768524702364671]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 18799993971563900887849162970665462993127531315315739624918885692573377604997708161174763086828638958589811175248523253206255685736476563123210474201258726430016853920146095484749469932272229034610120971606235915449332392114534389186178403561634154929977066091884043761203505430469572511716136491015888294289569109037181749038305265044194086368631710960576969337717244752887740561204419325920549631182357631232567910516481359625323847744647741724936519877709753245959013080646766805690225359878289597000582797707885094717296316950084497545108272520833902977295274757938493427629596339434292028163327287554437025394444033373488891249801534689273104401483349353443164635862753645435771642243783553127298818891572058475968448767550015521705283636831394012233636308523829988614593194268589783013169425816562044276773367292454869084632105893929812695842338473313786980240877783263816401062442550033245586532813045176198186945678532731519300804179440809169671221314121234093676315926581385130249598133206711689978456908177272619050901602018603179276776706002346536171285656426172223927832100194791296542589166250603931524773528320000297086161949479207909338652098640783134611087698674536957541789208426494882593388521582796351104203725331065316533789583377347995071096574895438339699908210075601301306697582513885154688833821422503641438154215577884429909555269855638303145902835269290967205084349338566655565413173870372148713280718843823924466585515804114868496454394922575087302337286904036801750881939990768523822348833578266688784827088853710613083930788479289392543210334140116140018438712765432486021058940273836091198927990529099490609958595960492538692116865050152334587093630183578981733848365644408330010918123986288050783736837183772334987307235994180737536575999533747834063317609232948694700989989905709075945026311974646936296441735091352717345162143915754104282015050535518323593285756466283745427041852138643371342579383354131963081525330925729566776993556387306940356875970505402165243755357123892212874950017466238553099150830677344292863458021133098253667354952347686283516062433688894233220467040231107371509634306246689913911664402576564692648350832758073595150197012675091469796479570598119926832006681431565809749671701061464519817891836918707778296706078986444397961974227505575723694129464139746093176411981799300666031190291833181959459092792845168756771527875628201086552511511872473951024923384554654177186291056556737731297351301545537038284723379367747405918426181597096430556919254180438046181053801573051750124157835155871062984872694634110776385281476629316195429708806479572817741824831075256960019114757906281533402781013177661554515273555446651609511977402712296778928486583602888373504856735770496765530616811186220993618953887263714530360876947081475782209428404513348797709942540618453047641762136489312580088525179585889993553517248250745651711797445913211947675539112435348903017369777107186521737219891815527513324858880752402544550572407408581030698608774427176474374989061414379491417836442313199924299172057827104139559876366873563843032760529769260520940726580749845556548703842390052195031597060069592945277808644783938158563325692716221045850133184597095883831462519416376130592148238756567915238880774891310068497379019284754295722654151570436964400586963538392152351817944391222392333102352485531610699732277161998444872533826292507612970245099515282917850542247036799186391958055332176657742689309680730478332843257653979225568510029679745987336917680243132653562139112103338442189636900886842711139657170735782198073999216232155576763672151077018803178118798319967878088001823054004582420819085150597484471854205677765304785657703041669535176808490956680763762248394725049990533836440939819744263324950250831077447378281451267335695986665594808850439368970497819804468223555238082727368071355229057597331150238183849305574081499298448574712125181)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4305949251964777473,4305949273708508162,4305958076243981315,4305826106662466564,3729365358919300101,3729365358919758854,4305896488559981575,4305896475406644233,4305949273708049418,12982267467400806311717228552008716,2079920626715704056644019041294,2436561007091750084027724608530,33945288105411482235924,297427630913880183925650454,288960574339203587943445530,261158970269240612908381213,1862017788374426322114429465632,1916636463795692325614072309806430837290017,309521021829217317921043492,2139411874859382312565744088102,2535586537648440792181857596457,261155132968157723046753322,279293744088092273029690412,34388009956585591944238,19797097653767791632988659221410864,20284826289905448847676945359844402,222468621639056402794034229,227299897410698060177749049,227304324917506126621848636,15416216021622506637667300021318724,253896560878381844193489991,253896560878381844193555530,295012731402221048802194509,261153657138559822728279121,309521022027578026697700435,295011993460532464421450837,297429992673582371053253720,178940503226575527728788572,215210638998255837792580704,222468621639056406016046179,2139341748600753815682359768167,261155132806010540784628843,2139339328978659500904604513391,214000090081355298722165874,261148049256180663871878262,27303343091059478246520,280502668286327467560154236,5296750613595745459141521788708109151334683892453948437782,2139339328387931393361793922331,24352170440183073256733,17526062023222714032383129681835295,295012731600467404611925281,2139414284445511014554293712165,16949764288381195541269676174256161663643825450,227305210361248067991778605,14929438187508089520926071361910064,2535596211121753634608466638131,1393962747637560196879402538445858148463926,143566847107387923250308159443743421753,19960307770096206695849335431411003,1290497625118956961191865082604558878389565,267204928253599367701542208,230923428044288049797870913,28041321078955369510213,287757109908769475543446856,20771623968550035493797628031808842,2535598631334360073257549313356,2535603468218824695829374121293,20771663611648611601989458031818063,261146573588835516111664468,20771623995127216659456479262946650,170161468177813165923924059079623652702,288967954964510066754925919,1393954106114065040293544507804626042172771,170161143768267149908631502665356948839,2367204931050850553443844568424,35273904049691459269993,295005056259511152869815658,3441027209422124396,18466410983133816316427000628489457990424474990,2139382852079269301783479727474,309517774391616823043765621,2079954477524385385892320916856,766339125169244630901430603210063214820784003384751482,20771663609228546569633141534504316,34536322565486465267070,34536232504485276038528,11419342826653051267887532238575831983011673481,297429992673586770173769100,5811872652083314830375316955307591615684461343391460504987,34977260795473318557085,10571756544974495465731690970282043208146498974,10571228424747192403343619699141473499823617440,2178967919116730649118830900644,4522067079435597221,34684058707055683253673,2535552680641041085551486449069,2139382852079341359376980784560,4017487970315482546,265991427100947724402308531,106348949735820329192693754849093498298,2436527156282906741717714351551,2792522048093435329,1916577303738099044098046678018667691587010,2535567196014765604528758207942,1393962748205616195613820747478534190675402,4449939106989618635,298632867258570470497596878,20771623995146403237001125813040593,20771663582629964478425108410545619,309521021757291681923478996,2535603467923100116571523134935,2535603467923172352289665988057,2198842661361722366229431203293,20771604179638571621174652308567520,163513948826649093879038051512514000355,2436527155841175675877981107686,2535523666421370264075031688682,295012729672812405223929329,37044827386399963756020,284125609867331494414267895,309521907543375366842168824,309517479982480116350465529,4269801719767414266,35273453658931121894908,309516888839801699788666367]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1901561583269131530650733983691825014439361670580769489386926572377215616928397398856822930482087634325442400409966535277362861609233142432391266408956922959086917674239395815060089818366736094957421914856963205253199126963300990374108853817664675183007752388888512082210323163552261790646211348209490199022517759433051591337283835100798392103026035996001221793304021080804846798478090913356762810389342832549322462706038282306281556122771086812976625407899196828239138250736311398340891606461279311085668687500377827858356089414336876988063993323901822008275849446226757199571959483406021675529994595005478091237793362852672502528704865496188684722801902928339365691744590858682937381553165012605008985055900521552382700702363415739720536725478266784964540858181100085910782132264028905100597170662095490712257846957344146332383970754093387949617100999863556317459335176020411437989725084585832591481217523139131118701249664934617293345757112885317987127434447961859822592041074195006986463182341709396958987152833070435549656877259790281606188991357525387216178094415789597623228189307875531750205733675869751373887842461204149392426457506437857648058514307338824040547900669266386285383123111169894502075255771779042398113166858112418565991028320434696795300173693341818529071710835764252812451869478536165844236045020256712355209529434891458730252817389241841884243923129412728933131036157566516147156179484381895165512531461519867666994160940514265497884505849494542906552341738261677405082899352295807751517462334246006453534846727018646656650618831920760530642438535496932673745918339518850982529865817013214498806551695301141039036369312362264629436693379236391124284677606146162384617913132732965981338001377601421594094996941012757454544645109602025433994551755171078221742082366079155886224653921835222414783836085723906118106521636801799341890587052979300747886465817764565039733612380097371105866171860586359279753908918105776186170973255296209516262442894624701527516435169381420285660761831234129733250523554859854358147808585120931498975200317816094170390079941871919736134323049480485294484726349246143739087073780441374142389509400572736238193045839589193031227629624530038383377313049972189282264379249797640436794608601832078337441450194758967328839901161886423027385314351041172781584922142971405797547351976614741859348260737453587153485620502427274324407547993241420340993559888331377868052495539000769500976231169994206550243700220430419688002065861897365732163065816634690859175826376490060759274751230823706632315596153182657603092584436369416450459869905840716921269153691417394597336847125619001747027283876080601487343786551880502866525062137489179347555274159424102746956677715321731921407225310599495217876461699913980502782655126099488389999306478343860552388747329057432651587336458619841096757219571542646224321299535812751257574876871338869363152105472644861729741973909307817292253982214960359083268985072984309160126426917447786676002317379546439176389648492051704814033577423661346907420763725678843610316506500574354854102329623926193343285937417610797914743580969194113631256557801251054860782781231733870087019977582120861027424649990156226043355514426270260707285267745187109828367320509581133330899408894)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51427314098056883668890611164922312052449265557313012568864258,16949894967448704271987055250708890649181697540,24351954225629182440965,2069015164136825738992925721650736446191110,34683860315545277478411,32617572777710674949646,261155133094205713235588625,5296681769194851547824210005108771738769756263641839220244,3441027209422124566,33945288105411483809304,332092513105433,233958488471912458624851263858265601565,29856974723800044570442618959869470,281706577618392367849551391,2535598631332954807236491752994,28558900509164714169729300489090595,35274372424055123097125,285332469507463889959433766,1938474340883302670392034583190332042950185,2297877871589615669211180840490,2079954476638653215677201790507,28558900509164714133691718383449644,3367337155829680722554127005229,2069153403604909313644324564816467725268526,93546721076488264604156801840809511795058824623678,2535530923371389792445954537023,5709671415985387184570361218836958254500558401,75730094260761244830822016936976119068847497915735387086272096,2535528505667036074293286876769,3783433712218764044866278078050,27747831922914379166236754385319525,106578556518,8600751939835201032889619040188009,288961460539537057539700330,1053684228345422776128101985551652803693418903017305720,8430378666418597201213182283692141446311851642,5709671415985387214280922161235669910001890948,28558900489821163078019504096720521,28558900489821163078004110933931658,227302996751809671010334348,309517479045548845933934222,2535530924107241687664913036944,19628362629503024772757,1393962748367885433997987246779476648933069,3733781919438559667073521170133,5709671416650406999043755440906961516223018867,23302955809347720595984754368740293793696120944352288403797930,84416120135610193865603435252910143407,1862040760769246302469631129521,14929616412183102225111127906203571,19148912316904749350100104012773300,295012730825764712262678454,253228318989209752806616308317693294524,1862077027363117149589393520577,227304325025605711818471363,1307410975825811763841018509258,4610189620690503477140161041233108333593862301601511389136,1143462081718740304880207864825944119778900314371798995,104449294189525706681127835948559564257666373697713888479003459870526718473435795971520481,215211524946524076824803318,2535528504486444589916928030711,2535528504485831964019036927992,120902027721363732822898685,215210639070298038667720702,309390212650374185582270359991787173846973840169839030961856231423]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 50976185451437502052136199472394960495002288485955623364414067207643685743056622525268628619945794325213809600285999724287648512493995230660725335948084913446143857225149007508685905185731877762345579274966360119649591289525863059062534967071577960620591899732149052369124481122620723563433667356599544695204642408211930616558394151707399847657595625062969220079158801181663697275743049064491929320258317607919656733618601336413898094135448749614050619718827873396403784394430326569596151894751998996898652284362650714370821046063393187394274558064716602230698618766554362901170381966956693694947940121234277383172776537652687891022848634450384349872176242475828616997046687666575708014382293631699480159195073228233804511487693564026964679376727525227685811904629171083933065413428560478842740530397477326761267496224750528273144448219758666060228072144727533140479771953739303834515723220009903275103831658483498019663942989680473696536963336031773901092545807996417125087884230126304686091590197027374491657017307923553886259620020308142855365549951592125040624839741318317642131077207250474368610192504502411910820700345264088605737246452051824072111265675293878541850346183755455634730197493841116324234606503868542238856492839681399837932289290325785564692281107439165026673119190836177305402399776045540828944735730678700902932802393047236808632505951933061681543345615168496033049965421909068232445641620413823005291886987303084647915184339113869099753224707447618777442065790013678031246433566270193510924851646124888955912649369231354419540870604479847444984640856761108604376036151200300899313958642067687571400782678234828268993593250025090904622865916449355460534781212819612068044840616751496063681775715266549437931344134281700044025431524435427031584620230026442286123678216636715723607082781115536972123512267305583202678725948601372768315747964801387379662388789484926157226961880292004102235792469022335387493243250225060455511176074412479170548664821695151311837848923466831056863534101814721428500501280830538624586219052454898325403675084697522690559047313710003081080404068234887613095593081344589940232104005114590955301980789318194432421868325018062976602655997000583555646751713746530336877279380103489643009890270699024516925502196608117176848202622530457914828941251516534340457526342096119614451366661481435489963491905761776185538992770173240548256473019943010303752946896581059585783949675260792088836049392271415857194892887546872307205748152804876767689211764360452719601315698812473104015147173231704502906205444937325831414530464311622164414494776163276163396993703732489635731750697050259143601899445260351952871190149794727707738946470281499826710019270090510094881340024531810784115518226031850365234235596499130114981752778540870915839609942327867741258415555458141519734956581567830432099183985853254340713773847214371296116757474361661792219320583471693373116442675913269390701640541289626433511879029229578703143240400712183946686008536865790)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2844566165438685060978700842124156062935531020891044624409,2188933102911955516578702473242,2436553755900015486608018257956,178940502614072778361288747,2476107382895786155508455389228,347237080429800217319995845187081275988979157213296693,122302606976210525231227183333777127480,215211524946524076824606778,3763492480381300654491941320764,128623563351684304423847698988058668094094846769216,2416686253778423729694073829442,4209121874843481996410426243139,5002556376946000352811540720803510617968274504895884703819,85080896402660028639841881043818788942,20771663611648758941677901268858959,6130718568842627382186591825248397695566911414311221868628,28883300220580992939569960044345429,114633652310,113022580823,102822033496,297427631382437072156178522,2476107376105762890976389380187,1862021415593724234675228915804,2476175091301586310109243390045,166173459780890634394043350048433977440,3585247971820222561,303463109778391991545772131,309521907561303985727092843,288967364398536516628854899,278081128271184132114954356,696978715322273238487904572326184027175042,10571250204812923044729704138868933948190636164,106350248047708567896282029534594480262,17670465894487308913538275189552635722786479091048446380383562177930999972,2535528505667036210634339334310,363681417674931153862309719752697743743451633570669612172895762769,661566994008027536322992908409903995159895176674818407,19960208737324494362259564620626295,16876549540894263308899413710616958,26947599393363873813593046565256288392500364453122412194182236675072866702,3397062224620361103849827088783,822207279377142393703076369439114132208021,422943688629252575832200926762038011797516507572002069230580939165,295012731618618142563154334,2416744297862549735053052787105,297427631166138928536861090,102821968291,5983425363212572354312687818856997450383815916203551766969,15542989098346936984442888553819934545630456611056705004008820207144359416821979462143]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 63819059208406574885948371509193449580956542149091377746968706209387947699396416089578429130496005080340549369448731752931108660403961579352841100122449838157185556882638127687412997097599669893750951641941023785908634105770477054739854717468594640717430986868453652657941143449527248279151608839978481990125852717710167971943104352616203907700223053023291183290874915195107195842196635574228508459161217167437742858532640330780319946515516935883996173717226807756546861321824016209591657786951415307507412106015595466020479625401667558049639329529419979471174110549542748770334627134558031006073598046804831550607471473695159273433158733466835818475907220495177170111483308422762592409879713860449001050207506486665427845666617111576341504049026200379835655506559445166317216526580246685054412221213978436412565623029407880187878017583158444597524019090821876447991479301404678261405139595234362970363230440789277158623275704539687216948502075303894350674260186916461696637405033710807789436645426487587222100490278374950019869876202622576576799989576150162980244706949671036420329609114195876650197645912896100874125877453442233188885369167948739863068822653194064357735897324177570940053581029669853184155899987575213328092036848343176749474169120315507506666978915189217568427078671168408744282567596320624362011519800943942371743873733212182568256705493592914986495513923069955600365047650785446540579492142746436974337478224857436101862965115246729339878391293243801982742536675929631299362727196349276069126657439754712527454682374904853711534542895235208848092836142197532988871536501417439311873259773768683737009997302833240158733875150593295027747350317573461663880184868090207720634186794979111060119433381934947195575840437025607600134232156825348513470236857519020589028083739303296570480804716591196683629813890340002456096099725250760761133856643118383058321446530123315825462362511850022304808226500406088803696016864305396376813966518811719135863116922838718443518819063848312117932970911333185476268380776226420662203673753858084065213605306359091907643166027376710786790537892313406878251219185230611614410104209437210708587935953909457557819965982512317067017892672918710406980086745586040477222187220552819754192378854208662363636220865344586065262556305833222289811943810451230065880650996053145270492452696887059502163982795187644054663695171442347593912951632932248877825708128967862203788439359790139721117818872592236370814851698867351415314951367813371618579848536949810512590652206967013108362173369682786169501835137023798143482913510243165458162294711646918944732639072821091678489065566927294133552141283656392216702993869090704285557909683918941856355054349649045945611630520203556662751415822711145830871465350213746213252932082528739544635338360810296350437204626772424981483506898668729169109533623765364677807200367057586325282263063376460354450073000404593443149019399116)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [99064265344,3496097430124626995241842915969,261155131941134673973361284,2535528504485741876639500745351,309521906696472113339316872,26122913731888301881994,3040818390158353295196292651425142753932944306948718901905,2416724941175538743136236747416,19482031767178800020126,227297536119247087384541856,282921259344760264836659881,253228318989209753544558128860113287867,309512757039433114537933553,1125505339844492758779790771401122331837159446693034744,1624356273226525499034433764089,2139353838155034767613926062844,12982059460832028502379196352051969,1465880602580131108274844875524,1053649150298885521412652913815288491067893018866236226,2844566165438685060974712995837898315292907930270283512796,2297853678904484611162687847390,17526081818172608158343801437371361,2967258604196790629995091994121927913119244829083905997795,25312216935758660154598452421698372375945432304803793330158564,295009779274655323624324069,309516889110017677432470502,261155132914114527249054695,297427630913871382464183273,16949568225922994958217794577350031076420762605,23302980329274182197750487760069136413646341796558138681506808,14929042006790782162043194741373951]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 42757067328946272726579760808604956229956219989894664051836331558518462403037625825660056598200075413383140005853037603924653791848580548474671246642150584221970135085118358235728427923519695100827511975028249070599430893768329856554085062813824796228081995815885241857579509065592833712881146695793979368740598821209009905637785092999398245900644201248049353709171923025269628293704082807275970526127873159811079976788657198374840500655200128438162835153402401346022244265587164011263980771690975844904812858170420822887816236403834286670077580197454258243135401031079777189466391464701459528965719766161110636996219675198594292707372504460595937086967412632983241120190434997533628026647144116591412731222785575892939801740558435925333905884976356855974934038912381875087773651564940929240446030526251329606638297391202477483399066348436636664412142355813515289517507688567462916380181047853909234326166661229733268869811674933316988462538481948875384686667344398501275073960280271598824559245626342411902789103733330566346210761944640015612078249654712950202132269628290520036310034708850744821081291264170873665162685645751566339447999651024603017466777110140943406823289795812261103054710402266049947876376267046418912260458006957876864488082358911706103623750411736885217905464882621748180578383306047124508719447871008097592200220622089740755692233290915578025308408027408809947819774456311946047991215594169419961527099253470107867673350566771949897310078793779601804303760186008204594450150294700099883772564453279010882794855405790753651970036600187061517384013282183316496506734350985073505727942837794593980641216215269438741861380755515800204736377354083168828635860701602572883018898796802830332101904967995365939690802453048694868991380864218170993414265821553538219949129522189758336767089854268823995846739464773997740506953628649622233683250436983114276732690453995750395399512724201497758335113110608464504317186252893103622126287309312551342210759939032637615008973188149160576700823959361310511336003051681050913605907039877751910346257705168528180112598810607189928923275000783263097516366025491186441492131737179370806435577168037115208858489437719740590541652811294368758573885279160007634985839855388038111256264566868312395696490978828463841066985796241033506278879667931595803121007801765449393149254634695638610693722746633488683860520229511550304428248891749286352593855772524323885036487302914560602876349794758643378032480322464178050703378500698669130712725702354205745610874591832561805325237118038900784338063872004636087243043496330514478240775202500319022283695158561570385201082754149157885592756207901811540188793910679441856705964468153455630183300676849092962450859945223535623673214791905990169806505623775805945115782278609891874143040252402355430416194046819278213744328886983995984149177317282217468278524209296036628309129349864)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25914941313978979700236768094604084950401319838721794386344966,57850827002560726187015,27155877354625513438224,233955243335930953367348563525986171942,347237080429800213332149558929333633365888536452185163,1862084287411306759111644625999,233957190397717168468999838625325595728,1862084287411919125514053172326,22068054018656829022738511508683886,146896245862365947757217763353702513781,210649694588658013653575823156173293708610489882032573356911541458,17850540996659252407963183596747988,146231631844632595875175642670782004438,282921554708838226303335673,95842647290,9679176835411171119644632212134686800340466943,19229903306032594525466783772097793,135591316833763334302910345939595607327,658863766345693705949001741010332718382373,45311725052878916543903811567836145405917655514462,1023675710514405512932405553099498145332581,47610541973859074294688137860721351380908008197171498390306183,27747218061667197402515,11463263673881595283715845865686753212476833187,335708442802237252287719295500905681326463748460597395960197463490,20770772142470139824442782507384275,20771009875323865203289465878887893,288959394504172196780883414,2367161405736433252528250469847,766334008129285576809480287614196562318130034286050785,15543174381972979279888527165928180161665065967838189916357490816525719239660759727611,2535588959633141609014471310844,19960248367123262834718713037766143]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5695287671186182353808873971681418548872144188794324620567808584645244076033598604822384624134783186364796477299697736217090744911057015062696254817765340466692382222711435394390878949654623305907332779130422668409807316217655603576721963639670547273299669261665515296722165978333851256000702768724659791345320256539037393811766634238249971001520875464952821608883614078295059539897913840491548635830270018732097405626957630536583554905904546029525051067473085130477773784486372257303671635149482612418774374115223018030022770472924412834403502204310617411319832453615466153581393685875912113589161476514948185632065291511415041050674266174838516585819285050225645019249368641244923762521926477057758857960000947949107359792422531905396862996544084745055165628127851251849682648216450731021223359011178386689140025126172229758840553823694078069942854578703638531942144570012941241560567416896075505531763138918838496662351876606450924924092883135738458749683395221162304336504842540016661265201573523107676589324739153098919776668230185936612800747576958128799783553425025664368846219920046322304472165851396859896707463944226126965956936320293246213662358365147685968363537102015965970071376976337274739886488444301744493394331579832752776044283148315643573067714263574241814405423547947057083688654194303956860315360071661930713322679751140143564722209136706533331616850855805266404434035125125632469483611819601930388992892525780696946321384886277268958276550418134229171639692696728438281967248569838617054167015314263028026068127842100052743515480926936536125301113204006622685270460388114738927577358610050309045436749047231194073519340817645015358898268380917415969811606143985621001668722805749631316878050387578554168189447931857182956479834329553462677548055257699009834714006510377903043943220420618967000944950352402701530530098613783363986269601164769094956843684697018592216795495857236893584367025919870713183113606341563421045033906460933232514790341464040012999936164961524354792173993765934603728713281331168299368637712898475596148527843568423781047960703570505998550655981086834485134060858991384619923886321370684001414886771592891292525299138275313469677817158671853224477945449458970083175920720664740295584031948596096861499922937806325141224940765144564803742766693549783164291909888453332247613071351618471740333319950962648724634980923302243667521778596406969750686907935832805713331129939800935475615821498178486224427070371004876923387201119037399730070003837116850526245729792822153599386062834365543793677588576699040076823781524058382759427298587834142625810892821790621275471867971520587647664646037898504260670383514866738761825687385577130869903722791153956417397449374991139785058683714701732842012771349953998308754856763331296526108135646240239740239350625645808171863359654008582135824385646875937272447716312530428987667802122110363254189964)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [30506011840789780536712614140755534,1125484878598530002393701526003538914682619600655236789,84416120135610190766298202893701496526,106350248156689607299379294258108055247,93545204495116424505623576088810207711226218954462,18012364437589522808855196717825796,309521317247553995839913734,1393963412008169172878099115097922611330826,4197832094177279812,10571832766230843990059566651086837385635741510,29856974733472189069180194777513805,3644784427818549221701916835662,134469569977220532463045815274796621343597138558803,2436547709794907636436384300944,27586226269962689858565979924742034,236621487644028318372981568469512667069,29075095441968912056254,162184964378315542895138662998074638271,42387829726626443997853725748197757614052692115445,227305210901653616742776823,222460799715027451334508538,680641838234311681126442215621267940753407]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 186634196708356298608808713277068116186670047690620306304364722678072434544243021855113351671610897023382079168404387161935119860461629490784232259653995233209812147912333941864303780425941947298937073454115648805026140746094843330401115566363141561739325605784852945592158951075850290049909687065806763677758738877492913996139319337122458788397906413738122411981469456966688284267328045852301338584896698144737949888898821445375133645878021833965998896155741665820346390964461074827976719981179733556453449008482315516670031738221133353691852829169485399841108912284153531359035084935260976886497033150443975151124921403259239948349989077615453930465993376673896954113490354032967382647496998166249284608830589740950788932412370714156482553891246818593188340622542445171380148610327274595786563312923652472178992575226624235308913669146113273687767842766677770600603098359985771133255414112851809896310622007421309486134319892089965606043879449191730945722434984848569773122304903952905288764007961272340994706667640680809899540390325416078346384966977392485820636154031410546732556334231413898369545674361507807994609342195907819581099549525664564464799934855905056310280610303880414150899675543883317223158059430945987887885043790553010087637963454033421029737490160542501512377725482050761451644119664644334721516630604056107778706209217543496768388190432881704373447541521163001119870013598391152309609845198773318979605756333328802410849985286259866242127490642135941616467596769137949300775448553259069968685061123316108684119597468348464881461863913594649973246518638249105290073038052035720735423190911281336901144525386309191452635929657991805684993944475170188930937019605280434497974139790674718450079686147401466967138123726437551441134986721523106837834497693937713957844899437613851615194568962442615443709664617185094008498688732489990826644560411979671015989924480181422499976591163543393500962157227938243471214858839011125384136715152165010923280563018714636510115652211624018631483749604807474233274546146861281692778861876396074050937285752628777390208467519090966757234985047214561939209517334480155171478883565440988740190102428310126129717356632558994532293097844711897202675516071694469942348956317394806313226859865065413189105109928788844998384498961964557959681618072686273957921805464416268167328921405896991012817214861216998041435147158648566714451335334684270065411216611426156243932469412038240523760196736235714349278779183182845531412325118408962090486484467007837010549937024116978487969475059550878388417742685387093650218454678810434189427068001482659920076510047761547473562660712009269716701584422160978252264070943773898358711029703626698565180057945336937887544177520933048561419148519688465730641746318639764951220818504781503057149872275320687748659771218310446135330564701825106742833598142709187938478362121874159976372753)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [309521317193286483294437461,5688997635963559656038861751375629500088668966519076307105,84775302320069925134352934378095560781051101757614,5689174233956457098111538126114287068504755407351278518450,93546988576486450954930387053509363924548864065756,93547256490364370028778215140838563259154965348573,34643504541972847946087474830393608,43850223393765288140983072009644946568168863875437,30587141450186330066371033696878958,347239639306561726020162854538315582606096588377080175,2198774960039219646396269216113,1393960087964307098277453822588628918387060,20771663597138697861373962836722040,34536322565486463107450,413485543209087237142266237,170159196122080137613480484889288032644,207356877080201594416705214822325308191782516136422885922420474329,14630895050805723655411690751418155999776915934,626962950462480799130154668558504960656107835823439566776203133414,175073382639497985240538520744478601109665875788119075494941015524041727427514996649148913,15991877211292873718914151920143510503255061182164716459543243353479679303436515191708907147025353697106142903751205678782623214412677631]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 38676398386963147214114323982150994190176150465984830384537427275570130624078207064728103457544568087746220324755002644653873793836955013237062271335110744820982405796851074788258938793237937288502454893106141076111188349936237762879825582193141668460497743564234971816088757389145825015113941741937673733565911255805775809330434564270726958882131553784694586757025408819781945354080732268258350065267353929510160074358776557899109169523053384292494397557517004292075844522155682359369486848399353932928770365706739969404508204757844098019221159511640474504120865689041066678600554740698871896788982523566237450779464479618293961753822652737333961517066736793992776468399077304513011611025544055855098405342143854824045826658889313774375417447656336881027857938452175587698129210964282711542629167318556210570178015091373757271723429924846722729926420964579371408674035453382300564647063582521300087914915495729733149574728291647491456463186717323322829364445499130752498086183864650282074808696356956617852440227234948191259911132899854490677173247031704009442880446114779137345667141110296982684908979006419789540597500092372745592579785805151804029643657240328677457331135730817865970039282093195839228061062806555161525816842782305396353505831144694074971500070933647736785708356085365230191668884074952477873426391048528421971390004751024239034747021911070193813274196916238387616841723323602213630015507293153381677907662480929653324057501829360902976287497840861087711867335340314945542473391795231716523917501724243314583761140099091429973805271476812490524514694795813366799146905747683633560198550810992449437616140498970807629946241092978109323165827323211200169417283898059638123417814022521965595922517192456851883400583880375747602290835725050569375161500355821528090379424761906833239527718065785846915462248551869849577966289892574372706212993566750882876950238203128738171763519455228098235831447009298255721417415065479712971124171810485847263058895274923148967208636328954107637457880141195516976510690492850520432116213561669205768047132778359682144735432160904468709479077888678397664397517061199731433833229736818717825134679785738309434009110236877919300226945484827773551913686545008408671845492667901015493758257923039063761273988274652061756274682214721329784580021475237117551892340046382581098484682087028813624168203749869087141864241500849356879225417167746352501769692623610832759169324284800800691890487648538179244459425146991856643499690470081284506474606663091199253219272243237307170044380236550026079120526412348389192101201925562256218117558781107238861706969477043223038212248244476139216060578108259531961170099816038525325162958979148095741856029508746157073571351025684306695926280304675293631143895233842500497518502974352012419766072453276182996334905247053466180941250902509186489422)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [30830530401702795198805484865241705,1862147413749195516107245573081217633108589,178940502614059584221758198,23302857729633105179097815446765399554575333331591644544418623,11419310161540560920952526444180803385414959952,2535598632220308038011507196851,209002381760122443728131292668898041704386764958295364064505938868,10061125052635147214813601842742200,696978715322273232442685178436080498787258,209002381465820441427209848395034931108714690728963560774547194827,5575817930838815084378341715347453040894034903,309519841237596600508761048,17850659756686621716380199540245475,265987294922151439010513892,691536856232048346562072438830242864874471,1197932845948526617015063788023414400795627,388384476652806735205905830018427226293175233403091225765030282223,30830520495764186554722439661011953,1897336631572818174763928603539088118302875906061462836813122132808749365907211263]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 115398525405988969896172032372863343267100039084389782730369176519003769888457016431275835159268209108807108968619345839196914089799956982541657539208319478877399287545769013980273063957971060694774422106045927231647588078553892828949346364164625261239997148319904240306042881431177326683914055556324703772715262952230978289395773020923122821193805569667614759608555825567579181091706003803687148787962110330255980813183050819426674805407617627856212527716055276234919106711125164185569130892662665825575752533249068446733096387670095920748296235956511645372593154080987526550705242763243448068687879975651162621662519612226774408458703909932513360704356261365206397015234454110419896307375398050387620646027362794342427378314598872079087144037029943490101773769166548166672083766120600051569584753698081598649803087987820225109050194584539191141621063822192502012584022353366876361130763253145009613645424919116262804533857446246861219669754545441789282877469530677535401283485671204318159712760385502125895281714783871312900321187769460119231066507269084569601784211201363691709217502168524824404932731760633926299073951907417398022012191844575496343194721176243432395604894164394955888614077644734218182809144104639462156484037912650002339316931816493078581799565033608002658747639638902464808501012338720219580380531927479008545550492897214201408679706783998159271715513271098824924961524040806459654612338035329372420679355015343138577506781996294826065540444714540472250821964094456891528673426872939711967174310970029363744903743338946752580893395024720077553237523922481956871404815399104289362285412121005140809391757491211189786711736333319490514893869240793183362540325788835865496860007198744464970501640634694238661922429585579583331792312859192289262736820868819802097534863927696890611240809957912405308668798853180887381420025550519826266777868181708367649582221023661813126559421952926539993556082782466552131838549803526978583513003506640600590430925150197242528151132761811865445259151502009268576308860846161856239798112369842295221394918773759713613109613355689277531627108259582886296705582191332960944226967202131625740315602485007250884021213190101361558384564824824036605425270190549274318452260407762153328114205759043005944653611453282171937061468204174807462837291564191768130159834250209177979474503795854713883889795284140853051553803294742309806147200816662667069662581795738614690473434367042936509460937196964530063683967771960074272654166779909668640172575567387474513353406850033412915567046898733086573514551755480107733807553532159737961173147577316851766568857454047861166136653142538172769119548700587477390744370891009062990937299566707299637571735587430269779120881083102912759627639267781095417864608599395531828570504117793927296626918539906811185381460743878612736)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [36454765969963087643663,162184964378315543928678748691175359507,170160332115212391907878313500628927591,237276609157276134076090985359933588584,2476148492572930182280358282415,84415795567535306351844551099689780404,4060590835221856577763650651383,3763491271455481086040643912953,24989077512598686292382010193397062,249913767681111685130969939924113605995,4129915477421837873158001608046,309517479838261557001700722,25512986018776909309289622928992923851769872043865903196194225,1393962748367875472442148667154574142260662,24910384252179787955961387144364987875824045921197355882956240,309521317301526822622414289,37765888606251710160297083883094288696001669871459698565367258,649560389024257834220826121529673230242051499827447265,2763601892068561770997178524902248296498095138864861330257578295870975]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 4845238172951012004686205604982494306468794588699038240882522030532863966020621997852577479473291937374895134189219991927901395957017033710647512226765358892795680960841166692213285825119893391605398328671302788056949733297387880264137862302202005732369103985686878902271019797257402405777364291542988972141054989946571992526952874994922673852798614477608160971928819838349768610531510276858178184255424838589338910420974346919093751611704073939816553372209112970845510093640822130771292081055210775217372930021093815754640442780816553904223593243505518808070960757115498051573343707166833162974594940800014583857884340292690101490429266535322622246241458252954778592341280711297854574704796824914144999040222724412292031459643224172841906978889030440395949559245094132873798866104551687879403394421789451299944324147579199728714515213665096163694616100221099651922304355557230550509039181298156033115708807861064372510131511004311191461997587323695137935234075329778455289980228093377695795042102949481265975940931733191383666903260740459803994805248599492600995556530881467070601097212530772232503631039027972071000965557431294450824372829577787835083050389326956776151034147936037910219136490089490410017493673336244828055381984135751125611738189668268677997095762892528372585807310128404630499143330734003928044614818138625155784662992070952768502146002900630104219323302267539926784700200249850481546340952299963518675571889651510001849522150050420290887542777582117755316946755884176972958312004549957671339079310600188564004477023989915907076930589958121139697229194401316458498627940880800457099199833891598915875258893062018504948475300302590628753061664439015531947467328167971209841728974297436428177216194822712276890993468081716022660129138439503912316884912513895768975747040174000751850968733729497661378540948439714820938941768409277762222130570998281215652336185885689801832293152022823369204577983638520374293959273925951351789906523816593983874068842451551833373072095711026360204817243497801705362418029960810037661451610212690621246170081014655147323712137828233466239632528662954986901909301391934715825955683611259215008228969345840143028475862544467409995169553794656559225969239636611547836848885918341445525622255834593512742193743066358786134257144079974263222778594629229517590568164013180754581796682709565680130257155372375315144670798748262398760571702693033150159330648495913181143574109697483352280704601558687279186156948067528114174666584223445482888433930657371359184747731192804238890418965470669175500840757099194085307192613456089815801303468627871094412442806463942143969767935690849326401294748749918087230804054793402215290839592338627559825186031908415501117246782012049814360712633907494347339627055445437324622675975377777251893933307191514561691814250915661174656026230032815694898603404015716418876)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [284130922385447976535475723,34388009956583444465165,20771623995141681014752196869375502,2844566165438685060974713076967536729899517564066935785043,3486193907448872413047189718614,19482031696802539783767,2139382847946568092348486043226,17526081796417994928203347501467229,2535523668783436422144662128222,170160088815503791401106830765908248163,2535586541190810320817108829796,309515708374264179492046438,2535569614457565370476894111335,146293159786440462860568173,30830530399283615249898735058962030,20771524916418241695876078283933297,3733781919733707576651456398962,2060145019929353439854069302904,222456519205638648858429089,25111251507712161740404136393672799723992671591919228289206026,1132582019070772789593884838958237592602380,1938453072505124126963317885601132298520335,1938453072505124126963317885601134714439440,83968790560857883665128205353010952274606923972343530946840346,124961793134527297363079825343017142101,3783443383182509027734415427463,2139414289463565887338894280607,3367337155829680722554127009741,42075580170734567421407350850180724778010854946953738362889818712119101390,2535523668635592042461983688655,30911630316247648501973634089404371,114739297513915163111393139788377184343267873048540,374188269380213812677586593681810495909344973545031645,5136075552268777261689628652634785075063265349198465951495370274162654,113091465062665305381559625129397586729700383116379025617873198476943666890751]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 59507554918356494785545602116987564321276659193124858439250362446977771894799450496827046447178222841457401584412278195881753217859338588084976158697327291336556108750373088857803491207386566780571437334308728336820721977016793737036228425819130085340909053053360743475196978680075388274893530185989494154410334668759990393582684659821265497538201733126657508979311186362518564836365284473364749593792135595285974514752453608089979787855047921675215447408316444716074577275433456923955912119808802156105210971080836492764014513273286873472347460233301578395510544901274374192846175047191948470166668237461652894311823344139879249993873863255309972753819203739169852124753800931950691587692285130577682175987586550890403007380798821867902946671394190032276143227104544853575974885748956673603468370023910709991221888174937277317221906890578054206449920547479952841278165410745571701723430193178045728661962936473574062646612941093469653390160607439266375513201021882632163464928011614725720147660555187823705033134959823276278386167321014568099652279462008158879957962150561142654889827373134545988887720967667796366383088682905111113809586501241356122388134487342771943754270690974992481527903606533511156941257393650362045267840634444394376625729220121954853325133456731734569903174407227107811580991322364943613572789118818318566210253283419988069286405833321858970735207258410372989977373040542303735128844711454428338814848498290096446143684795092467022068270390773423192848353307909076639184360538120363785029082630700337866046707344125219192768902765949665225500690813822920041474737119333533633934165978973558886592125037201054655308198800135111630449574639448238607861358811627925383803103730749369388853658397763161405309266833952206184420888328318112255304854700884745305194808709306807202566546482098460213036811332727337315773375936625088753021755723840823613208023689115627444810440002092139078001072351129320773924150288490023424484871457526850670633162332870169625918388878455154295884772376573963386621465908018832628854156611122009431216238906838866641172829417593812585209509075532761492350188360835568770494276727526215291841122599800078804287762499992440795356886842832928360362798992714166170785922387248097636505697845063730682730087604285337128898847119119594803999508261663301979502654665185152845558330334883452050841864897414501196501532121189877038658349188254434361232136343552805261907744791759624276266375423379435818317712759153234338704472966111203820677241179626799028802697426345781095187588864812764113049818005091144700446833732526041169815342057049025118236149768691289652338567069416449535544574860159335771921966692173433698894164455209183306237741419476502153525952711247612833193739897361751038814805696977069486745668974732608968273346600612082624400396497723241426365608374915677362585033399852371084984170004939440801427342560509)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2307751163739633055309863340123,2476177510334591968354629732444,2535598623364970281461831845981,295012731672595384574822579,20771623995141681014752196869769408,30830520495764186554687263879350465,1034580697397532608596266224913880321640644,3065338318812519743701676319080521630998452306569848867224,231604499588615955017699408233985841526013292017270034443366850528513494272412,680645826161727565198400144518654738712991,2367161403964789185943174793657,13174679518891111511626403446101531892446309632683088848400568080041025972569299405311]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 4674951684421795250053783500348355808109218623080302534037339466127588551433031929003526019421986698095950832866795354891247242858138765306339008378711001904971451069988043347824438920794620739125279364253180698751349295254084448582131460544108088679629058363271437425258899711734677290737083629966343665649137867842848652231326132294065117512223557495565180003773028072764265188730154182088126856020152803147054546570163453142166632628759890702940399710320668830711065627820180128208081987771552441887112448384176535302950944154054782306106676413379712695104909844251912802887111187282573456211471772018475898987180811326696823406805650329860982026556060217338248667296505586244458187108955445289167616905789202727549814642975375328743471868225501134836260871845307796902088810045393594610497929444877203563049823435258404821246367716100831084808907116710660996419115534266283628511411495329009226541260706757007023152152790884503074481179813425442841053768047062187912600451239949345268245953141778700184953512749669899552859897885119189407157085769731506789453944715009710276336423147170103284757334364734459044547102066353643272582498527468806144368649298754738053803252066679293108454013669442684992590440366726438696777200764026619595717072127546178743909341899827714647781477188187306594461392613205133285657676825665787437314172868980551122840892888846009638800395488553823441466030754458749577898968462450191260321450090933966900297539038099493509464895669564496705430532768415861871967756914081612555775734840227249122039972163381714662493605020041469055851649067173945998662706322876160909950948289012705933934279375310278944163284092162540371543704471731154109589247808362364269872050088590847197835850777200946531250171097699740828458412390140052420046748919330537541105198230906372669728239182028035000028713142956385351521525444963720809160958321702019455497005375670698719589735230188975198797431301941056277638336806969279007503505484743011478020806406818832858930508693894358880123908991301271211125190310521091706945160313176943029885299032478398659445221613328865494290406942157403287785771855660865348644106899312404867433738125229237761730143353360209076160827529084495031570338617562213715246814932103418214939937542875408177691236461460879103669094665118316170123614248077280250808421054651316110435507185074006046042967111171952756475157869002554658431113064043247970034636712532196847782199966084119777351314440774277328313731494419534824729055711450948893774445246893115737169394205448162581035924146648257910170046799892514034040301895977298614913258101394553879824381180226263351149268607894580943719891059738918217570979018900404261676868476843303845666724166689018498346392862063479681781545384385374418173887613076594927270843199087784294519248803579701547515234595984973529848736409843682977526815393076)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [500954136062493824407581913666524193278471,20771326824241697713866615808117325,25914941316972135053485012753214496478434958414943669637532295,23041728506159402168703226862946972,170159196122080137612975870623984700061,19797929626853561205993386574236346,1822441188097977417226865101519,23041778062447780691442246074550992,343778085659769172330111586734633295089779990055464793016296682910235515603696,231604498901076429327353491783367714986230257870554808130460811778658549287668,1363680734654982005610581886774264813793486972041390632066291955030136565142833957,696981373615975801577382651451656955415341,233957190397697824917944151030761278290,1434164842586579616040907276695165682989725914960121259944338349307182357302601075631939832665,43591259803821028084446595768967285106179191346554390825847665,265995558306801545015479156,2060125672098058715791563443061,205712377447669270318055394310860197447334181129293170443131472806,3065338321736459687775440027845637961578391556364316101543,137396409470041825716845828321281601306563267218345,696981374021653712680776631060791145679787,1685195796051306671432649447229920350424064254715645560936824305798133,1685195796051306662448433105696000193845848057046625185551859402853372,154207973573102487636052309499552746495]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1118508430682542020111830226591077946969283767620720961614079419757570085198077088181688925907994849829687597090461127017120627323013045278256984138862980682048027666549094237406707408873734415368436107656997197492489411489461651679070970655483214668362358657254501986078869826483387629620081758944912996579183886142151201504641396287029422670828401863209330820289583085658823318065211258859251489930187454968921402349504362475687554727748070322438058784033517533433851958387013715666248707770556576553980588360821407835957123403718518130216744884101159840921196108540508751014549946940008831724310020963305092232396363131161049396253788029684271773918202158693841588242447475144909416798556441192889580815853534799862290516305769740112853305565543738053279412347310027100898607136268043005070823355097564678907973126273633017872786928498000714545388035607615202500907814436139663341930035331804075307162601734497229431280032746212774645840787882788280653374475402195093995261891021136706156993589464159189677689113046001193291326412566097363763987431292529308154190350522969131176350853014010423411387207408574272724423388132297034017711957021644444556749104500629333373064859215921507118074834567584233891061249342098000518870069929763863186098514807691501595665798154895017028879159820959190555166036705266847624979380928135043439156971646781683153030665514242629313190417069324598010127424088727532251121957116649949801629074951157938813198832839970345842762257086775986042654527562104381294209777354022102545093866304694393963793872904059105641804169289347774371165186871558239124459672730124722154608438000638009059572292451908715901734796604403404022005686750794303019834130693709160402586992143027551879403002527598246371235024098611389863158168886049952008417107186491655923752362528281307896300141846607810802994746934620697733864151636277414414754366259427808774889567141582262264498030987673796981087817265112156778411726542921507695799655061063295925885779982147433816267193382316824546998712574172474738488995998454645079061008529434199106369768404102385326013406160246601287510037960713571963794920207548016862197850872679422456363448840543686570033598201744824124428696510001178161257213875958795190002734092500647825821121752955350235177866101148078310594365677382093497356992546357335504888842093036711576007330222415034198352433467445667296468720779782815295020969472295743743399103164200115429044522266098643507962152301093366708015667340832388080578614355485050031139031446751713937612786095845636823851030485870617676953884849553672173030873244420447031824525129996003716961685467536200432776701036281910744104858764365751295900478789250903567112864673605606560565037314172786786972137902307266194054623741753224337362797641687734334882385650873165658126171481711471516993619335383304737149349560623790987794954155722860)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [18824215495042599661584784279751681,2139382853850444941256790133829,17525824338733695121421126569839687,4248764971648666662385050242159,2139382853850444941245515844737,295005056259517751550954665,3065353295916860370874014213249512764435140196135168298228,2911788522656161824095520181493,3065338321736459687775440027845637961578391556364316101878,309521021180690184077528365,42388365009856058952984241292279078079973869374793,5174360963117194696409209141979780315047677259,2535523660517745673921001999763,170161468306616958448945057085981216151,277818063226809448945831058095985020313,3065338322832585915773617216498401586115603821106265509346,4512041061309486259224762421551232041001668866655866867178,680641838234242345602581349947332250062318,31363234082167725353689556111771966206444670686659207208492869090036338168,261145687928841642823142905,1707098818485497075467126745731933941542117434959442491490690998968355739835302657856244993535]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4987789386032690189413371531164303497799539407233197540857178246303629449822278541194657646013798619577877027914002096251964521391476090109952036287385628021696944992987408782290323837400465959511220814215531152255047508178050317282831261776381415284385345656439013200429549843897689429864917115614914730128118877700110103592997268677671300027278702492304998420568568250309855407971125314343677067514792123507168500430037506267038225700017479908874521212310531594780895155915175025915660996865800189924783920528879848775180488999170979192187711658511824859921185339247585875765525423619237120811212295211605867124777526161261668533815839142535488331699882494182387678228374659879262263474617719578203104289413783804756773758678491821884467766501390908471914725224142448723219668543608079851483489993217338100236526950375587523887433393226788353785674263074812506797774402565363772245483894522452869086043026173032933399265227066719039303883131022983064068564419632608352524515001393452633711913915518271348916635416622960455747699434634706129487238520220672224073682284546036332358527609944549091803427899880765956692797587407923796128897982172684527836906498228991002357310968554269259499320973455893140387343144629127217118573612358792374372003028068232066576067186763400829415300479610864884020912874491634019036386684320866627881056599989940673748269288218182801442598361128737598600291912873658532593140200569480948694180178551371843510269092126146170973012663298726028710469985518079307623138775067842807550501340182867461771116005461746900424191334549433869184387513832969231133654248186775725547173377534639555856613187304747427995663080051267039101372113364200272853154192150697081437440167267953529525718589501599451412520972481626465034788287850963232563402683959984477114650188699088846016301184264706779029317891525523963416894233699763543109938190765588718540537897993881239373289533248460211887061366644077023204463090395055037357278346385358086441928394910507282712403159437530998309438110082456743631185219246831466635426701581571128119706407075973682165754866823507734862748705509032392455528644005210864850203304797776405826934672477455297779173285687301893104962785436419356667807961215812196264805115868252057937550429529789597003620095048711962097031191521112247021611385235269405448695313425591826701287162553592376789451230132729311110175546718976886083303861362124387531800734250890455444259501466012041648769651294684844705299728959296894461549034583911223564552494800180830724017116086207119898930361949486398493113327173668691784515052593968747160584668011235850161322443627795490753817850070913093590037319787110659062741704273692724778883558282844896231377191748339027622219873686567628069430948620293966299008870495931110597348104023690597151034055702369030962318672214265101117015758601830987300767027437316918768)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309521316328595364503637541,3763491271455481050865130688038,30830500677841897104213320446430791,691536855745082323792310976932424081133272,374186806495668914026083535044008988158973167356006172,34977260815278487686942,309519841453951931620282143,73926850215449485420106423442337110639410405710491771424362277,1393918876865766283916965900167154133552936,2535528505667036179848013303593,18699833461619788959380785343803470696757824888808809446444634146865673713410308755288,5174322843515676861567346148466867138154090331,2535603466890064579184571404127,2925457011536632975316421995365417370202603234620781527626141569044407,214417053162066042251967493047769422945846996675388382736861726483695723007933,2476107382896074436482007125950,166172729059495779901203433767468191680,5983425371982518831377173959038877454103933044877352685513,199041618720467490453983140347511593627590720842115833744688391297035611066341,79294671174635186258741791519095344355639965798388,4340374618679324336371192675848949827773039437650472390650,5709649635920062369673569524866823221703528447]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 39264220733859854524684930138282883583622950825337417912165060413276654894929954846350018402135724918892998179131202877736881760705630225258165869028104146084877089641150740137409125318224059723039832350730185489650270757599479270553864609011884192062627561084434031941102108432047312398189683651541769078706204174307920063043220568035063989192883872620727179464330341701603124551975016889705847405063673657068255531874959327099546210195487435320555198510476781923568231845747809859995613771076700735426283341828123416288358787129956700326477371276097465723199669061063344243348272229865414639342858976448597589125292121780744223283338753317829603892635858207333246896521631593617782505240703180079699879995405378799706330568022990378443317393273890290085631365466185042661429415838316215931948703803691829006597772989807290366354969336267514675143562486795338639288512488907119639233530004213067165323438186023444729477810932513795132628202726983076615068603227667581742826451262164000170177034606947604375345591893742430255181270206019712449479958772423257554982023834012569294042100773592429608743519931349627668328672258006544209276279093209525443731352002425490170318470930873601637513857526641490805199639042306771660586571366238361050586851789856015386245837136014090567298241153394067949738687470515393757457219093839078595313930923900394323438483072276748352141198855538093648793243564528638547317888054058054878157655907095231514499772415914138891399291021495508134926451818851276665148259857108286793830853795579559047528673460757955466789331923473552580257247994952395886222261984809967431335838186666852954087115365980954047587513088558805488587330081877151868252231732972313695299563609441815462704592724923478680839139411770974071946854665061466376295279217500302847335268451089222675181360642813856367815967868100374033321514323132933257244132427505447369514617529520925928299401115553178588562682182504933065840108598973450603690907712192600545659922812510313077078235814056368938454490548681350364500322631948095192887772734969577114432037892794597795585037795916949556911675945091677226302841271899628379772143265907022178408094080468047361169140931284700683964008520152150298914800573977574155461345184288799429132991787835153336295440900137582254557904585907655060091052274465093878865289987830896678053534200468806602113863416457164094734227080787786089014150434885804187883075762501566074774755875091240811938922469953689480413352255621445632193488069712628616517328941459892631651724243661535948252033931077240241795442178376650674790163094223219514195971287121751295316651922083726133977942621930426127997581698447392449355831373885812455504477081669475974842502201452360820960554999791674533516888712386038000691009900738484842373758965601686205633692211758069257579428605058881059556862574394686830024583679549)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1897336621080909932145374061727363481246067513179920824742118701758649467165397028,652577296544666476773467933829741529648101934502563879,5174322840856977451371709639765039052998987818,117381641005026242569359590060265772099827340492140283058977878164512899390540267986800717,1248234944433847843519226348236185547711002528199626836,64531239586227236586088450909634391782028734637485178205974033165628218824212557116979141962316828768,38482852267476160268835056880107444328419452105935092820594230166211321784317715386404523200656858371709932327039,696962762476675873783705716455694924304515,766334008307615275266232523261302918543643960833691784,696978715322273223978433319515419535102091,5665048144193529580234013366843956884307890322,2337467770493036663659427942547,1897351102822829369303867863920083766092770559221540860460577196657863307274375333,2179001756641630293380972433638,357111451480978272121470086037004153066363344667026487138417037610,6277850114117916709369285306512331933640334888129493651779,1499411667496252806101416842454214855391928861016339788116064560356019488867348226187045556594,141251335100639393524153801683488398851760628738742108008512038034861940513219793758900599,188763438184444053616819042146467860857,357111451603592892494680370350816672005029404884383856671966024105,2965896929528465640463692519047579876541150695766595477773680963146163,109921610363365135284419889451392391325293618944489826666184926673904294560924031527342525,3376316684791128247862893402324897960271546727609145601281423345314011792493978043012544796983283776389042687]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 761171041986310992117930202498129239480012734489843949175932509143218549995675555876633548441554308510663385269796330188395438791118104587566682370389627734428677077114520901913535032360197965095545325058886049130120106250140173412631719780532451418133171888357995702021346326996565879479435769435256709278307538643219463762225102519282517186273322638173535965006356259078498432576039580241105832361677178742132857429424485205200509630519654582473433897895561087411426460533658924858471793181104257390149507394160500259896713607748862309676977408945095542050852800465471908049994175242003072121042016785264898723000775478201682535360282182277715161154611474673069662372295742654737916919463044611883679436810742493152252409589914240127975938844945557213134909065675757511337236191851345613388641989002439745316333776461420011771957228261639513201220032647159040113466483102286747178770759662918881264237170404893482024345421004230211956506829366797145443514468053683715560671761955300317228904108403560418669760712763888274057455163711906278610117212798227326670651532353659907031491890681540965387925942660136727711478762513184222476565614933448167731053314052580414673579039402257985076447010998196847321761224389013596970724838486149211390179967358221160703544311829817802185043216951216520520963684259155231762688503834501056297030691705045314849498827337479326669908354469607077670745624801769389567060260582532000615773232423196744650377560125038005207589520569206960376591854245569624065503287240585742244188657716441639528096611684193790028569215095650841458976456005455452295525583216961930476134513964687850602209203437275096574239278610501996106816930984110887797302380948602309885457622575555143009022312277815074502757549759626179293423132252452826003458317133904055728230828796710812461865087015145717903074688347089237713113647204230296411884021701206543803234354234311968383203337914274674175149743007320506951046427368744487549900685361055955549566818998948354001211183720451713522660906547888966915500108294465037677099739689879071291419783771313907401828602537211148424237785233912843077496416381965921314013290918383314194718130476367506895603799264203636277036797508358442986005022366418591756849072007264107654949684953249227996136594931323648012247466588447302761741271181324635396430180266499691390938305391625293989306389988145076681441867101216331105927675663653245753819608743657777599473793328154584503238376412237954582552139630587380101187933694029672392211801126469643137074461953430428357150506478745650785856407530795681712037414870457754000654136515056766505320798426429933613887956934080069105512434179817315730323916467825934879886135568293102600484986616494604674801846051577994721991906887759857632420849562556319227642398732867955957078405753149767450631964342749100)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [50311005762304082445642503857406932418826493948887849452763744791778499130777668154979353712706900481,2925457009527347328980848291873800129711085544748974597394366499836429,93546988228031987800679496024115074230534881825294,2925457010532174038148176335517711671966871485442853860639716449374748,24795396738501280453149,1043053935069620241820466918101720835961434963685656755268896840647949679020769807056240824926,19797929617182154649078552199844489,170156112542091316681658199807118725842,46773449817457150932455018066683779756039619629833,295012730663685696769381181,2925457010532174005215794253904375828084765415976498805936828237140979,47268686351131864850548387401842837091453792029767714441237929040210908159]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1865512385752105222055673303789884365156770949238304599762742976505578730580651301967816575090901085318444807761256264025224466117803735597748837907428512786285316152072783023064102837287582595921032369653987572890610632506393301789058001955093651214494981196285779151225217733345059572423026562685593326041606339427737748108349287613730243663864339449328896656444865857491582848860981140232749007414868387596031014639128076144879024232275528402293689647337753866487602030821469668465635581322192646180008488443745966342417861821692676484282847026179355079748531943404531412676552959964756604233277083897307585337086171525502214785913616643502860256234836369504306153360751810175553128977278032132274572049554776217597047030764951856507327101390967488823893487071536135424839042280754751010509399499554876286964124787410956843737133455521825607261574779766973858886895612638916067509445557641433431278106800454423989309625440668715453724529652482797554856032724537841585236958617423321373427462944093654789089202420448232476506819651263210372924577833027581146092959101911681955031564133808248123372188092597486347389432218109061977244715538855972961111463808607367683045241393894386415425901172599623227104423419460997212706315815326597449159136493713842531114006293600530743854715029914286126924027141478286362049991467445259552524472793714146614434208709949623390357595794224159051689483408403798938091925713287028474197992912893913109954682857531282306913687486136710195736511146552912060025996032709390344945747612929887178130161548354793336637111415992886362349828496892981110734724890817474749110767110908344579497728278542177600996507319187216082526523683816980401970182889910058589202723802983737536364893512288843397165292465129985385273468503940166310063271301234081602817278928609060591379689559564159599832825251767438111806282644536950568516973671495399186455770753426566331594198198696827918180128629440583062008348081659272340219025997978611686962475225506166640871636816187142566137378783721144503452729686997888754421125937547536134075099384071265569003178340488861427867053697843167742719566933552711920418954847788403250265090876741174593037658785513929268188080411407542177814634283077421412141345022352349671501199256947740751443825876342912419950700364831244543810051664735510848034253105058295593085419751878324972224117372237326768456385945393027851824399048845493795714918212511625319116675866814791235342039896835344541359574734995409952187045903906091645482141542126649474710369642841081515496277657499143688015788902672711146729566242135517283928830845089190186763296064785416245885725691453242261983896420851402062520108521197938919386780795061916773910281695306652126480353676231969084069746828824561389878249001503893650967627927073978924144)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1862084285050087471287615640595,34536232504480978457690,32468539656637070857309,2357306247030430045643532162142,19481311094466365248607,1465890276201089980684429841504,58588696765509108257890,2060145022143449258196996740195,37045277922313553990756,5321186732071448770377501037214767882721924183989430703205,2535528505666423584736447845501,1862084279737208899713297306792,2535528505666423584736448107689,170161468306633891232992272972762731690,3089873224570714592607747765683917711373040022090105935081,2139382853850444941243904972012,170160169955086836293912956040779617599,5709649635920062369679614744314776324318188932,33588581498849345023593159978046855,24307782485582666602633151359737051899878367462557789108491689,261151591103100416586175920,30108635492477640693169,107431533305773931354788773782075855868815922858939885035922396481248037510346909325383100,7209705937147790510267016389839242018707792791627641968660705875248244537544744613999976449758719]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 37347140254238853933547852914382548554188346682614675466494218668430736072765014364024384430653958463517026585392956606199747055817541372248047450820884384715277874117439182116218122717451554810988518229285581687124598961270092839516409886961422889545620341973926224525742185481464883241245787296751598979320419502103662177180464109014587244989498720751703706493377354151640970296031619673250535063970760087478351937766692068594943470094079986651515195828752565957566829916170680679266771891657705263866829175789707459601254905909628617194482823378545663129749961126954312591856101663153066761761077799397354144690258647799310565173417090866158026103941004578910565298411385576781404454288085168710529018801154361966788817269104007315277432477535992831150775489538043522790366107071943580619523172257860775846609300550615657140750405246665070614635401247618027216902918278363191110925337923159596689727749106111225831392796964738544156200906452685622954655507078801567249452980798525144814174613247185816867722694515711977209084899494331040730074945258101780396595186504526195010801802935718560382687221527605608244609978926269621493535589037666011096525456868313680901010307791620377903635673068369094289904376748657038397499336572549618573136660270347949208760959754366478300623548505851731619646977332855526103951996891215151652156553002740491478393689524875571290437450543498625483368237012541815815920264625367356950017545996032752512474865644421178937582692874171143505687585445063341233283797063310179463971879561517309975710570521221659892651071688186623323168060097111671863144686604800881624119185708518862704376233054631709697110695268051254244049651367748646527129688381412977124668426652817219644176424685101395487484882619654940111210935725743997865844857561276187286412785070676180805003633316103474615678922358348827765795899731366578029171336272038476680058546656960681964966612594158407373070979759484640348001856918710682754069227795320150779857918937694929603889031614033902220391263389452486182728035216179968159063628048997170338754452873186307283580088486925734586810387128529709531775177363792006199240049420583749987283062997489001483503599766600021820868686101948064079348430016599470411767821769989138198483405896192756460066469754956956935676483371743090427329224805119030456640205759807240699124879781950104619809948492828891925476241143367421881090331453621207860676278574079350401889282221065484536344560923430059143911797401688775663341022789130198636288002205496621175584766767305106488067775247966353935208845636993056418115694798447760795177935071334479823932713067097152143111038734263020209123429606299039770058354797938751820663960978741049046268268432130430360184209004185491720962538769829163264153435720388937870866425840472347317130439209988047760702384631747538984066896177596516472976771196283084591103863168188)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [309521022099644417903318587,17525824338742845138919611322619474,2139382853850480939254598358867,2060145019929677868381021689698,5665048144192231456496942237669166974855960505,362214185082654157320158948894397197661951767963949028,309521022099644417903712230,170160981271278016495393566037111691244,362054392782507314338017758552419642489077441804228071455681861617,303476393019532904718555122,2060182498991701489093278455795,11419321055228925281038440686289098045464270847]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 24331263434483928292913192518146543259373788593278433500172981088377704284607606781396000064421846421640166006192798208994240200953751973185789640912583241506813374343634177169796583879098395174051215199421371188927501282773680283790577422479754812230972783231839298169938734415665558815003942196966009086301704200323421654057875424196471142332080314397122389624451564032639365917437314725832628677387657568263253581350225440750095858081528141155876277062015160553447751798121851509261831919763332121793771705596999692042445851468421854917813982110904782596985130252224577948332954411151684262316460387567941037647218095893275551977378719921556501923365110842346735415017094892116895146472375303360455612986809347745384903763456471228179284942604027738403549443061581232422547953666688787542919375194063581780228146293186580835574003541535635500294394641088155558120138259110799479463409606124216670962587680332001468617565530068532298982369520371462140614349436324034847166206544664360665965115919852623460269032355469033625254151220588148431884320178934112608035184026237194659973508637032919022221042947328685916794726554745999973391587537019905321591902640652736288212729449753287361875467287931521821763539963756807846971436433226066184621050186830705037267089436831102495387157137617597585328092844166748721205231614895060374638758723854918890306543217997588715598347070812028541553108134618029749718252845710180755297640759443332400255037543388130221523056948215590009424683175971787936152337404200213127484891551629665341351544968657632877311381879932180533345190525138088406245093911584609093119604663351540341265724584468161628924438316090970183243262585130056082974878486596264181920135310792954898184100300836678781309704774683985742027015373752833743063537758482621534524364398750787345246986210426060493692629113791275607656576765116184150148991648453965173164489932236672126628784016275624049240060933587146827097661446140207065921723678272258160273342215807755215273014728616252132820355309306379090552529355289328027471744780132128370373753113013240828385354683510963735424735632896033349426356797707243695704848552729703312678475123024771838442558233696929710045480776725784507973936051374033015046223652724831113445402006957324727022675215972748634207005615906019535199701126712725063587354869991118178333858360855351704177017349631046534824966738224794509416233306362383976993782293580651825218989225213487967313473117480495722238240296797379583271496014323177463405563884461468302539320522980717956109705893129953523523901673683794959122687653360197947491533911047651608965985448917412240381630447701075753582157487407248791364410581034935738244335973200148699863777708642778829203388895152608778813975110008341312526457254939816063569817525131559628016830032811963915979901720228)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [766339125258518418349693129643087976816876020432394251,146230008974524626888741065815195408409,3496039392091609289092491401269,27585225991437814779633170419177541,44193640864116020563946701751620177861645182620412571338070091,11419163081788395774153060869075326272239622306,23303348128206182263532490117814087653514238992139723835889951,1328619892881912108783016750123855933528355,5394731540928670808406364287136731644158182617061804661038,749686935647305097799355825167481288176432390367021774043791126894156160888898291961354705233,357097791624728984855647850132243821797359665466955694556858997193,302264220284781501362624970,1393962747394171297345124245850389884721613,34536322565478410049998,20771623931068611458121400266480080,8211161759724111281952910418097046829720214508120439862071515897419383235272051498122299461261823]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 48041197966050996861328278822376189737348262317662120287815178978268780920742375885736385972671209395092819061042230611655890243055817004800664852261357667955250694669428444109181094670911151364297677056220470697042094445368310629250089524217605421517783394665383502348177632561958694887422234743508626908783606631130274934371893037832678485633871148995854494075842911931201875190767399755450859756256476281145096483533953760221874112851392877018323986311341115889605353105577607485625139514111475363423933629509321736976716876599610243154141511831951704960441116393764979648583754032509473878373779741140980029710138023550425956626858711446352234840857150620009084786558258216235457552003112757921640992263781807470772870965474284795926889945723350254408831750541206055324501528924340799425944323809921456320364682521346694850625340351350119296646359426367994630319171446317838265536157801431609017848328243696074867207605914241781012550198974236445276821659937747010398911817051852718817341296444099340002037877081378494405025936118460827827039396556418826692298457014660997748714067498995131574095839058749136458439762041043036776044825019078757065156687120763552809764669992767641448246589279654939690601578368654309710169789536414479054767932291613923084752845708221534239774371571854322440579594232137014563226519013843617983056030533370484917540861489003932094730619362343599964371760469544748810827540021647467615576080808015760112870517373548475221524854669842395166515500794458196304890443069500770083563095690815143326342971615071303451425449845057137294873910678173726032377574200805282081778403690033406592323117293785684560849089269434280196825319558564500623986659464297111560461332054465496577809758743563946109613929735439159714433660169597079869112041849461848809136167810447307506931151475385498250761997687290000891061557439950376732266530135425612265132018007552942877828592685770318803286000145918134594401912544715158542440051426388468720277669847180136107548093891288221913296596922478190100652286911780199477701064292423459030261752371781006637094156931052168791749880449387096639698991497668804482185229800173529751989245270109575452274633345683211565896481296171982598893178904988241370226361019430400069875770847519758791588077938878216319372366872947885680329688776069914852919126067765304688160489774138862883869381961754550261968792910306769631401626083128149923105781058021864384196472402314202458114909081651661495503617439339224468559461318325466715490903783262471721438566308855202136437301092198434647221656275825031920968585481834002948664355942491604667903132049514904515566484236698204491034642956796297201844689235893373225952590593493252416166862922581297934904437828619550902081102380764075409834242594001835385314192503288146545331636747689923861381190109304033272737809745513)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [5296651826313253921471430077399111856406583313242054122207,93547256490385645141558626007173070038988283763425,170161143213603510025399855116448652193,28883300220580402643788181124832234,347237080742026984982264779903263760920019007116073973,51428000940435260878030887325706962459290611111436600036973567]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 5630183541014975595732128716788426167207579166389867671480859798436516832973933312031297863599919246072362824112513237645050503657481835242137430607077499213128097847835829933063634339198426739774731368250398034022963946296195337459695271465227391034960176872597387872435347235804633180851397010922534010296115048194515269871200477698445215327294376260191941145783469633372774353159796325653464703818925785272319140811238768129175813672097819407300395799894669902411914175664280657306786704316942118339960943625743502281168256891010411193395176437069838651193048015533186192578612853355110761850124146720652937725179913801057030601400748663722658463612593724722139583132782512305516680214690589662937489758403797390651380694816329543389146554500487393802469428744451790385012494232021383260556015378647633995230842203697317658058595192481867284883872904929873618318197012139428873232005093007390269911219981780836880071996517937600591248786204674910360217979807948931380406755067581698042085154993669913854077973825678976759414505667327668491854731790609161952201603296588307209592108462054262822107610652686263464590152728063495384725190797921102337487571311650867689408520049257814964784338465550181446122771106699651831085731130259616068903306337721069265047198269222254573374192843031641351247691725493061789405619668947318547965154816590176374555180804410558664274868940196637484209742115422087040328464199477459519815784860661085254864652754168298751992065753107002481014005822156312947422860665651509106562184198917842564778125829678097352968231902809567306285519114848171759764785778565248376924603384487154826406698952252761691386435397909575184697916970065074237829316843854269228595024583787476217018425729305947047098436524323951513262853861537725076044104940331294409454288045582320986291166769762807450335001293807463619176750862539502509121376462644620197821160538608991168228493656353240885603798258886409364416835058423752397014885959098401637774965382939414908366926922800825491026421128413367487893080205391526931609147041414192106988137741663992027440759368405456400056944507227437869474945004888921931837511802582059424797159064262878900058425077918052571844263407513611639082953613425374952847987904776568232603656174068295183153608906705472150621473560600947970109206709049229787706647180586900218106214435778439175207725939531063721886384089711284482091573782574385904222358899614420323289659917565405333201327780705310947813156032135456541474755155039931548849553495997573474582331205772341372126650437682662062385630393320582841338082697830528266113295322246395155046496287870782721370136536247221557898840980354608466274540453557341023322870286893771830610101184947473113058539865080405720522718049064170576036661217667845695810448997488)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [11419342833299028947884925535744638070156745918,42387338957766965940217868640535127054436354153846,2416721324433108794108999130493,309521022117447692461956479,85080896155065975563353879781588360577,93547256446837478030520227552928802510721870945675,3783299521305050712449117707660,362214185082616043700572763092232217685929273084534157,696982703574168031911230022007437956636048,2020556326851708494666918419857,23964427177280131706777466944340648092801838610459322859177879285132352946,205711373037807877245547312697087080178288826215615934142265613753,115806115149755740036437100580047775948889905737220673270769757462694140763605,2535523661108599963620461927909,170161143540459576129487290346199014892,1393960089749614757318248242536977276034548,51428148134853968954872476252147975113048677835861766836346367]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 53191418387776408676536964141074226402607007862129460620464885991687982063711011736205452322797109294636270256809621396450062174205300026024565911394570141066473636518731198587076044017132968437715406384282308370303971175886293532226998710957525954253609980257884099721893550078389300853071413252643424409589959602925275458770698479639370734995685619652037769222260540915501709795053330093969597335999592461208350263898804891184380577936920948412623930107841644023450165158776402562544404656303409651447191900601897499885365494432448976195140516860818276797379719247244165758652037418562167539211499420971421274600841907648960841446484938593628891583724945296516699766710358468733929495559177541735757981483449927827565540221853558329154269948547638250390240897012547834436084620415536069534690358221154415535437147309033768968568515214347725641374816923329194828260501853888108886650241529291233571814873379507695663086005230175082450981579575799081285771316376602141514068083774689257886470334328123618704546813104205724268530316125623630356911882849315271975741991423756532814968510352950076731720457660948276331274758610846422496757842866762909869196229900108705134593374932128675854351129536506938905762337608244145608102377750992977458514452636273363437206144176021327438231223050180383177837669942834316039204601361493285509096563941904192725471368692548210179315764365471050556998850592158241117206221844248955166945709123871959357779784437334322158018299888039797471450628071443249043874696379552901700932452034027893360570108329599948951172679410639545450022666211395703645737967134554781330357417122440393840229709913506873529108763767649274200528716869983665014804224851694916554865210858231538111366053932353258258558426989182600012153570093719813340949077048389027404364605114142155687234476685391925925248048130753542290434954696882743734484738208355085704669883503219319097480652969854557672193934230418834078947275256102463607663201155692606931864180564623222930835084480394562191507087269892274184731481546652436429275400364285013100613236285224304873819737619968552932952385731490592171809576067338919279643287264925747093804720668670618232069105836660861677955807665070256480591922842289070257629797813304650987417794106723532168900560398684555291523983702474209950582129902817072659706016690169761654415685033269590380622886216942199842194464505845075774854719842226746424486094319054952851819600011476174997404505473030805097104140392448105704908723849616663156210087879894733852953082656786627668749742092286850551929302836658396248991351308538305508727704166652564461277311469673734820517319555572278544324012144288298566928318924279428182194992704306850025113183955383711312635229735185179294439192730880550924605146785992750425594812885026325)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [14813784162815633249059563111004907363543514451464625945352268572158533369648600243819,2476107382895281602809092234860,1916614522040920727313632339872769125572209,2476109800747425380368759021170,28041825482103433354868,2535603468218554270909085998781,2535603468216824822681478061758,3763491271455481086040912355009,309521021829217316310245112,2844611070441867462299600614734943146022031276488840634189,362214185082616043700572763092232217685929273084534606,25312118796176917294233445849063459783258928686334076604571551,27586226269962689948646768565182371,691536855744993183652462577091359720234916,2925498147141672710922745558419842713772440471959992877192947381231548,3387157494051966750932156604350,1897358342589213078422065203912187480676641268876386287858605550819094409656295387,512277339844086413145244622665981955830966853087723313603239356654066437629892970963613343184556463229032423129505791]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 150278009551950155405211260230036696122635834561136632923447780671000718233762911978501614891982131192857011519931063264101138625874558105368960416672768253561551123457098968174495225040059578630996090997777254947718586292222021904173043539613955566803963038295513375882667634210902653239750956960714243027926395655769702262203652110281358855185083068493558182644917462663774743997516045706141395506144265575416431260886624623013571684637102446668223145064025372119162989576945155584970223492500542007461004817309586617081998989919016753280143533993397699321344666672180948299760924417108082401088910767315046923856122535790209697146566634170499498877387474610655074850321555621539903046031991004876597569636513192813934306505426430660039614408263445538771519173813959470079320593590980351177000707571568157749982230519222997288428773374364280198508234594962861297965223836327516376448069213205565411892323774910758722342166040708604158981173247775639779029830340063601802742830675031428824127559353647965728216941169840539071549664133195953536177813098179508396370503022772508126713351391499367537297410027004264631578141703317165012598413694239729086669280338954739170492670005231029107770404831716098049914168746725351624504829993091879557766538000469743381259738130888929983131698365804599035833090538091260879338087388898131618264153235360574712481012519162702751955949563098062115639979319502327263711500438767062627482638461132645038176000255230340301782228955479939283866376574203559338970053961599677840449813066866163089462797674860211530931013125755618570473232050361392954659391607035220952372594195900310780660837559084421387651658909849607444118483770534952755690911920604637756726133285152565476272340926292946634885276611446111812829165343133003113379041994169212542063014116022778425462796702985341265399381735749946206146429310737223613962832892790330583722504879440601390767432516385432856915762558418011066542416454569205021914772828775620962737783511264063101347293300976820866727644116669919102649164746429314998930519031221942415067978737681654012560479328291609664799757913118924436243163284573198665176490145193048406423745804994083925774002044454591663271156211367328231200690589011869586658855790329712850562602436062059910056964736959788441334172277628024259380284047840020001775857391070967182621298755452951332596796829316902912921877710282958183674060971049855618153425220125376208865415816993747873407548379957171833227822038059736681349829739832780208905700208497914261334136015640993507802669677639764620068987665275876734472631903811758606167298910475881060893930682186032697631505695908241144465940222109270847038867815169797484411319626615809766274393718877801990279257381007995530807354417624565726020166955392198708108913445164295260768555502904943218278825224144780048983592993827107917373483772901329)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1938474340153056685617284796918037033410724,2844599097820454447542894690148793534231534255089448575165,170161468306616960515737064056525119678,11419342834629717435670828586998769538481217731,347237080608222513791081041054049451356186432118120686,347237080608233404821313551779137361291556791502692591,347237080608222513791648958432518117266712595494265073,347237080429800215326153861413227780772191179594981618,347247312190119599641221776466403181608188383288549619,529850251144315927503494877303754797434921588764106996,529852443396771923857872182831003871859451072662921461,565748749103905021320876913431751531237687717972336886,347237080742026984982751567637271715347279135868379383,347237080742026984982264730373572636142742141541736696,565748749103905021320876972860128447629183381961629948,529830886069215331451583693347435560503724255610069245,565751673489940224963438844298222110742014657699176705,529830884864860751203103154982916159602503933136920834,565748749103905021985734379474870832692258677503222019,4305953665045815556,3163444983153690278010172218308291533286284554828907733253,2972677039846908166,37783165745836175876359,21990050276291109511436,49017397430244399235316811779906591386240946083228164032749837,27156814112127991046414,34241048387993196060943,37966755861782257067693170168368343830587336658324929705599248,37966976633937457556415104122572815590860861471955834032546065,35557771199708418415481195538944976443630588945518979904102674,49618895952701558662967846652295248862292179267731925468635411,35758147930955189029878255389087913886432585549035838059503892,34682941583427567247637,37783183533699854131478,37783165730425295495447,17710892081741086613784,625317445856104764523072247970171228907392834949303642569220219161,76332696027356538905641154917633216048316979406003039432270106,421293362816406950878965105587099160282862246867041885601734517022,413470488450011326329348383,295005646213127108222673184,302267466641313578116735265,297431761831604795537121570,309521317301383885305700643,261150114426746624975331620,253896560373899528607064357,302808194273945840957937591675820140497496269364438626158652875046,51426333300910729009290527262710340126737397080018117300773159,625316843033649828589469525732352267418475325122926754721991680296,76332671507427885319028363566448259341798660777957422566400297,76332671507427885319028363566448259341798660777957422566400298,309521315283707463119888683,222465965307826231103480108,2416732202847041974098887893293,2139411868069124898237791002926,2535603467923406563660082733359,19960030464274294592935707227742512,2535598632217677814875058528561,2535598628087192530390775521586,30507051718885260993443738631725363,4044182901301721871492252991568059728652192570806618123845496113127732,28558890586300848794992708804337973,38873021591052384399918983675197166430235438524861464237780842727287742774,13805056556449323669157390317872298567932700416980757729793598123155841335,691534197289090753966764284203756547629368,84416120086058738238825998171775852857,3451175971144213283734459836301965943573713447034476230464409436348730,85080409585238430661429841973366907195,696981374021653709053999154202508603056444,126291588978356365786490441421923311933,562767287548125419827020444898590755080334346819363134,374186806495674361202653729773871408089345785942171969,36963498553788339827690906027071257166024371213184548368212295,421281308524972178083667803309151668142038107741043456298589544808,49016220482647384166206662586258524689830169003987164761088396,625316843033649830050971163068572341073444436590954042208779690382,4090301396164705704361229640079,114094039440,111947932049,57998473091917868851603,4144310971880983976766055511379262640100105300422653305237,32765308862096431931799,7552485262467530094207919084178169941245753772202208190872,222464193483615634893595034,3763566225299019050816625336734,2535582907033158461037272195488,2476158156303965974915583074722,5122633426544356691011715193843122109450200447368585180274138567336356,80427868191265313289900691250754904486,85080409585238431694609639687687659943,343778085363209758790587278495145935276854222157181528090058975660282621387176,1563843120333429476150829081006320515002458801149741145924317277774249,1563854642079599149932883722496570677068292026503030763250482497642922,2535598632218290407786259177899,170161468306616958448945092270352196015,3089858247466061738663759837423591062563017621635785220586,10304424831359697510227923646308843,295005056259649692946293229,2844572159422275164340306359829956907702915956940816441844,3065338318812207516930026284989186115625117795680847585783,404819031583441386129428452063559630377519964286111878054167110143]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 396878684166790288059993752662676019673934305825011460601439056058162099286907340496682883091782928912138027381519831783972580264047128405369819219212443568470010542563682559230219807196235784259838699659571469993538772851758590448109516570066235530330468602540001735378835782393684763978768501675800178902912897299487242298580078055129263727847341823332809429189230476669655025054083405666388440473997084828137374930162669053738614618997272906603952033327448843535463306814121780890434118607614823019876103870122511492111018603546700744532412415422979786716477186964864904171833906094389030465288123859595917002860948336431490486618519134780879739063386725322274432643396773367439849945446790464888116307239415297435294321460138073700884122754334176629831563855092195175691903698731836831607967962589873466737789252204687400145872633276695051215673719257723934776129813269464251069161632376148672671360582605330557735929095142043328877705704917518336821213188961030259142594278457773815636212169099539058570003497757381621635510800350713590142186145963410938029558136375919683508878306898457290864197899821780473388505215619985924489426931843720514519816519713400546723202657564531757457575352376933172280240414900010204212897902216509140695926958242314540678015444003468377003390764087341486650999312047817277866055013916459470482669956607253731622417926522628169287023937030396240553489171597981824931120296396502363957052866133111141560934411271111889470712147051830088686020488698302758157926762054088356598213819209299710079378440018224516439404090077775962348258782179146365288075702612721249186389437631322928349917009827365449912250329960857827005590443195522623210365214608273907743598800824242542800049536018303588993100299977046806720255872148408500108525217294517002582111070584860389031738422273226990089986416420480354856595657640063708106651244746660288089749825147149590518864561871530555355992667384736041771628375167530878817170363721498075784742511752425343384502750140356715328885224978416868244396726678834542957732412287987476177494779288009657296651421701102829343156133064250306107486417359173813955514712655334168533502159245486916458475034505893484834438168437963669036736479954850507639944341318837268994999235456646075307029888578058648339773832121675083908714409366617412512368563284674007027755246840466155624338834820523033196513626180337831946759451268051203606021795344839976186607582694706651225902891961470254624442543806256207171513892757391225686527620456143021975268549034706745299444386712437585093980371572431760594378066486504141470814077759903016591894569254093586856327086120430417210879900013557420365187508218630703020174649855543717744026316670330832168774108223334106292532273962705977811088408643351623773128873624831349251760221630913433840769796671407953243720377421930757389071118941370763270791851277045052576713572377261999228648499099057065219041534752097677856604386023604890975696716765995661411831117290717827481098696511051009512905975465235199814191914172037114738936297748233893063293410817931909100163766428539589017555021831706784172043634206626288428475145305691769671945225485074814122253765713788)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [28558900509164714133658722028544523,2416681417779997295628741403156,347237080429800213332230688567748387639551313643233831,295005647204031172940554796,2535523668783436281407173780013,2535528504485832034396907987502,170161143659307871615044882826491814447,401532843282931741149158641875710878420169953412358875263380152881,421274478891164511297833253066862087193723361787166237079581680181,84416120086069619604328332739973505592,93546988228031987800620073692713098422765258170937,2416744296533159259623604249146,33945450215193973842491,421292558341810332291707527745641144940842699398675383085888102974,6056952209849742026856130198180186447684224941673186255424,35274372417458049737281,84416120086069619604310258960319701570,21370721497930778817563846774955456723732013979563390499165199723946443931996093866565,525619979149895,20771663611648759716404789316117064,289640943792156122788100222476889966514811138649008270961971225163,2965798200058593469945273775554542415891170651454584739562467040092767,261155132878085723250516576,696982702843813118084871788540826799989350,46773226782772605764416787610702635094856084120169,86599681677824140808476148969511731709579281195628,127329684596434429764313630205748133672724253386446919656568577260303993354074107501240957,69998298404667303629524639689953859463941876080190772859122470245957749550496926101495947996237587089,207357681137702011604388925237592511435775214049409358416564118170,19797493857451737310724619433337499,288967807336567064281801379,28271170824149782247158630211980962242930134682372146268975874239923151533,189425375231147869802894231218145616561,309521022099574049157309107,84415389731144911881186995716315833016,309513936550057976763146941,27585225986601373577245351622632126,2545441688532718381368140522182,2535569610030743232707168854727,421274478891164505451826703742585556972369288536971083160309916363,14246876175598441388607884276022431594769005818218611227974808573852181225,231598094066981697836935979755982148093464196885758478551997786944056724742908,212293390874764855812441231038000507831345399062619669741588112149,20771524877722284030362638076633880,19797493857443324838919027503293274,25312241455683293942642669696482604361876966765728664337441664,170083767529023831663746343161042563042972670538436262357969003678865702445972,205712377447669270318055394310860197397804490152107860565743035377,46773717464511157096874855538794604062305685791735,413059813276471260154207405831255542612892719273294356579510445055]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 798139966132452280732007745974009865824959921412587052331990586583246862872167747419178812944008467094729780997617902117060774194893584186197817557918155635495094249806304716627443353350032239254152409418724823799266041981302891840343786745098155556633580121300469171369619170771169918807081673312422126716506409625994988152902478362383434938845692318041629049447602128814585735970624066761761862547059070498516695477714925754181704546540113950603299095141105055018857511265346781359782299131051328093274379005466765438753221925641027129357177330794183643452057040037275148680550458409299877673553857344774541142362693879347692185584362822026240643068055051547035676758530736898946410842800792307709525328200307805416536917048185166307472989512033999472869311865199696257424603701168972329950504650826418840090703100003608656418420501016466622037266049059618262128638188877279108123763621392312560336397241545273110824978671676620017072800931622847414609294086654837316455741629622045433180986450142875397175782753686937775118538050963981038359050664870683593443308138142137464636139563246367728098230414851877688465426948157146800758919073100299538491389341128901365532254452652304782825301040826924392228564102718247491215881580900193254990718217794185515204582133821738269101578133596442911285573205559045991401173405480372738755324777122695437387354264151718805630504414472507817607716136146954386546680539855986451654347845996134928594721970199450780863335846763616535301645242744324097821242970664693966405252966791539408957735132575603559574152732748481107000024834365142707838462376156853012602961822982039310959640692243020619639237541466114520362444209684561346324703926815845942157516474658367675073283319591007884399002214429792600303505672810083410537701385360063573711455052071271025898708555400765561736477802891964034767997513639155923842705018319927141132168014716872532288347820557468916544460072523213365131848563058814098586066086673021248169063157329209555971666237559163477238614112950870739797885105005141385461412234127726197801989667027571612455459024084695761639023916874384158598087004465054495008963814914221956074151967603614343461382708064651092957325648682810298454916410561839698176740289156978958180808846600200027314759617319356310449406888118566054895411368048625343550723240404072927418671417826022809482569239948685897557037046109583831200815708182043005592547677853925677869854939812066104845905128287981995598210993227462052859267621462755196360223971475258594321662942182095603349615275210603622483336845161845593293437206413636498767326972202151180716635092889877027686310796010951394769028330527216727398919813873315168623666618046626615576543020341257458697812080671684413703227575849111005607933030929675539254152544102837728524213980818625595478816387208516501203545069118954859964732893525826853341844266067920492336777191715730878233748725109204610908121329851101411500403567822602858180624746250078172)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [691528879971508937412630708768822911067268,2967258604197102856766742109293372152269613649677181445306,170161143659300617172629675346991474014,25111251540644543822017472237554856263768049407269043584558468,207358685473979673473266521138619836378019020764183628937297061269,139217710176162715795330746112593609479964561401244,401528424325909672195172010148624215557769215932958519141148583384,3496097431895658550305350378969,1408145801768664474284312195518851721815871286465834886888010206124621902727276031]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1096392118927416798013083619716311933625644373270284122263790358853387520278333678403841685154768138829569640950776200802500193736809643580512756286889393628247916292139438794282112566144129326758707135521495470281932573156774630498720719074103446754826758945637312767282604154641486733638342806961223703291997690104242756540095835426011266730403925933821838202952946787905867656804967156340578368251057646106392780826754004648869454432651616753999234378551218113863135419254812972359830434879431344963502306158061511263796449841363138603140662509461873021707453734535509389622030491652240445741104970931363015856994386240949816758910145739028305174616806047577294033804954565603524502722775095919839007781090758730276222951386664543319214261086217972282700546624502516349297307516861264816340193462820098608354151990530256841073289569418013411645138298446495089304869598227800491958584828462859141883246475487475845810486739564391912766530856985946552316557599030696399935947229501720750390091131677634226998402926731693242876900260491225244455125786295852544789798567934498561792836846695444956452293994149431997797399214835408427275415997501351601947808765060189823053569957428686815442814107861849400275689060258783452924334551729983174769611238642147444438549461274355090575698061879099636465575986902955594761800617618947626807030403954802653162645170314043443246389345220676367529217329512572163213358656460978090886801089144619747811074229191566961161011860668285848790423471083541249903437180130160773853066764931512161102776483155887914248458493625090890740445262286625540029201243578043670137733816292324565138052131938111856621580004389118732214820010322036539651104218510137202213754247248938926759453855614845169220152262021039512279696825915523376837878927694196334991990565064224686460933503570995878709946550020857747612262087051164519918622214294515549744930101683122474093188651747478432319653192124062861047724678938888599647122456594879405336728382248301071785378051633969594650361692535370211276308007876557688390167381797260299082094310780710964735389967737623565580803074107702623714767169395887347919616871279601486864655627247111218898338080434200021752697568492105130498256269221359487328824634624499412172503244836113753866015933365282009259672247368955389888169871482209290367058118571644023970259991472669925312558073786278910714630653191571343930974061813118155062056349183738116859966824164891014388768134834808848686919233396472663123275861113136781103131102453535120196313619598509867730488569222840453112738681956788166671123890649991999873665877432042399710232593099244291992001459131310793151176643331887348196805231610948611250795840892609200090345807868471880784200433185103173758387878281954844988827782921899828765705289)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [347237080742026984982264730373572783734709129727633099,6277475922193176394636195920507378569133353085259122665287,6277478915348529648325372401653915972080977340608970680194,93545918118938850326905140409302317414218937821076,51424862063280015302210086644650970556306422648083110896527287,2535596205512285961984979396543,2582550353559985179693243604777897202323824688075392158482659573836115686364984621525250082406940661638009647246113695743]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 547642718650299950459018492176443577143098407612425838035479351354596288411296413906622046067915699190682621177425677975416173483465598454792904625821427917445640145851866382277224645609850300637109382421324538494811937858258439529442838078339484178777052735500424695436715855202790595046213545031450759768916347436293063324791445606979641316695314261678712231942472447683833849196731707582945052157850888472149044741511559793665484463756470126785137917727318193918073238491392293598856202769359923901937810899484406584801229202099119630080824103287559093550476747300305284731026949634548652703450596001987789748348900083373913147205640058314547071177206139573402245897101243469961952731492765441525427213069125643165818592464169533554048109768631743384301576679757916583769852962856251990246749014717343676456960809207881128098078733921593626244650376275281023360296505695998470220857119209752101875622861559650290584417278780586938827324594273655731074304177734185548166480948675509081053291855965943906667513470051496782628312229031232575407268121066490349244314917551601111586220297383251382272283294081563016767496296198893127540301438635130871926254961967957315836660758432167450673594457097154592826256962829080305824303836121105353481056396226799697866782045601600179008479139700738910236052112963125232232616550912159548346504916878651030976152294944665518919435301620421996246057782734737469851503151244545297562972856938264534278922659964676900740084494654243521147525049845151280287596891644538114415985229783197839933580835449663199615706925071431819441847204794479466426344762182864909849164585735009767341109964596037771698437178091539886799430464548495242433857982819966911294125401181162148852902721999612265571910953281769815939519016523429840910998376415763880800764466805467713352296120022418358811782155092821912725562167568436351572981505676435435527856163932852447995636083837004085566112062071531688967932680557171251348795164604204474298560730976560958280532546433904650524395600394369887212823695661876430143083054369196961228076086757261294987247274954632207727238993411092089182023864249109256093977693733529031773144601146876667333477663995069750375450325499737917511103736396232227345022890029433269177048312583613597511113267529717493543715570285959996643586174816910991080493597193148257132831568358110884441952308455951726952745033624196710059211016591241068632694198180092594949857142586947532499852736947923874142591204897232115913950434461881870149689674324430377604972231228165771928319825047543426707622726063364690995631496157535179832509900344629600323424621540786121169820687987142657080137871218292674904721027553448932204321064730141666691888940378532070982106884421960639413687765136537803918233066311844312644633800)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [42387338919653346353982536784577965722064086296850,274495480114227357156723864676680788403,3065338322832585915773617216498395540010748207665118374390,227305209928726561501768184,562780441107473774061394134802100691192967234415389183]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 32783391192723723381527351499053873273787452581354044645934488955074073284746232258889270047622214971743356360817915126544366977838873263137821543587951113795424623804331205875257210080355542496302551983603853112997066013837406848899839025694868033526382707856213893174570747585602465251316039015999204715823644951024304433715571554255864157455375251284701575970101468754145744628967026188188531220400670852901177368711192010141679855737249640875659698430556514041802525484484331262916093753241094538006687166589673419932160805203565003198855411837379702886313862735473670195346834651842591083649629730123679700666851973456367566747650751743439174596292994729869776532541027523864591185312670130438566215001357352527352968434925258972951310149182865581922007267721597549179789385684259973296824603792983478642440626414053119873481627554348060634111120242514453781626390024234013553413027635206046678945276987017904207273172662354818076468923168800265920564932349184185294645223311338426429413288942318077051339944149143243089978289899447233885761620107566189633823535274731429185824952206568633702349990137518409945102414717530345163352105673801212331011233446886579924717181804366846824562395070996377143771136743031384465925343305605576291267657913733375187230520251467112197629277125440790318024053221632297594187836973821241253646879298061322653272267770338785750285344737500002807681309243025874624329471691102006093109762197150681045548992346315317608737683618300205692006944050354497190349039746459340221411235773016813846772846176086048830587216065162461612589219342843583728059127041877752108773072933522958731284912479193464822577809544021598178606501767044019201127691489934024770498819149613442292083135131218785332896029622683051799940855179458783555090444047540379708024706128997107016109704819633356626287951033850973916558962537683932786946467066695803389426292799539666920507110363739549089777183452699656267700437304727356000302133327915956871729968156857253551118715423645497231873292068301164159186913341374489755041389241531230355999001552028178626253843138076146200423251231672165250651331551357764571757213075256985629307715015400718026660057521374789372869909398251085510435905510913092989461167316099895242111344618545796755655596079216020502619033926734501832948779864873349288215834094084420153889167897518827281118716216843935500813998079691713487126578446262786309037508712656954081250441157507205121257657697997223157204710493147620090332127525544765887227417720995062900522052373002198189376078635478216931976659357345680703353298200610918517426028902119364982583057396119333672550500940519224190865589312719463799889619051540607709374451640176853063672888170490005652619530339747931224689182797217522312895726717644)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2139382853850444941245515852384,2198811229291168968606778944117,84416120135610191504258042232677886741,42387338957766965940217862594430271440995207015390,355465947585695143753043786096380892070516094300953594487313198052,261158969836807070031834086,162180744805114668380779995450946644970,4960840834642427553584152120012659218267010959821546122004761776679915,2198845085706867772596064840687,253896265442083553451731952,2198847497065253061516075756529,133898408304611398289829099912945834444256433199631732062660977441990150122484,19797969240934818338162183346220022,994167561714353688547461173849634165523630662285254300898533412595387373227621777861572226047]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2659905281975872169070998268850071932499731622941679432528423816777180901048976158960963300008282350969325260685790498529884522837551254657095930364523655581682524399823183458453567141995790437872627737367106509693911776843848884375135162332238836350515859272898089333291583594577223734040030051507574432911374402039475095181081349708261034360791902057453976831539696428440932244173679816661847747970389830808517396047064167020544626302250793497470211827717768032592081232391252671544341152423549607059527330038266349554218636345620169495485979662234024351385401378560082609495040237286925809894959962979241456890231017477203841586655439849074160816460944568971183190679454106444103918974542031494251059640691191916949663340069711393557408634068750512373340451952235710646532228195916168279475504347626702794507420653119590021203148009486474455590457826811454550025703409939203759586900797727950967113364447040365625147422798169713133210864371360493993158464781401992094382198431827339574059565680623322036454051738600356820332875474774235926933036894871869648660237434196626525555024263536997914027529398168527099789718119102238569766705819053810001495743117864310555146398632832627586446292147101202844035251876894294455303866651208314682041480454593759426792169179442263495535309740522672685188258052842048578641632987373155895029834283040115836703916872937584161060173480814408381034099550771190222531302258633120436219558520397348911938787400803689750591031772821822257077085002368616544236662038096422161700814885636422555697132009187168993271671132522419700811999381231131832731793758249828869008055152516522159549627214629098064362791369452964065758143874949944437865794465104847469708592011062157893053473158480569160505698465735101246091980188278311389429585945368735165227000991309650960214072071297218967891417896601321678226382224141552736609238291465308400640018051789982648424343164523820574676277182348202572244326354096032470537965680431153457145466424028414891133591280505665051442242327561687587619613325380252402040124314721204015403845035593730400845411377409602827376903424418956967481603160256325959019479173775642243117057714643150106567895085398053201603822613014487267268124564279225745051760673698515970525186417824967515721425723993829072356569366474428247859957361922913468464690040664152239910657051153679385689871823226023290826241731715314318444363322120819568071247201572491631669527177784814222661572154567508470747708828282674984478333592804024590970480088154241357075402434781938602617063670873090780493622723696568044702083168504141872767344763705724196151164063964658219408473972909709658818115500267623517467530954477534316221426658563882939585311223771022332089355181498006331292582438191450555720990546736659282580665188251960916269759137442440653676115324714821697427441534537959371994479445183875174305503478788)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1363683448752929388307817105961403709631321364368014280442046073032688356840107011,27156273680172707114136,10385792183277985207191637309320374,2139382852078620761446905834768,4512029086494750183893536766023836097162240675062592236885,696959437215928667054697933114255400660317,166465043884472956749064742508355457316822748021499480498348534978142072401276,302797146329593488406840886917567301937346684926946954934057364867,22728766788543378648470,20320426440747470851671083518304044966011870883860071592619718205679791535,550794666224308196072735955717895102643597250523065778,20320453407277161303471223838487874454186232799710422109592411656335584699,44580974212432735145850534246291185533078223875521,1822429098544362923278727671234,696962762476675882247957647502127163010500,7243080746520115983210815455106358146082265505142004279390392281599019729370506144074652444716543]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 66645787052946955001209559207559855441494830780753285093693180643978406839360078864864630973126245106965953596106748116943872500745202195242804636273647980036383974132826929478298312069261911564055405740588192937765922985897649422362402906969416194168708160884823270642681585583456818398259661481239816822500976336637436144702127121735633641376170926370389237088950243443634613557592162437095669066757034649906945129695790105545955044840632397789030958451765183827418969180284124567741912579531577938246852508333131057914622897153330190276148230416309617234617105247517431443185864956403859273610997717301948144374459013890246391321250509474023895697291464261304640186644776994618065906654347608637178777400828708875400450132988903757333294043783833863862506198398117610079998880552649974446385260708534906756435597112668510753370258806900825073231496535285113079350051009760352321676516492567359745422826063079675400482045899614837222316032437997525799761465491802268414358764351990153492185561479181076440027960282329425862107138535890041519553121884921887697853140272325501617722979908088814648099979286409511137551129247666687281234664992194471545930391108686085522191561861219867585399114091017939927113956137671068652829295991470870199642776788623535037664027652157942376974063104499162305891689856972513502016134675828408767608029526746866789299763292888322487749315075713789488932338862017997865118909453792765964149904369926314266404903435224198749267575444457827499445162524174564719214327186179277634632532780097169469062996842385592317053800060242974699052062798915543759511681259423572878720320720561421923329683560541293716925445459321011279050370727571595645188485788439816867632429258927530184684611125316614952360948507878791681712380088568744172879954677749154740068674529805643391322884738181717872809090016464163841782091383703782607819257278037072270248651326667739792926391642525347112557054100498317567356654718587229164658721777943963127792057455948465438040019825609630620141523344131123686127170655179471050036775014542279664278625126954507284681215497182932492190041810934090990225707835991309536453548750654327871169060090431468344898879234791778413501823703593319018275917957673942234037945012011000830570463672522897227704141995070951554112235754298270717973319889993018114314446086099034225185312788084456217897811462954300526603209452539400807324685781273078274343777115522469282290303666862037290627227367553372401787905920358461339229564667544943799364641060127182815166009772328559537702009819803376399165806440923226084016292396000221777514873802199034630981913818033484957552655491937559108531083263647127126071549204286781843975195872007972992086404742603072188951021601495635548288863606066463540487111778241112336920635361304325862899548255904760747178700)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [696981374021653709053999172216907112541739,4512014109389785021520765215759298293979297379073866788400,2198811232538048215144958815917,148226447592084869775325148184008683182,44215598764967778772042567573552397511052612529840,1214271058674002740981753396306890189205170,1852887850040860204067251260955848972750365779783349801568991239469880007872147131,3040818394178731655926264564665928482152173247183710252744,9317947077464735144266314569984543986586434047573898751733,25111251540645275509554550307722980515233153249199160545177341,20041041218137597158871465703993092,61869959270134737416379856291943088013414128843400109768241031,25713853307242396862882786092350916491178979371867707858415609,51259125736677111601128713481371967021824537207269454205788604057356944360902549150818550383207536889860033015807]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 21015222792833028162611829097005514615914848330346894801392671936377320796047685168074951874483537399085311282298738069999626380338654649682050827573633998708168188162009365399392734931673286933438921044297761571655231242791143496349243420470545465563184924011102085773845652465992493846589453596922407079860518901649910354345296367018049300353629095314969973879874714232025841518410989497819266539626516261430815902132698854171502125334951790951134593376923503767508141159096357751899878464014311741074356873472287829336228418946825803599752540118950105741165552997375804058941981038051674465580013384729632770557558337228414443853391004287892962293591117513850233910639361221829365355323421745401521585587105180223066438945766111026920732890010375637025361739141317608179282166331226086701782302495069511835559713000246489853260163027077737296982898442272506149494680720673196493285800897698556371462685316333342897928299614683039157469697497432594058955036114693774438391660448094020267866275438102792563635409767053806085534284676763519543592833051354904213619020346006900127880401603909790403569720731443765324340503460174636168064143886340976409686142455125970112941281932318040495601949405550220733240445852422910901170188589868144534530006619356323947155055223313081773885538086470808711887925283364796227983499261353250366338658724176593087866935016806652295501567620477869786919038888658433833093707344472837643583252122367660678100738233863328218131904202092563526444336161813207592004241357958946313128644246587018873808131947958771152646599097702443879521591387638855098128234983436384005255707926712344430303715000388504074303673328400361906179268714005491012432535977521615974899040724979615728361961306037762775040387582273312001068875195983655279300015406373309588685718100861929939991018650444820157311490709372751810968851561784098676577411328673224776591967396025155398654276730408771704502408562201851429905799398866419549929395662764219122560355391969294399944282857692118750675726500814195803363918116158807305949828818886388153944365084139621633473372715048731047503240979883359757650896541992331355877688038947945414687594737658230072320056972723799072042600422016184584813364175697144834628685263597053384431792713646951856011203020187025592927771476241867076538023255348681563618694357083806715576974358636430126643967144517125285204767982269578604064521666655629499283819852635266299450651710191179979682931743084615261390222674296551578735111660129677078336094818369998279108781984617600423803127764310089263312457998163014732357578442943294745340697196620943245604309532004948113517978482724792597394986824598853814034691011998367022041551164448996667634157491090872157739599727227554504688802110418519343663157867903595558515859166774210238531099157469136)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2139382849865011472601759641632,42387829688496208899362300103926137802022457635179,1393962748367885430362649093452349230248300,170158709265010602108694607722730975600,42387338941433412328012816348188290284270332866966,6277832107680302939077486171108545196319903881342300123615,209004190031321840373242303626119613390845412318302795665930121699,422919983350322184509410424562753853393412811647682004094455837166,14025912413217544358855636191694759082786131850941846096110668966850130417,5983209829352859667094039226849432090735134172251471147512,67266104117743122167750393916237820251857684346295483686283791846836795004235673616525148695772197375]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 751754973372510223628403132783426408338782224026959584615635728094450111431493195821611920286156537367356590384726084853582727024568726018822719430984538905158784474516594532919510104979834240008716184704663001916510446168139700462685223745251309932906369336054468385828921133290834644939323240340676673784848844815800977963217631697464147625907574663258915210769302962877112570996070706452663549975993352076738912297444808570487287143868099007018958266227308843323390885476683306647403596453221512976186397069752149196729367798011654459100484517113497885946611416217423521337155397144956243767852971413394992827528839049460963285056462974607445195536548106590799279486236050085326679255723258487456752986725438617137550270071712931635393780991572762269967170475746637783200404384479026072784346919859360772522374683471045142415490291284911238607326613255688647579617273259124248895873579167445167088835379386600941662747822810621437325130484378922516432372198494529000108774396992766450598769273717748441695070733972772194870006819640500664219167919735361292357747333495264512665238636147512036666234675269603382948659385963174749662603332994741327654472010533583278996952187641853615340554460467651165581538854255260201157936052157173846002510246970317800362905104069556839292097339089700846259097117343237541500643948167751811376392465695618231323396398418313317147475344669757495942380189937635175413756024731956600277513296338053967452459547359165403882083842784666271517084708080977498760167674371024613809318540420137897901993590876887269698867293550215466620729522950289478065129741109442208439312562966085982337907613606535568351657272935121683230165143293676386127083511129126700135802637466243683037599547756727800003849934460995131316951892626161671432244805151434445191705873407735131581036268528183175179786343296033776039724730482772414741992016695808263511955910284627085403085094661360844593432787869038347029585007999594349860633127465525294462782997446941775130467154806213455046009657467031139110303489689972276988732191561776305995929242763913303473682621355301878862214298449874804224758790279503979706541955717909595060382080597382567187921396140309847808159859185708817763269629680025981324763789941896239189056279772441102652129585467306250802569386176208560238080766874526877737946274848338645695698592190534272260847580367439925228319589014242044972135244812411252732418687250619779566533857896395896210612122804534480033027434120389467484907384062557110022614265529728632022926819739349858912484617533925839405561676108228843333706954259744349319168231398101012064214027262000457955445880887919770192476705454920947920924303483197620533162030197397689584744093875706332087334605271780708615323724754196275504423466326396196117594607415558949303911853)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [28383270394294341337899719932767615232531629946548248296424755140019548680,42387428275082635348145752460997230131515349987893,2535598631334360073257547166264,162180744597126237475716571027415822909,2416724943979443842336330511025,170161468306621801532326334147916165919,1285061755993324646542841401210416639013679,2844602090976164529494118266583419832864225012388716540722,27155769131878906229558,209004190129473389620029665865881962903722140977927666638904292330,573441920101660053520831314217594003548307738405325501443670724968876291257176871354308041485223790310399]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 39992661309728438678619630032561623124402465722063145002385795707072380651180063699333216773738200742431909142754237036730622815488830339891812073631607223146748491563687903308218748257263397203302906111943033079730825867424293511560402624475705414155356095259901349530258000353609354886795022945753570288549753723764401887958205604883932075499785821117436136102174737165145896318279098021151179538960266503874571960906060326301910381316078337539746140347907042199136716056632777015437483026565310197620678079368111758124971208757690701663907322813101968736835317811941946016876296539861502050037074562483524682677284941599295488118491521556536507254767592741199081039502105613352959599294119607028927944690136919829923278489397192969788814546880093436684195116499826076819262865518619866953134858335522554385868597343584461895875672279834347025044155119223615959158348730044037735286478057585062588006570194813232031769366179193367574851501114367809476124004795723183613541928655993096439779925604077580849319347996917017449507711275632010800674456623514382118642909258618016472645788234828456980617858212513531431879307811292243734584453106863456629021452502610407201705577824706875359522861483368938269915639608545453086201213400426267989284767957423802729783180345185329196618390263235214618635724173127615475362319362238703809933320134057314762470766191556711636275598709319282286535294859918259954937872197546867120495137480870590743209605249275489525806850279334525470645968562033813890955754978623264864598751108039433724415259662692207026767420706731617299711145961039991618672811636640665968046797365258636726982843308717841943309342761260015162410909195462406631521263523584991054083818515545875601321604346863935461607581936390719953546630021237910346067248083429366582034319548737502293794018993665779765770674192312584604136798535548658815378760794545230145544692121327504632502392327578709725092630966825064926335999855535136489946467250655304728693490944606904808263593443774982756480960852386848729060550593652279107203547913828423551980100476602324685524110516047218121803641734247342378680636507144044075250621642047700352534504762931770090976215472171582416981652272867905592603366049349007537561567677622329281727498398754505528939294802085635621724116650098747988096037185822992161073216902209203879498452629586887901875925036942259710361578423643801604757467234384678556659010907755902246948176047297412744583278072887844655617525117053541736187751735990173861011121722143472615676133070968459847813555331470907832755104688286133877430876470151633506500254600175659344866611675534843820587473688309634254828818817460175207315168759549412138379563596376070287273648319645420164841451721881529556971860109823766902495398524361230099129892332319038575929959564780)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [42387338919653346353982536784430391769474409886998,1822441187802325005536764654889,374186807031001133666103925758543815697003077961971073,374188269380066782113185808821733826340660471121769863,362214185261174453783689369344360532837607894474225035,2139353838155034785222486685068,374186806495630800407065266614266569291906590234047887,374186806495636246918859124945470399323031877951092128,3065338321371173595758383706222600573861405864130819323304,374186806540384739298430216644758013698739124830401966,15903231575286415233894889966695857,380176406963620824094795856502580616942945740733478388,9902728806977991908914391257845254689028797945,664547725437572734611997928751139017041761334203282943]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 773625513920414254706063867686086202723703884096028686173685234712241000916996090477186177956787026329288924642150595665448172309216051621368814187663708139835327059689833444109916161542037437166538421300713818837483660051172266175463171988331306507293154276283094588268265901347977201452911705718779436497102092984530570496158666742013878500867323385147945895323710114502354196386292738035779179561975777137236786560163550881192289550201450545402823133272189797654506737743565790508037834457033672704267315277282405687159414358581239952985364344188411391749379349399597745796001328132670360690423255342801533869374810844325716277759122343140787308154539618400484343170351381797532023016226385445477774519172169129101920599120355941074458842162517098020445328666955636766463257415877759193944983272689667891943112919359482048689509548847973722699822033776544903545554666457053451718576374598253225775787366967205038880231756053241275712249349352733818857836778800046625219518731539717729101437036870147484378481807072888451205657406515078110706480079622112011653855321385646504387083904558100309326125177554288834084103209136501088313599619857608139207664845442791157384003217319171964629815879967264085128976224504870133093353259823820346263603023329492566189278682628101282453250851548009555124880494015764013177013735592236153669245467715409393395242628822137862190792590545264428466995263439800577346401418907943251515049102546739158849852347907281149787941074387435434123339239179670130300187313601114053284552527470285325493444101612125866134523476646135796723345005898733152001836858794358801487073509263871406735719447851415450552263875165027353202572252525044991497219943587544748416929078482611504721740010268152915630263240665916276487162483518442368894723068243964742623368428574426487202836458675084584246946996485721166000859731735054001999998694500072677783545170251078050904593785341821915952246406809798948700455467682257323771835912292896344213371075390884650461205029893515260451225654946751126469462424109710392681575054948052378913848663892698605385104330837835251424316665144946992436201909589690861425493778311638405244566331801153199181638915459703229758891315444936754685972582326994746444471443738323072570302443137046457846172788141036051021905635881081232806008511478302115377157861748052376637973245002011653961720300811243726172610865039175386364657809294883300601827539657227178781461038841504074127985366057587880210406662610841309626334778424202845185085853412814205762921196499402929949027652879001006878316059987222870893284092215765028751928045209803180227906710622569466852647254996404392609276213802178190906467366557206150467400599299905796118101599485874375463339834128146782534376179185657763718917939952283031604866204148975088322528778724265668226762036)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [45677100402298681690246252406268662516310035592782,3776428233723279514796003528290620284097774952189106779816,30936671742145632019705308963386083454065352078844880153147101,15745594767906829632299310219251909015301977827,64804111832298850683738683389902736463161263763309573180805279460206968485382577617606009028113266427,115804900401950560788833681094849673161753553312048058772652488479848215541515,362041939110755991111833487929693548575956678242618719227380692818,1110787995878109743920830162261934053554016,9635065410110130610344713068551730943549536109,8544950486745013246904519429700710573166338623162943523726870604953610271044977376048019434305407,3451284596341194784313245496251419203823664106917100035184363496765325,253434420115190212480132224230416019695264490327943768415179831219,3089870231415361382474714250417497585632491890166932371385,880101003488335014240333602321657938541849204982207193138137660588441598549380749739375654860,93547256348826185686661161265708273141832624142295,170161468306607294422491050960554522586,152342954603481341079877596,1419776134047800031113551658514036549514707149546554168576479062545135626697662695486219169395524632438752064174980775311535176349665,5340595071490457577823903272998778870934826283895946175650376814225545197171645866692770569320447]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 322505258877918982042950981055924348028543224127424095188400247096108553649583700181425309415012901759617178072965628671487030881512278552218518340861195738593436580675054769765401620993115852054211324404205784319989165992547917689838282997496681189984673766362996739375993659638269137922193884084194212649731840198270185598965332954248221515752937907847699649959709318436273519074412686031130820904661909922093141042184920772652650943558031439273689288523611919378019457370808601964216354102180254212181214393136392457155201990909111093140019073321542734724786368295775720118940299267729802972138740583940265024474140943584192308467995314087454012055639968716126572721995117941990493448524518562835376484235887227268862198400903291829570255643446233246633773685555370662524920054437225456678546939062876364544650503051758896192928034637530751476475574986800146154621765430440153931630285202525063675310085760784571541739010738237218711140047891262127555798677455231521908187607403119978024338935519176434123992008272691232465811796613747235651526418018118697934942372397501265504212271775751674623489683078064675605248276880599196098914422823922023579018311442666874095129749988770492195628504485841556617875130626966718319302046902362431287583925843669204095691758057431900217356985766325989398772083852650477841581721316245533736474618139144796825545516228326499219186589399102429134404359767874296505795137772373877004538308323113489027051258462570288250332915690231564179183572426091864609125605771515496796673355175068419462191816936792804520575207746876028673649570310172024274418112851809764545110905363253071209149215941810846699917146905304281228376609972119944408018190744632063658626909397274242051956755579482020122097184494729796075554238613453192401160438491933064392931391275554596228257426251941287400871224767665667558757718244478720045374350000994262457007064869149724049403433742958411051740973237029213605433435936357675826868502975890816208827604319186948587281161836375364542393789656341388334914970891766330108171993505246145555584294262552294853062830746314158070935738356030737284965373652845554329147931563540967499557318140640189878545577676813180459797161005689261515949756649375679839324290490154266158527175794587207492988246797014769221204707179033303937714308208644733443499460490154005165685555074830036099822411193387348322857830661607601927483282682121319646352879320517380182083735445614103436443463264098930255070206008443330582222104251940173078189985772511455959417232495643958064954916015827223806765655245072231653855654976672266817501256944118367840923762456610842541117683702864667034131655263105325788403749032906686628112823993028426920336765046335924238601046193918235252338121237367275572819867736244136917535070975739220)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [5174235707965496381101383884818152062143625590,5174235707965496381101383884764108866615179639,5174235712618037834499250804984144202515544440,5397411958614230807134102487005888107551848825,5174295616271509875410437024405026326664378746,5174235710624195840821876995628433612095027579,5174235707965496381101384327576038628191828350,5174246615610673260271698298461556152041929087,45677100554763791506235823521446142612015509862861,43391839310880736943486683047937399374695940097471868649535951,5983413378533681585015829453716949022185593466452275558881,52913839221189301222907548717558723186723622449519633247649366789993979037678817799524003039833150834220791429631]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 274465310300728715393974183976005859486345444275336401486809749571865081216717289975643982594208402500976383837047227859811274842473424626976920442075616883531221211983659660795752695736755100990587030529950605836234790141990720689311992996207336270146623424765653709710736150802110268283359822425715867646548271862673549111568878698332352434892937484989869101653919306257784555369955216879710208867642662017407467595484525106459766148081564990771445064991887673431803621678418766849119727736607487731937429425564743414602236554269119334966168602528351575732287193954738533824228213790105017617339188761897443922849301075879252876533652487361051104484013868756345027828883820157183005030568929032821028579180347721737152071794448713036047022298161075585936196918341507345636476793424495372955518365607790279485712593229896420032761054764445461096203618348687453916303762504238282458235715546188715500610791079581169385722180239054244251445321594409134002953161936651044413608380478351739852663141749110347643294254461516633842859522978240090082581703818392353838651471882030748576907588558445023991986320301676567672016696302490786494145671445489578719842730681826026766686146327329626334661558174719474303769327927388523598800474267926633632105821299800222674276613816206734524176795499319286457691013219665062215510285442874301704138006510612103759230764538787862272594973886697347747610795514130379034174078130832640776381006825907323799523741280147537905696919860116076335231929954843124007892585807047792340763734885755431223032377664086579982946617606602221954267351813041928542151276306897919509316433728938844207951331116245321942287121091947607816722199240256943092851131070408829033989580761331385251535678594402714509097226620402391908909020391062273441502240760381376299068387409238614343886249571223645435272859297982729509783730904085489869627957404016185133439152536211765630739602200588378447641127790431405385132890562691163366458169264566476282655321048704870115821818745534306844352883819259109536959506402344259661807888552909947133033311747565375322708175780189019528435863941060360500450724994296136191464449531467321369963742387058956469963282784453908069834616711240883552321600701817637162638569574503375851192167596479169261876722147555808193398949164917752612394186340152189734869982823236830490226770121398224672224559543275923552749174907197601153255180583412523037238132321324381477850838143072973925889656347192239389859683849785445967860348715943740928082053538129440858776566297007951070260643543969944216012254435255479296848858010627578905709572285436182183904719955119457841178367786562313739467991620466323552275227728839880823922248287155898126750815793158662653533088062863286300781698316397857988069240574444851434217415918425234563968179657724279270308980936817027196770616)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [631620569820006882458665024984623104588483]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 196 s53 31232 (Replay.Compact.unpack 196 31232 689010873499529808936634361666423702403289345871233637026501641233531105541780903393759876596322417514039740595167020146125597335373554849911613660028676500526856115438132729253888091061156519155902305603885184638953534777777327369213704133592940430286318566089838270022847528156211552544176333901006606944557950190766056965798591265008302384291368171923151077791166899509427195858528979175660274848384514140164138031102199584390504075861906251293411620047064621156001003546780313312912485726352168709826697105586411123353494353373522315998547045869456162987798311977983667617351785789530564383963298934168740086791750500032981756436111038441369926560204723728298054264501245138400318821493378152851371094254831518557269646727391727636431359025072724906172766740324362650022913492889421454025039539621529803802040768780169940993161176462302519812024392734942553438312582951000300908309225817256441584260709579817593480627318149284319054954407474228544653933758705755856839140511179713860540431794952858326122382352789973069631047552205830984776753325906677689459207583815842700578709328142388445644)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83076749775242868446357130774315040 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31427
  rw [show get s54 31427 = 83076749775242868446357130774315040 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit2 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 2 = true := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (83076749775242868446357130774315040 : Nat).testBit i → i=5 ∨ i=18 ∨ i=20 ∨ i=30 ∨ i=40 ∨ i=46 ∨ i=54 ∨ i=57 ∨ i=85 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83076749775242868446357130774315040 : Nat) < 2^k := lt_of_lt_of_le (show (83076749775242868446357130774315040 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83076749775242868446357130774315040 : Nat).testBit i.val → i.val=5 ∨ i.val=18 ∨ i.val=20 ∨ i.val=30 ∨ i.val=40 ∨ i.val=46 ∨ i.val=54 ∨ i.val=57 ∨ i.val=85 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
