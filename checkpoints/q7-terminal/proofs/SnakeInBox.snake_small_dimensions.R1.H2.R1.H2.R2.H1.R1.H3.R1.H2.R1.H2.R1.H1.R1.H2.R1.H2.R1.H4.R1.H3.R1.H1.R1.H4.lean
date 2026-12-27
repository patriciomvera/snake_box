import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,28589718409218,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,50583172648973,59379265671182,59379802542095,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,46981746713,49129230362,62014132251,49129426972,62014328861,62014591006,278079800105610851337310239,406864673280032,371679226531873,512417789546530,406866820894755,389272486318116,512419937161253,406864672362534,512422084644903,107764757401640,244104736247849,138551082979370,244108494344235,389274098044972,420060960624685,389274097127470,525614076891183,420060423622704,525613539889201,420060422705202,525617834987571,525613538971700,406868431835189,420063108370486,406868430917687,543208410681400,420062571368505,402469310664762,420062570451003,21208928316,24430153789,55572860990,58794086463,63089053760,58794152001,63089119298,63089512515,282920816622902522117689412,459650896138309,486040249208902,521224621297735,459650894303304,486039175204937,521223547293770,521227842523211,486039173369932,521223545458765,459651433074766,490438295785551,525622667874384,459651431239761,490437758652498,525622130741331,455251237245012,525626425970773,490437756817494,525622128906327,208931637792856,490441517404249,486042933760090,552014168559707,486042931925084,490440978436189,525629111111774,543221297156191,512434433658976,525628574109793,508035313406050,525628573192291,525630184984676,521231599505509,525629647851622,525629646016615,33021464680,31947067497,31946543210,31945494635,33020809324,33020285037,33019236462,26577834095,26576785520,22281818225,3664450022650534889795930886258,66311590003,67385331828,65774129269,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,56645750912,302267762492004626020765825,556419732115586,547622564827267,547622564302980,556418657325189,538822176313478,538817880297607,279308438048904,266113760596105,279307900129418,560817778692235,547623101763724,547623101239437,547623100190862,560817241297039,560817240772752,560817239724177,543220759761042,543216463745171,279309511921812,274910926442645,279308972953750,560818852565143,556420268658840,556420268134553,556420267085978,560818315169947,560818314645660,560818313597085,552017925607582,30506011840789780536712618436202655,398065358508197,468440545136811,30506893365331175986269552153202863,468433028944053,30506011840789485172599460515844278,3763492480381300689685440237751,27585315141255268490995351576252600,36011917996005155180732,28883389355891336869634975299932349,345287726633155,30830778016307463190435649757548745,111413072074,102286266571,36750057930947762262223,113023029456,102285611217,86176993491,468434102685913,111950074074,102285480155,111412809948,28883389355891336815585175990833373,32470161148251430588639,308312981921943310526550240,236971304111765484544889059,3723878398533872666546276143332,3723878398533872686337485443301,101210689766,33207976841616005435625,30506011840789485334737851785154794,83163850166398374274693694128317235811814346280381393734602995,2828570663971066100,43392550526511827632377476233428957780815012511630201286168838,112486027527,101211738376,3733781915305948501027127824649,28558900489821163078034899139006743,3486193907448872443835126157593,3477198968457203994,20284875877634163164006128634532128,3763492480381300689685441286433,110875087138,94768959779,85080165988320244103218655056420966695,30506893365331175986258556233093421,27747505070471363116819264557584687,3763492480381300689674971222320,2816385695874967195155961347039663060057399672686077533884645681580906556735394113,409051883999554,30831174205481346995383677681537349,42789654520781091476551829036799283967086734138452337426305476,30506972598331164416485742591906251,3909597323735077324,30506893262560675186628512347591118,3050483746679072898637832458703,3909592900726428113,111412285906,5709671412661668118386673425865560719585219028,696982703574168056091517481936670884893144,159525534553754731898718516881628860891,11151728447728343269381986394721140575955849692,1911606726309908463647973577182,9318231460474374750167638644738850625164549737795651244518,17850382505274932280669129574617580,824322315568758063719523763540656036985027611419464711095163438722296491929015672239520340236467039932927]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9995573576671168358340178200621314438795662723288028468005336254166966166421780865237904853950519215386594998582078819153419045839230530272491077849117730887141700036698836951404287530162650746890441571238811163802865226489490566271558427291808963753546897009983196953433012461091398284578640034614730162202083928972599839946913034504595035311158039188366663975872990269847706122386148502115570132372602686648216320283563907031319432565569941768317333719414224030836264821812025090479096764108186512368885965947337575929074481548374277661208228676673653004863123647086816588821512128075499388465022059982400170423873843799018663437653069980992169496333379883756581823633961016159504320734986705433045846814409237128233772544168183091404651693374276084384508255456463399356831962197633952635382304335759381500984231445551531322564293681754472774245475250017602803911161883628269135644349781064683374264056407292594023192298476617673984846753667997132667924213347516929972980426361674808747498255353973005341600008038423157930151091887884671545344597834906452516891460733809153270644164428605560773082914277897809309540103210166178396029249469132900098522975888852714200811448620385044397789433681446881390500198592212363762013516072700311106696715152364241967292857756808695567252972765127106983543370603260511804751723625917248327170456449253395018795721994413475886884378123708688981846728551416028793851836445369787687410393535502158322900425461496849677978744916258092608412599065323728340615286247388365523154775272756696295026618213159696824886892617997690990751879457179460576648167867911706951446997623084208737500789404351158255538418587357997129171942094302369322819006445556743764232490558369474343652203541163727360825785033735110151157324363835935587269552872080173509318472919652685114890756218936685466475995518316079743546612338533166590718339888119661357922024223939944620283550951987919553715975051319045437268171996394425411098328569226594272034665263652160171388771747211467134882814552469574428416264602108437054372114702430928605793497391767875125185682272590013621538131743171058917981526507610706140276424195103933448225170272234697638694120767878366948744097187191640073181554488763322757036237672517297227361271889704722519010975525974280997007010417555543233200838016332742668139525056724878533335301624409507150793810955049716986855995541161205428038592152731643198205887940809469857294433974327321309528056607941364990200796288936161223848394839729754931355071178916442532437784508591950046201864611215091543177442975937034469235768849859075052697730872487067412623641290324167584227082160105930653361954984749479931032770040146060757457548220736198935673690851240804719167452408875118277824776230571518828547634259120971212589746562880778729987592662124118553817155581255506944354493135968122100345459938376514450366642451042234122218598659231337948496249145407449364303482174352888580170810316414526562767855104145812261384997222288558479166046080323703930703579249825067851148473005933694826598397974372231747659802662196535176471886008171282533025499175706729461494827401557590920480644781555118631179492051121289646329947462548190064104849517938894797028042548377304458662838066981555583242992828794884781570054899736901543341675684430374105042746797994227530042887787086936300030503905979534359104130576569786550842007961200886811283779022248898735084455074911792068352736586820567333290358960915695691399218933835936800472495797250653289758157965597837738879948870772189680916391628510772041055500093274938739110426378165028920885213717437968541879816642082860722535339962684390172629405698)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [350531845228164002275409334753494434443321056730201709350373200531,4110115687248704104596461589145,2228558062140731386156382589595,309521907741522755330183856,3763492480381354750475570647731,10385811967347694962967165753135911,257530126738967899341624174,42789630000853534997465180081626473708837875964297608563135406,2468265072335000496,3855294611787322289,28558900489820572764194748492452787,301055737060873274921718709,114097165242,2828570663970149307,4558058480440054718,379621450422038109478523843,3369037809532736452,20528274700028617698812784801092552,416362875137610355536993259919380346790407210398312421027228718049,2179001770663443881926211048419,2179001770368223919152820294629,11285538362107844624713506901739455899283887085,168165191542274701385416686320237679607,13357456947294687257109463722702898074404979775340158732289294541639025904532459394047]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9119787665756638613887461526171273412366118051705313472990714855793307109612210150264932945563691960480542185080842353845946166156404551816822969488523778452579279272835418412496899602610661675157070790292974317916421571068620549792508539004186699797138812711838400607306796367352992443863856525613112756781064069227937725712698093542719026806709623376172945606597298208014811164897573640559571109468121012679204317395823093392626014944664103080159575758939987071170002268669698500232975381161694960690513299788914861707484903130163978563228059462103256261126868533650859142672735116577315676259150155289030653763648872637722178217005253193891879043212195745129880996832792281237594535387561760650048639498710573233768043179850861556576384614682638925229659951637381124809176800067911525945443647927658825323141927518897354980414202648332118941286617141062458167483595838338889685323000662433727978774717928258579359560805585675063059756740050676944940354160159360837535758075703726507680075001999459517140155268088197722597138005450729014681719930908185972041145809629870441710127024032296794694509213848856656741047914381445595641075192388415785724592308344329409278899296624722589464064702249943514274910581090935465839871784631224136199414049839307210405964911217275046708474472393391937167228358864121185585568452997466382700916246786311522201720120701203938841873209065977499769413875351804588169265922044295422281019955953276483603330422624252911674409279961654991596022196926380115809182086941335089220019110847764577355957440498125105503225783022313074617199991221825438029181898236733737523624512784452458706272389023280032275067742760396467515646915323996970856896977785783071592261451018309788816664432090551611206221424599507798861447642295111214742314176595566001631949610498244204347149967014735989165684550006948454187296769553081260711229935763385010623947044819139338167196013134871915489479284667569113290913668218085193590463904031542939629525885244149423123566173709184581799705538370417096916953319013022130313873464524697283960891411915558388186012524487523091913136258547498588202300726027699517653337232438460305070228575072401960382726082751971342222801883965256780095915314939342679468593982987310880355430973999743919362598766957898624167343953262899662074592132478895936837893557206173669372066225721843596917244207472556770215697630939970106019377546958458235817149043935271172664006919944747385957045924800236346409363395737069031102857271490098298781836542225443254122300483393394623401514242554582262150201279976345064639929706853614103112075490880223142513430165368568221313786396501853669374678816776119278295994527621992357973144341541240037123628674093237933598119054304868283098917218082304015659779142772369776938412038962715380210821088357906919902984832093011262158137903285245)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5223331529321640907887149075553690285210041593334063338544,3603145811899356209,25962752096817538851023880478266418,305893801522573226439742523,33207976830610420044862,30992789678531565876372492133438527,39195907139,319167042423459685991584836,24795162540335207420997,29517817253581004346438,29517817271173190390855,29517817271175069602888,324003336069786156507731017,30108185121534821667914,3134852824983639116,3711348761659151438,3711348765417247824,26861305980577678693457,31584104822205959607378,31584104822205691008083,27451601799733551109204,32173968282603196322901,32174472690159777059926,32174472690159508329559,33650104160455031428184,33650104151658132018265,4143711926126646363,3351060798986622045,4215751927441757279,4215778316257694817,129756600833122,116561923380323,411265941476452,411266478347365,411265403556966,27452034198080779261031,33650680691584670012520,33650536567599693698153,33650680691583862576234,3855534333513405548,4143764709665117294,4143782303461774448,4215848693592888434,191337842971763,186939257492596,472847183615093,481643276637302,468448598135927,481643813508216,472846644647033,481642737669242,32174977212080062010491,516832481088636,4215875087778288766,20771713134087215073809799312282753,2047375332365407694500056957029581749097603,3109936306392582184694204404869,4486062474086585478,30992789678531565876379095108883591,2476177509891185314930331718798,25962752060549764298616001279267983,101211411600,111411238033,102284432530,5709469946223156043013043959928746906203985046,1053715655224404656260171102906525287379524951521137819,3289475547184520608484455745302485130904182101382298322209667354629318,37635699906033354151112,92082574538,32027385062549857801420,11419370059213399971428561235814539223342290131,20771713129250330392972684065051863,3050424501049752422387882792152,301058098604371898172445913,301058541002038669656855771,70711380146035761075478078728107192527401021224549144310093051,3763492480381300654490598872316,2069121502376488532259658396730630276781309,30506893365320402961618717065876737,3169357424292756897252252849410,8631972789051608322764595488724853165201670619470664570117,2525699947904613748608421696775,11374692338253528000999674354067571808320525584,85080896432399607344496919866110645524,30506893365320402961618717065876779,745383749050159555478813810957275983949677660618396991,128623251168472122859643859377371497537420535829836,19554352559233979247999911381570894,36011990053599193240913,547623098324306,27499846955716386353493881619314528603809385786185986169904266951894898161,3289510107400661713448692368787612246674989520629273960657802275591678,3981650504696468991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15502917761936086544932161783567785485109758022470180685243686032667315365041267234948127338376316452754618939918475857715137225084721166912154225102947205986420996369521174399170089151413020767967121048666299502682234124322256657981295306825577728329947442277293754768182104967324497387702617803921098167178303174807144830380616019231819123728177926329157530038837697894050094628043805794932417296186215186032396753194092839407185753905435011100179567898189960986005082576672792514608554264161463435177905334716978715875415074154387518547040567931050245866626883517601207453453369267267530701690878124944495878756989259514809093540069126369483162814114035791916034821072147822522244959907704640962120383272008947685146525466067480353753800675151642143294510138050085798250003753613195452481651229933890504449687958633914345107356900678507191097783293196828675400569247469838635779549842404122416907227892945241332829239460725092767884201156804159186804377631055447059699299684725859746491510764444348761698355873854678869593180050329783535127082720630517323882523921664136742329440866855087843538555570938430659104147098595332805931900967916894522286638631437241248735499834657764951736963215373071517743186485600617328993909622660197741808109573675874869838647032511694428829228121227902246475522361837662651865559952481251947595428381993454845210798804987028551273794674928409335881928332999139294444959528266408696020727200989475839053855607154861017273543327335989334691789657263203312698398054017631298513357670446889790634675178116393530828290327256638274044818083918952487552950331000821919227970139414267921562061090043357144050882084654469723082186897812492225895252138437112339295758243386892175629922443763475824903996235343308171676572575540414816812025716040665113180746537068217301167001992015170801870957722467234093937858589762805703203520807148705825351748265532209648742422209163487208958405418476215329231432569558452648209481603139140998583913737249993972122177080937886696016956892075290045446479488904657249380923411525411301501845099273055345249078166069587703136883457767475884334501681247452484725342741514341781489826054548377367883812342297677606266051499005447973524675884688491948066682586075611781688344046154013855278155104750866350062851811929299070667158652429931879891837444680897753929987814550898733668732962358973686295925181880989379400451568433074175916361750867950251599941834222801801740564862633315259360167568026283808635940972338199611155860420024211121983115170835899163865775294798698923281610858919706259287304359120282005680478402857802858365102104868793292744513131888637518427387790618341889577978223827865428987017466900118234175220303830637310039081461912262054901150210698244532443088642501179318555672814488401554702647209756662539224882502543143559753332360807358220648335592672337563048686511685817844550217188508789310725781930995234178643595452867569817334518763250880457335845008211781232400975323317819527084445978173208515872779465423190556398581366999805350228029989657225026691162266022660255271605110853849772295022712222002991303082191109956)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [275160580959274943604685319674409391617,295005647258146966304593450,2476113429001218344078231377456,251482546378110312668206641,1916587273921850910391467805476986654004791,272039746142385536235869766,113023686215,3496097431305398786334775842376,1786151797918892209652968959753678330347677420553038757711442407378821949428831818,468448596137547,2416716486811801317281138251342,2416686261453242209024809801364,36749967902938632197794,2386998669362771676685198956196,2846466286233032358,3289510102780224353814264002859201244167641059166134064706252097066810,44195038634758821311869541740686687056362052023378207902046028,1050898964644139659874939377718158842173262,580902482345838609262438974906587894592927962406184478929463318365,36750256177291491481440,46773717312046046712997605638513705534516770936678,27499846909638843808996627007308898004343641755823844758202432142744917936,309522645467146318597035956,112912420853872128606908587533472096403415660238778,102821304251,3793203032468739777818262509500,696982703330798930958641585321491863443390,208706645572185471189752418629435692997,22717170354137377332263135847421894,9318680468489364821984563647182534089635374158963810146254,562770576952741699465128384028367423519485891932100569,102823270363,696982703574227489305465317472948042209245,2109658994280714175353414522850,1388496958548881500465190639003944322734054,20771653702083816029053481523877863,12683930585593930443769481927244720472382553082186022015458097732204402636428206560237798042834929,37769793814263585336534671354360441219210483110567446394132350355381000191]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 570296776553035400574990525320468337835029572554095994230409472797214400938038724205939520164522441922118360962263579883549184549466932732541854739157055230648217537858766755543142254440300820705548707202049441015043477292689834083828425637169005225081946954016478333651771937114948916187648116639067378629453232932729342408783841518146108913933601899112879477041457618590387450252091839935373916127606108443116354470127664832816993771929012028127088537881336356868414187874648047019223830602774332442385974030433657113180037002102947713547661604910548464822091529859227432327313843389631988748257416422524186847751254789138484404443529369085004858065621454096945488956158540627689427843247183244473550093787490651697106730832147358759028015718424519427453846631348311766998004578089001042302081579041354804747172331524567634770004310893230314269186140944562824989851311244871486341353945958574813053132683850178952183300283175889936661636586796962290941583426483385065850485860847039511345129390897812392204863554458878558906261724176953411807663268880674521118942153749712801392214907148050065287567593197972377237325922528256229663059966129002537352166178042963764436286512890016254745394378294064842579338506451805124956243621755667498849939826986912024857118399577632629822415883398227974978888846475249297903844219728240151611687451763521679509682262848790314754655612021416147495165911993326343296711129756284215011099792689541195844124814468454274041281607057467043892262865963227600531985917246282860188708874992802593702607593766549889379385422278562354607109790910549249477148634226692862690357825339395650919512748761285707775745272240306229706202570654163069603863337360561803349268145146702223794278016970967327606890179553249589392547824552964874497460929012108459859796920263907715407549864431609770588287761063578349141583501070950189676612813177308232484283510056934950404405437921816003197615048301663490728276596242208950903561750795995646640503350151449586024038265146502618563227274193204891008439389798089041453295569606640939996800329199480280548092438226351414507792582976459233010762402155476221164047378957238952580459373476157494747036720036923480810749815515649678358458950066156707204206484924353971985100211106110027827774495445702867386202405727566677800383905028218564631264043512240040431843875397818363323127074093739461127166325994436214474736570891692136659633761991527571554881382486285395243917653859577297956930807766579695429048899936859516509698231112712674091546332050900117317565800207706408791020684509647651513230146341249239214981181591745484173337751788073383352069943057546298773794712461111586173996654061228747640773183821717039587642281034968760164467864543513658737999494738275178518528140091529005502219340789225230930352661043680612488065673856067088627504271241740306972216227484257349375712779267101686)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [401545901518262477168129892061242413793826814617407275906646841641,2109658994280588074563848149290,2109639647925627311953611725099,3050424501049698372590720620844,3723878398533872666537954482477,687871127806771096188865425077134865741865681511514805376299866433,20284846161028591721209543445682502,46383105848608517814467407987573618910383744700854574442091479683860044140,2259616495039457495967058600247224975497584,257530126901150262483523962,3405101791461775739,102314927883056505791840081372924224602166291339648,309522645683396082896181633,226183592814298016552310657167669020382137057371583499283619775705130390002087,3109856503267827194049862637994,297427631472515647007332780,208890938216079594482744335235896580536779581026914713642875658406406004055055491314326015]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4572760000061014315060517909199575126437665200150870527758542984139089379227425811333412893485634623055573934603008776309828639247745292128528235924518021217787095386103839410416844033319101147698510000564151783156168061630543040325653534708976971570315930133387576108501717408921965602985815680391626485051944211640051682010667601752402335674371819081147723252545826109841134856840435428948049933341154876017172359068961836326878837229773094021092092859961944638480940391048797276223879731894738688021874366570002183728338250016032553845149384618120902450790136095978705238239362234928019836255523951711190585471962892606510303943935926313157031429073657051298951079333004134852892263770250427663408709742261754645673678304276216502493472944006021205757578689239785403035100811618021799058381902536728193735572292367321325466220483957051586079579581916640826082196098859941331369726167504402651366324300285033258546670199255904170578278012723066883800938569758866422341025996969856755244753989804167997268731448363201084943984488501688905364817408069527950262127807204448674314600245162687700669484058863137794667222650374800592148735001296110181070011008757820947697546205008235916255538948821702012305785488697235466083011451772920117310104558546277381887228298287107491641780015159976751216686893939210257630981276021998391654920949632840504038253545773783557556583471120446260187766959278824632789073010193954050574171048047183846411141706471455873390924236700360474322894437918602290594473326090114565199613884243328989682547920255859349794508957919431477883710709256228807180078248956446808517465021814443570778708572848809294605011950981420383447716733102752273256760957800386415898145823142129109408340130822415206588714026177210476258258861230222722917953920204839570750957301386698074469394231959468565855944375224855982531157262233991628598169874531456901581688069049782236642204821369014752459396465226648465447451520219925895205861225727327381296030273575277181889568622054554971370896280403298152274527496792924244098777423420461469602735286070575818829214398180970191052924281529330523682340901169247149506473815734449678277275979423061580732940167561319736750828871701876243872131430115807843555458579065410723201989825942094100187167943208051821032238042611988742779345861393826019738819584811974458203410324274834858191760636475107048081414269278235290549474021281356170857085978709439662329319362855356837197121198962227799598899762734394175831706865047639640364575574367190026706992805850845918006016353939658145502142490835490487599137651664136678644732750250923258681288906755913029665798832353114240489993112624280863118281885376246494119366549973430151506351346160628905440717953145704828211482461623161652270404)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655847016,4630230433353636457,42789531888202882317411517248890578039263402813789249586240420,297428516934245611226209189,14875137351237256284597123284901662981415550458263225740905524926531328138872978054075,295010370129103360006691773,3733781915305984529824146791358,24297018684414857143655502521945812564836739535405638891109781019648498648,20771713134087215127826616226356185,166173703189637101787670385428721015773,309521907705489559727774686,539838639369445405682887953493827099619815268403118784921261624056188558803216068933087328983746917866495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 53843953081650124181795867902413323962082909706052101556145173411505972900506963959946366956408061029910528779796515301580145597642839744994997799827039923351280024345214098090573181846586385617007776563653434490659007177921339517947118771279284088803822196690391391721944011481293352120022207017176676408460639235398989399150851344930233334940412858985390269301160459960884425199503385311605746709984098640298220548409397014341324116888972198759697553941418401151635828205126350848262355159587568934099945248978152480555106372575031883154253361891964094833896074331048716613795156251829894482988424145573928253402373530972470951949809331881540990584784812185843495311028113510098488679209689117895789907251675897080019304129229239751798535012790143027127125925495634971768948010581410063481989925651650738994916755417091138439568665622088106980467811885349090249327777097329185405285036311212461424071716091289091551745873944041664936476820211745195742765685840103734403540119741135763986734026865156028162262368426167215847841009006602434554379213870814006352933969164692401154793965319973779226965868353608318325226084636104835921021921184089597039212342567769516063265711406185766682454512723224999343420380756591181473095223625720568792429733929760411395306251911821369940698488783249651695936230223033009592856240321334762803517493644350368544342903100269618099384729503635880681025702550554548093048101054415524129259275857605983801358659043677165095516679849536445782709315517153736509198500844981794901729277057066814208606157526892250404895147780003349623981696009279681442407586581464683220254012734032503284107406811014852182952366656282496417483513219896590483307434874827896797850904157562046381609006299832997923768226809779561234275343616065409312657110079044980715463175792985925442442296490813443375177615427762185248842516717816201275792401457612482333393653326645010151108270202088843053524538563829040356934232356334586152814199686084304715267242888796758666015931779095152193265947472703476842158228608702638289817741683682212642670788967467478073618327615796001307817659375251929706322124377104526417762544177403785908702170430409800578244246205927800680930987314386196955495245177223228467383007992028527817967583152883275936727110948891322950337727784247239161304839514328469150522335294583178550260463436396460763940306689690659479543400854483044346264722556426703920948971507763664226131944206461720445830613336717981319448256863054378825420417481688522007262711282996126867039460351638305997621726043611945143708777055869944355073682104643937001965481386916652471791414114386851272223880012824270067747808246094269126485890957074150884654138208330045978537834756656648856871833923481353567535009065518591828957676)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [110339333226,101210496107,110874172525,20690533973234595540424794495196270,4110115682525797128192438312047,26616099857887435928833846521921392334950834054782770270509508756771347674,2386957563523451315283724344539,2535609509748563508814213520604,696979375635865440794415236090391373356253,102284238046,218039090035813875129055922540798884276537550306123255293722516642749703691550,2505892906537799543916030500128,2337513710559841927693408279843,1815812664945954136303359702414215312772505772462314833250187979868978200724282674,114634300723,49820572500606946141015398403361924548514487422669877196102975,1786176225573387265057627851965289207562281102631090416647446168460527104155884913,309522350427347328759078258,20771663611649202150032199376641395,14814636479446757553025954667381296952356494329940057789285825073675648421413068905897,121361502039630554843624263022551511131608089866724857500479413209862517395770602177338879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13958167527791561815087973614513496710926991102227884996785991689668957221565976043702948745969214463826226810649973925202847836049465312284252105076539764005509164048180927874350736573924938939352681877993585818000913538530521209182010073210600200383685787535077139761076320127846270094100779397491874076459065195660970356622015161162307002823195396851438355011448028452892854111830517976093854973187046348459082226785947997910691860992332475804293281792807718089081340832978890839339292863968687976266163023688467600436439410049569889689671135837239430062012285189275346981650860665702539823874605101243514962582418277661087893188549328106947245497181631655766260790764651049252913065781058288006245954382768685414950326326673791359261616118919335501465165484503924488522710251899746797456048304938008010006637201576691170605675627449475430697936500864032657469356683954962004602585844871840426089593089628651894093147003320639317378136222663425151955544451844107533158746419249596672725172658620515608754110107143807527422974796605580578335849951672876678854655204015388875801050468515444682988052542722255112060375925783477649238654962591200424306747757407065542566710542808237933909588879376813430344314128965819851140851288801892786985356009906271850711357368808133645746302615891641099195292150900211957303358625746814322939457416705680939067297657997225941919893894848709983414806027502248418643478162239591293860574137074505680636024806008084977795190426431104206557134726229329280997904317623981319337420388675119432541051251060208032594004144772846598912272510523892087295870635527734655068038257237506686920033602073942472862913026087424178696630785546719011047744984652362586363185950313084826904352479467178951990147371045184171412955042175050123010328851701494550210307422543584160789209365017121586646904513809056576280140530823366874240660591153118518854727771711389225618217667137194202295803602227211812065999073917858976539430505966993494678338326796711797476745441696640398727656936751285814705731356860766778295265847936571188838962435894896847399826511990424016455103069482283291202844491172109378397162559124867747815870760648176340110286529658713182579259231839036629079232829159647214594105223239252213824947122768135187429600634800772414231493097681560220737675611201321693560425856944783351217267600438422221045673069625356635841644612826374466269503323956908791476544367058254909628432630962287425520201417957954125798368632233759352489153113225452099520649806592302878811018201612603052371514729075879330854879412704776048699371252737690686586958742585558467038070073559808478555935187837311266812107132883783054144418292197825309161364949856509472216568449688470041367878436686016044379404778701787637719567783374698695721002636120700794509791307646383670426711414150909)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [115168026163,101209382452,114632466015,309517775202462680950513249,26616099857887435928833847252672211000402293156625186628651018584737619725,26616099857887435928833843963535301669120686011522098595744180067686063914,2535609512109710710468713062188,37783526058004213342073,114095857531,696978715159865378626698897816232640388991,5709622378101785280895357130144215875986235269,1043082288140695992736835035668997445886146941251437566216752413149406402570109801823646162943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7964082006712926294307345560033690009795172920448369113789268843007880025349564609085001252202877562048564974177314397051335951573215320006954750616153435752552424605742304183834416662396664087594698954283187427108496649969414470437421956927196676725829096227310955767209411918290589897481073995369028404678377978350203849856167456302751425612459805119614050390989492511893908560560205044137678649219551657817920659140975137108896614391882790767325740959478741497284735804461407002946220614005612638169292444141288058170985318735196526276315821915182076728508536408580161462911412038823150730547799051852479074014272398016713744315558167663186742056817769025200786318723859623214043660878670094995944828917068941611178385668594149470228832582409911248420078932414631783996385567204865938902155106203998985336376349441091140157883834955234075218006248909882806056827159452007670632379867711286030143477092347854226382552960219204497870977195114263836374221881403815693043356486355961951400097666601337556304677807793195475440725396179102576363036610522574904987661356703818352385062922247379878306537439791636699447537927407986956699564416112575302760681013405669241287733902513241383719517890013453221211946842136755368350473035328184830546534940524826481629708803007864201756354028313978154353435679071366407363709290827763796687193189681672068574412326031383381749627068420113791279687735965418858308581903873552835069988004082967350069342722403429082255518341488371293699468649901045770976807891508458605272593388306716583359128100692863537608277132285099203821875634052427732044675274008535309028162144520539979539441936418639106054049100445546657304283776361613654662944923737214054281344611925966368028522792037343683768408990459389870206953366061507825629822462324915119572211616060528058652795342376123525228411153984679908047628436825104331956713294391209603981228493022027487034175622003401024032293906524677907980579381535046113339039907328460230400508079524906788047563069925735182270678349695566713712455025177358666236793147872050027613951538445962025657112362202532428164036473837204598000920554352480242122390123800793357903970664338515971750766360780327171834125316827431049560719675253189175477677573612498312212694594164904842577878745566029446538375117053231833056971255941122901422040802964895942407231554853184818157222406865481472909253386383437200087245159451809080421228494922270547422547960310980658635848211242497138875040845858404824567669819489581512211887517016422030925157934254750845352983579663379666321532630136132834039389831473662545333427990381291437358684662666695678417860293828332253197505611405094734638665887493302015741247396862969969500006841896171905282972334707822444713725127178203892053668)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [112486949014,3733781919438559667069225148568,3486308759976618446889656787113,3525797111177821447951516573880,169494257635361510844028435956245078467,170161711675713076072135289223885758922,20771415992205140432098727211344337,28272963831761335898260531584143170715185301819805667740866440148845765078,26612432974071876165585884099518941,44195529033331898708514649192705760357640550102715283369239014,25962752021863400147132920974057960,2535592584787088904005767176681,113021460970,102284042731,309522350427347328489660908,3783299521305122741461758976493,2416724951801295813707712209392,111949292017,48414231881896463803577858042476032032189057589070258449588722,5709649634589617181709917370910577794564530675,18466176837629571614000147156401085865495765497,85080734133502651064239623419652219391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 254938634315569674868754226819674459468711117111666550877492683558052806303322969668443931546220861835393262485408482319020217185552388531976765982674444078759258297916216191569393207909373703289153214173472878098382326701550132477266472216669286622637360305236603168098994801337223774545657769563154745209421947977025896515384453468501217476757584378806132281411238135383498780580819219909975460774469695456770857644895361840338230497330003051412695490137422323314623008311444832175476867691907964538333091381222970105484050208985689252410107644443925439485144992893475690729737384376544621866456535213213663980164881693641708529722878949966854068089570625789242118942790011032063477872014264113971013270107416526841458808566071777357819040401760926747293114086918174520321226435149751114550733233496277966860210843675011052862372866958531343039018351845092995117579842877436822954879064625548194749456424630863481846335648186765563837933931045702945434271020044383395225457105746183839878757449967865940732231604227276653590073579370328746064939137140970728934619262623391403956651656905180915073558634871033682954511215459137181502881927684331690165255373228849979986300546310892911754619160628778576780216148238662245637682037838027993486233202163314926566884024580862150740887337167674085130763967331204754369685546129304481290103242149049694770147161563132833211961285340500521954612543598916234309692190719450946665605824332256836302005628818106527454877747596333924669685173932436957951771215401479512970365776980875642244092706218793962573208594329512843625851870675564228240889957461188256645193601486691179690820241948974430268691497845273606906743697431150045873734419752864846056718794721377571116722384064308335707891449129107275617812276680625803802879083260697900976850568145869340728250286468725085243087504529789382868509959390609345366258891566003479028004868972341754701991108029930802966561785870030571639021503812004221918438074937672428309671481797507892656318353791886051527499516183157279269963653733666455072154972373286353572322607289363709673836224535813673988828788947534642021061643191476931538077860743268586186697789880331882618646120134886803100615366495915423603838057460172395320499230697374124568945392561528448632545039254613211191213746186359014341374777017898756821188070125837905415739214589285178783285216329843025525120655072555418687373090024131257041475221498862389188265604987346378048003749430379227664654340229663628280794555793235360307227745923447116198417074038923421903610101761122505779158850018268164704040321811622433824791517814399722019743863964088257668670184629165173882155264880287492037379888598396997550997420835821985807214921786747942371817189445903852996683796381561452446097469751285144124480071334952434648066262829397735683810059922985229)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [167502200840368185860295686196086317819,2900663432448320253,4558058480440058627,233964330687431858985564340726730335041,5223298594381752876250010698508631207692401363624286135122,20203716526246518405137327590253395,1916613864160979947011366254238134029820765,17525992690126003298043480203371361,302259202013680962824381282,308312096280054001072415589,1911588588438081488895001273191,2828579462211576680,637609691696827972393603218332407269196986562973705065,2139403405146746744934171714411,36750112053307322606451,2179001774795568617424694125428,308312834257920928134243190,30506001942105612290022095569298295,30830500685095895032009041818559353,1897362869031305682240679273038018757943459943993706024579119042350668505533555585,110876402562,82955903875,92084544389,113022509958,91545838471,309522645737434884141360008,110338548617,3909566521305736074,3441099793833665419,3909566521306522508,94768898957,4558164037853520782,2535607095586705378292838966159,20528274693979708235415442967012241,86177915794,115169993619,91546624916,111948768149,101211349910,309521021829358088429118359,2900667845796963224,111946933145,279293744178296237845062555,111947719580,116243080093,3441099793833468831,543216461882272,268413411801764561581712289,268413411711560621195207586,305890702523649436389352355,413470488450011326327759782,3783299521305050677269577540519,538817878434728,2139414284149948771611616125868,102283256750,4053725690921362351,101210301360,4053699314453062577,2139419128709628192471013139380,3733769825604958437173826888629,2828601454055203767,2079929089491877701312470164410,213351479115662273667680698567716643778,278081423725371495029711813,3060342529211794655077980971974,3367337155829644656380692014023,3477168178373075912,3477168178370847689,4630195248981484490,27585225974511820179247453560251339,272039746142106232361493459,115170386900,3981650504697390037,3723869935314923325417062147030,84567303127,3060335275214119078536250467288,116241900505,4053699299419366362,110873256923,3733781915305984538622387299292,30505942512520507894589773817062365,547622561391582,30505942512520507606339600282035167,2466273985887697643546584589285,4053730104537195494,2525703575124884535462131934187,36601799413621196596205,261159709220025824889742318,295009779743183624014013423,102285091824,1881896164038803480619021935602,116241769459,3377206820907361338047855207413,37340551996459176797175,30993433484724132335303426693506040,308309292032646041167406074,393664624665595,20771713123204816301605542233121788,1393962083753946938481796895512651570553853,696975387951878081210207442167602361279487]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1354451004946023139228211521424896329678132738531091591018357251285962410875193559045886798681830904807350978499474487904156416331275563335668699419193252619144482727182654914897731169815868812650397982933609603931132967082505079097851061463940558721375965349966120564974934744431848745952226452724782572027592396462474525910007397283928233244717563091150029499247522141844587407233649798146601351941425289446465388987596917884364329271608993497514742678603506233376741948891178207877168382154758955020164980809642419048489503340484225404740264752873286547743239142451005565996954143607465255576227233576161725014119401881482051048364273478748074487686462374393536901915510167246995772423417418980573865013680463874710636116149858921143335142903945007177531053496109929196195469939416466925716458578833281760361678100397899019752079241556282003384219689806593501548098456476863961708835770195705664219921530415211945967266510759270261616126610678119855417825470605698170204649467367616240150698099397977408935529500767647462063197373860214140784685048498578919711228208371398185376588751022977343947873878649349204405621263329654783613751777693109879166145980175031859319185074114488837488947405628453767519940972046807111796753123908449896394355401268634543177917420403541511485811464472207148539205317208150679008716468340675289927844294309878114535140130901290580095449715153444990991606393190597810248764491018392284747538920463904366612487861581865487104403494985713483796812958854152331521561259135376935714815059692111918538852370389067396136377351884870624583056447697666890649568653334582196498698510879179251967439613504872816813956101263902129357794315443906069197969288194723564673540106444962472273498081647265676767818170540358416780097389260751044674386534342808797055006795080035539741276327509516502991521595654473976762321924786510808225293256907548192047915893020803090216768525606587423188133952007983276349559325799776780182192143682437580063359144875948951611139143842281229996849864864679528302581103042630348598598928448794239955030828378575300807489141242639126863383639676075317148257083400521696745963484459293171441517178086316622084406047708488462541777168154081115607065394321203259884275591362183371971954814347177939507417417417362217073528183679585879594889344396487965664687207610000750498393718491695664969565181131815809551734553134083853501400842597845459374004299920326431445140025829519552259097909836841560288984583969452599907967774596608678699423431462273109271778165777766148919074502421110623085579058942124528138824403821296878231041500980660410521491735108066689793545284479455177367913250628270554244865648508346928388424103040809379952503171855803252925248088065797731025340877922285560667445140142500517063050707131470501888252610145371476294839663690890393786760897107873543294574634115656738105130140899616966862394015163408611621723044605985234083733923116250811558070801854319233573619194599858266231659719981639705720154985775420135619416193127084567024422545663235881194717971219485779933765055683258786153251858946108446646292147166280013736254178031744250493551477)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5709649634590590866137211279969364507026793475,4110115690790947402684741460997,268405146561409287078224902,111409931271,91545707528,3387273555357886358417650164745,309522350427347328490185738,2535602258555117275268959970315,30830530399283615339979525578433548,30830500677841897176270915827016717,30505982130228542017157719531496464,309522350427347330101257234,116242686995,301054408678979835053253653,113020544022,20528274693979708235415436524561435,229719520333741153487627292,308313424553731295431009310,2505891698054791874441326797867,115168158764,30830530399284500837703067544495150,2535602259293131225977212675119,2466273990020489103136084239408,3733733552221550857218802983985,696978715159736631650144885105955707692082,295010370147111160102134840,2188929472002876404135522214971,24989077518643758166336331831714876,28558900526089675608296515823445053,28558890615315806407566541582214206,4323598591941190719,18256347678913287934654244387071042,1125508632103991030462686182256869025419969172814439495,2505862676308218940559023154251,25962752096817538851017276697519181,2466248598445738116050577990735,3367337155091774904431989630040,115707257945,18256308055159443653868521228510301,18256377389476297719883186290271328,3723878398533872664338930377825,3723982367187467326339911820386,22717170371062338806881139238249571,4017683700299801700,2139420337929748923379275768935,1911594632919551361721002009706,3733767407458171298334319977581,2139420337929586730020476232814,309521760131561166825890928,20528264790463526527589667650872434,115708175475,261158970269176840963728500,170161387157154585189711884206973068405,2476164204180790063686679864438,2060181287704392399250813887609,25962752021863252519130538699433082,25962752096817538833002884093715579,558584391509116,2535573240645719407059767665790,2505891693922288796991994930303,229723652836803212342011008,696981374102783336584288512231770889921666,1053661210185349227376045365359784155813661285697823877,4630261234711536774,15659604969511309263837104999998601,696978715159825763332973432498943389475978,3387150241382492785279350121611,4486062470865822860,551988664083598,19960119603223666601579153784284303,4630248025539617936,3367340786149004507199608333457,2047364698541441415170712255066095569478802,205376111140952779020607747143664018584,35274390528624593085593,85080409565408419409273415886410097818,3723878398533872664343494796443,3723869935315049426208776004765,28558900489821458297999871284520094,3763604910925408868345191474336,3773395996563116707419159274657,11062394778565036960462012813493161023825814697,19960169131705718057456368527975597,261158970233148043407828142,464033369695407,32470161110855148250288,3367343204000643734258934490290,3367337155829680722565669725363,3525793482629348993020049106100,3783299521305050677263940035765,461828554846755164491031734,305894982708768070848750775,3060342538067312797524101571768,253902021312825652406756538,3763492480381300654490599138491,464033369760956,261150115777978264850506942,227301668694507496554767551,3763492480381300654490330506432,3773395991840173693419876525249,168831915574386437210405419417130968260,25962752021863695313052498836104389,305890112173789270858409161,253902021276796855387792586,3367337155829698736959615804619,25962742186043669650287302456288460,2505885651211994240328923129042,212689218214041012613627259220384064724,115706930389,4630248007016654038,3109856503562993133419739555031,1742393945000874939382005333612955840816348,4485992089236022493,2466237715899211738235194615006,1355828522664323636982549404707485531645152,30992789678532008598214867998975202,301049833021608881235600612,80427705743796209186721612236208448741,3179184782133857213492353770726,4630230441943573735,15745023091536398202709564798879574753651926255,2525669720921750189614031709424,3981527350535791859,146892432085930503468685570847589278974,268414002115584923433706751,696962762638974782829834699979537490388226,5709649634588562268607797672161985380414727431,4630261228268692744,102823142665,168167706273830821572112055185643939087,696981374102783336587683127520880899269905,277818063068330149456789276096889234708,305894244658814945802495254,2535592586410618537690994746647,3733767402735228284338795324697,4238846938763663436497638008090,3377240671421092814961251067165,2846404714655753502,2069121502376488532259658396730630276261151,189425375231147869802389764286326646053,2900654636356609319,23762162853617411597609,308313424697861878548538666,309522645521213707139392812,2535607095586705494855033201984,1388512246455685037051962381156942803019154,27586206572935639493398867787687320,85080734133502650473727616095751120283,226643759113131562415362009980934694306,14273865431993353348070682093730044500532700584,3369037809536083369,2179001774795568617424693634474,80427705783404245519751944290551080365,295011108088938316237153711,309518217924320462598317489,208701534226686264848368706165713479093,3909592909584803254,696978715159895089185427939478009283618233,24989077512599129068293972283925946,10201053662684436758056521301881780821327232719390652540373,32470161148255189771735,3783433712218764044866279122392,37783490024808610932186,4594166460012504539,33208156686498232378846,4053593749522490847,4053593714894317024,1742395269847870307938294691155754140345828,2535607091159018465829089355240,4486128434318419434,553791109465520563150896050826651489050999878458975725,30830500685096632955806379701872111,295011108088938300935808501,25475914766627096899847910121711094,25477232093217512236695174521988604,19797899951356780724875936647489023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 64102665538985086396562480937741566266832894479975560800781790709080884149856430237473055719194615104662291544574716941432519335098499015444902807543097550937661687432679193796876953399558433112390399674473738769556503567915275616182108242922814123941445334105526223256462223887809190291793249196220606043125814486208539830713845313629290686726799490820072901935197037891940126766098681504696985507556859924732923603770852740644750211702656163066033519118167910435765072779247142881582511640792793834038344395042198402787769557955446598862005582789599977625903587772825008743824985627054637649668570835126215222737253822549293696966562615017053170639981261652731335621900208579039912310175145211587139698340178076721142532733317899246177967119392297662088636164600931331191025794053762825598749870391065107686113965082845599518206790595802910653536856732846388114899466718637355397394836698658882145593246938756753304727196432594153802929860927950835514601820280891020950167775145547050305947837876360092193699757208043512829522466955990784728723774304164287483423518878040216346153578986138309781973857218025548386288079333576181531147737961083761166558299460308755671186856653690127766482366214335535595018599867344675591669133980127892817409523673790751618855973154273959394029556846366861541718037116966636137113947638984828599068362948961065712229146573906467328925043330012406833402613323466983070493780564633629423895822796696659343033011143917464047869824905969898515045961957556742963100030395268125547364927958431626735185294230449634579993221902193574694327380934911312929076620022419361605584791705476500348491976275426495914714650510287183064211611952172477627790215145053369255098302979995147320705410676811548167829387268256776904039563578332249921516222178667915822705195261928724298385434243648861571539234211546540379745354961781571153414509608203051003251006273639101142110899889998860283114846641771323651755861506986688777003917244942022272530891245215735582143119445769724432413089991720264252587187402276220286953774225379805658331690432255081248233418641073623747134752915802233292686304007317527598053296289486746621911647597005279435084431446579675459262440032786576763903625783182354171434006656140721969924887811294846384360581871394850117161458878477911062101080835661797551151238732977119293777144018323526732952725040883291443536753880204986508225006131029867711167492251272174958789003484569934405981420694509703555350440493600974011046381343428822160553765929078183413924682597830433989245221514931144437720480225301268529444642865316635231443012845433454817408779688444181990888147204699659409923820440703343975378832667132499665405690184194862763278703550482945503901668089659726142317622881394321295376620461809025858824175746658077691437705115746012935243215050947931433052360726234219369233350614408005475150489518771646853155689081945489658393338546373264292057511512249732967865215614769025513812112850426334618186407781694550217179385512680682038232367738487587851873968955075903671444228816851995520757781022939825713112640771889405438128470143970101734878127483381411678146682120347142660041512005357580193492913251776642194784348318737581807855429943210522598216411988169594362499648963027913089276374405451201051504097635353677499285142022402791679184223567949310502415980077087195746838177669828852485464452466534151361856266876249072754719213102693752398)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33798488866542830003714,85080734113695608073625505294596220423,1137490388838973866107058302700786323071322379819296273,30992789678531565876357098164430354,2387020436816935488611519833620,4323721752278640149,291385068013400438760285718,16770857370669050256147540917086097514274006551,3119722547176363657377157424666,114741616453826454426903715431179524102080307308064,11374420037250576941037591464803903777348167219,763324407358723901857627744488205190002624765473760855,571760272498031798208457080417729868581984283356735123,2535609509748473419240485955221,3367337155829698741366789121686,2535609509748473419229479872152,37635573774458804381338,93182014863755344439072552008092181164246978700999,169492229374503421885751605616643450580,20203587728492718965585551045699285,281708053610262798514530007,169497097727333383856858756505645360857,251480184870609704674928346,37635663831053085714139,20771713134087215055784415351219934,27747901236672262112155390320617183,227318677565578017557153854616320648929,302259497341747723753039586,2476109802223597352983478249187,763347065630030307131403520475063822968431990796625754,2900667843649480539,4558172851124184924,28162535918188273711334195550930434428589877404004186855369089728488712053,11374757678450801153642927313953569185716807630,1388520224582592377914375505012076925724628,301058541002001273374517205,35274444571820121532374,4558128829587924952,37340191303813672118234,82955773915,631622563905409290578813469398817653270493,3367453216250228667713392879582,23041728506161468258095874416715743,18466394634293757363995945712143341366406686695,1889955794154230396180296048042557426366871099021611248823514602431084110230988799]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 132974819609782953870598243723101095318737276228720651762244709498976523403999864824647356231124526749861335741763321878435104888108583802132021644116884473566055808439677427778112245094034554459795697162455994801450041979634041227480306236988951647491623324749879027275462354309313740161584942522093858093712196259748552329225352768400115722319626939130503962844311865098483739835447686740561925012244091118634108199389003262250632209456594197566340575009975158594412028630935954479418158271244388270095640514309348544459043205453661332187085969762488739403654281299207592099913054041693730350227906218009579518924974513271127689219480382805371132536611165462729060601825074566338693559853948509291131034873165058218092314499042629273604861041492765380199755761480152539586502031073637739362926396657217384743052618885863338268542802542348581300746469075080061631236729166632391637409985135037614272175997350377348240989856987712406372437670836673672858187547756471561230480512260032358319266872645121608739715519766283468275110081431040101877909305016082959498434578392222337598655375978448215625528730983686855214710439600563720746372799579946230536811646145325419423121206175537257412616654801176093106799856340185639333146392339849441458661952576032114334388471554051342246239761480474961710951760064277933298800272024184118389515492285362097776112052658118848494067099909529834574503949264630621268488635916646273530776735945634868552412552102790659724885410074314133402642140509921923075407667608331645055467986703070856171824790938719725389428907394137856032136087198171348263637800760018570534072958771283501114052325640602038174972944784930421733162006832408438423007067279899303120984056699282020498342901753455159676106704451498445249519394858854974337468073509624317653994632567982198628175574997023764384961168630238868108987418533997190468799506961921597505788737638941027723631158605319483622316921352788143242903271004418057610634352981108573249848128454629974871334651612639440332662677586853631802908856342965662327232109266020051445216656762552110810106090195312520407606737539672908803677518956655138097372583685035949754524757290113656175517235985864029530946346482089706902653892150730116985951302951712722100300821719656679835905766405071682480895218159454298686267335258547694948477099955379109469728362208033917563050083942205659368187725650455967169408502757994432545940276089032158757821691790725374079494737490115435963811293648960573931042239836475929427025499131098919909795189814424688080326871074521130752895004177811307292817421192782811684558795182745432338924991129579953602619236772353645508765024383871534809869934932525107887590463321375340710139317534204731380879862759793472215107105226716722726036423762120156478828176742435515403052663571268708000537202626205187443373216557734996043757344391091431475266260)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [50825546362252632117148218709092444605999419772669796146620475,30505942510102213317329964324628594,696975387951878086046353748768245974444177,6253339161641029674034290865540008860097693031369305139491,5442013433725413540335577953635544120259389733,1050918904524400044521392013726347172653356,3410843031640287951495236394007580689250634506189588999037523478358340,102822357317,305890850043303696322570571,6228819237372795597559824603025893743310483418890627754342,1862074615562820714625625532775,4660955911197986270763999840111754532532897451301242458148660822240788137037758365022973440952433583220763135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1356886492281248201527717048779314246220720243071892694314651174459932741684341689944710707111820976195262514698630356693127864771066142786638052928991066607062161761036144989287809169466233479761631577557186675851325958684665182801971863238134410368087130551894017748209951279416590738613114446123779737197071895083698796417350493987393746921355752355583267118429403950930597052239385119225158788626260943601817456896211372711189558560512490087306190056930348948731337741570004581107609710089025896414651671145442328737003038119220784886992302889926140265290286579619469165303942170263654372649728089049957001290618395768863071310509633042984855881139581362074035328271257995720203927595960107244701082470153043507383333600144494369913863161542153841908771620510283287458632671034542507367978851537347934264173496399744736242448651630370465880848427712731300934910029372015636766448162869806621214319306315522674791561635986127734660899983053443114931983688590363966787474689008856290195058403320686732384384152076278560802642353370734909667703784544425291232619366865507209516017190324448785282592683587154878227418064017008247224246458932879732886861368382073943574343912455990365831793438414138320238707166215126862457321975381629501225537705889920621725397931978314868416131794932806554585210742888327975437489891840694821464418087060544385321139983613599695299962935919777098179239837016651388695934623362864284766515901837631214270173520571160645842522488511123087549136085908064550399797967596604935585386592256295288468148848602394703943048865501443161012180987771910443703243767481058820914990600406474240149947523572307026203316583738473550941704421970074066087391956257477670055563489096288320070577465070566114979864542169904509145015041326657714226006058856905677345402801542679311496531778971262133360024851877002891079563407502849846206862666804151368778999413224859267847552725554061290624447511815348418955758471112349452420537543136341380983585613061744399536817808133877485137231938448189514143808616341399242495892352805273668964571868557522672567838280224555289912234075962960660250956331941287588424852104138794685654155791407844127474578191938080206299098684283409703456817421862015804251623694095278500628361667226655870637324576222403427611719012595217910717962523090527791552743153731633041361509309190534038306403733048076235293263113215486773477399012852953491878730309726072127036691815859263861948479684062667074395119309902378327800427448951869015968115453219737722872293117971904440687250217004968077023305978260199706206923332718556304397436563867345242946926977254304472730648892911209589932904851776511418444376856854135349863614608199394039958098075789200971648687118764636630940911116891279937806279957427408162228819651073598412030132)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [114096777747,2436534410725430145578361465382,30993433484724132335303425351330410,3486192702064917774345849055852,416360263961302294027605376327638437347679247516541309272132594345,20528145920411066880804085843929773,416360263961284323036714700010321576653279745388556666598230239975,18733644194633106411679046253890978254909221614,3729330174547208948,10299118392886800373084010324998935107471047885726455311205,7577406312308981760639586004779985997364131169334289116011,416360263961305287182958630016814918494216650464165564621980609388,83569115822570895631692962755480368595214807471447032776502137,472846642588538,1851340786573205404646491160354512563743612,1916598574063458259509621684160089956559746,4558164054496521091,4486062439458417540,15165900697084577683212991300057834766845225865,302259497341730127272029066,168167545163449401658637712381486869389,3107084638655072108032523615253204858794015155740932189076254773215323437177112073951077757655023477024768685799373188095]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 22248060562489178127978073241420270506062155859436181172042665122467615631988338125463289465546496775245905896147377233795366558347309129222253497319361637491897832245618933318244506196863112161421122545053003781292312585763515049178047928618973338500729034967303842337760504297458494824369473616962665342532557509959507688801349040799382349619052030666474472102549707886112596049668539575406321283968131968298631993606420812544064086992176219114653283205276692145422164769749899497467314786421692766704738032536644570002438433898346169433057126260971603904909150003467760360828906161430881196781420991445447984627590728949136894150242364487546594906813889470203015913520781361961041852561667388702199895129142405578565119528932382504326304071711155215094096460098999002980250998728111120497101254611825472950930846981524392957269593014747559313219115058675652426477715526321711392692768474223043975919414138629768189551210823123672790516440775243608820145653253317494052202182155696196429569879424654117704750734623743362634325250867925044285783945005906159576096737387630761836901351013773967931167287939303228471124696930290228745306543306258712861078922152608515967760046048924748493623396967545360672264345869089292622927489776998239674865773788409032099772829838333465812463956688369210754962564544407169737124823458509076402257594142682664304408065423507905653399746533948179295790728530863160733221843886378644327234492154386028523561786225267076856097749185974836238377853598805055814850156250665999355460621593343068204582118266515260221819868948000892036092803093105679097477469083616382831758618172659451762903660508700003628184387761123329991103804818651428500896788911020178279490912172555289400252019429105531670225857624292725202025277911182312978917007807918231389599831938888254080107957656918579879159439716932801020379086377841434607404190410906408214562448196145146860681414218014665621618448560931453482277178943434127414409727026740559442745736122125943865501198499228759806420717204160364017486168288504083444270975617877486403005509014515339191376087521231711049686182856235166220164711630479232014587056120263273462395866859384645052822401547868301344109207755149641931173565067571003416844567646528274834812112788714882922722122335445342965556405684513410372908933045073495001883365475252371431941173280835904625538630624275897256969117996157532210871356856812939032662612345410905931441550414217943614518580701418240618171857132676659024334684003145511115830656257291800944556457543456481678744264109992463492219620160152800436993387631724288447390580550925977788817549906268423777369060509157383350625998241554421153755095993110019062451872530365952153953431513152556515343636172142677581565252301840978792359236843865897922132716798398608520482346316372786787711733566098019717420)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [416360263961284323036491610887907400526703430517160417923525160095,302259497341730100159818912,22717170354137377332263135310556391,22717170354137377278219939782110440,186110175490105579411574844420644285734,5709649635920062161694806778472223415649053998,115706866991,12489468230074614684549103394635011351605030192,3387157494051966750919270116657,128285999087451177309632143056010095922,3152895787706756404,13738620298054461313885109186455356920329547063,416360263961308280338311883705989046762394158678833452657114787207,5665048144191825738952417725409109890329881994,302259497341747719458073995,127330109599728722703868073086796354317337219829061124602578498381168062509608077730917840,38483164277368152112781453407984378691157908650836265912489368795224380839578203418696796929907281102175195278847]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 76281338971696242625020038325331842717746785233428319340624685259719647343683245106195820768881319301774725261609948235906605032952643780416187047055712445682735213828523305619149143535941501668586104143363285983208451615930148420248579897853526109593820402332245994118923210650498913442793177431651984974645503329017733237783109022325059149830651127975527027829672815498437842404122404235188174616382257324496444000184446770023237433544419955809194675626846248327667032505457525738368358469596585533624973297777906411766813695807131047141979336027807298985432323077019490533557757958758020625458100528822646407362773894679173987340537588162803471974410038431004633334518767936969824773364724889393967100675650083558613824934066931387565029252238055054696012456815813881115922550288293106360309551744189406014991689925764879194799749382794931931903780783138468715815272819345717697105308801309021133645976165407577485942942778020515361251130251444223428485416246412342791313145651482256767728085730190578406442924432453739902194452382829725702303618415982042438244979730591301213018672734146841656761918006547605712129924629486098047306205197928316385167703518708181704720825419263259120900920217221948641542415046926359901273348439352660551254224869127692904151491924761073412358226975732796075684837051098867318588421969708109326568409470197677880542693159145780193830794544104222185750213289451539360517282986249962732994423063255051478537467493617631626080689179769273013669938346138369815910371985226244719582245526714691710555306824122918909118365533309572083678073526052807082325420135742829719206507397287706943831963834300812755738688071118777765588785089693626940251820037452950073219459425785834799648502193892928809999369844394348224255678550320469190314002544735984722372013817041137408543628728359046021830861326250663295571675017096807067605198058504891647598238366292135871383853687750618389475013434637602395015856905377616334067847702434660810464266291250523257756321213829925916167120368266465047104034828246945663713361805446224744046401130644301398703426600996998443033675726015996050100146197973478198314886083993533649189287225622675297761577417514759569474107064086855274286766002894903997701238481232224148467186089492123546480641053100690726047727571310225907900701996235077266566702683249105352331587491723648960473054593015572779833855488106952767411841875712671048984335982221853371122176991340262416368118724309416702854798017435545513219066909046491134220175344476665873774354356389293430665677740960809417557513486536059065446519912468696488375271001327176933679317014353635221063972493103840165132135488080052930071672108512561567829593449162519915642546410728479387643655642690826077132465862116154738744772076625849674777813219947233503367746715084618584085890007215626)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [50825227534336465214415479842362380493462619401677890333879852,512428528086588,17526121502389274152722544131092047,696982702843813091484814840602585442430555,163513948826715592325604758328233832034,23041728512206245416510369722674789,2535609513438380744113234325128,35274372424054317788809,35274372443847674572426,27941464329181930017225649298126579359670173903920653904259160006120091443,233954513109726622583165178580992700213,44215688136765848354544851253781921725171383283510,30992789678531565876357098969739063,696978715159895100070040429053114183593784,4594223630059450170,28272963881132700189385208440867011165785345480815497983795555088938217275,128622001972838703565266767997045593858055806627655,265991427100954327112658761,308311653612226236653711178,19797890041791246993900453969014605,2594321892443205454,3723995678507222218809292894036,2079954478262363281442927652693,3723877190198438995841274097494,3733781919438559667073520119639,637609689868085176412795579667763036511302658893983577,2535609513438380717723344645978,22828686663135774653767825414942005821898023279819221292172545891721749199553554722663,25475964356764217491943253638819690,3477168185889271659,14875226311229432682567606637483280958722747760458441651067680025222471267400376823753,206911358607476409720787219142148710971530228937119421242564166016522737303441719400247295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2995621679900884593198788734551820646910413161760833638760176337638253954965179975284700490559300185188719170147340132807670921331859193152387492953198381216454651412937337785307323984632515139409510264636126493661149981211863702439620759464760717823318273304515755961248844852522732313042816038607771916874702696249795571653154431988201697962803422416297171581946277876631778378353651539731170510855405808281745456957167789152544472323295729462265597875023741719496524455178703294884358723320819072437044871440484854727513555636475263715862728577253276863976366506310891867768625967443729592313559671842206414727067003117267670873521068670535729256242386958392032122979278311884807171286011692131647944810114826762046883672653517089795219427562178196394038562859517307910142718420238219692082162344170533014071102481827894927515336701608067354408924071743449297729209936288776056357895687273758740158777798110633333057545955896963255849272988323988360641885904003191331506211919267069441944284447303145352293568283047165824250878912684394775285593397629205033351828274749231257008917017510956757028448154366639652575208054902648053218587135083822470049854967880826164363978438056270644864761515113386960981869362029895307896992764661268998322443922475655326865601812228998311861981127467477412797087713969214143866998714597602076132847211499699164678574156996055579004327516781511073366033802308820245078275167603798017586881918293775573474715165616462288731930231465477323490690380030018132196399232389607161758939371313198205218457227252208022016705972376254250335304635229490330979066892100813723471810225880241896786628559396611686399194588171942003781289906031974557103999718063172671741716965507787170493155338156578193716494202911013169845781636127540494744828033821893640295486700955362049526761653632031627880421493934199000390371253713138071555985485049153909629037466310007934351921811605129320810022882815711173457978401373075020881480104633147254196571202386103119321025992939864981741855719418938040902948104696704945028582217748496890348059072382720700444250721151093357538918701560922667603740222621509129907908386304038309091843882920786633675519145758915753208441610172705821022259133498176708073541500763213043374631399666440995953543619655870863833887830099806349477479368363194487229554296389238571503300738016526420991960323867388474949068278487548058968027992799705055126947306881960820637825285001529485842555020641536024187794698403936006344159942600946106677668158441109518945020730586530107432042306809857117552368977000050306218171965082837116194439355357139611094159843090737340498636161247658996574031723363975181055228877917388214319764497600530656189267870967740952950306358154872429566770688926051325308160864178054510292268886248296342522319138829125224468223854513485740373757104990641235918932144704770400928196707978664484605)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2179007819424666690570567659736,18256347675286510475810356862955737,5397411971243194900738650048891019547103506785,5397411969249352907061276239535308956682989922,571760640549546888311473613369470482351699302931673447,49217995226991310337307044444400367443376419176772010722636256,4110191854149645906175587267041,10705054676668720781471374614141321183160447461,3050424501049698372588841578983,1532010214639360727886360678318587847539501086077080549556862093479040838761948067247527211519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 60793912645426341936030786628213602865259689003774236946776082363821101769189148855373190221080481346710656738606835288147653974317915514087076347092249133820749148075449390457796544921020637876947250372272634271225605024094888229871405752248088609410828029887635881555909533977248316489004562284347366342002029687904445168466078244403927900524391220327568363359823634696225424963387602959960739518530976471297150175577708870678232162284616513064869873553411872035093057262793017667650026990740510203374885272556305899117699571276030256975287125283259886451647756156157580188107371320359390963974932935913547167157210670474117042623535944874399696510495114871600393051701783818595583726854753602934601376147116761673319422845243102168002829255207424405050475893900762497499921563002614462511538785277827113325165842896924163277156504213088775629118962783366747620583854646088405742316217086414659081053859439981780194619078578156799966745232953070645398166298531626830456336234671081985693614313609016849854681255224659718908869780414114167781404202542923569938465007226050791410463665954118105092127166686637016788375914391679173704682142861517990909763025357180998928701102236543106366721427740833555915960820157294736646700170435350012503008413698929700521045348075363580772031395765242881005754771369014563321078042578617708315241045231200786010044407243782990276117705661230251010228760586778662330172618419696394363050305661817776757976638330876549333953374236651530758790903837610637366512446166196702894884364323657276398406850441544142766811498197010006190132003944530079043038157438167771624400006592773529120327649234807433633296983438286352993504854073332730552202922849355385077768122020210466057318564431718111150302514186004742993385128170005776989202434187208681422428722124491607875185687269064079357773011688081023066196341635946003827564529244901334464331507179660922827945746827130383745248591164353979551946393875686344117890743293515871332196142944270599950641243084153679850699981737832365754516080054109385149189875749075391336275165178344560491307533479038371725803014349396723027604287075100985358682017420051851861804263873076288428930455969564361282765552908347841832962368905875770579644638493805109967662176128302239692388078454035673541051926588084600487188047355579617758124871982207442804641471475583033226519358948008953100319148201596379187441230789793364246298390229887540778786660162190405697874209824156386315273908801835812452281130900068683334450731923805855863262268958430098440510112223835757659899869391336962328199029149633187566634286192641692587547889721045857720116719342110146185931287734867850935689306097769610360845446939081226321304895076018647397472365129423778084319025074665928168351469714018796)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [403193817095732106621118155741925852502127260351800048468036596321,3050428136091370625695794999926,811318243473650799548487119374744941146754,85080409565396324542186084122766226053,696978715159895089184099233395771970302598,2525689064472805861821340201608,2864621454982066833,3302963748040907054326767787452847758806726564437525587954478797468324,696981374102832885625458337764288428257976,2535609509748563508813944894141,105019397459191629877923973835258475199,1388501613280131897320932084925565281907394,85080734133502651802055275002784920260,3302963748643901172728253252002007897626570742613964218817146507408266,1039010205784529498225528707053742035243982312999692629720346609168722711351829627371086328751,230706610656494748908826831461674010521525337549648865368193465895179264635903]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22244345855008292106813245685359682031591938909520165204837827464942759070287406448183807084365170384247078298675257321541295350775879170891082468547916677045219179189960204225716810782790397870673227430435177192615941211003449565504394555813947939101615138385093979784759506279306956123295937639023568521986489191109571704038057828210908516021289133455995696220989959537546724103434115793139358431584764850882607968601058860524152168929887576238737672003321864075209471911824318902811710301762785951646779692895228182325795206217723780926676496068404549665455527596222773907746148509221847713865021798741743550327402616157010347493002619608425876536339800831813077642798958619981179821856376966904377662831301807549937763145298241473645564527242601660078282436948350101202339395916047742345045475695579979042364134127148695647120634191906836901016861618812965608643999981090525814039323614666326154790747528553075746997137717246839878238722005972234590452241122907821096782426166742313492144495478859139975408338995081558645294604884942028746675628558058363905226874827207134082765606784419305377585202726339501610403336109982705216521181137843788270029769388002681057535464688903668863229260854953223395020099413299577467089742483045969699263965023170205634896181719625905412527214997990672753965408343090236088292509478643875047912502016948040098343395467227472415977785638204133524622847214491053759187620540180053631914051000923898196852254963002201880099003248986166829719588796303637172784767361396035896739165533204841590447815882694681934370517299283318181250101385603053889779006044480262492964470752888886725775325471216943188509282965665804997127517778386316530591101147905048815435278888488442840209339110402600873510614126613988621478611670732944529969806133170412183540141076598499331670007456949479573154332006587340399282042410421112405867106283662641428463627762458864040237316265403822573694274166045339122456467606184961390183402986726951143857529900667090059546638736925692930760332416814675792908089580050399970060348382285942203367414239283433711290175869349426502806885392920942861710527111700551992086318790254357450337281667370876080503580738042935851654377268338539203782178673825945016913763491888740780176656214973727123163070056536905782105455331632092385316005004569535363265952787110794447346883809167748947746266537932265686454081345792550412900144277835990336709599428997578361315873786180202740040350721417440744713904016143940538923706490997364401955727437749726409928298662028327332019457097877849901693141699254155659537793206756088316237341362962006463909636337229378036953995506834270882166905295622697143162867652717531224429473115772809867132618050335368653461139423366985687419598499073575649844906718461247766464232337136180381702431113355463235412)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6008056057981980500054669865727713071663394855556733121573,696978715159776246944607985985818578269223,230707494349641414916213758238193409110302461758781485672094140607900741448799,308313424265465716647801958,2535609513438380735317409576042,77102688326059419759988004473973388398,265995560126508718927525253,3437809561731836819384186162564367729238912777136427907160662964876763,169497097697633707674127224990917899743,10036386238300503767513685159306616903476098534,3437809561731836831368137290852966030571915613717824086745769671308780,230707494336161442587342604737426095841682179720873997800225427174192482530815]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3051130332447574111855043505728522162166660652635559329803778529150384122704674141049459341472944812387065531628002418101161550841091148865091194533654542775378054528574301856522773693038698931496564556673807462033703592009455439144133287438445546129471312872684165415411106322117222050762903182025300334551267533602509887898328774718436341996365308523004519792850861607885938486006373795693203385650439685958443893268445757477881263935252695660924551318376404415911229459130075835821581883003048423131596229550084508266374048054517491177268333613385044079394727420930062736405187477487360898093029242031280973276038497890705433211547341120019676500002187067283068050512147243761720555801979180293314736519158749269150470217459698325802348825632617069345912499224483990551938332586828795940541497153008532627657618424981138889273501888206048662218420601991158407601700387535037720756157878867827736490099808185238780262557048957167727488493251609470032982738377574109166750979067568799779404237931818728826514607863308153264339566619914430280609750292035495894629071745304559425242718925419063070918076574836548404475706998179368262443437237599254360815960364387993604964808848137918854707531913831707764560326295988973071806740161877193397737883102929872998384639046754074299082594389112800153803572517391511013023895789752358931937917700537169401179454945357786216014161625899036864517185875996577847889100120932588198838092397699292359686106646565751151147734726021790117898834320868578599048596299517205961004634746464206554278723249289126703799615724645848946064890370204193654273797106403474150230824690308489721293833811680729764411985907046109124570476204678532217679529664608523326584298144420367044610769465509874070399188335932949737819836661226697784960890597635586783244882174345245902630473479916915496937853327278866651629323354849525818063877184882256077472602523033970233932758958281486916092886351228651499475727077085618784647746044222936131720784880836699001793365741644390787826510389237822824521298086967596374643966349230508598847733993674477538584518242121918309178743171126862871000193843403333177884896258698789002844928846587035567641822096405819139267241060324475616214523542279223384483299055629221652251579500648754222620102654209133681673818250416539502024608821088074949637300880135696656840536427579714311844206810931366839874095078749867428957155173893447625611369117106213774467530555672359182234565214571787163973466909097963235079324970685536745590978049831559815762249585554822100275180504988416477849874152734777023505612756616162874113757350191691607735372776430632429496799168380260431243470711573498963389411490410993776306666683650273332010061428369859931464212783177926457864916289109818431968196538827223459760375920342055886969853081629837246461)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3525801946881099906468214355531,51227354376243623973401964408848413671666924232554459808839604,2535607095586705459666366150582,3377255186353266526451082475448,19473341764272217500552294321600441,2535609513881156612091100837820,35274444560822589339582,560817236555711,2476109802223597047312802494401,631625224633337783838457141342288332076995,3723878398533872664346716026820,309520579431803472500275142,37635916076618324096970,37635916048028336601037,37635663806857926162383,37635807867068273145808,20771713134083672740419935598294997,261158970827684766871893976,25475914770253874358691797645834202,1245246174432929026061022747732959476967912064137607140,1388501613280131897320932553352704697350123,3405119383647172588,2535592584787088904004961875949,11374605215990840502853080362509074617657341938,1043089250969577389652130222791879706200156333962946601776124340720941366884438490754394273788,680645161547571199489440275286449560631294,37635880050016033060863]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 417039900182482400050442876268799557803492902628818596547168871844069957446292981645812350138469828273463142367809052840797265317552249120519406402040525665036829876282460702144541191629516932856098586902134057575827921344455868879684267186747203827066843906031461570438511133755782326646494076107491990904814187931932607546548120432882077873508877467370289516417095878896543052198167934564715482852055657273723113044300949199370769827257470308237188782937510965814362541591643165900097982132811530729528487520096126260714907860216474667306232690638354765167346276373902582522215323825558206915641702243544334291473469900016491006773977522940820665444731613653204615366142551822456495702970484255788761341555351691146647815661142504308971083754099097907664701664253052412766010197827325142550160727568958944508707672408426609542133639875091029799200005409006519339203524083264031621930933041120406432419403832122294602090531237531022069321087557688123856197378779961982312228809191215450583234761697191596989031394975181931223587095560812628453323809531454160656883773833087767625938835612425120203212193730239349799648531519485831120329002810333816163065511895601759674113004500142081466703104289814684238973381728564691352779917493633800546098105515879598240063726944584408417813350729326764045331135042549377789094796441509047682196268960971244944626704839542394189536514342208407412056769548101912635073106327530501010708821047300022314284379068743551647540103010313168174154893923641907264223251543754682988897496382398677232291303576594831122405621165746379688958047360940683618032476987622398674903432764476154056845841325420321168539461056327150829214169516226943310963191658070243303364668671870751957125528551370181132379455095658570877632453500046332449732670745696669493064462968560424336508545739683903466083419821159035312679084870507699741576487906996172990671794183754143008006948584654720224529539004826965156739431537481274122539055272541214522061613070084866644159385832309176075640984899257387779408331914325823642149963426869061133904383398233770590597138832583642256922228716408089887973372506383005871487510732325556778821104801773526075467306743344010727602427049380896390902655003378934645662349752659779406526416778063077427859019196529899755493777642178272219666525390526067685024128993669711749689792275756533900870322164608992202362236308670197559834203322617529383200744759131669296708558890154835128218231163340001005636121343948126070047516966534164025216384988302078650751999800323077414335216139729207520368685452887002196500223812206080693613282345292536063362351086361817005519059250278358596148833470138791935029810054363934401317807676063099886726521059936811172043773157319261990092959180072444092087955783744961921293687130517788400493276988017376100506520404543630730028943316812120866572455601174778457120827445983043626999549)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1529994602086104729265390968916284338386953,3289483775310325819895979990394677644079744200569763722256370750634039,1128513115656149547521669260328633063972963357056579749,70000534760588096371483758673305607247899246922718081613046735601296514993782514644912676774674348222,275160580959274943604685319674408876224,137392573279148135108542838493110195449309679073484,1043089250969569978955105764902045815762420038328473352966312242644673532794173040783469754595,169494825839859850747184156176257071351,93547479394352573565949930477330470113040228071683,146889511369394916912506330647872026884,20771713103860527412232169717479689,20771713129248412454085742837119243,231612340633084996301045242328882752439889254424230744643920951223892339767591,2525686645587860659281306335530,1043089250969532924581923695185600285874264734180469721404373164002533503158509589255827142970,127330230831246335322072680489776891474392226572247855700109785638726144779996631591729477,1393966071437825365387176421834016080836944,1393952112840038273504167502346858683480407,77102688524137080043342485576487975256,2466273990020489103136080017759,50021979260422045760392658530325880057266919574418952714598767,315254382373661697796648122433181407156000478683710193107605959420097880579804532861515888016623484659130353140021634,957895584603745436556447862552100213195339542534535566,308311358410295443220347279,27585225980556744479288766868109712,170161873994446093104884662605880506773,15543241089980931613227239657483873325607961974917828723376830224965214289906738051575,631625224633337783838457141342288332241400,696981374102783336584288458179772557343227,2337449635720226407186785253887]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 148990232683067590696275209943452085964014653099363636108446346335833895364563847157629446144823209089778297662260721422723891854343189564317607424854634701574673999462906779700714159981390710526013878866164673867453139824576116506919335445609380833578032539924273618638394901530803389054784945322630213797817333728949154779060023824417422676948634888230680944123876804737193203775690216835390829257246955545882501306425260944125485447536635950069403923011371256186981890982860149685523823359390696914934522497821583851266794422865277346430353184389613052825224179560436372860923085251573013241600665243075262427845357508772192886229780854731391532068720448247388673588536328713623273039529160292126311420495673165644888567750944375027686871397174824891800740754937185332656449954349570135356881921788581102780547142046287532281570844867151627028396623859060686484014307651086660183062187018515589166885677172072668768731516785005327888885926409634841323638955257956182658888452073594407318720141634389044510842709177573130280286692700070765881187280222649707316796870413463458008824875983821362914556676127038824209661730856073859590584963533289880515708354524284764516002604093963420536504196120991624827215465966325560406817455447869307424901904460447740068438367316056475998663478906065249934011225520751393175176084360973045030985447249603384609051907862907426211454364615321343556831424066304524859365221928288321667855071627810848187923483618856874873831731772380380881841864001718737410301368284673354783837912176292847512679759746958942137046945323153915061841262745761359424499828643912098601868889516360701609630870365416409099274444267274231687378481671453758979215944689879106922447688388425673349381931540266940232815301921783660148199811726517211920724992612881843808082115209436565792611177204777465103241422713476886220250263700729784344831694461533066905976694467491392786265093618761716180546001275281052666295319556823522700914531511334903619614241913331242998480320308006827454698533304707883868877317625388149745393921886154841320028003276138687639121708924043662560110864817613190342258826298308483547373086008623527471246620095063352253499671904381395798992695515487658529023714267860038906953206016875035786811508154750791496022448410925819739534018196486493026598415986962667467237791004252215220810384825622589454216735605751146782698152140571545113028810322249238575886599800395810567026051874672963360118596610394504057865266951736034555092547140335072800371542569395196251428092565462646417220312773851436394005448760814277195087245880894118796857957760148135100000615024610115858109965241113825832875124372933870021100671323344642328116916712701341385940736688385250632381446069953281709567853989056657112705148548852133612901567147860359874599863983617183361666880562956087256919390384605053076521240)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [27666078287756978340774833254185485,231612340889211072662130382127420938151760570256740612048499289152937913662128,35569538438201992592049,103689926024936388666578953914303888118,170161873835960750757325718839895243516,1897368297337668824164875452443815674816545449590704075068463081449524921673104259,1043089250969562568263935066465198978278782585943858175226385741423414212615945917458626821024,20771713126829232270789476226218917,3763492480381300689676313410489,20771713134085296324112199046675406,231612340889211071657426305535744202612028259256997911268053920649368327076836,1897368294466164838806590204523583443834354843240816480561992180917066656913996779,4594197233455873004,1897368294466164838814625802042113022992989981307978803215185098423459211580455918,20771713134087657903736380098132976,31072213097041788482135269583714449393135935746290767922243215454092161668401662816480266370700541313940718519940052689533951]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 16632755038997167064682089429069294460922075077639889881416310544510576186473377859483380259581767002318419476095433265084792162357978447496157444328835198800978036037171975605799029328749558185723848416819565434243068822034290835580918089653556356094614959207491232256550146580692824594130379742435482417127664984200791797834868050936606822155749135407872683516511408204095616229934474849291017234007867269433309810010111609373465201881041711558020606639251783636080625831276889531424112915090527786046014675220180014430338124826160089714167117020424920256654189019440790496910921662424258330127661610522472555843151309761534617560577308633706029550708248904649728014506905518562227767604022083832855144807149920229919910404500627030777849177544754966312379007174669843859339418663761217983199970472066608534207798518976264726403017718146988566282687378522312511618133841415932204750623998836675812659033347747416175730145753674122616753481253275196013741300175352103153261915341524881836986533283757169058139704832864559429573338357648482973071063359200067597697395576056301268888980393760371880080687058360771823519721460836151609431642263873537590245318022170586112364379970364547402646036124886571687100489889827370891234592786604646467302353613366654963602936509786826540046102313053366462663102479971398122846842476086569804194490137904883260865505483421144503678165461719652016677509033023140400849542632116485226338564728977976955128273662100536845901422379565541943016188304546315561910653501577394929381428984974914911053404119315098174481856970475179945371613800902415905081608266498755303302613173844215295744629060410124370566963659482911187821740520471783943333392346497912391862209039142762536746905770727724950464653261859999136831515055251522358988523838961658752412581392996621731050936740734068121499245816023887502510591967025137736663186854465990364267592484160740069038413631386011779580356439092990804293869869948324729351002903886997380155585426421187818421217572828314268571767614264902198405808769021068368855514343361166244022507114360918386786538638954342891152115559619931495396279193674771551896285611560590791070495197610250203630598209984657947657870809002040149164162421810350978763288738065353314022984459571844185136391851686011636379152561721053494292080476889120722402275104017665826664703334020033844593746907232704221787095113205583824046355788809495967221256186187580436952504782241908151751668043305982331429909014308199068817448003564007214219102357529975317254814452903415207207002706639043020581179207901967156512815163331543699664199471758979946858389207664864781827322426996311648193262334186101574846248272525622359113126146781127347146540357825607566493890476123785815324458877097816076000905032072922821140956358546075151189344760562890572401325638342194928031381)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [309522645683371894986718288,6253255348171199155426061618891072164127484717834789600373,2594233920774257782,5709671412660369955034311818230809626464107649,1257205640680598788223002526686843217699548268873530510,28272990831202523395654981103584041685444678383306262290687292369132764437,11419370059213399892184681947863272733923818786,295011108016880720856890701,28272990831202523395654981103584041674145266833758105149494998821994151278,295010370147117771401084271,2535609512847940792173610351986,2535609511667114938090986913140,250569863037253999955964889059222502791,51428270737492955533918449945786929273475273742529513820667286,1897368296564417107248172090387855711684866188624323460883706295852652066211544547,70000534776893833748639897163502553221938504714814032652841158883939249379286370769496716472532516327,3515203827426785425001927341529207802124258135255236408382386538124305362307006236451036653968182395162296541823539827409680317156075951203951954210053025086975]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 294058462280028259873485156908692427690797352753847168202483296347662808548500361037630348099981836573201635501203728751501172283973171795622330466792240022939707933649316703676522559626305879418699346952965011637950760190274301813879257077880685777416858948946934621020294109424365599389191691795756596113134204465434307899020189240291139479614313411167484203386815044276277822424339813158781223612796533547646060183687179061332775341951145999132723832045166544564140685543828644250768037719077489804044749004263336913612370492210410779224875350600463745447829004843740144447786773892376885184440675018508168176643443690582255296735563569403841199267095126854455395089978799332444564945524376406912710941907234680929409558635913863702216148988729255207317732340767226584624390093079066440327033983014297368060188845646472647160042351509187720414454169792993617043441307306507557760208559551526322461537199011103949930532096609667537628873785226092389091007923903266823321951880831693769295790571191433647238883166455486861441657985048460396812311911986532660821586984062556758925877007232052686676179832344450058093433936537403259901944862989952483447727414542692516801255162656347848938512890161324865236887796413176595382330653026108188878506251892253057922940326014491456159195648565372976583673910034469528369048517144676752198956611811685023471811483126172769665190156820439772962306181892981954927241796678090779588922167036019546218926428300711434637456873818901877013444901638592985061202676699339309532898193217913253949938948786513484010049963687360614814583240999182254965627854482453026383542874816120718323729911374631145076268319557455191073765541826409581234541835833866157642369699750156328972418067977018383823882459166408291727398690261555790432361954470380827531809030311327171153273847416461553383846840793956946861264101758892841009276243089156256553528918888085843132939499705325704839355178862818156602967099717200840441379530001391808997155333085227485441809394234464169538628865305216346070264709254214559634927570726009869893692453970884239288479942307920190811966956285283726088453893721002788606173592039313694142503397784481591398776756401322443708956839025710921075940693781953477735691961994356583595233141725749259263847529816112015023239670865196217212939265622112222617900593939938870191276517558135773759487408940300174632126116712117028179020661168036794941976448554002827048396088808406103461498710742951272068024411913462660624451646223705523747725409541413938930797044177154432016731740310029000140268267906759016070605722010716826706098090489939324947212146894982702613242634509603642812596911094425178196858063040766583323314819450596789330188948853630651073251689405032589011153665381522269682372785963360597252140770573153606996755827719239144466083728)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3773381483992360453135567306295,28272990831202523395654981106438618749258483136933392422722522748511764205,11419370059878013721671350785151107366928826131,1361274370817997264504687130654354963316531,1043089252123059282824781108975487013867617464278324710365107641850250030621447572916611235839]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 15084196913610503571203243833196041381487538194421383489385492345409385149484783573092893568020778096478607706143543685699625405488982176882181309781343292777046504045990078023875135028811308299826195906882392710452783064363029932235126670237171362805105333850238902948891653222987623327779258985588385057940941854066169484138332419075896884002682584133997593570650263643930407480059096489152010144969680297677063864040305804983684514512027383941346714635922931693993620761596681330351297190207573062578618260778705169241949944952581395418578033800681352763626505343760763865634707136427596426090780813288710304038619179377826443234421278973597158605765894078546848577366790003749171847032960320126763685069235481605247309332612078620276605561343891702214751602024854520801377313481140247769617541826123423436379543812028678927745475256324972203014627144563258710897167227757723566005833837784361843079559052159662062916098518710563353529090657388692487011181678415912370412041180786682582297070285594545458124724194932604615229622704832798801538692218475867901377844235226947056070135140838984585844454277303880012977363852822071991438232237337771070426018090778291362024944533327665782786602513390696077071681737799999183950046182349017357450622485347386520000492231754964194585916940730842562768920647866113512907290111618622320155171075115910736561905578084176258511364225960509463895355296624023217890953976231818733964950329246610127304777930441222636841075404184165918043664075114140466665647454270421525908075353963874092990366323287934266201328609262034815986273116603947903050678489094195011587863822211115555488655023034747960490151819558041767332455806466761286824890304315908854994386184126367033151936599403937145826355732101582853764725796674175067452744122689277314037508697923581748134038566424583544946775502366490111588590403512494788442698113134604385075549146055386272553534339350857434794006080450307080527920684858861624419416098671463402968024398715692050425858931312690611133545463837242251020669007294610646642652093266168670240373280240538956552125718245504461620316309783179415524221279676983021007638470964882127156715284170423734221873918458303338914439775170411126599622443162852344162152175954430377522502958735200058222257180836141383273516129985973094240544612266451850941875854887126351470630256001357221734214475001488343153367494398325967295555523557945267989659716041331984815125779992541732587942919063745735873303879589443159073658255407207152368247055101504749322625966535671959502279190820623631807684985793169863818950809234385119274059187513805116691775352219545947044303472152001419209204609040864822909112458094558658457680714266644226221350830891113083082533390099104112737631007881)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3451292826074526781696164685496098837175935892792737445006713186337038,37635699906023689306384,3437796393878679622473219725581257285461980837148673514334714620985623,22717160465124173262914251029004573,9318321263176219998173639959469907978578020518728140472629,275160580959274942571667651546674282807,186110175173188093503629054150590841146,8544987156377498235483498934222633485381599244859834966839731995015805861816251072554172485648841,3367337155829680722567013482954,33207904783986798936525,5709671412660369945128371881421107092804714959,684581123126510017890402927480151233959872435112271001032341307873,573444380959084261745241329118147809203964151106319427284731227134650283757130383541779216760318265311734,343797081584476667120471462320731021108294528634966144291354757553654720348669,27586057905277363925553807576646143]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 507595638225783721239894064679637451488039328402623103896959219344324848335768215204476735546844686409354876701447849014769254127464804086374971646162782415393683892097129945203157249941218985992626909607355369344538674490964612660397682298680538978433091051555559884553735958619606099315348347937931940330331670797538337599343511963444866659284703700374986336457608582814469374642546600885799178902662144723727376745215216478925961842978455600542794165605641248592290058866622727315425141408846592124824938789710153706802240848579733839084467685187828420244168469766959111363998083935434450864677971613823819758425130030864410111008748203848015996747914825870624150932236741616068471281656359654878017816831521274007065937342637572425897825571376237054658048872775798737222153061732658068921489115135305885869535871191984922876745784545369781511555454834749085722758223263121889653419614468567121431900018761248108925218915688905093877327612811872957106353849520882774720900948671135474574540400884851970054718090499183095404995825043810454465467810668878280305108340626422102645031838515987571653382530018817648163041576504792616391340246940702423541504208071850118960596221463591863264698964004517984391958202843309457989107889003456612693520341044167825246623792892941879010205353095490841380911880847949085153661592282297005040584223457839580631705860220881389526742483739854997245791444103592305587590351733226981585710172987699757789591001087244078970825997446180273737243056848587126219861121727960376375670000046475143658287526141869719487870546771074795589024278148149949570139484841211070098925335288181731561267590419788428130556333579651974689826174915420954721847984557818378450147308683157082079340475480562555494054436006183878934817898970608375672376366495586102370278227290700218967108566296771193808741821978950737290807212976838268393973173536010743944094942600507028951556554475912906677074791074334434784876453181655140530459687252933114226850164531198948370613534609785648066506643670403545076743647366116592142318629505286095123121008276052799874945942940057295884730611773667038122905641458513496997670768666882060135366664899747722724820260335545780976669277764526516592396584244099572814110497894509218706789263081157171721120135435612204334930162883277342026759035563763780359106108756350533499642932551621481706681940641033754797090495702988845415692269240252487246862155262607849327201568348844696631533117616676134909909366687022106757461603976433086697901259389806635726963379999019272674682238000145276902282364600950488388078786936489739843408250694464921099071762531367641072940689451986342162254541103869714528427898211805079783242524533469120413123214543892849856348382949639824876861754091880127611235126067820837838082563770668792244546646042778838933739955534210679468)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [5174273840196303125204644886426800130582266540,421300393342020040940538196966545269984967911438917456654571586320,203565078921636998369325572502449998206088431527942299327540817676098219721510,2525669720331399946787579740970,45200429436983025708340142688024247996882814759533877995684652,28883389355891336869634971273413438,308309292032646025866494806,3621195402294608737,14273865442630990773737380889439085324204426136,261151591571659518334747545,51226667791294148866086231863540709387529836721011637327676400,20690543876752105810274801710056434,3050424501049752422387882279924,299847991454552811915330549,265987294813891301225677814,297428516934256610372699127,2047343430893508856515712272018072604034042,3405101791461590011,112546152984563367365544509495546729900711535592447]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 137848876046044104139251146200297194503935526376087285051615448212059981712886807062135338465405558469383193620536152231171046857628908294686003783745750046404397737112742402918604559144812585810989138461850988652769870847248308427196811673858281360389640837291710647784142066203574772107689748794226395477960898279673839342921698187335192722789259013531016736842395588140208090901675124977390519791636421782075754428597451556848946400426889816585767192155517053477276982964133262522559519535658874010355565566556684188106266285503119057419150804847131630470311278685408931067873253444263388810192805134537075868554688169338124315819704252741595824108345891175020550344630168656099819190998012709726591345366280484277760252599577523359629780473411605657907450911473148807291396337971865777703982185123118550677826775539082229766041653509147627698407360993383582334184766166197045233293019020938666728444356281428683485342638014791877648834979526223854943621671365353573020918751676739308465775731871132513806821008206620850495535074756874165747996872302676494758281516866004411299544678033052774571315183514832627107401868845571749479280447528478249113290203067030813492359751518426516161464174052871034813142981486707551580607129840461340468996399927245003694563756113672407246527267911889277419761495196934642181130219341300618845192820549653075285159085022226448535060215327614749376581995568038030667122741554803080333337673927554173635374961288813347979970704869145748042468118252547842889517684512689990655138333223585614861038740401692919910448730521821313768797235574585967517679606663001586911082660068077331041671709580359725256886370551554516976376621116599258720470622745838609959555395844667081194964293748175494351565617385783251856016436120782356776594999504058893201893282754028468974356080862492974962947774588661993572822253878756413734267176825310394921584186386701282856158983833758027075367394994288332439160659143825717402451974613480327716518839339355174364347793594826064709124703820657029084702186028128695562758241535009020032500837927397815660900726437191822632055306521192820843089446879404365383085722179642237649501004328200780135349554126900822752849876767658802180112990210907312279117908857402791229422362337460741977813133585958767365432303857600051891520203794459675092068497627730644325934972990690840013555423123361354847320924092623184236972770148362708534473902275903916809816581928719835208830321926663238854903427988545352848368408531345347781041858529649286066703343044607258260578917275793080832860143907106072426980165607961370593373727805457321599973277414748751024821506338325109693943323520502722943820396038421391191135454439820428327010205558859526271947121443876195088218167972230192239894709534609223796827283030224678573761749150469232527929849652669971724134139515505156)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [13738544065498457930364320006780606677332411392,332092512814081,85080409565402373451433240510618977289,419648862546344523773396738898832001057837354293374762746368148574,35569466310229545763935,696981373615767782922593417164850371118221,419648862546344523773619828040518198152403956835691717003460396390,3119749143249679667988829717863,1388480343036021192785715721248767862261100,30923261397104508964712211334832615245502501080703580267680705330970805637,236971303337042981392008582,30506893262560675186564740404757896,35434120585,464029343237514,464016995141003,3801475731665143180,36011575443127452583311,295006827147071980487460241,3909313615108523412,3909335605877949847,3909313611885725082,295010368921859365391844765,3909388382436476320,3909388382434510243,3909388385120896422,481642735682983,3909335605878343082,4017487970317321644,4017421996933465519,2720464469087765938,543190959211956,3909313615106950582,3909335605876377017,3549128999011894715,3693384937729836476,30108635386924524422591,553776128404623008636263273548982561077391512180278721,327677014590915,4536584933013066451912166444018519212796083914983545947590,538792912635336,464029343172041,538793987556810,4197618765567116749,3909388381899212238,3909388382436083152,3909388378676413906,295010370038993982719673811,295010370147111172987045332,261158675986180504375543253,309521317409705596817262038,253900693057180352771147223,3404994012745975258,3404994012746499549,551988125058527,309521021829217316309452258,309521021829358071515530723,20284846005062992234076530401068518,393660598142439,2792522055609632233,2792522055609697772,3404848873453012462,3404862071351166449,26861179837974454257140,26861179837989486642680,26861179837989486839291,340889142707708,393665700840957,2792563859868567038,464034445018623]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 39176872988155533868352120394715096866394151416780166455618882936166660046927174731409907258964657624852686720919443516763798390618978235719407730807934336796343353238982898288725374894644014548144846568658489029624102973668879285335996252849967886865471118900149915079423448345922401447721933736357475922227995132306125968935711286369913849530636513443551336791541682822196581608940442165526726115190739378983419581807808150013959356235109799247408616692732509663444613891694628654184465660564248158541510415922013748480716235087316244577820179209234604269617693960815484729359915134474224650966731338861829964259300475206752014095291745320960309331682490810799455878143604641015023449993981020261794788097564782880617452432009153508588869978580678194127489375022372256616795073082624102072737305352965358764377157729680817661760812737274010930077049668429539636541499379986611687728151230851797719649475293390946663983330342145068423885510571243004904770708939324456899866850352953785447024244497681089545749038012355692676609726564752743921521532271607163857030671624777202066857764070746259941069993124440037084675040087298707041311197940548593892691116505261916084223388211480417133928316422962182806044236502320227224308519424752809295619902736163881234010358320068916645352334847982556214224712449414688043476016146314724911881643036382011677205537610524333167263851955663387124813978558767814233484866884376774249142677398992299096761784078789340316813952596437763827012764112688880511265789833849770527009830815963486836714290528270797899500190297613985528269042311417711183861818606045514522187710010568881648206861106016143082390067863256300734908218331814509154130701018135537775089583450363688160602847849811764417204238224273366467567941463723386729781643800208512817129370274139277125764012271260412288684203801952643908925999436916585362058173261678169782116430477120743027381926836792164249505305382887411801756408724448708320292912610091938018682988678209880031450230621802040140611006297906480193527309866170597220540637832360583584550312223166177359667692866982860385260827293056953984299640925855454808954590430682716767600840958610221582641829314501189105505111304563919651688696210806001679744483323421567556755442231265943224491853265531431997920897031328005274004496585950215678791476759715308538634475477173188846506641628092917919602945647062682173383922881663220248981549822801594797426868174449517543326966807884525014848932670195082273596666105653409827813467991511330931365598865162581857233594183982916600634846843630179995938413165988234804731803759203769740645796038070433319209413730135546885406006340619720219832849372674371183344549654250996558901399888583308499404891511573754609226781321042090473050291943756977608643747541318104762106308917131250079908499506616124710217681799065981412979098607061392410208800176211951140067904712956084435267402762838732722782625752896470018777631872945045781139555566184319763087248254420362471499568453175944419432307398107622803913)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2720464469087962625,2720363298985625092,297428516934245598341318149,3188794843964261895,3404994014356588042,4629973125887444493,4629964329794422288,4629973128034928146,2900529283439937045,2900529283439543832,2900529283440002587,4630107279459370524,2900458905568953887,2900458905568560673,1584749446703605406305039697445,2900458905031951912,3332927624225506858,3404862067592545836,3188689285478368814,19960307789452598288942206801692208,3333066177724302898,3333066162690606644,3441027209422128693,4629977526081439288,20284846014734398791044142944175675,3404862071350642238,3404994014357571137,2900529274313131588,2900384138241263175,2900458905568822857,2900529274313000524,4017487970315486799,2792522048093439570,3441091004450424403,2720464454055380566,2792359320372528729,1862040760768021310176846825053,3441027207811515998,3440890868369671777,4629977527156754020,4629977527157016166,4629977526083012201,4629977526082487916,4629977527155181167,4629977527156229746,4629977523933955700,4629977523935004278,4017487967631132280,543192569824889,543192570939002,551988661929596,543220756858493,3441027209423046272,309517479982482315373725313,309521907705524752689809026,309521907705524744099874435,309517775202462693835425412,309517775202445088764479109,309517775130387494726551174,37783219778036588037767,309521907741557939702285960,20771663611648759644268030440982154,309521907741557948292220555,309513052259431098070615692,20771366387544971171058219896587918,3404994008987879057,3404994008987879059,3405128185109563028,3405128180814595733,265987294922175630145373846,265991427100947726281361047,212794558642941571084338840,265991427100947728428844697,251482546378114711788471962,268409573888082164520535707,268409573888073368427513500,17525487604537522976166258582242974,30108635455098540705440,267204780931709796950394531,267204780931648221076178598,30108635455098540312232,552017923557033,552013628589738,552013628655275,4630252431102330540,552017923622573,552017921394350,285334240503034159461451439,4269929250501969584,4269929247278515890,4269929250499741364,4305958048057804470,4233759698275681975,4630221644776752824,4269863279804303034,4269685155697149628,4269863279802074814,4269863276580849344,4269788517574788801,4269828108046452418,4269828109657065155,4269801711714322116,3188794838594635463,2540322667446683336,2540322671741650634,3693261792425297611,3188794843963344589,2468265085219915471,3765255598414251730,3765220414042162900,1584734938414475596268090967767,2900529273775867609,2900529274312738524,3765255604856702687,2139341748600321390945778550499,2900384138241001190,2900458905031689961,24794892297952102762219,24794892297939217598189,24795396701117885368047,223678138114639618760296178,223678138114762767284750069,281713661005989285024941816,280502669871779273676965625,309520136601859309996361466,251482546053851139497543419,251482546378114710714730236,280502669871783671723476733,2540322671742043902,3693261768534935296,3981522957050464001,3981509762910930690,2540126954376939269,135596509685301224903184765609305327369,223678138114762764062607116,27303361114260523239184,280502669871783687829604113,280502669691635288582145810,280501489100014571170842387,268413411711666180753934100,297427631382417280946882325,297428516934219210062251798,297428516826132819005359895,481642737190680,3981663682461058842,3981663689977644828,3981663682459223838,3981663689977251616,3981663689975416610,3945494130235164452,3945494157615580966,481642735617831,3945494137751357225,3945494137751422763,4017692487531317037,4017692479480088367,4017692487533479729,4017692479478253363,4017692487533152053,4017692476793898807,268409573888082166668019512,302259497161586142177216313,285334240503047360043435834,285332469507516692287604539,227304030166014491901708092,281713661005971689616754495,4143764709392566080,4215875087505737537,4143764709393024834,288967807336567047101925188,33945342142012089976646,230931693140550125918078793,3711348761387059018,288967807336567059718850379,4215751927169664844,269622632606906276981491535,269622632606972250363512658,269622632606972247679158101,309520136673969689182357334,309520136673916904034289495,302267762383909433500452696,3134819809297483610,3711348761386600283,3441091002302941020,3152834207538497374,3729294959841920863,4017542958513342304,208706645443425197485101806759327975266,3188924607005869923,2416695927988831702742238644068,32173914188796843181927,267204780931709796948559722,538793986377579,3981454772028721005,3981632903649838959,4629973128036501362,4630239236962797427,3981454775249946484,3981454775251781495,262354760872077488655484796,4414040056906139517,327677014460287,327661982074753,30830738376838321070445464707155842,393665163970435,340888605837188,464033908148101,3981632903651673991,3981393199377565577,267204779508510738827102093,3981632892912420751,3981646117386995600,3981659301863245713,4630186457182521234,3981632903652067220,3981632896133646230,4017696910007617431,4630190858450257816,4017696894975231897,3981632896135481243,4630186444297619356,3909309213839214495,3909335605341079458,3909388385120831397,3909388385120438184,3909388381897639851,464035518760876,233961733657485314798940380381366470574,3981659314748147631,4629946733313410994,4629973121592477620,4629977519638988727,4629964329795471290,4629964325499455421,4629973125888493504,4629973128035977153,3909335605339506627,3909335602118281157,3909388385118865352,4630177661089499081,3765255604858537932,3765464512067815374,3765460114021304272,3765460118317058002,3765460114019469268,32173914188804359440343,26861684241140236863450,4197726519855433692,4197862859297277918,4197832090420266975,4197832094176790496,4197792495115192289,4197862857148483555,4197862859295967205,4197726519854122983,4630212839019923432,4269924875272472553,4305962474826909674,4197814501453875179,4305953663701501932,4450068853925103597,543207871760366,4450033669553014767,543220755548144,4630243625345501169,543220756662258,194651372802360576362465271,194651372802360576362203132,393666774583293,310731423748865732751706111]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 10300284500841805560009471527020898758856394822605016984566183486114083041247278475841642787651562411963440904500551873734619594008003389851158427092848494452528492904444195336019201875007956826099020072851091853202256623076722710836548260469972262445255914523708394066779965555480634355167057638617562642688962361468881856073586002749352702375155614533416577766324429242126852898501982628977294307259160833889779355062035996760408172882545381036131240615434674279079955703527594832846119806021017073635433750092659599087153446210564035697810099797494646531580257523318548519697721454448374071609991010885780033871862137059505069174288265871725996702159233123461960703953791792430417208155185709609352739304192657617292684891442849772795775391161000826641778509478425837667754695052716280487829483308294841533924639864543191686481594362873864030429294408740457155614097771975246410337220042034358793042582195181797342052175659338039146115520165563865332977710213440421293050829108322747189826018528249564049220039587591138708707617796366920550896116746079843015731742273131019140162379389092931282951827716059626752706637539820034146294856802307015544723211841744725706182678817374496498247568803370189597017245218641303115723416280057071340861573563911008909835214583025866025073313437877271757404378283062914958715941556683907375674547791955813320012507516111815143489205682183465673436032459734031720711292303644467541313323945231466398879797780974015288619485040948887933320061621218692099683996543510450141815134143718304062261094361818032212710417047312360632986194869568738241245676394588723174359872147820378785747223631463688833877690713117065588217491489272893015895427350230525697481048868319380608974354459457290294304147568294237747872080346152048990342345551779619931664329356213446439129304036987831214523726869612148450626508968748341183598198453193518606315738542044745210707688279421116501644703336754932656200424922543613579539227067284000133598088122533410493789912359272777703234602281976575912340247355701421908069264960629209763752833878904184024332301889859530013101032044654759284497131789300349655123597347632576628098341320071873372091894502755322540420551729952632522126952269931346462305999236636454061950979041917242763654637861682587925756144713370705143831616417634457214643016804696874670450275303354289734781897485476175695546369639538748571970673306680709229701131488159673929478255200145194788915330282789818697014526066189721678999515615429028492634371296864578392022298032897838671900418559542321387830329653302875995998618190087362644852701323601227531132707213581148276619567401730161516356661058726201631399377556555833061835334626869275076924899951473161929721448892536360960190910729058286364580853500681586129478634465999766752616731760734054114252608973994389134641447040738309788206570588481335594703882396263994487719658674458336426971582121226870383010480984952573385519715432887936532905548103948157801471994085967339690407526461993923148912646531645930297012935575204647738932664314319756777988074452415694594313294369211861816256496511325271473683210139391488019990194463908935298219242893916102885591358185125390771749621874290599991611842844236042937861648920040808060762504920918468020018302988465920087421430839084106416789645801968981611889217470799964213542202339402244432727609378067633151790001388727645778977962745420543993209281330697561454318063455333508464543298462157261887177680670594891111566062233448772357754619361659438794215522860853781920552077342389836347679552404716724182294008641477338426488314647007757981837270857252386573825072829334148416978680370364427331237026929108121043879878243649659077734732158285835571535378055165320334402480636796779871879229375259438530077960561722387083923197837214522093332743085380383780903460276617901138951200025222260015124750)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [310712679785004512639502338,310712679712929322119514119,310712679784986916157442060,4630177654647834637,3909531339078780942,3332995813542217743,3333017807532869648,3333035391397414930,3333035376365029396,3333035391398725654,4630116081994844183,3909531336394426392,4630107283754338329,265991427100934532141828122,265991426992848141084936219,285334240503047353600985116,285334240394947768404559901,2476107382894164710101504378913,3333017803774773282,2900529273776130083,2900529283439806500,3333052994590623781,2900379739120748584,2900384137167259691,2900458903957948462,4017564951967123503,3296967002833045553,2468265085220177970,2468130931916425269,3333066177722992695,3693384924576106553,309520136673969680592422970,287759176700890805498824763,309519841453954130643535932,302267467199971058545215549,37783183744840985626686,3044796222642997311,2337513710559445538330243385409,288967807336567059718391874,252695900208876776013219909,252695900208876782455670856,252695900208841591641131083,3044734633616623693,3188920201175386191,3044734620731459665,3188920182920202323,3188920188289828949,3765464516362782807,3765464505623529561,3765464516363569243,3765464512065980509,4630226039601645662,4305953672291436639,4017666091199187041,4017666091201022051,4017648513778927716,4017666099254085734,4017666099254413416,4017666088514832490,4017666099252250732,4017630919443564653,4017630924275402862,4522139652303308911,3585298547746293872,144901349133823219849134191889670359156,3441156982128527477,3188924613448321142,3188933382429362296,3441152570391808122,3441152553748613244,3441152553747695742,3729418120178452608,4161781306925271169,4161763684406020227,4161781306925729924,35274102256442300450949,3441134978205763719,3441134978204649609,3441134961561651339,3441126189897173132,3441134978205567118,3441134961562568848,3441134959951038610,4233768524702369939,4305949251964782741,4305949273708513430,4305958076243986583,4305958076243527832,4305958061211142297,4305826106662471834,4305896488559986843,4305896475406649501,4305949273708054686,2436561007091750084027724613794,278081128469113808173680805,288960574339203587943450793,309521021829217316309977260,309521021829217317921048751,2139411874859382312565744093361,2535586537648440792181857601716,279293744088092273029695670,20284826289905448847676945359849656,1881862307326966142293371603137,253896560878381844193495236,253896560878381844193560775,295012731402221048802199754,2139384064841867621343999051982,2139384058200967646636986353873,309521022027578026697705683,297429992673582371053258966,19960169120815644304629995424499930,223668986602012023586572508,1176138826650601287772380999688698064324832,166828499292906827820227497280958908641,261150115507762287208286434,212689055726960237283932125160844871908,170160981231656687144048347234068351207,2060181287704068120257170524393,261158971134057100184602858,17526062023222714032383129681840364,261158970233207414619785455,2139414284445511014554293717235,2139414284445529079530338076916,2535569613867719950874770688247,6007936296322689013118205856074601666519199751995233061113,295009779653006064391702779,43391863758976586705698657600010506268485104348191524678715646,47610959019184140772946365302515816019775119268447792071624960,267204928253599367701547267,51427118040398589715041561140555049897755846350331437547931918,1214212565989171578701219768366209109215504,571738715348881167390413556215884902451212966296996113,295010370038774063212284180,19797810808792143845019493331159319,28041321078955369515291,287757109908769475543451934,20771623968550035493797628031813920,2535598631334360073257549318434,2535603468218824695829374126371,20771663611648611601989458031823141,3332927624225507624,295010368723722972020099371,170161468177813165923924059079623657775,288967954964510066754930992,15165900695090572202071140444275536405828618547,35273904049691459275060,25476598186909184560250470242634038,295010370146974803480037688,20771544684762912596447036462614845,3723985993964836054261940635967,19229913211965446164157943740516675,1039988658739599455427158204294830685636935,309517774391616823043770698,2079954477524385385892320921933,28272923431335051363454388257617599478978073364301753878685949522482743631,20771663609228546569633141534509393,2535603468218752640433017276754,34536322565486465272148,34536232504485276043606,11419342826653051267887532238575831983011678559,297429992673586770173774178,2347304792507642404501835008360,4269685155697150314,18733469952116583471795121380267018381922290027,2178967919116730649118830905711,148219307371725046228176305033757542769,126955472542069346786373882226288511346,2535552680641041085551484881270,2179035627816958242905461049722,309520136169463166354868603,227316080436573298571631918611824429437,265991427100947724402313598,12982049528298380028404998834243974,19960030464274294592935722260121996,186104982232517322365671068917446625678,208701371739604289151116393565360376208,1916577303738237712725997696316850756929937,1465838286044301806773513767324,2535567196014765604528758213024,4449939106989623713,20771663582629964478425108410550691,12489457272583550074175723276909843560140523940,2535603467923100116571523140007,2535603467923172352289665993129,35124870803259837335981,2198842661361722366229431208369,163513948826649093879038051512514005428,1245246168678792310394186637842891698375806917010049462,9946829340583293572720397065254828850918607288,1415609874028403744794543694605738968373351018428196588622641368361320802779843026,295012729672812405223934425,284125609867331494414272988,309517479982480116350470621,553776128404535888374720110061097327928457657355520478,30993413601521029019040276230556127,35273453658931121900001,30844685631846404901347,3333035391397415397,421292558537987720454705485133321195675251986615132165632480954856,43391863729036628646624729788226422417982298515902117875993067,14273816436651943170311017570728058301887465964,281707020430324315832633839,13738544065495780246155582180547462574132316657,43391863758973663033374398639466399671605012935720615237044724,33945288105411483814390,1039986664816476081606465686439533661014520,3855733166106126406312405457821521469429077083229451916510239505435135]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 691879852871767564815568080889538061533670663229787341921236762743699457124513207224439407068210639055528711818348763933882422790291245376677892284750899013777879120533454426941267282077503995404829321890355688567079941571799610207716642696586298923108643548730598956174954522154553727778365284771883192729455783224223486939195247020728400228385123378705718102936665262420890398382654530685972229541110671989155561459629730196500624674519750407760252232514081385023249701116035509396652898749188480528685298312679450066375373494989359507772621149024529583287010627955354400548710435905845754797343906952553043878163120575938351560544068997292507474833022900087852280106085998344858332994044012431548346823646925799511648260857743367765695235896958684923594625712927764971543615404134744062414398865988034275919654262633625499799580555465467843042795188961984806779883450377053274858386962863494839744690909970095301109212063657714775215013991934655170946529226505292324912171882689595120142186176677233461296566604239994144357181110611131561831679375785312399886778576442407881617947673535392929334149152539002098273028600502560231446289199712849041188609684899982918721658071860094487913171139606790317303710876306844279270465745532316989604835691329362898972149787906839468305981604056820938919941378239830438678106501934461194616914074745448035609023634980720765529157285316140478306681202137160408351908827008139609026692641313041158747513034501661554226568223080617337614799953590890736099135614759555002021764686703045961055108581210921042855199362148474344540526483235268121657825808345498948914349555249532645381379585578047329454102681647240158103677067929596437404139750677909331449342698301590408117216144975828305771739446280415242002887718570905465320486053078448313604846041707010632044040144045697895635369261752539131469386256413734133990232600686970732268947883871989802651849833655589184758852497447229747190274803171620486810768637163545597153056707049414378623618306150077803343864057202125243107410800951295364554440999780473376848625747740081582562671209061136569127915892595864908208546669083939219835911300519842667991646207541268823194934739246077884694618931432633919522889651095656933849803560185499899553653306818283103987724619530676854880486676891500447321060400871329156972109356394973152893501793425365095582692158370447346648003042925798991918623871638135156923892029953738575376534567275991960899162798033713102594951816260913916632479157646126391064585166835712124382892777811615159244617128437593309288436948991227173434075279819202399940508368418842690940534028162384335166091918095501781538654452455009028396222015524016080549888691204304083025875227511335894070145694275035348938772885088290963945310418481965644595758951492264846780479642775305994067654909427238830356488044615573059733856930428651995922155893441179765228937142715289688226358354442570380960839676987359059002400020299917987004061384546179906754880583624557594584290626658787886600671178956065564830830548322176046633047224406244221527055574554179202456620107695388238956578408457084606188394435720229051240890671191924644030876926238092785771281680036343350346732297325698875230627770290471581871644360471096095027790074185326426988893078690695587331907813424062923318101000909381813333449694848676724425351342799218000726621379814966607019946139000018347183632196314622958800895257397341176470130044278846199794094539817181488288394790033771693606605500068018457314224020336867672803994472043411941875130059900623744581619716510788526271451327106788)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [43391863758973663033374409273533754866175816211264464495233701,5174258722091645408826415826932992786457940668004021226150,332092513110695,340888606001832,2337443590205144230533671570202,14511035180390540153357883005363280895566740986841709101434766931465566110083881290591,287123064924724094276169424281807768418,13738544065495780246160418474175794440569506663,297428516934113639766051688,2060145016977928338897092758377,3141197484412541467738419556925195239003712495452515265534901650639821,26611640623529107078737551063010254,13738544073474069125600190647202798552849468368,233958488471912458624851263858265607124,19148902437564278814242887327304668,25257482230570643927702893994833105215691928407119580541807752033853270818759209962495]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 88529793350409214421354332339726055102597952732787448188813740362656327126468305017827730624307904101410006393414385891940145742996970804158047523510403723574959659363947119260796847804847211574436622672914510394258425725393245155709249338834765859492204161196914907505210351126036628778006927225284734110318313942165908898018680928575829377704255993955545662625687659584441582843736141285555486244514789648318557986837600596891279123411814791915799563945326021917278234667852693733015337515488857040152156361240947894035262058572853516442924282673072376710008702896083339946054477049654492000346352062879704129157893477114802108448594645672662449228392972040719116728397178755974989056521507164249807195504676209786294970804691546743166488302814432771507203024170108014213652319639750583342366376636052113952023527942691558062137467497499174122321297960431276144816593318867062475393649292940849513505501966248184900216907124537568862563843968831440891154087530311530845503037328602432095700571999645743240654510863579604059700106316875773861768568703392954670713002220664381015244534738075431973321328864262767233960608347262264995186584735437431677850484488945929985685841309000190639563059028193183818380961464410771056250650436185207324676423883019541205814886698178197541245432354147148982446949164113454787665338062077494538112845276175874836448536056284851399657091209859141247261682810435984063239589917157660924373880538850976903351811973136756976554081653915548411930463184222982122570785128283220826898770988016102601793758481038037072510266073620364243801933904897248090497177904603925641701479489283439869619646842322227281233920528077315655237159986524852510195302581363455359769285892515309051337226740681338456211238470656549992521767853865640606765948700572243963685026049861225537103598010731331375653950283750000501918141340356675350853283916941275884550041950295246525964552757668781925686006491387110409075510509183432845629778636136140114135921385493874039672490432715229042847671691192268610977284147997178687182149271595442648110020927871825765310398561597235358204914284281889546575489141366423593602174755330700590852969682840872887081320971696989111781763797137473380197556809391999796812435630563523542368714475127882271002468039957788638855178670545832331808793315248223353761546866641831107427741528756836195912160188213940629752376669330796800811134961916691182247121192436625370063044945895050849683374034998210634849623404069429414701054438694039248819656336481429972451990348205557887238246378608722093261399293097481667286650617936167404037231861399900622448489200877977707607705672359606335056288570982782452945852289629877588721012541441200604056694655409759843376677183578726667689163881511812986638893104183938196321859224013992)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [85080734083956028188793194526219586610,383446958546452815886037543569969391752234244578578530001607904410,28558900509164714169729300489096418,35274372424055123103034,383446958546452815886037543569970040819056958373361671584249990518,3141197484412541470734864181154047673148533229955610909478359281356217,285332469507463889959439822,76335834901509127895362538123763427504384306513746194075405777,17309799255065985949955685119792945128087774666046539054877900736417790378629926764089297349750766096473440996194052418992665855273651711]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 263312688512220633888365876342825198102172299959095047772247488151498500006974127095260082851618793663004918296944743726380595864135419928399620778354563262311289523632141619270287928531133665010260468076122061187498863994275542415605587246832458868568856201213578208911344148721152332021959731333544493520202539360225506780139249758131770180489867308679750016368687789492218271144602178119872961745489401727814971598583080207082076098715545862481929154526633459690730981365353574849797025938594410835272126278829646083804748092767691832593555446644869019806294903101217647576724179893666036226002764173508382036518011510701232114088665392723367797534633876376416410816024414126822269754872666147053528071313339590589324918438276476981190274434521619180576807769539109865386235913436909935524898319043563682106849654188393897333849517831740816220227133159672819522725885798481736629764120075811786423982810128419649052213644140050741462284725276927641029479140717450227692310614296810593764967980165353962731901001402572535979679049040104655521118492932266247183581113360866608388926610666938124929586122155687165808885515755959213628717075607659943086282860833275960944323645663711323842756014223846421317350306883093186540330717923692242715240503983620416896275319444395813085080468728346453586176186893187898745084750654928613362628186198637935503589894765960009188837680060179220275756715982101259987970240219802995238484740933968812027958076256861677428280803296975331653026727861787665338677108548887440257147109674225141268592171104705873441137304132414476174432761533909065495072128561396724670169806194641296711422588591232329842544453678102218814652622526313607276367402359365958484275264478317309896748582147957577413866709425286826479139864091118199272160526403401496011658168582330477806969740971971841737198403256431991565234547774723191844223550743260807369619617252606572494223950906806906398193985247332451831918645742506492616599626552975991267532852291299208898952391506522607716773526235198680721495627937990227031203000072093487356344517549967893907446710157772316782276265566015960312422024565874685752458693514522561944302265525234345868173411556091372643147358201574058766101472900724867521463985501781230198994135254650159526847429841163562380081237288146605863839229009273106365482467968020867816784528588890219253208567524483188149755917571617233826572839513122677161644982329266139054516560814016623441293623082057140667538072450627117339398052991007538138867764301386730453388089845307839379247046846446609098676189105876133842228120412524207521055954176308317801515033597191091217336499886850157467948675505681040559999351812219359099862908168779033617541107234385325429413924362167721948851726487427534696807337544096901071072692889748044010021532050118409877174600600290148733162876)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3723878399419406515654096604728,46807490056940041001713567330318529266630156808908510352297627,2297877871589615669211180846748,28558900509164714133691718383455941,24407338781228873671429814503356714493177740451656425427570614400350342970,3367337155829680722555200917308,2060145021258005555851467181885,355470166705394472074649428805666858956381519611681681304302571326,41182323918180517017754531911257323839514269399441981634432832,27747831922914379166236754385325891,28558900489821163078004112544550725,2254113484646101083546334440602290145611593,1203363411144443282389293368076417704152913,3723878398829110705291095986002,2535530924107241687664913043284,1393954103679779698685740509165739033644889,10304702164991478653268008168607579,1862040760769246302469631135581,3783299521305050677263134084958,19148912316904749350100104012779359,1214212565583473854519653259819621440048992,295012730825764712262684514,253228318989209752806616308317693300584,227304325025605711818477418,139582773647307166123072249124260756808947792236399,215211524946524076824809328,35758000829346584402576734897570919363310357845173461744144248,2535528504486444589916928036729,2535528504485831964019036934010,309520136601788924071300987,267203747914057069894881149,178940502614072778361294719,18743006656268116523824427928145794,67265336472958155883577662543145406840627269281911014179669375353464093621288541711907105916810874767,3763492480381300654491941326739,4305947072536498068,4169488446050004713983294328726,2750219008124060478790391238940939563601927371590144983320054819377052,189990833758070573383714507328236470200195966224546821090318545878633615118080603847053215,2149291208982562845188321857441,20771524945431133092949891904720802,128623563351684304423847698988058668094094846775206,2535586537500866839592181190567,2416686253778423729694073835433,5709649634590590866137211279969311724025728938,93547078084425386124579238983620977641053162786734,85080896402660028639841881043818794929,28883300220580992939543570423107506,1366659066207492733503746379583384257023924,2436519902286258062873483038646,297427631382437072156184504,2079918205322091903617055215546,30505962323187913631267886192152507,1214212565989171578701367990889923564490685,696978715159895100069745281147934830776254,1176138828435552370517083667885555387748288,80753496706205384681966236418024308999309815828441,2476107376105762890976389386202,166173459780890634394043350048433983456,3370302724008214859583341572802723172101486402668357738853180788756463,1018639348454877440372223881594005365565641925027536193805023643491687571989398146369536446463]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 32460435354912252500413352483605308742450202073219731996503188457580970136085654506403665712356901980000552360621736713477566423357227495922426221613886340917220203836061598035782446188988293999989714464806973978164843864726366527326188439067294369862109355560965602765314014568852535378596042072865270253007228137653740917827130102729735114900787807976799235325137333776044693555575169459433509770336586878830826325666167255082110512257171281903966836810438352157678994074206336703467800905783682226728663128322411326413872214271348941885502340114512154868010790589686149552290798309425576187283634279961136061664370313791990916266799872615885897833428713745242897293914831689453234052349524659311641959687292539858605098715260265239672554335599614955884067100110949079686560524713590166913831208226980495442813354707030447202170319435968291267224019052476226949412650236408261495237565629030842304776878065944372215072842255951379439716848789718668233199873581572912955969767386670630784550668158509686182136075196130209446034438470461261054563014838624610939347713607732613436188911925369200481469544983228139148311464781857353492943752181571475154408364321320907196288878017307207752292202511047370895955198057636559608079441127067282498791726268011979749041887406349627819619848099437163519471716580090999930023668936602397281122248929379839865285627263754117632951415251849239491697083601501387926372198120660142386986687904187940830016223414509459315989793031508621334626274619697523732952540213331796299966259247827116245471909612238311870836713601320872674077068177408346797373175167206534700592090636515024926925980339557179612197940234087441350218270946244684509261246503125213424777126133259354816014420847738969519694168949800963300506978557603526583776535677864983505164063833856681887954329389128748650188658606595470554597131343439396903704386883759161509133575251427064348425489403108606294652708436844648747191688679072164926071362217811976958057847836808839102936656658037125031970032797506068235711528712938669617554345516956673444570500739631542476650280854501958255983413988994093261773834124839018890103911171807173542448119422178608653206648817532680277332107729425876688542748819872696642441804000093874173491377061063108668082879967319433026857843924195435399100135054765397168508575027097582769817448402078728578148724927758775820551922998949234493288354941122646320420182866600226863941790918837982645997752516016884962817832188528079796869322564308332414276699415559627905980024069918682137290392831057873999747215361210114920749873562527623849142911485253702121572855140665940152067025456466743613737913678648757849449592898923036022807496443074977653193234863875206421739720644403686206286546663431398488247580228396040463261715196111242337799094961286839060480677087224553802532028658094593091377312323435802068210027978850961727604040787383348492619766703191196377582515151103904477708784497551676338877610354934804976652066614295624294697646702892)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [288967364398536516628861000,278081128271184132114960457,2060145019929479540642561937620,20365975771641299059039754670264563,2535598632218290407782499504378,5419458011553860015738316908873920054412603579804575977879,421293562874259397475091878394047450560189271933436360860033995234,20771049445882908250351186981179878,421299588891925368688625226104719723797186264685893674046430401023]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 33087226716546350538905581155052377131228498860306403943532159395207078177899200272859540573541157233346955859436345804575653985867463230012342140515894012871666831076789782267515908221308645203934895742918749253675878777605348540026329673716640207914713035144059644293985136796383726757637021206916398367948801641743820335492244309718695941959268066409120228732032404156941581348623287090643319989999420978042714012853887354898404089553549346680167664744337837419161074407796690120450371833355392598236749984425724131720289560086851335890446616956190519118805273157734570079916445630733184338660796430298994192355255430380420827284350124947964434306846675612499128508070176945052770828929088086879933412172819662041195966429796147770485412576468080762346251728779696989273918228451206632358832646725824385461952546016626762427323523766250979946606765917974350463373177885166321811472094457814519204009143129857381578432139156054097654455361951277617357087961474263504719002978509445555400442646256965424745503168029591572664138011483963275546836643930664187507934873089592146936543137858687181943838133838014996905522404490691472149950993561014763236005748843688199300365454168340486349660757272703591834178366322526886341941493180670949443519579258756737209782196037071272139211448973935573392691824283058320633826397829435013505425984204069234472165133889521996985199309077117769498695898469626189404254217037869991882890097340212679170784301558845598220470417027924955333283930227674156562483773482660875291659053515176029243078769370904578114916780814442343947086197049789239717325611970512618644327278005042103696196150184488335683784937847021097962742435399302164742507934887838559046504095430843987351899979197103818224655886593076751515945350130455923697388935571679754939871816206801888339619401521402657085475682532044161932611281224984015601616449943689497591732909856829446696598442235473787017809907005629394670511068801991792007778746622083904676017822709184490831548885085596877919485472780097654638771057499536209187849356952364280449802611884293492221926778263714436645110078839181032133031789345070399606770594252674931931072071784044633651927651744544845572997856576604756002268102460664379957077580025870903181604815840217445535863822219479396250216481099988302980958096095079235407150374628517678072006517700076877409796087460282658488076487989924402023853716221954440099887197315854284971086838136621290917693280724462987866232079470827547656469840556188416510059243775058927730477056569460448796388407120709356993559649124897793404234200916467066361705195754217663152940856712626523862804828432901525792927893590575069779247356736690143525539941934289556964648686114709487741278943651173035113301958840591690807396023791120770865136339825031459057650813342993348352269727973852)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [14280401093487353615476236424335949,250273620558495683493515944,26122913731888301888266,2179001770810855476200010044176,2416724941175538743136236753773,4536557994614887081589316570536194701034316689577158824871,24296641134898850774513305218445654575051792900440582840836421015778546615,1371087809090345527126493288352119996354504232095403340103690382784155349347128278,1393932171173965074093178818300753610560483,19482031767178800026601,227297536119247087384548331,528636634548813035481225395937200167905955736209332499448592048000484937358816035607066587446479378207743]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 49255112410412137948967312054307003190739215756017808816135442393634760865387836219173124465235154215637451181280914624854047466376238606125709546368142640616406338282937737861463682113086133163858776372458319645151286481809130302791345557069472295380135387141551191368993539293269854168552308587085544976795472104996999732949914042382716622640084564118906847316846067960907867476970364474208769967671437537256072346742813300213827420768389386038450946058387537737917160858697599029759325378971323629682462992664958941889009895090397586158323262895005550491634791840626899063350236456593421119742298571857740728774152267762440068762801248137092049410708549188914663609815620209837208890297753263251342938166130207040433298102417519980699345228515414430353425634886240113062910032297490912098216285567428627419584325059459096517711297050586729225508245541281923085390996250113665692336492787595445106576126811048013890537404405401694622847367245353175551671153697610438588998744920094587667787702733539531115215054492376011514436731453017322959644684225231686084129627020979839057102252877875383241452421391203849582019995588230646372433701918207177935845893430311878380189967952691788581941365830195049012834020000567589370951609025691916242713770299352472878742516137758601581399029118528465913376871124344036512284140524196439267440332757411868470148553950307710754387177857676038577138067433664070976142769763072305503632285989096068382073671041054857081418317127412229479002271423754543027079709865620403689445846011559771688732518298866606441498768774729364551901385089257308857348709923588268250654873782130587786350543401049975828002913711944972582757670945456393202938270052007055802181752983153400284319491424532519550081935997446383810643415040150688222632117565452804187345201462132861110783488031635942775281165135583253220434819665693189450435121368223099384829044164102380135497037263669021485498327180562864698089126313389687671543467969339038084782674766897447037363404419242983535469881092615763961737058221179407991587849359618708236977823837951599205303007490742804483294339119890643118607324756135045656483415344623631515179133917661876977132728409528154442901448183153798445558054928409169750969391046577526310772135413493420058506892621169859465205289732853881178286915779974726582418121273191067151053702626941352339637576733178066037774102688738772707449474195989246959611983115589361042773417589924245719021301136954486659236652277590349993840637009824449895844251070432008229922055809302817279979044165647308599222658965331212449927153794498752144671517697556521995562798055253900989003943920703483020184257545495318677158258863070010944199771920870000456625249662158850555299899419106750305570146526284361956442896550099868864448683197449263017688621698563067227052159916112902169924381236650193344710)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [103025880053405860488183296983315666221,297431911243254758980146478,2535530924109241540995827782982,15416493375809273989673173392971079,696981374021653698172928871821921461392848,4536534043889958041123844274032674335705291655576067429841,553776128404623008636263273548982561077391512180282834,37163409532099194703223037868566698211790939722502144887543258,37163286887556767676442992763143371840042465416910153407976923,6735543811396081613467667966744103789863392736,5581013406567817028299425896756138516342557341309386361080182663992812,281630338667756743578351879232702775936094845139597744024020005724033093663886641918413681247877878623522255102605551593819919871]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2487373226947517808793188228238236130402679114160671197679056902040191801606126147399751947679975083418306823391190997650537394583490163474068217867529507733297969671150070178929304673095310815550247379935011773512506629639777117437523380096209239257699209636825439171565056421151031260905369576691327872244408410164168874565609937185453134227488275806752571666323608869936029511840044552440131225857395025985667531774295139601040599949391459794402501166982532069462576127286325917618584845768494917435705001057949513785317744854836190555260944893014885473859354888373311045381451801263713336608293819497342487195023476652662874165297831317980999170673991988582552512947707334788937504523634209527353806856100344005273559453964503472917141029273804622780888283943667469008241493836748305833177158105024059097266446000343718043045477391846323075185984024261732144442307862500319646688765255192689487854778593631367344259051132641082513238483310567454069414531278807398013629433208993682342757322596814925336391010030389066191943512792691863538307043085419591759346020310549688062805997559504485025231599092809886889818151969132477283469090676532235003161156327981139129758935564163978321024860245878010246777856477115787334655909156628501725731563026467623606261121935238928800394457149857677396472127944027215981358926795623338450903967836068158915513538167647386662675674226858194028302860925481111688174636273328709260185005551003601543294492027586245146795958773804509968495763580244305882777760286624387519543580728568041142103146294526719692825350674155385544370699478470737089210625594610481909040749150907067888025610770521685062355644298221713372426199869441519217787456939442297765388213251230613216586830026206236971078264453035622802984014952678286005066183534223444087704386031507770388122425201592739699755568355606302853864932459555623239651391679346078102492935557675898675155392031113578661792177818175797520591333719584202537109611907075685729988342672804893111558406030961905624597654727526544751919251745753464456871046774023049784232700300730077376345191637206312857111189340892270738466577353835409750208517967718528301154576991384330353284099029109713585763245015721354611833765796674794846475952094793082390855188873079597611695830471861112830767989637001268239696497959219613045425076272907202614233891553139779892954264350208973044788746614285956013192142562338731572637867617223171597010362566532457318306519166701669246741694392891837497942822234931218132206762060326151711335767461190498950118072028703472060563321546715893211948930203329351539551470639630453229787378403956292425810707909659474067430828168549244806859947433703410809884545903886282603716891272124959254704130208916068046634661181191241470702180635540802174065500357952936280631451915834565887118306459948)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [304443655321358878286191576622398549774700171260304211427849590453,696982703574168036743981425088598362347239,1862074615857860480610784925416,304444258045737096779083175726428113964083943435210838474049902379,3783299521305122719465619838767,28558900489821163060016111441401742,28558900489821163078034907997394831,696981373615817339210677008224256149936018,233955243335930953367348563525986178968,553776128404535888374720110061097327928464254425290682,20430894828798139195349410396543229387770610652040946129874459295576676303,696981373615767816776353793599939138967513,233957190397734095791747765663678093274,20430894828798139195349410396543229384447540662578656447614941644875814877,28558900526089675608296515554826206,2060145019929407421476946597855,21370728952051382609312469858886213530418552057261771890950447526946967628848625539044,138848231397043693533617085046042226249055836559336,580900272021273290014112878256189505050434883352646376779592161262,1053659382772812434479852833958878495471906117802317813,433450629887982120498347564718053517741696141994151180343347197007119965169337767914092248676953196367735007035709439]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 44458647927361093343707689450969667937378446873943802367835471764166975845406608665335055749125221321440389271178951011090202012365137380235724413254098385394681015051788630778148643588371740604025989233291599894340632863199836993523125043910723100049531731047867760322112925566288654295881837898944018585780093520287183172820065194650975275451635920695201929159067232712862996323737486495806190534325518810251299888677469676012838070199861226827636882384501173663153424667586831059580916846559544815436766097251988345933469852390700821131169176294564282254414747984932893157212303544671299374190204696524066372709031800794987698043515898164319181212433328857600831722116783568482364373841822308047422462540654563038251599101164964479380837093107891745789529856600992683724071282436989419228088503642032269485818389972614374374213177510759404930965139167176440045480063085264136640085653834767118385246756251156135996702192691902572370833585505241989711550518116572004598228784800760231576374786128315050471537278762668485240514514887605761682437440547481243595642994231440859536570265026903331936000389824072888423943558937947703473147208864763874269298456357802128424751964827343651622261985122332551050663614670891909720812200956112972463074395741521580836145212954024036807395242202164103638834771279227277301301590124431440505604028075451033633509781230288615602552329919208223744109062765423071253324795960495472402608273316267988931078313498438783701200141167477222662285563191260629634119042085362006364097518119437110402351418321868903238507774904687362459598419630721694387236457308866228105578568975691755382134839901654697393186092557914936724893052039645956361895471401181791872573829202675596933193970950044073547078656733116824114238654458774891875535190104012337929391330070547261969423122866137235254920573810768051481382214650107452816534075856753495421869327583605164450448156714860719688711134282323506357970404955062352638169075191572201049873907230670362029865514598343587621653756988344189379669441376358796496470610652435364922891546489380974482676196948907008649980662482884959223757157923202256060710967790347369938277810477710452306914311289174868571191025550847534335437450804524323726655594653073595741884106943518216168073875190877554004468989717080871630867554027914141207139382012529262967160892861954287919057405945102560384324818742511431517816269518705533202084931039501286367156226519020860161484084665802496734654021947345663282933068991206837136443630330913069286664583025849847041142052405330085620529176086632405408605387781877206786453507607224427936224809207762553574141457106502992676377323229385096121889737492390757831992310329825926804253616171418039678326161837614969936216755156947661049655023329952955183149528699947758077844639158390557530398533657789710903928893023465638364694078559612)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2494005716406022850994801073796780930394145659482065592038663838423272,1881862310573683169057360009450,81488440516912331826547758967668107009205654575343,282921554708838226303342832,309521907597407550073166065,3387273556539072474077889091828,20771505126306263556753721259874551,309521317247553995839920377,3060294170850303987673142155514,658863765047480833564429114803056401864956,1677034467512700373543152785162905922918654,2436547709794907636436384307455,27586226269962689858565979925829891,302267613945190943207282948,3451274714274848866072550105936756535808051944268457272035954582280454,3451284598550832845493096748162520989935798103784697866298322124724487,2535603468218554270910697527560,2198774960039219646396269222154,20771663597138697861373962836728081,34536322565486463113491,170159196122080137613480484889288038678,3367337155829698736960152656152,20771663611641675229852597520718106,2535598632220308038011507202331,3387157494051966757516339894556,144231542195280534395630971005241448740,17606389428134830858890051387447590,36454765969963087649064,2476148492572930182280358287657,2179035620733156281831045224747,309521317301526822622419244,9679155044045136116434819746128889754409294134,2535588959632312931289871178040,83086567571731045599917705295989594425,28558900518836120690575755157494081,19482031696802539788610,1366659066207492733503746379576787187259715,696981373615817339214071695524770775619908,1897347483657554012704685198033358532000519674472252601798736683008331490139593038,9367750238351931961673881515684724932446988650798666111315,10304702164991478365028828407683412,2535569614457565370476894116181,30992789678531565876379088396998998,2060145019929353439854069307736,114737691882038942499511123993601401563862595950940,37163385012170540804486933999496181011657798426306724692941149,231611346660232046632879391635016169391085330242024518129682412794057236863330,3367337155829680722554127014243,2535528504486714880661361875300,34388009956585592346982,10660888785588778901054776067967741510870915435,28272478503350565766937743411041592414799375877215907328532536725613336975,28188894899585663490449,5709671415985387095433842538950714818587941266,18824235340775347997534425465772441,265995558306801545015482780,571738715348875719547525443117660445912095893777471902,5709671415985387095433838554381930699774810529,696978715159776246944607985985818578573730,128620530134518711471289370543784583762366868347300,20771366353693719840076122569890224,3763491271455481050865130690993,2535603468217977810164298766770,309519841453951931620284851,18596551996449538070968,2535603466890064579184571406780,5709649635920062250831325753470316844272998846,3451274713670751359876818716042297532185113746194090234950154981923263,85080896363045947382709650666073938369,34536232504480978459075,658865096222756308742818521451897983490500,2535567194687464722361937254854,20771663601974991489778396503759305,696978715159984231752868976417513757759947,302266581756288517379807692,9817835193146799265425077967018446,20771534832029731627527569276623312,170161468306633891232992272972762733009,102314928117172765154336683786472114406683960826323,309521021829408666232445396,20771534851374907582130056791611863,212794558606782999480818137,1128483881385618805554069287878209042692444519894800867,691534197289090753966468613810650333436395,2535528504486444453575875582444,981833884092670251245529605698174134234796659550476787,3109858921119466429900986964468,43391863752987352326801686071325089950685748297752241466956278,20284588605422479766244762825153016,309521022099644417903712762,1393958758574309570372942132594060905372159]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 5693891935320713894478775398837403470231323965171890422330830161638030666835941434227320863726013239923964193897552671722205302484862662199218976062313533067119678817923307568097155521819270153870491085146570278323265893572302763341654609807337964933132057010337635956095075775034308682446875271837358597081759128991435154890017764449054216758389028932899126720395497037661727842364956592592772082369130426746321576645220845189020344901501189627901949965644764551927735523049408956738798442531435677568475746695843518900460918441372236757367515631544636147174786266555703006667990075056095022130414126554518308074748205132257320813185384035886734968476281512474963608637818341417434515746641872137493633474780498129230067270005633507313983466625940680696093764636717249549435992767984379637739321359953060718900815597761679710784110504689665420763293316798020557807165840693023750747920610871418048542496489756089339137000987990303197594398383164620309092432119174218712516565146634961047213570661338444110795422661293819093327646443736006788675533655530299792913288977998150721639731640233237771906744938911851284330789771067377416645978996514190895962267021278918001812895787044060157856426714332374601666528145343685412466385260642348224421946413598776267337506294794742743872171303958373669947506954984900275020742520134453527100524274337919092060449277878043700515671573155066274544246058255994054627293947417704431051087314873316183776070446727001673711809849840309978034251280628900077045057643440466900143693544556548517684872985598951474809422950855094148978353623537393998716890948237760908931190944352972375846977302923639062938727897144626890052087948098917764482363095635738771296221165987984037680782974088558765404448641088003624404157258631423162417294081532660604511942093852604260755663712957572740106177060291227846154298679600279769514243378670011042681714935084796157942217067211944699621629192557838937171419776788387967598189381771589670032339492994291095336077406595010785740890122006517625485948309528669252384250606046051114983939452403610629858763096886850641342127921222643948059551169571564663278959422119342302171946999401135412887319375676426411163090640339976099885798522409740212224852853668114649311899744520606998612352432933084440125142931108347500150861975163236888573583939893238671166687402861405113131009277709347478525894416082863634934675350994336458830504543432818254072075225550478053268029614456192263993010632463472536274181336351413171488182128510761652276301460284280338902206325829155433610050462654582521540985286905685561195307729874825648610267306001938014266529008774703267141931974956183174455730911703795698165908921815801270651314133733591575182543627772506607131738885939501365686371143950273541598094738879646231689657667076748918449745368905642149027475849551001330406612047379905644748773590984021993384147883295582019265543426014126616468591855674230923671167255632958008061167063252796002434102451587674005175492461142324058337205106580274544066197490070590134094214752466002286909680813816893773489179535884243355472736653787990158552531771857394393230678404)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [170160981271278016495393566037111691776,20771604159077386513540159051192840,34536322565478410050057,28558890605644399850649522950134291,11419342833299028947884925535744638070156745237,5575845163397378747639656463807911355879119400,3451236855214764910699055229704615604910846573932431293275273245514281,85080896363042316620249683705732291115,1916614522040920727313632339872769125571120,30506011840789780536712618435172915,2139341745502133229442694797878,6866346351972768839476850896023021729844276401777173748283,93546720629981966760006938847089824081539987692116,16999723899307348188425108527750714310325923321283860682186905577591057406746562058850,15879981794533840368576797056352653936840825447,16714448743360997212434284463807080,11749232539855908923041878005420082000839341566860276153103368865103575263975594288882475527068284,67599625049381822311367200935192544897748104043133,3404994014357117568,4305962470803561089,4305953665045813890,37163605718472304525826068781274150802266203675623873394956931,319167042423459687065508484,14168612792238378769032,362053189270861171660033188420836081646667981085658126163850484361,28927161102461859158666,295012729708867590521510539,31878297830102413662862,34241048387993196059279,362048166412516286930419476570086998662097646182110909099233696400,36012007788691680156305,215211524550057768519096978,295006827147074182463675027,1881881654272096603468232809111,2535567196311606924750318099098,265981981647278481251654304,302267466641313578116733601,297431761831604795537119906,253904972629681872006568611,253896560373899528607062692,215211523379097668630272679,2535513989996182022297066822312,2476039666224727578467227294377,268403669200385184256383658,413471373767621662277950123,309521315283707463119887020,3723985993964836027870440348333,3486193907448782356449415977646,2139411868069124898237791001263,2436527156283483226676721900208,3109852877228238113106425731761,2812711000025158366473415711410,10385831797357913579243797868075699,3367459261470054914375728945844,3486192700884326153643471723189,28272869465360356568420183720372740146168136267605127748145219841609358006,3367459261470054914369285413559,1938379301730730291534909586351020142910136,28559781940611000341638938524408505,85080409565408418375607106258709666490,28558890586300848794992708804336315,15497494193489716553466154861615804,27748544975167638985794910595898045,22717893338930337202840706654821054,28559227342262408222011327688759999,20771604146999492466574563649804992,126951497169979990430404704166650469057,213351235726747031175855210111131638466,696981374021653698173075923343752974621379,696978715322273223978433265445834385414852,84415389731118311823644582324145380038,148219307371725046228104183661603019463,696981373615767781712782153834683137940168,658863766751341904067402171331178494745289,696982702843813124129501373055510598441674,166828499292906827820281540474875927243,85080734083962077540762162490191436492,1176138825676867330785133067982715604196054,12385885282986223177699065431499247000377823233923914182824547860277139072475233442519,11419310151569972006240404144317350303599647448,37163286887556767676464778810237715142942730641210511666371289,3451177623880237060268295919196879734055100631508704946976228802747120,30830500677841897176270915826801394,34536322565486464948980,9946818448224076266951494919852163202376391418,304442650886956594239793302233880882528882382056631419972239153934,4090253029095270880087980497680,111947930385,105503972114,268413411261147881364282131,186196418318654434160696084,40981456662648143233311786649714678514198994025227928623045398,211586223082941356891855640,379621450313938518376635161,303472260372298475667938075,2476146051696853665834601437983,286547592640418585009412897,10142403268035936211623144842877730,2979411472317904168341259278468781410949106415006902098077239801731875,2535582907033158461037272193829,10385792183276656951541931841313574,9817835193146799301453874985982760,2149217459489114976323237370666,10142353727461674522191672728607532,85080409565408418080531313656492645166,696981374102783336584288512222973991607087,2535598632218290407786259176240,27666464563740175296339029747751729,1053679842546887887496870159776635170196754702405655352,10973219020360998240373470658198802275475708732,22717170333582096533880294559308605,28558900509164714133658722028542782,309521317301386068491066180,294996496538027540818058053,167369890450994331831515592408798726045238931301474414151180023120247029947220,20771049508738785756103596741286742,2535530922338083682834225453911,51427338767647690805914857017035160892226357274117577949109091,1371094142464185031266022480744656997447781177288102011052420247642429256383257522,11232003215066051582485518028094872756401447758484039526680244674201487229488552401855,1400788481305014214202012574937600398611655463631552918463218845896596911349488585,2535528504485291532071268735946,3387157493904302706545837005774,1897358342589267093765912690409602731420964616424599248532540248820751997734640602,70000167523723879826555448321009367487764675639346898850337454480524201443235476977850789491691150335]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 53793439389378841683197373414978702976236434676973491676630666604697835042463867442731464600355128785558364871105735516233967026307788029671671915571533054658888436077828817520794184170945201953881989056228261184853346012961253057792204042899292779667751592797389783648686387674261011332109010368226406936092802505938571380152433054026048132201323915628103038405127520776058844039474838226382639964541347814621990544509739049917991288666509970355473435354772550509756114041934082922034738194246244552114524371290976782034241453566952010629845579894035115097661755976346217597328193899483918746827617048038580848676098124011274044273198211863069353275128662583917170730216631376845908052991384667785411736032874480788769116138371053675065084367787593975542100001445520580131725423573068132274461948848627357150785265190098283855428501905843542903457014471258958825940530165898713521641044914181127139387878985038856853905893345976545543043163727409325822845499650957744452692695968326751986965150850216872753962851342142526051110182873816887746577750492063819818580749160668389607575890578839268224029114201064847143051699193368694579021832752056587460626802745379633200983376889388892268964930028272014273850978998565778878104114009467895021520496337216709664440415876704148819259623436490738274724996373465443758419305783056479203864019488053706714020454195679677357418015968096963030350174207174016114584471164089329182822242664987689776475016411914526359454481294128253983483685261574223081978861915415953318356297437727530493658591044898869907561734167966566661656496613904082979009089557540374634230121995747515303050120443103128963268164738014543506572963797618877753431497535051645487242900803628502554557689848293494992084180776107662202705333267606567208619614009266619508446827598815906495374804014475072860615009693799244915633320213164212782928318267000423592826171087436151375098342344064043800072130845523028910287112174228445394638177566832365503321907256660961800708931739819496803593823250580246052732080186198701842790287598884600554563147137748091430359906322550818651050783250896071422454907750806819099915353752287292404984616569598516486671296163267192968884272287016009395673278486735118635467620525164047098649310412692017348053371924681502577960618126212660871924591980074975971662136156755599572300190219678418737339341448594033542459876634748974702718279805788516929186113772273323360171274610124835690648328330234757262786487518290246204666292117040357431851900872601818348665850846763901740361127887785217632626564072133189530441273839362930040480019303251085685392707121537022822288315239840601748586133228674298324395608154579187054238727155507971482569487506250123606576053483320587633314528044764724440864384236173544232744011357372729726085032074188612893327187087025646782593453096960536296050990773472549598872684052943826529540436883674221690238948058715819957445765049177984744694007886377091456651503661541247065944084347532283519905395091073007538459557563081974022089184473774159489724973848015956006481112641288388973704993421720801100271259165465458677148759167875041083603780040146461336479831584660213868798763393045348370829681604522389198613473083370976175011090141470149401896113492870610165140090460469543172830992901)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [149923331644471053466885146,2535528504485832034396907985947,170161143659307871615044882826491812903,20771604154251276929176833787714652,2493985967739692860701100485945012141590536541951183399076756246158495,9946829341247988720058309941968798556655377588,10883972486082852686502793218097122847910485262,2493994196066218223046160779827040059213645543625457631911892115447128,2476167837747515523350016712025,1645373041967898189512544732506321970450211354748523378382020037169654262116310384,1637879116287871358386393455350757860953429453221665611860854171945097670538222984,93546988728973493114168241180044929386335479586189,1328605932093060196829098350827722410614169,1897358342588444715005537738714421344281748216548300418507100333931554123587149227,8544844546946461118805213397756039307283868679278237190035177004157454014938153456884726477807062,119096887361394745022610992000011351369487726937954654211606886419924856943219714016442005176544343842296345654779802669186456461362931883519]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 18479306927410734725435484247705454837371948852257442932709614422290788750292065580648548406548109338837942089282469527317441417450942043733564915459077738679208686598443807739831901258770025489599842430451982004881592547920093009522771978542602200730319100594186065212164432652150176722277313374874019909759226111220171898427162324579767461482491654205695296464874868837719476152431749930978679636840254094603766667271933626504901759801246804607516489094626468066011762136616860098781864325256396455477594360144929690358199191504798187619743529276532317930061894780775637324899285266267392516219482613161631441352483346829955063468229952713055156561226273199057684001865013325873815167976571870951075787494784910953189137544799906761365048572374831856130162460363418588373600692094270386264159198057864071854322714095035099680337097086083128570650204474185832776922762793265347067931802086237450711855376470216490174677111381123779450786495602769317310788377378901512196255426978199742830075701059439706889693640538957482288655085594070312460024011033428678378028524712189419137962616102513011140634820290986547947040017883936454856107304447022133756920526028786617544889238030820605111084239322339580942170639958833695834709439567123066074177957851274428740969640552850801248343111413216001988829371387173697213127698330127278427887091047449719301721644776073361020427397792617334088866670208793037608000915469711941778455248655098523559273183150845162131841540783272786776399560999811518036714791363652222889815611359524057734576230812693649954946047110166691926334672612047389391690417072701450569033284248431056388870929177652288861841490560562692806135020629047255759141247347969026607692986980687740072148664346972358995815660062996150609683962470282843917683707485621351538452795016579590237052741151978304185747931438373808545636751637487246003386989729018102686110604381737600160489690955191758088986881822253665071444140849407838785052078216208353575781598793155214553459104362472684366594171482196860630242382648028860859144626035363096870303400451085927838082299666568686057423374418834119674566011454163262504293263442498888557655293930372023527343948417049350046839668527387892843033315855197737048989717303832835567399788914251654933969594492105269071519245652023414962644322093067998907152610125519342113268047148820414178039529909322466422837362206800092778497080434135299655924098226822462516891853936078877859669900012973937154607989243421726031323798609068981789237378270038650115316799450095758757782286818347505155515984645630844527562890943994293397843283426715729571071129427136966065338162450959338130674507189532108182192334019986118385595181816406808667167557841056530082039690860895877138646237915476519775170907891717556345113952042953468200810571692386468077198266610428242051664)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [10142403268033574217700783422234203,2535524870329567509818879336029,84416120086069619604328332739973504615,277154422952952317414041030264829402729,421298182821136640609963222169144176695468669072553892602500800233,33945450215193973841675,37163286920483303439280237333083738357515784655510169184558982,2535378580268996095571789668233,36453955102086224306095,3451177616849637872445131991757945773436136968043488922729617125990343,84416120086069619604310258960319700936,3451177615041464758758183352178786533860080278987203936057901881679854,5665048144193529580195323017673294553650356210,649561119685846294293668750108852666394516140780576760,11419168536941064189579613636539126441514590207]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 228385750552932357105801778589311272113229112653580216932683804606885010120784985792811141561103583023253083340581812636088419456847211853033143238611140744124027097586573252734659691135557871199658051467489542329491543985933710279965014370476359796771474379537843834214953764393810237375925896949464085475913948118411418486989838917792923623996504543719707829606249728015325345164231665943221382266581682729182836690438468880517088485551753468418059851070579917351671603234835000700101894280981905362930222606655808768756861491527103433511676810457214808372041823495313410707073288758572119093290216165248121363910247271035670496500163780169136226886268719013922464166984202909395570336479443301673462734383593588799268910124582357695014602959472565086391326606768817643754192704507122645488517909687906129265072917036119885197703044844221879980245925070710252041701361029209233062115047003352622587154199032318690784108487687998697003987502395847937490585436464092458946517096069534385556170183291138454082965657298528525163905101924596906059335764518118924052019096077485633971270296379908697893429268390068391815627700125779685567783196400051807834482185119195221249732825010994649753542818612381574556530981138765775179623229072963609788918417773757686483092283175513177011221708684685557904155252263122780251424115677268583482589887068937338733606273982087754695189672745943896726782841942148628002399459677088982208209519916574298325155882675007595390177721837402360264755312656478469621190319253268329246381195618397633729314287552045342066991279731817780145385465240828049186481576739389379492057572179968249487750630428975261316650318684548042401234027840083018684510728836792986715555785133134214770334284992578581680270961536582898111434299773226998223883034161492449404744620306115462702893022043404044145218646754102101623887271343456547898568251896547555413438609093807461914718327926651644221737523995688607841745219730631833765908820356711229355405858545204627259080590786549184661995212631989309593844751885147260047498601451586761788935391657661260818710717110875935303320575719432190566304203129075048010849504501277709813177814238842503392707776588657187774828640138209122764149420998745823806002801464301560445594366214646208891756846825495122766688707082660335185665322094845897052642477160284944419690654143161921344351129656153860424800427014255642444064173765723646490080820024391642417440628691047242693575549581244311382610706017555144384707086083285146663802791412514050410878599875842303822109321396991669255390466313369186106050589905196231076831294577306544318845136441146836686807089847756213006494224745237768687353371016111169115730468082783550191018626737568679922969438986758511277770216303809804265402061496906084754591958659262282355172168978239831130249305)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [128624097981519265922258109448342886109845741789236,2654280067161604426718857289782,278079799997469449261703235,37163286887552382457885375629925880194739675886244581786181779,1339496299578436233903888876517266375565463,401547308079339019516811570182910101086563426359124225473055973537,696982702843496172789981111226475985133771,85080896402647935396644543494500573391,37163286887556767676442992763143371840042465434926750940717441,525619979149701,43592730984569001895762470023490948858555102215653630614626772,37163409532099194123403662706770496531862264651661343264793082,680641838234242322629596270099643253973503]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 43462484776972483983783159513811463312906203723834956134278044726338043936419349147906810039236280797614524038080383622095925250487258452529755920224917875887769206984473991921969708884546609634576824240165035120333119753054088854533358418985544411589527211755112915527567183547994541834576080182956385489677687883715990844306132727110436018637193086683844430306594526470044613022889901101866693931794438067138884608426940725123045234101719172194753618241566926850225916110322881192567945926742942223891325836537673883794142058135899145103789014295196407078453815436822652214565573742895768316400714620181184822396777083981378651423915443631196914242112288712893987321997788268577652696242475094002396976636022314521744968774841466887646484319470942169524594562151586402953029116079067695810493023654373019986517617602476046021359559625242350256521822555569119128248355975555791013305245760233570484474521722894950774310392441524946983829831525193430434962055100572574992291941273377646251545925398523332005026297542684073372692742752248726334308503738389973221896016483388366039914035787588470774787995458522596257627407198503761271607770909461990562413513730914957436202294546311107809160226594395465095197055246612503553125177335896238634776303264850823474500779575340053502919223766607071881759063287493333080905267013362159566219511291301810644306741732366589065289631876626007326930734803816027395955464131628891456223760648674491732846988010498633415755514971514480646535249710790166055055797177580942975230444910810104422039680969828728294607993884064295887335650821320977121879564109317017066058399356818424009563144526994443853972103502098828830941578445701635603786228647110986752489477391877977641081005017887738015974323631803215657224670122990664956500308144916624796959957211911851623688146961111003964563612784658777743822843746564998290005336212421296953096961042642817937945705609547110972354699267385127958215007738075855345255716306888672626222657937792815212009389503760781117252093373172177626060979272442568592816234370854699711246312131093140825253961651930200997209038488512106682235593103342651989442587753068181457555142796488329725138848084771702674573552531359491770806630208133861696634687220481320539539271291584021018812747304580695015517099199222690160056787533929710889952389013754837869653289282792305205874419517963990381564864085683278225867294564297570399425357292252878917026753162923108549674649427206887102119752407312175818904516226437035600194404918007874175587201638267248570852609801454221168092333791028709814785408634948486393608785581921814982894652983765089708713155240151164783818835272927603847077190037594074660353941803077322120957195494285415181018487742559049356387964501372928512668546184368660407819244433538506694595389880571277811371683967907705926588389)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [285334240503034133690638948,18600106526753744732702789841948696146155594343,37163286887552382457841817492793468029716131533260924398265074,84416120135610190175966308761322054387,822207278890552744608516969918603631158004,20430881348825810324118068591059313779437773021342794883919650874162864886,2060145016977928413664420324087,46773226782769946902737407996117850486037537252093,234619127048220928224491502469831615237,295010369642523277441131276,309521022099574049157309198,766337658404108711575215001379344108096072749186442001,1176146139433056715809516945456660907844373,20771604154251276929176823050298134,304444057178469586301782663708281297579658986277079930624811655987,2494005714597849737304562984939956641752969155851844428962511391744971,268400128506448524370338766,2494005714597849713352012472317827127067793300178935838634540897068018,921934236453435153140138533604401624585221532635751415,279549771319272613599566161568811565564204215292778551242935909897440709764095]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 67526346380621124472018601851354549155360810516745777741975419960455382633839628145810737503892571401486648929102504959143741314679529526640146890557832742965083185102666838946059267698454058596758977406934643735429553160829307578272281724320946544394865542817512826155588486421127808453166558573733857435342301100954279587893203654782485629692978706289896625565755160082185599170165679600198563740822794328442761613071586363869064868482948139039103026098294625307540450467970771954690987918783954129455692961719166054555022089516687694534829060562859018689702479388574929999979257671507861210963204455308048910578218913058505422694108870514014292949331177492061966823934593914741285025607428921127738286706449049507852625862010162292626028346135953194648784243552035781654631679347361838322368328515168338226307028042894272633319951757500244720563096796877724052183589219568994820866544177111838908151846756098596597229933091452888940800970452407851791908938084508739030776397137251614242973745044078431487628303787468479344385834499193290720295037906597768333060969821013406846226983865738627751166804334111088202042345468096638432189442216162207423804540396727191772803233333384821681248402469977848439643831974722421184365322243631175331652235664039846375540909875934516128457438481072000408747382043688053062736718278608288953919555588579201085696473459936101726428686048882036491941656565613987621222932221001638239170766317901955696532306308671532395444946677271829633532418779734250192946857208210173536231006735521522475720920351281403083683644663565119496085027737893717341453861363683675550574987923511984028151350538534476739133127385040994504441914934784665128053519462517153691847264291875225318504490214786959661842166043268272295884581348722770369066853034965381017967815519618441968916086940716970850742321727705879336138990980826648798816451035729161479385138669676022778687281650780211416556945918966907462014017819337831429457889681136016684326370868047311577958682394846029654114387636677688320105797082858246800313256599439233726229936097818342969758525648798329000784295195672422345821139954265552081790706338041509679865084678509337850113577095299926860707126315630136533314851249223487214019958351955456657223322256533302382089167609346989396008452214230586648117744894697640267641299197179803997965788254479573792397426625493379969590586204124130701911587013122989008576956869906573837388473667237078146144869932879734927345006981484103322466558896929343137888842092602090052362827209977329182870398541864585065763255312643024951413134217130596234828161776644429639422183931107378914884645252422335300066395219412112511864696436339255571994442279641767389867237829202097637040421350509302395794541262298654353094212938300289393313002714473178650435921563396267743972198780859867456626881542827572202341350803121812768261)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [37163581171599770389266616280042244610662644897836169083413545,412262447948007033103246378,2416614926417142660428587230265,1017766366024558415000062848292608636744288310999540960,37163286887556766962753810201548079084214280382319892195894638,37163286887546536272886532292875668158099520219995408620250606,69998198056200042611413736925984443530410241329886288563665974525341496396851824094965309645450044927]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1642745729982416691731508650264481521776086742623937963581204733511861866085029665376166251114652023695835287972347697374513697920398187295392361029481272228759596339972131554040854631809377718223005206685676706900318090906956189279460267739114953416037380220261644468027458707675804718561292013759966948165166394508783807781874654906863539114391806527313524030734502923393965203807138690456001682120267425281928602108482129778032654457010407163991586582228854069417563619393084814570535305670199472482193902195442312233056060860759522741041747824148028927317116309432703749298773598400784021134687735315182650304124034263179101148086343872618619444442504127701475552345878620622364137289338059469092444497206759536137153869688462256194094072094339080755902011694122779641231572525497686173010769071326395598651158561711619927853435987483878122251926144002047055059794927294557581589284521372496523522575204940788410753477001011602400733136601232719037785564513068567242585396229743763055003301144959816826517247257629853652632733679263682350466487602431349023631814879338185169495823503264103442323837084717924312340136837865831027420035526951830088014340434570153078102230548157761126180424238676573683586530619341703033011144462635035043706443421529821984882240442609224453103948466093167028109541598495159025404879038521653926679531601183430575522252851393592947319287965534340789712856647166778575334669285372065280078115440244956074997904196222948112727061348346699046104745032178416439190186482779242481511556974949696286386133803444500367262111635544698483774906498960353576634657609786901201627906063600253148411779751048938712876195941361969239311965172129449859393932908625498809385250399347313745129843341225444567844501262206214733749364000697949069526264845011526047973798825185280385596812182756265092654776165065949375707535706619553623781573976821834854044503843611829212591540099516060946605061940225808354787382193841037213480487120585463101920742575785156877972688531256939038982471624239862090618998619822808605612082586174656614225274297035849168718107675068123263114803640066458891284894126757724304147901071338285996935768464617156080743862862721784483751232502702485860372791360887416901046882708286017877779789524213575961312652115682834626175580835665977594887775696923085470172729645734245125229112947198635243734240799014113162058481956514959456813956604626966686958822927089362389695665199121932521894444750078228118658055053019694204669523327009050192389482643804199500455481066210528807766831439397555214296732510714582703860637429331517914570025895422606512888662705654093162397835234060745077505442483102019442589490524145337243880724805449951475039078375327429993039844090182223626759281445016743988639806361390068734488885693385)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [4536534043889957997565707141620509312160956688516212254219,15255103678543313638742456420062008920461075980,696981373615817341632513648576593222723086,3451274714274848872061784484920828386399681068099359577796086340183568,5709622410006097034021933951089678672754009617,37163532131742463929817336400810787441339425825253658225731116,3451182565415541372338459286718702441826409871873482416197320000857683,37163286887556766962797368338680491249237824933470729281136350,2198811229291168968606778943296,37163507611813808826644973216517353560845375749509141355751246,304443655345878806938796934840961134963553591519283331943937533839,36012007784290412423057,70709197579013954798312460637522444986783531970921547747321773,28272047030650215221797675575459228645802406820467571362213691071001978849,20430800454172249947199918523054482142058078959427506975249818544427689971,433471372161009050132072910951467324100091732349319955461000576248034260985005113330256873290643416111012720981501951]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1999685223784147746895315747665649287984562950868363430271670531261565825410889748482640372136111963653980028829233734357899574564800500562888971354617340688882906175443682920590187137854363927690217604927481710683606281548115414862047174269416084560027762391566028211424861169884350650803690394637963025232931239045256324130806555375415730290750962703346365925971412999509493928636734743512609624892583369385223146221616208099127393226135117671447037752672073330124801603773345578183615575774593994912412274999138693530994348097153603424557334859756299637081341605053726235217379408251652472175995320881623162593573771132649642395393633571193242759344305640987090028091411815353024266994413082613943759121777055885050543073124378205260096057679025467691779707517921461255369406451781930441663545771208150913266705254980365401637116065942594321050113021205004101650854182863003210593781862656584910613509354402111296661086204569760803017161485176054600348236710679381277643774905387669184814692190154498352182680205458702047234055403984302286301816983582468135770540367980232173984717928702130723106636120926552526128506357925778415938214119685082694877860801978095653755876601521542610802082672842686522281325144808417724028736575347960753919422277026560091992320246667275911360504995518410980561502217402231725080975897929598926741103649383092150916947237133049976689595202490105105332995941287729893495955296575561917102591582494469764871667556101360596303583690241306303635989975853703233250737352882242217346226121582815760263175924732057346136174839708294778085381879976473657042301050870508351578889250797822657295432916801965277994919926370107727905232814932996950246520152722408862767517893042572891913892855173216426505318400603945439353963816545019790832658392515770158447502653919538826150346110661444158120622301439865155160268422874836058768520767108376595761814062546123797713273948006012811375647349890019341580421866931842020081711812671213887246475806654344985161860846908713886670406246498733869399437455620875695028130954721398645671353462893741087756161921656797042079273732537573173438889615997500087710227586590114851524236399234969924447006808727151269701734710044711570839947836800215413378620693631418335337412472791888424674621328652614602206742183789247863831069970482825069830861031697175912193993499066663818491565000276500394690754428011596407552040502611746045705025134658691863392677997954993617486035407237625622413754075456469082272458192883064018947758458974981086693220352999823612565090234500665818177395470207644533098455942705193620429707671416393643880235624395699279224239370957083330628352228623211873131246753039368787091656959401334889555685419270966628764670405539685944279721710458988344927590539222554208524493313557716511081749615829433966890609531709533768970898432683842602979033196)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [4536534043889958041123844274032674335705507839353297496119,2297877871588480788506247718974,261158969836807070031833152,295012731402225464567687234,2198845085706867772596064839750,253896265442083553451731015,295010368489570968790263880,2198847497065253061516075755595,11231914265027849997507784803567959513311051942753830691895085035504379153003720403037,178940502578043981342206046,3289417935038560922986625796442957676450735397676033750604682994575457,18823541949264540235793133170354279,148226447592084869775325148184008681576,294996200885657632695412841,17039175239502735727575826860632170,3289417935038560922986625172022092117593287434675922116450560827123821,696982703574168036743981461117401287387251,2476175084216883637907594045558,1808376635199511338993474763049767366262434710259909840394319317235171399051962632,2198842661361938574202359802252,4536549015148827320521787127096582492191660107304844847574,13357219728193578484605275192979913713579759750589178900073366690102529606933081942521,1214271058674002740981753396306890189203963,1203323530166581812970786720027754925517311]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 14197680923773428242465898145352275570199320240341625420623900373245738249756947442087204467639601328349194301280064720977978792000607978532263419873485543090633365364468057415614984322840075290161149639073871603079199993112772246592340486429850054252695026957001576345836073272273795209222219242429943522041145283286165365758006452320474699851759103025153668562987703348164211911311458731136179955130531264524895546553988378522515527208918567363185356029241295520258372122057159572896037054098424417313409152152101467701585941089557616254047364210472851884289390336397055865509785447014525325183164667252577148291482462266315807490215746558433611784369347384786628641573699229982971768570987048048086554899392366678628981923083773542162281993496528264801970065781362637297411018796875380385206975520850459126690668210949077583991427844204818105133089199525208347042079219796928790862537841496771722487418082976469081438301903436988369573660071063225737855220472395045471258983107997848961121790088448180122238689808771862339729934553393033267642079119531571037251094103089188506954253705565236021955086242260777207504264305249853075579732588588837032667023436245517629413488659512053306584384492938517521177598088658256474912065678776732149257590708832857037872572284777143835466629863458160565163273180609896784878669128391608509749270348030732244928471708154565842738973223191296274339577654121667496276690407576304686133233738154231388430942244960155502578457247702484507127404794934708216426821891028600657913435513471425419080883646486262915401844504979135406233612691899067092915313772868469106391323976097236064276664774789525498002158821518135497261115374928107598075386959974735164571728823133937791519050259465913903897637602426085751001617048567850495777589935488437219629509335852191083508232882992198375941218907524950464051444576353439191214921945740980571911703400578436915536593337104925894473214568419796500944735695824288281231695218342024171256973426600775350892613684608466119929484862032695791290303626479283066946565331380163747526806867648082171608278569464913792936448937290737404462049252703391490618451933552477111373066457615174362730705046823119462229165722170804061704787626496656093671103390098540476331538782336593294091723539016159054596839158392016213234894270918382507118711967576816852959440938440474655304897373580575510561172917501858299480662880407939036235923720610892871328235868363628648760066679739396433924469322434028378447908482559895643830588435977652774386420898639215610538021476569897599089382659789254762235684656647601083828551749415669094680412707304167921856526606095074556392261223008326289889738155538892779824353885868395927283229575771535593405756638718675504566618852992754818436271891660972458908201769483908714692805218033402127360326871484922408392930456457778464599914908967990908102998021305712280678946062324207716304)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2476095290095274576570725329557,5709682301695705549059457107399422056659053247,2494004069093292332279574516762607119807943405633838275447830717328118,5122694310213124704189952491494674082659936947381967825264660086975246,170161143768246595071960188640453225234,220749100989982822331802186752395438516986181947450472313313351477578904824624,309521020099808671120649012,37163286887556767185826598395469662726256663634829977506474903,28272842454389187834252751289274537362029616848020956283324174780066098169,14814221390125648652353581222100378146710234788859900928087671146263240104801227697151]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1738424768450814356656894167666425548005500944183710494362495395285778938137284195133069173670230565370073931694173799367454125576303959883780545092504745386472718056546926363045511051386427043827789630367445055413573262556177260188087398058344391913511112568381685983733029076429721409154665198520242322516311597130696338975994039724366097935538999493614194674912237023029957431967222998689505995036739010585286483173887559467251872705443035214037082403355878721110199819079607276463399780360475913925958571599705717548249225239604962545060893673499745151386312877110353126142079056232918504579081277203768970352638545154603429549375105479787073400394596368048801769293828472677016171465022651653955065651432099812776439917883582096920790023961022427233325216513160126513030359094237145486828514068153712891074845945666602830349029697934570245230781016762520929715772787752602047215704863800884093359247100251142867183781362461548389375401283723391055699861972992439468321186568654490632460640017098580578103408872414142307917005681059160294865104651302351343612861603666933944738223593543767224094425609922290556113582760966906685356493663955867405258106649130617169266301496875762657110002420049626630653080438484559510873053367944317555116626729618731092952776640849529143357876604153351456198274523474924147701751982137275515759333812087247651014068696389365317841229865419866107428538452846983206734241677958889353871735003889778222325757469765923332103495453788007671880776792575640700106417750428826542373465374539075790112834007982140096201294575490271429648652695414603253083188990099589801064645998273771924783191466007082324771632814851987655561479181847319159841961260598345591678780997111755472610634721657060426079462736296041359041006606985619313438402152422207894348309320487579329438365660910823707807455315363887968045406584024622534868735263112959219727002858250169204532399576431148500485162142492111205082395327697350443137588060161971261274661747114160221834882201776351194920127340083904665904553412886031199495511617064217908604665255296323164229548999270737647863589411061499974921128056305610162250451884146986794814198649554959667865346370671067140045880886658487591627942032647130998688482452109383403052947090516071774809680054813754058579852366895718253627795376451895864157836671318806541295337091724219569068368934440459759557508106914442715038310982955459523329426692341278990924345552365057084504840302235063449393147955559869886489759860117943883483261332595036351446730681002744503302497037690986245703769463928958980107112555419749978097648775704672422907501841181759993477005749270711253423305815751596503810799226064667931993679112383209469037904116957896207722245903292996984312423410021725814066079759051435597576877226961398052283735133637552310662175573617846938588260325)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [4536534043891206904633033471868661997584751023230797933736,304443454355978729216320503878771652913040667089371255115012828433,4536534043889958024790290661827628089463526682628423347478,4583495375061791606189321159656073966373606991380273864173303741476121,363700300766253580571497043090683809964835460318758859609041464645,112546777481653502963762653357622844628381003836744,20431528405648782477108725470523740375086646520636090457325623385214348623,3451274713670555155545142327688872389730891066977076634616780122680719,3289417935038560893047763952827248041330466277511917769608614988148155,3289417935038560893051783082329908024355526410801887547912668802641403,15603430627592351087416259130714630272541735727175984766837112844974513784448669380095]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 97860994873151585734832827164461401890214845270891594121946512559328037650798536629227103265520291027739201622969703360504155535091592442343726599638790581930453714365896869045146864137387275011292699237905031017064968260916421809836089248644421117911108132404926023044186526610102636970264909165066146153245611463287805713017009508414764735248173962407147620830039970710107442328525570383041757609613287155946010896877851656971236210775262503574972068808667782823560511707199529731329927077053371506252424086060623322826553003947962113491064242843842610767006735021187741787404087496663054878698050739527372951941800671839652740056775033544998798462156634400840114699644689580447511625121174729075058055789217632789700970759087281266689556540372366110415356414399644055936848953071049685315573934618910720144107556984916795841986962196192968816787731301012496823777967391927198354700272696573090856728492592581470263390561724086258681627067903709274237096700251945142302562406761842910384808633228133205307547181404895129399991611215519902687022096835332176320519917599441553327615325370982420946544886153563578976971379292175457620363804427328309162713773214019603459324451608059727560901505361814700856600141381598625751147263385813042251419438278174510721119499657626289628806750211239027377938563200893443573848925780317253295285969179522730140229626706591869578208989153608653036476174781040790873233434655584150368993639594560064933512827527806781741865235841703388306198320244650241855398112759879976913415685217604948355037413628468557411280386318888878655376954256838406994964376685948469325433888136619711564711138421444248758199295292217900927486585984662588955207482588920200172940790629042086660316121977707577367406579785633033115537648694349433945272524127283338573487083077967312014241625390676630782051282595628876614400088002732782527034501841165462756988561662850552421023028165900448825179286503995350056120500788258800338359408087694341181928994483007890815661293618327889102969308303327863512082443766367549026451413701543622522936090288766155578897299335719399638012780543692257162592966122109805541049281452149366488182357709890145528894821336389466964602983637075790480735004666652330906610978027809702606774609621790268274019929312577974971690840029429708277179543653298961256048650435861777935228835531448244736522087797389307639860562953567767370981914340209160129313963394564880989681613660405240888298933408528620022976042868652480425955677962231538867370251835630957996496420747878688184357595112766362007778454258846751707131709682661429290037373792015698622795084467216140378467803325492017980029040194868016842189401512242428240485511591757153900658519624446258027386248211471090099012036596225372467504662523300670164942440650868751681739060534720755467921639180068300632)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [37163286887553478584069815669982120793340668763548860950179341,37163286887556767765733093818809027894070571656430857186897422,2911978683707590456706343173571968759407631770473227892180205806480914,27585225980556892053241351174417996,19797810741079603956450006169185927,696975389574500567317724646947443633352330,2179001769923538232430102605507,304441646182868028114633896610044126706576734763404239244190215960,2535552680640932999160428195680,30587022593430725945529293236465562,2047282951019700642847627868058064464408482,152332475609761617923698599,1258998652490415131091163138460440726735517675907212423506520918446958470657820458719231012786,304443454355978721907920222080107221616728388100766655609586511808,2494004069897129252116292905345081310490536962216520102411373793177575,3050424501787622185336264355816,13357219727289615422494482996462746433753897920349410324825122899122103531884197113855]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 170540059944465875488098567080011728062511730641446845146427144951162146308957514436293057997651004875705852336075281222749116903637249794982256199601926108236335115610464818007148843351300415323017704925253681349382725477497692740899074878835880664147758373232093637323084925112344176677403155015457786498617455335736086404599146153404394247676461604875039407071860696223974806860142372832604672008232085758004083996944185576287549007180967436655074499908321406606104176561570193105991831881262828860935241053815604029775092966038884372614505574843405383420949144303972993691992438671618590758393329543885380314029609251186089595391448501907900012421643113213278296544848842224174973108682762661339531440816471376233956171423280320842352857718145339465663124346174642174324120764799706432600822165772431829297689892912651068004902302715371743829590924691847982000061794883225303883773999334364440005055961799334671689780823918964600201981263301707382621473960191759576250449575742562299716584327793416474855748379256004749914410372187108350078026085279082900922214587026636179699874601468134730497417826860119135682558070279639064974970153164248657069940307545781960164951392519735995097911262784458003109754858395659175960000249619063443870061022545581719518129899491420581597828978530020541439551996000863817447703689586308323737922433527730601266742847378327307060315970665555500071243622666567156239384162159030320731897342204922463773806363513365644207378256437830454001964448558675576420044654212505509113094824264514031200305470740124218350445501194502731115734051184447465139498246453004422619411703130737935492511000866939432827895073152437411102619854736642459303649809701252526476622023193280808704841770731140871132916642709886599108049427723112290267502366648070201080594963390787788445470052962374646296819531810323690526043501752134826205593931546760970550024616060272536278720457686736569596954974922504272092413654921712066209890727507263122927029110557624769711991027477479820899700063589236954098050914031668908280509800117383234857064981973774343740509048710193323405634539026971660041188189793067539753256933189999149078683232565071105436550999299510916387259187119933872127436406139591813792675503661463369416911128623713744704251264263918345482503493750679837774689724056135837715740264221680664490405684567516520136352807426077124941253954290121753153066348324678278827043671078017551455839504570807018553416896291816548340781622646125382999119759473873215045333746825097577900974033150085152626825926884123908175746666411488418765453237830065919599198751571057358584749553480884118822249531667817340451935049995772159609492207192835771692018355111838961658331783721053833012840355487953175426820761913609328765112159758026614746011935705081967826791064363916371828550613019072022460897076669982354465214201995849186842137036)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [37163286887546536317488022689936914441169481007751836358602787,304444057178469586303076264830784102972598043784346024451225612394,3050435389646270299072333770935,37163507611813808826601415079384941395820355440818008996901135,2535528504338870500982441079075,5040518369665387975192694248401049290629771560,20430894832089952146824856231336035481328915151534769819755554297893810575,30992789678531565876414272769618322,27304334014925337588116,28382474983719606051293775653255217261414940368351040330871633463682200021,127328955895489403897111091763073001275512482874973246843412586232791468581821551517037026,93508000685399868295386868277960520630595633835101753715649911790958194280055500983169529,51428148131843640957380148966621413326997036286482201835008511]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 3270473764858057142209803933192904401894712582007454750891468763220218669074004704275251705957841162274480057457273784552674159967901227283050342396742301335971906231855767926801970255896930463228180622213331278362584004691371434324525547682993010595327656591405239051030293526335495423916099192418402896390937930550907430057387476483361268116384972945659683163680339869599347436830878591028675385619498665422270428245803522389936713045369223382233614993744292653860165523694459394627121520537237041313301098149581931624949005016668163372000115505676120585930911434695780135912437938714502752300853670788234223683498800798692568379983364608650781059610860848435970574274321553589251090910409357701184263666081093696800423679899913781261147548621723643401745268845959063329414199209476488161384708019964613747962887381846321779989220481364160684782627127630969963110460074543077462810099980477805328346008531644891168422189915733076547002389462164467456837986599798441714079134432428218355548507159394793334153475071737807667520693538376796049096332368280362554515595280240432263221027239136868796547531000404071264665946311049225955455471444579179376310435674627358154257751208119811149358001672025736048032352919481827681339249727246615674300055576282402990086947370055766961719697101424207563111871663458247976556941694400639109586499634829173917607002532869275313291410646293241992519255842661347990604297977012600274702841930529415539066971282431796815822438422957914757211379441134666363827355744545727779858117202165424424155187116296578941786345994114511864051414717193812087091548751137401142638065964930961041955124991900029647330805184516208707413636707024939140149259277565241334071029251818819427521455628235445440872676159988343126173441733997163561601388082386684599644699865727267498905404676278001530333972518333672670991640097910778495016466101998342542752836743559569160087123964597610921462088185462810285579863626886006836194741563184345791076404206140560473719487933708435032123650293093620603817479941234055110640690938187381562824119400592094664522472674021291147277527539293686854725279582441307386480948269693870098004343729492644284689458241829768929154074889842101481754159267648727258797328299682406384383017069491224730995788684827592760560277361216953926985693402007526027222025104455572605876839778200322208817097691100174663309647735064866471492840147273551658150627934855123495758680618142562647460559718515058333075905941750639951143379391543639340520470442940227188837212862561827565045181445193796194387414729731626327889020290677134697709469273528490097977184494782765114811100013072048485040106666452016700371041976626763202360347900885801100093700797647331893503412249484489542452139756457703284942820530861115359891158165749899723385081151389)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1881862310573575060661037986409,921959448427185648178829048990098428871912724007154283,553776128404535888374720110061097327964501847537283692,696982703574168036743981353024407523553949,304443856090489793598513980036569008652770089460904828512139408043,304444057055869943033269845718553961356237016009054401969019876038,146230577040490960002082851671205901004,2535528504338870500986199634667,107433051467950768262236686797148451056582097325168490172681014627661837391221513555211027,28272936899792465096494473698638448577264892920033845334600890126120416072,2494005716807855486672955547708877378981953190976595626917057343714303]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1783039714813952701915688313503214567540038167654543032708699694182566597407907222177531936861456507294079956911815931991460530816945287749898838347016705927555674826301854871287788241970297219866007787741655990516485941845439136502708844014517924022483621488641874315857206455972096945370400946102026223397371672370957129624622316330374504921817304137424225273673475503015677237494505470489012555995984438016960208852414342985011540304051754645384823684901057142368427281428096897049222435759065206651989631345346112502985326909333207563421569226711039190955606786358406256739985601756083904346237531803391903178609327798585858232716263872371248669135397428391459543746324263791728969313727762961398178654923974406703359141208047393155248580406918442487889945646453704765661897363350177650511145851190538863520106796401263309687682324692223621406477638965522541539026134206089274211615993852560829199209093331015967203281597353777084062672093950696281526476052075468202858975311847927630135673031792433592845413479074696168820291593607560250849803691312135575257798538263679412695799233424016948560442070281547687494934516618015644307087264999633025320683804375982231461367142975878638500859464579245291450801129291491529423299713731690967851962610307640187838129852010832801234410550804765294985995284756969050123429081153912458428764038809857776076407705640553205147258881734385574158990030473583710441094612211851881905667400217362215103872402948070092659260470421655447476813746665604268801141576376728737256254848025586263113809367433274314586815744385271831830050166116242137793832793594842740234918982450844974664925233335089038214946346919375637138192070027209080484419458973010314053309233763394094155476093592362954667869305090325765874723245637895556444622295068941373195960679703103437422514911707205772019913707831845699184242786005272654454746450057458079371466215368981023404829149815723337162959597105009375859668033151713406269033003909581959159274273630229530692911518906139310525859699160774615086955812552124887775878342876747809889128243078114766673638275368669251959989235914296635180267497451329266120436681313689827734046217818772395344710375060845608991941728644501157900543747081661140739693447176933642224204089404120216771305360372564379963785814898623965013736072990946195056844829089194274640839283548292149049196198162403650301263041725227782919928570807441495710093086593430041898755673907213894560585694985576214884488713868616362021460956152237034792440277503236947984057176698011003480871713246688706024006401992257663343060510750821719756705889573131451339336922743937850382778901938185027440516867641628964492120923300680411569465140295919814283432688080703618857180091211093323223443082077841787652218210518826982765311885617443314690310887173884122965772570073962525)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [20430867860623949258100589805013930317622774374875902427606294492143350817,3451182565415590436147952846091369854669339407437110353393494555817000,4288379048182891887777912223112,553780513578649914104739074111614295999122766110848393,170157816987490069197901438281520674194,2965898576840926356145511161849226319248289932398378017865104869488035,199041618733954045805910377641376561303149620125056913185373080015898805728692,24296641141481672546415974766820892662187469933390412599947540842200626629,304441646182838102772617171850456989915102016256268928669710742987,24296641141481672546380055075214092775275730222282314683855506089603167725,173310037100701204181495044377332657360818945706574021856638248976584021384931029086891984318550924673006987685662223613433411071]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 15159806888833296372082114577733226735055519907141080275637414952803376158341310306517468974564981061065093996252460140760459045226670271386612514857721320358466940965424248062250339032586002428726867160261556319946661672938078548016698189479358461912870620224441749573776035966760299039629202284166568092494688458188700462556723796657961819024889029286561366402545195887278517963887863762981770724264398521588071320540908343826420196931338344050079205063375108702826358458418377209070883369456925644831119996775671395025467360827334510770411135915729653587516191076327797694599973594310203744968559422185719810727447865934364795774969689390453597380296078205653641735098633814008791117698214531548432425964347169195788982905552122167596623301484564142362796002772420592273269383730087582908123791908368321183590978081006609924015649373656091752607611511457667403101024971406274995041123363206966361473837008504637963606715340322573311055389270881002790168563604655983061226772329907502625826103917239862248085636920314369524676007802049161429584822137064741079983801762796244880081968208771472950228768327443435654584105754748250829284183638915565929132345759519271451522249340766538911807734386226683813702282848537166670321629445593195555611191670452749607132372914505665300678097906092286547061377354882980211851152627742147317523411917159972176189740818002691525438743278835037110319816337133748988716972078284134948702071549609699588118242115021425994216719787317764470996702902011144499621608467676718149489949582934903517025308967019358115980514564898897567707863811648130896798806575564018593082262884733212852076172072049133331125373815628404810575018199653239215192395402661710892047757243295616717862860962805689636529225646095216410729451526427318339143670901426884315573206701814481671839282630157661919193639443694911371175173617643194867908035137802213085891570032637874462831597928958830756044013631957319443032005071488377774450081401035647697623501832710435576467952477568911602879498123003665074002950369658431944453723305339785624578901444461513982487061807595509740369651418333639310591356762650649832009588559760982514143853425496995240454350029699798465566882819180007767664393784731210280691173332277134554406745537235982005526402151642294472823626417551351217589593177411775488475883168290538611501513437441674408844045784591839255154829554183342885465749839036504079516861735979580956729785579879624649964006838676778717023821480796501094213483951972979369303187283974520324305977155175266848259813048890664300034279015871175854500222446662884048822274839365026016411950368816298738731393033914434307361196950611661373215053870736243830094286128354449361807530707359842437481885343332375161913907218421032846266870565064795965252183664111078250548230946643689)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [553779417452421915927550421347989758786858024161441578,553777590575375252298902666741948863433083454245762996,553776128404535894356489519624962127822178389097641944,1277704045202106271288502679516,421286932881710824889744319943730503825339322970685028985790429174,421299389520723752412301690433133711841114731767394778535384905727]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 24358145695596116372660527629240231071175279911938266941404629228675355467940162257892519959949859894451952801088008829985933299412679691342394339818401720311635605849359097967044733300593454501982709474881894168548667235628159968741845416257466745698115006631370026702170668445264140576897289078429471066408594980926766319638638219481907136658270417811434649379922686136857860315059895447228652432079428502004424690359758614620388499210969268032091793103460817264763355006637066064165931075466122953435314934405483500768101622713074271155747185017176528105191677146522831906326111892949397314342750618547187038814239806910050823595905072933489953811062865765888541819500369731871057408938099961794869072579938108010563108746748646370940915256609168440774297290240287336078641813553087440292592838447969287254775221255591848032377561398347906806815454351510926960771785509040205665356301099936727757154085351709235458306187947525239143297804674340980044344314270501440268515246440851599634164355897985344089502193059064234449220547607116980322439538861280723433772203322596491407067073847066556950862165323453632057615684676316348904732751047120318152351026729545943594445595928080252671780827544309909203152002388082484897261589069225333876362184322074850941987391757178552431885101041081453841518947943050094124888930763203400867547380277842796077257534870356828030821257410365644814956301718911772469589648420271146695925041104159454617407446024665313043226986016265697963690867472385178495962844227253553954807473177201897403842277988261714262055008863532929264904499912607104751777374693844289280584963418794886475621571679608696808459222928878640443690171591356225369076251723401866920957184684176376692657349820649624518105541831138843831474112456670298647681150459154088304173823131677421528808839834330411193821072486031183127039213914285076097491057679294968873006641724523160984246010213783968196133990143384554825797073388911341849840112473652942278188972570134256302095126380362920360674940991569276343443020965986876264787014176920324701218803821936429480899328118254728933705106513724563603737597157142312011930175453681345254520386373454891089998682442606493847124899672449086265542354455976077653651733958252396385244944662925121979637388176804928418996935653764684887716555582344106356263885979882713803596925162340281122553301056636526807385559539087532795499896320511941812377191398074478385603959963125326127380584269132206741080694062102394593619163852037585954028116166004713372433868233917639886951284765741602822728076685453287589647948637579208498537787445772398950641319835220723596745890809427515578802650936890030224285209396103856435328048953795135064909415272132482352374282492997984194110001350668230558067830976573497936336)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [67599625049381822311367200935192544913141266839584,553776128404535888374720110061097328144639235562338337,553776128404535893691875521732504191370301247236536354,553777955950784585024632217663157042503864756507965475,553776128404688342850712093733967529002044799955957796,553776128404535891698033528055130382014590656816019493,553776128404535888374720110061097328144656827748382760,421286330206360489255155826046850384436703121429635998959941384345,553779417452421915927550421347989758786884412440508721,733390661172203230060192268864657360487500242309544243,553776128404639342189875478595228803058574625333508531,580900272021309209339541256860980825814400409982191153218540992969,166540493139599254702397126254026927375087039068541666267297693569790479709824934623696291160055958229788131808944405203195984383]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 25705796408324445938109819005983637216434183582341575842835777903229007616412344982997229575881302809053198569132157261595771819954341525509868533946942385314979071403316581717756072224174268054958650674611463303214012208916425745188312087307929320744640455654687752467575281105317854427496320442451831223242192115622178618766971529639201285416887866441722646283549918891767127793155540559982400437743609525545581014292707379950456890882155730175362708289128314616430099313637705524721699822747081878935664375936877373452109643283304303019190026331606934056754296034420421416030496834243835525805459616998620796518342298236540250470878554481731624434690052012938175971967734220103774657317354157989767917360315287995569384891440612566468892766253166049312650020644711271345909568589683592218781872269631885538987874318315148001792269636028884890423528918904847636932595553469465194699067093040272047754836187428060992740028309354153742431010095601709489474943761253983959433222667494139519836638719813180980604982232049982874057009195494100868562952955575358900250378498514956167862330819406704355999663335362801505532099274636898827588366240675752409093433876528484925775422868436024376821545940918718112597863230459915099393273494793989078186762607382750118854207941497471450213752821509240351554947861254058406486431769967372456050388447115952432484865951167118303733955105577955633018323378664341534152113048726517579665479068015335525392647828253798309936985109166430170501065467994920859413326702046332377473527247146269036690843654002444054642404444632402857313444638608720371813247622065499131837896982649460470851468329700589298765732130701895808158975887655214510922239699622085851395593674999790947387019062877080552263935429963019078005317776629900995657153647859713033511934092182035565789792976847884603491594205746105299824171875343732976917723691953517344501338861863335764969438738433323694114568615833998648119766161643670641698647214586710834628929329812782234824325044917590608242949846886408345185703527825872825121410138533707165193499672455110641715526206769539753319649407313468167284020612359591747527362671009417806385656205452199378373750508391267082530231993453291482022456866214124914727434335878016364303511953216277756400572836183669402571203552704453153166035538091821021820723536713778822065105558185950712589267482037307179731595324393444800241002313780546949215274334824456556350435303516096950087539318994171280817510978008779405096950176310335421373850467953166720651618206707729434401238759169631836294151718151480578404154039328702290665028463692129068174383580949226928167663698809616388538286886083730684559607431216319098530471921520264681996987012340076051838206450449330866076483157745373616886083507170548183387767642832)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [67599625049381822311367200935192544939529545906897]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 210 s53 31232 (Replay.Compact.unpack 210 31232 5931344361461797583297557983393055035331052944200310940591871034000992756302540966788277707219812212802109447439356072465506852905959604571546372151085068603163781884155636894018337968838066705678809752279173739469834783231547826201541272022798823535880446447237467516425442729009181817867948093668969423573212477635227455165225921271973014710149699014335809177440633510525671273102027960327146658193026529024536007965931401284186853135005513462722855430607879007034486238107970049736654325672651646424530508013552402218881284525714664621925098091539234499359265119967953100656228806517199267157761484124490418331449600418655795638810791446899919222680861153368163461108053043489579335909140706100618062244668319519386763851228515578548133168937913045976871891668726947930456336170600551484121896281448360340182661179185409600448671843693472849482832250320679252072646053899010592796831098752314170323572092952457320137531409385511700683935416336649765191610072374126194563220043429261677463262820565778973580238584964644853001556204438697953257865118308660219685444183801401177280139025340937870530497860411612)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 49039857307708443467550184153847651869544635196334678016 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31441
  rw [show get s54 31441 = 49039857307708443467550184153847651869544635196334678016 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have bit5 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 34 = false := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 92 = true := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (49039857307708443467550184153847651869544635196334678016 : Nat).testBit i → i=13 ∨ i=19 ∨ i=40 ∨ i=44 ∨ i=47 ∨ i=49 ∨ i=53 ∨ i=56 ∨ i=68 ∨ i=101 ∨ i=116 ∨ i=185 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (49039857307708443467550184153847651869544635196334678016 : Nat) < 2^k := lt_of_lt_of_le (show (49039857307708443467550184153847651869544635196334678016 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (49039857307708443467550184153847651869544635196334678016 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=40 ∨ i.val=44 ∨ i.val=47 ∨ i.val=49 ∨ i.val=53 ∨ i.val=56 ∨ i.val=68 ∨ i.val=101 ∨ i.val=116 ∨ i.val=185 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
