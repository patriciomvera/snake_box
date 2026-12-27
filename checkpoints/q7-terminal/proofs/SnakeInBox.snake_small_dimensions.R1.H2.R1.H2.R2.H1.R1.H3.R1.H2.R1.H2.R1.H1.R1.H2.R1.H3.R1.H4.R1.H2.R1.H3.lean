import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
def a0 : List Nat := [39464374272,28589718409218,46181904453635,81366276542468,151735020720133,46182978195462,81367350284295,151736094461960,81369497767945,151738241945610,151742536912907,310099059052556,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,332092513292310,340888606314519,393665164447768,464033908625433,340889143185434,393665701318683,464034445496348,464035519238173,46981746718,49129230367,62014132256,49129426977,62014328866,62014591011,389272487235621,406864673280038,371679226531879,512417789546536,406866820894761,389272486318122,512419937161259,512422084644908,512417788629037,389274098044974,420060960624687,389274097127472,525614076891185,420060423622706,525613539889203,420060422705204,525617834987573,525613538971702,261699070038071,420063108370488,406868430917689,420062570451002,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,459650896138306,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,459651433074764,490438295785549,525622667874382,459651431239759,490437758652496,525622130741329,455251237245010,525626425970771,490437756817492,490441517404245,486042933760086,552014168559703,486042931925080,490440978436185,512434434576474,525629111111771,512434433658972,525628574109789,525628573192286,543220759236703,525630184984672,521231601340513,521231599505506,525629647851619,525629646016612,33021399141,31409672294,33021464679,31947067496,31946543209,31945494634,33020809323,33020285036,33019236461,26577834094,26576785519,22281818224,66311590001,67385331826,65774129267,65773604980,65772556405,67385397366,66311000183,66310475896,66309427321,67384742010,67384217723,67383169148,60941766781,60940718206,56645750911,302267762492004626020765824,274910391472257,266113224183938,266113223659651,266113222611076,274909317206149,274909316681862,274909315633287,257312835670152,257312834621577,257308539654282,556419732115595,547622564827276,547622564302989,547622563254414,556418657849487,556418657325200,556418656276625,538822176313490,538822175264915,538817880297620,279308438048917,266113760596118,266113759547543,560817778692248,547623101763737,547623101239450,547623100190875,560817241297052,560817240772765,560817239724190,543220759761055,543216463745184,279309511921825,274910926442658,279308972953763,560818852565156,556420268658853,556420268134566,556420267085991,560818315169960,560818314645673,560818313597098,552017925607595,3723878398533908750322635641005,295011697808224143180173494,398064284766396,398065358508226,468440545136840,2416735833167861125340178550986,468433028944080,130083280804198016664320581103066182614669075943648,3763492480381300689685440237793,16950504684325989337030410764894259761806741732,27585315141255268490995351576252645,36011917996005155180777,28883389355891336869634975299932394,345287726633200,30830778016307463190435649757548790,111413072119,102286266616,25475914766627096899847914417197305,36750057930947762262269,113023029502,102285611263,99063206146,468434102685960,111950074121,102285480202,102286004491,111412809996,3773395998924552176819246731533,696981374102783361978077160749058582122766,101212262672,3733781917667420008022474756369,696978715322273238487904338121409338806547,236619865813851644096680911161841193239,32470161148251430588697,295005647095979992025796890,39191744799,297431763849446150641553696,19797820673622551787526058064613665,2416739461273719718727813075234,101210689827,33207976841616005435686,2828570663971066151,3733781915305948501027127824682,3763492480381300689685441286443,3763492480381300689674971222316,409051883999533,30506011840789485334709264214954287,30506972598331164416485742591906100,3909597323735077173,111412285752,3773395996563080669823899799865,309521907741522755330183482,2466237714718169757560147808571,2972668251002507581,2468265072334999871,3855294611787321664,114097164609,2828570663970148674,3109858921857390249244942471494,295012731510465797989470535,295011255230437562432753992,2179001770368223919152820293962,295005647204097169408266571,33207976830610420044110,2416685052970198506357725466959,39195906387,29517817253581004345684,29517817271173190390101,30107896891158669955414,30108185121534821667159,30108185147923100733784,3134852824983638362,3711348765417247068,26861305980577678692701,31583672463447323906398,31584104822205959606623,31584104822205691007328,27451601799733551108449,32173968282603196322146,32174472690159777059171,32174472690159508328804,26566410312165588341093,33649960036470056161638,33650104151658132017511,4143711926126645609,3351060798986621291,4215751927441756525,4215778316257694063,129756600832368,129757137703281,402469848453490,411265941475699,398071264022900,411266478346613,402469310534006,411265403556215,27452034198080779260280,31289353326164871090553,33650536567599693697402,33650680691583862575483,3855534333513404797,4143764709665116543,4143782301851160961,4143782303461773699,4215848693592887685,191337842971014,472847183614343,481643276636552,468448598135177,481643813507466,472846644646283,481642737668492,32174977212080062009741,508035851194766,516831944216975,516832481087888,4215875087778288018,4576127838426468756,2047375332365407694500056957029581749096854,4486062474086584727,2436561010782828160068721873309,3763488852275532137509664199070,295012731618618168333963679,2416739460830457272853517996449,2535609505025620501427032953250,2535609505025602480425011155363,2386981745581888718978416480680,111411237289,102284431786,2179007820014908451136674861484,37635699906033354150318,20203696715578226576055978371223985,32027385062549857800627,2416692306082340262381890441652,2466271564641497293737410826678,2466271564641623431916009689527,2466271564641497324523736404408,301058541002038669656854971,2466271562427293443953771581888,3763492480381030438512956445122,459410703171527897864081860,393640733708742,3224852227480261064,547623098323401,3981650504696467914,251482546378110312668205515,272039746142385536235868622,113023685071,2416716486811801317281138250195,2416686261453242209024809800148,36750256177291491480021,309522645467146318597034457,23762234893601007636957,27894593875670116110817,1388496958548881500465190639003944322732517,2535609513438380711120369193446,20284846161028591721209543445680618,3405101791461773803,4233764126655844844,4630230433353634285,297428516934245611226206702,295010370129103360006689264,20771713134087215127826616226353649,309521907705489559727772146,110874169843,2535609509748563508814213517812,102284235253,2337513710559841927693408276984,18332410488703554166766499613600878399942693375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 39787078985967241154194011073359264544683022149275142423056077016587685041174403703812464544595464484928959777814923475495696103809480606552158859454568844249027632752144033693547578621084433059209406545115952194600599681962287742319760328964048832610408171631053954158554298110285878462168919626955674184253120965571195913326812547534588304491223027580785004600330712204580330601304731016027019051756856731582506689406916690691982495314127605842371127853432827376227465496036956580774385547169163795298955439686270332427487410631608740570707576691762342966191388562567664768402236375489309767879094701014946115493234132234601903115636635990358816530168992820517087986631260096423512662984655759698655644773954201175235629784041445504075835456948222197114921321523641430705697915762643984746700302000709914449689320850664548395998296834963077489478168082022723675857282082627619513859952056601589522360580910733181711089118476971499266961454733322596737704635954882251886188430738879269797708614259743116421809681524651807492963045326307335643808217343056527268645483791169666643920555595093363730037025974414957438216351643655990397541449816159415356991673917370745347355395402067176063037742870264676653064637846676391622054223467084536871520670278365186430168082155963934384375475447281379256944667680187863967612546573686770139643486977741510436755789554184970716378434831341120971482989920425429387064154434478188262475722569045213285080876658047460482119926777188526939441666258541990434870518221076793557284285296724529900488009889629885257773875103848698120353439568421832826266514150482009235815746966496440093147058186360398040081477377650785122081817482457070405595236499292153923362231218754097439642659296093977762995718059443417496676718882628832164419967815128529447202274919376099867996095190649244961815297956595165566380751598643286960631109843459400759165384953817509584787567677980305110313551695300447066163151417702852391628690452351728425045449106568176305514743210229106974733245211406541535023218720134586591282386435232114758957851520498314028640115109791573813183530139834142776990982870926799947820296057521264275420268147041899299571855078475261748882994688405400371437535695467306248037532340031672150754405775309121264353617182489938764834625099765027531422683254513339431240794149729373135737604013721985002532922326982051975130142954384282605943556887966207888824229215662451052841399356202491049615617722687835875622108877461756280873365444159156335914279193580107454970171506780523043918930662829471071803798166382992590190651541786539937556173869760237459903704572677667785605632217414956115463342026543435103849930245833314529822478388166331174191636032410606909264968448079406821628927251455505475795347303952335885800620811684346173357182428297625347458530210997868111078113196821004975795871704883756131865617907554040349205969162328165565501277897160082860750297185157684407223913344948316317747223169525638802940310384236365077042519088045458734590595550510922438782029470088633185969050059976852553589240799568608555602277502064922525957635692302246048746017269160414117191322187758664538261711632860927041821309714110142444974137427720501526068136475514297712988589675924382003748766289363515492894349889197840250891013931335928116252768209118474347418605345997884258447563570364438966677541920137676734279222589464990521901733156503504176559479398936825708838307228464172022043998108854115790282686029000712530768950701481840258322197855579443037835643017501184095107119864993509387569937125310955285333744066949497860163338979002761988733114749113400592554536902199552015729634566508361998661468393489863272188583546038269493583011119232231989605172958800677428388027695858830939077614932603749517182962700418950621639136090039956043647186468303149001744651804148400230262085303490044032709884548487888271361911444070034721310523770185879512494850914861251273069949269952532557150704862261186665412857980663945146377355163687297986721242873328304686538193719718405124479677829339697172835141489623751518758638355639291905932243526869189607386469736910850)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [80392091314101360415056021782787264165755021496835,309522350427347328759075332,309517775202462680950510085,2535609512109710710468713058823,37783526058004213338633,114095854090,3763562598521722343123494769163,112486945292,3733781919438559667069225144846,115169595920,169494257635361510844028435956245074449,2069153403604909313643881680776333404279314,33588908374265346747397268000870933,3773381491076774974126438879766,26612432974071876165585884099514909,101211869726,3535711512562530955135843832351,2416692303573204730794384953889,20771693319789193640304440762831396,261155133526665655663464997,95841587754,113021456939,309522350427347328489656876,111949287981,2047375332365407694500056957029581750145582,275167477691614204853775309866681635382,2900663432448315963,3477194569871135303,2466273990020326953752115188297,298635670749404501880967754,20771653708129330552812377542398603,302259202013680962824376988,308312096280054001072411380,4575870552166601461,3350953018120901373,1911588588438081488895001105150,1911588588438081488895001268991,2139403405146746744934171710310,1245244711414775735298701984378889510288628913199551448,301051014243997462827766745,27585552831790244359244673040815072,3621230590160049121,36750112053307322602467,295011697808224134318658532,2179001774795568617424694121445,1862087911827564296596084659180,3477194559135060976,308312834257920928134239218,3763488853161065929439659824117,301051014243997454774670326,1393962083753917242428111509763975620498430,82955899903]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1257557220544183970674514761631626035674531696285680195400453507350896561485616378213631639850772607224823239215265746639568668733474952449600876455073876188949628280751797026528714726242027018129883238407163178139266007805931839967300371867735412863814641323889787151505425862923621423951445534715978251737595781762562165684086487695461077085939131483980888691473837565660989419627389043630486073552974698872566027259473439023490996234295146201243035351841447018121785744541411511461459147876796224202286132878695137490356294565634743581181243218877112188400249718580350235662875932935367001034251829185181960120564815597159906320907104918353488920084442518746256733852792120941894889000439758473353927017547013325083103730404331663745295713640312293397073395906657315302320908983319307021822154145524110024819609631941371580415380070833173369382994237258942853539960756679643161998489676445008385750659417266545289550504531578274160787495429694719720853519609702566421521876390355129815404676607655209971401044593529763298835127094136248153522139781967663447986309115402954621565049416608174773886881772314816369925281370708249959725118286514939576283700457498404168109744564214024383586324647327862615421762876292559078693213415171590889886211184117133983095997708874961379372322453327864895279232781463801549390319461402542577902409870933804022554502371093530866991575865917239662994824915036768664788759641193105248642083427155376385870768166219346559411440764318337724914121113093728444493312508266022536136614170081405407676970495680183742382827345232887831782536667710421553004713392722474041522871222732487731382391906872178305578124052930346016657276680627488408612971346050540927213785923178614546444449128795693290621703217873367598844297603603778192817623445078394748702650608313898881474767009187142886263828611381828776504701846572865267646884868530072889827116064335223386578851897830507535375895923795000956307046889331042445329501438033835260695045308084493049993374206202440419609116717765401238647895288142875072142591074498219831072905297609522473093634287119463714007346362094110524369461503531356805066729721874625180089546654255840241481551897154069367424349795848841578706823786745039802610521546422606331732467134017856193403650950635598704742183642162913487410970526363848121287247684592562428093923380194595203633898470682215783503760488436480944916051154692761132304025605533636678981110243011335036968031323719805318361763529936274276212218216350983463215990013274030411044510329592770122702132157342264705040093532155639432475462924012130779746475100581707927387539184787669733196106866625421090794031816327989118935461024153436401200498141555969320909863852627718020782905313949721170947195623499480635734057971239750942690662380640318389780324269754560611555118981467861676152251810670211930360359091260063723767699007390578591627678082666040913292607790969554804257344809603373829071329748615257048482962039857348408506842558659067775268920983778476895277027165)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [113022505986,91545834499,309522645737434884141356036,3377211657200935615718815568901,3909566521305732102,79295429557859628966097119335723319337217660687374,86177125392,3909566521306518545,3458898668467164178,13738353512688271525866665707454544426954265624,94768895001,309522350517476503427224602,3333000191993844764,4558164037853516829,2535607095586705378292838962206,111948764191,101211345952,309521021829358088429114401,261157642067684695001961513,111946929194,32027168942536247972910,20528264756611389824956225522439220,1176144145753431295097907438469287382357050,279293744178296237845058621,2505885650621626557101383455807,2505882025614262411804075496512,111947715649,116243076162,50825521785464261701623622491387283374699805339326483597890641,680641835962463888170527536750125757371475,543216461878356,268413411801764561581708373,268413411711560621195203670,305890702523649436389348439,538817878430808,2139417920077911419181570364507,2139414284149948771611616121948,1377628527707426860614413902442561497011296,680629206267975747251247172039073990055010,309522645665377284733539427,538809288496228,1822466579672259847426824639591,680641836124752875560683749268301346641000,301056917436268435808064618,1377628528437742168822289988157660675052654,27499590795084832010215737145301557517028957751388251136435583768510993543,114634429576,102283252873,2822658050524519784743469716618,696981374102783336583550101968687838139531,3367343204000553657863777162381,2179007815440115920856705537167,4053725690921358480,18256308046692092417754682300011670,2139419128709628192471013135513,1355828522015276652745439192563917984011431,3367337156567550485514051785897,2505891693922505007149987009707,143573906237714960561152654918059431085,658863766751302283940482779332308317639856,309522350517476507723240625,2828601454055199930,2079929089491877701312470160573,393664624465086,833110269578391778974583257748692143576268,528174731168527041710248818772874065482958,103776251332241759998686127121452082000767243130068,411048357058066173695497440,32616942341947599754471,3477168178373072104,3477168178370843881,4630195248981480685,18256080245173125262425025298732271,101698030954393527706858301231164953840,94767060237,458007581247128359669228996874755026457757205915800922,27585225974511820179247453560247643,18255753396360871402765121683363165,187014301446562664078606790176477714764380693773885131481529379046783520262670556204406131,2535609505025620494823517394292,17670546815469143074734516496272057658941644661677279052950842830854854045,272039746142106232361489829,115170383270,3981650504697386407,116241896872,38771818957674607781067460571544760435834163925981268525061576,44214662144577086555235220144068110383920116536782,4053699299419362767,261151591625702713864263120,305885389230775280165590483,137396408299465830804906770114369660721789988541911,2440168105330947048079276409702761176785897235512280092720144687863276,143573906237711330241378371768687760880,309521760131528172884661745,11285532906956231637428958987756595660571416054,16876836768374066806367159872394743,2831110373287161127622398658531366639535459485730729407617431805138429,149556081325189919603819454620598801919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 78662734345562153809869103491542656631952136694512355985678420528310116724714937297350324456353651486501356665641233855056898876360170036748014541627851166718527626509253568016449100811419278046967647102612497099901318700697229675646646206339006113504198235912704346443385645137282188971784895054065982525772496684598210858379054495795097243711443494843723903767608118230810927076129354055603681196818950894281652488887398502037125721072257202345026779327140439398637824404917107208835172604864244074161678305339919143919017733642388570964987764048648191662213612031663462183261087124799046593737716138783999361532501077483653850491707437870714965852651596518424091774762448465539818615373736593194506787434880814270146978075215300044317418543572849017700168793128997724248624707166485265085425908849857653833620093159902465806072387198060702263876715433264564914913797587542142885396461845025515803705293196237879875739647808425028674484668518141088445406837825544704012958048164738115325707921607305358639780885556390092592937100812137165580771339864100646068003571805668418191019629628698670705640431396010322914942606941686115907315599394637280695623006321508831698966795801774011346739473882191369500213286229948194101969489075263898430183011971175475291546703833069432339212459877777928117808252761324192376869063762116319685766572922467339134279927418675826893905926297551739195006442938761382140113921750306274850187663752969827529109540625717915815263374395058712172941472248031440597608011334551152988443578892628491849632614117859263518182965183820906819160796732599200974120461335650694871801168671075379523883237678706192157317702983500778210692696296619768921731281816586959314329781064327761426660421106037558208385031044214148153960714930242105349198870149668394792531464673897057018088148029684824900043626525254338357763351666413516655896493848020461771937904347604837659856958205958232710092295687364769403718196243155452745922256743277489442625557400024235140436602197460624189971499308011669335600362880778257832323533271489155117868281444904279136977545024816528109005725914882832186764493642440050133528122892579666647135055854767242300813909174889058786548114649822460683467565077327660262243679704832235899569582573351520032488008859138717734530716988504615798930161022618557720670846511420144063999638570786632608506039442223136732219957622643301336921915895671495230094217465736690151962695292847858499066700538077805866040777938217797267286447213428530969296822329441712447376029356529774269646113997512732439960197398292194805927397742528179209949801631761985921686872851239523762958799737212951843841523557070972224739874437039601781873686492723389885704240314953349241148600536817327084452009887434963566403128231019076065025782192206710078469792438918925137290778135077697373755338367029811516410129907486722601327613840829223763861017565338206216429445098523900352556511893496670309217448560217494964668604863045090292406502085167877426042666871360285362323664629430185543864688173485347661463422417741479232498969961773144269140718209446608374823104207262153)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [101693649557752933914746513027089208915,673538885160910845210970912489533541127965465553016419,2386991418316611182935186609765,3060260317385525874907511395942,3367337155239348846021986358899,547622561388148,2466273985887391398776219407991,305894982708713084797326968,2466273985887697643546584585903,4053730104537192112,82219102192493999659364072259911539739536486700737,9635081746327066922024047902713458559727834823,61151628056168053934245693527026964169,64474698045630343616505211177727825610,64474454488311732681366376610561136340,2525703575124884535462131930905,261159709220025824889739034,295009779743183624014010139,102285088540,3377255188124370147898277369629,85080734143383198393100473984323557153,309522645737434879845340962,309521021829358072054552356,1881896164038803480619021932326,116241766183,37340551996459176793897,4269795122970203946,4269795122701571883,308309292032646041167402819,393664624662340,253897151210256208181925701,2079920626715974224237244028743,305885979526585640750290760,149555675657152117511441879351979448149,162182367724748708061852624391780833261,89160878097989621955873722949993244981464033007599,9635092596807244789533304407824459889899640826,327668424644604,2525699940082239386080355620861,528181378687789020903040015663630402328575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2852053045918932021962017386840060586130742960499774656729217265269296429175911490824587166547648293969210718807061772791023277608128227484098503756142838005557864132485449975415976312945319376108102038796696361897243084295619068708340595016888129004165444932273257072259195558038605564119237830086253394778471006907484489914966532080040511696122768079885312525177295491913886203024420714408541690270692710843839747365508536163213813835776720802990189278202335246940054002248140233422092898678938179126994260188367953384917447913125431967521210068869715535159843059284379512117253971571888438309298513687892411830637911668276657240759334914624091846042504487066950446848000688969296358583907474831457111866401850049544201416742542814566841964125439984420633128154569522662283138267577925022984685810406195194962163764528094006832301048136642958108990817571610420904601517224416292258693874816621333313940576569349378941077267120804237964830668872840483814221039686019942112942058957664505711681279313686909657482623288694304101012169310805644933131979388274350279847701658535296896482573160609249293966529825286739124051857221070626971621468796541685423881858403549784931580330857587193838146232257537241180319098364949453864547015679542699254969266071172227154145042649167449089766352555573543663017834967782419904318316719975786719905641837564210726219346198498921815520195541814125266945921852923380081944698614503016115487677333643460004842426160775104433440286243503167434363086722440731170355492418700901175118814261469673272805973548130091161148978239342713470438740710963939152071556565310994010199450474069475883984754770779262923716357087699420250262523947167999798405461448378778436404557275511163302395302373239757913965769870323442301960798922436513712547624053370764112456861201113255755918766601773721702076833721485670908807156956288484670552262834134163728199843941470703470851428527211172436314501211770669231161344492356060944429949374489230888576889595045772248176352514909183724098824483299787976038893501932573315502753063421574573359721249918668583176654645137859498903187883840079107938108041157504856589850798900221399901299410354723190411408871062373438011107991543081362466559319891530728444056430575217034349639898037092041115964215232446263118085691848423652233353808632085871837763665978584624755918142038208870518102844952223972225240806672703429566116658675017456648193582031370401514450164349354479253044673081824518515430464480168847221862327597219142971252010710606463940669454902620555810335602117704779044872405690105029025827084345753163278824165493525374261420186142601902709722068604534956583619360795740465130706528912593317928772784319174874854581922696642208565752824506485674269386478295364108857547885554837381138334670450967950004911791833256220610311469796068761873483960900650250188264540835974886278676762688589147489362115480444147650413977)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [7870416807654798029927691596470279,45200380361210776541299313262430305430322151450557527621933189,272040779574428810957789318,91545704586,83083808856980755362601536536185280651,83083808856980756100471299484567345292,45200429266361112827647064802823267942475293485794381139417243,309522350427347328490182812,1225160094902656701037130306925262658476194,305885979526554850129713315,11285532917590380122261943217014055613738293414,370281917972332765378280807628806360037819453705222001777401272500,730408836828167566109301967579933023911963176477006024,2535602258555117275268959967433,3763488851832684163550658042059,276871759909884336913651976,24849198853464037762976280355316317930958475269021797975102287093833275769,2228519375481486008107172141440,9220166707252735801035119442904544923966622921579581708681,301054408372735064688073138,309522350427347330101254579,4486097655238760884,2466271568036058535243105212855,138256263751095364124000022573430741432,116242684345,301054408678979835053251003,2822658046391908618701372398012,816740823970654235003679097983485496957387,19797543371422103634332423969348060,4035695882603043294,233350430457794278639737313,2069153413666262040848830257955353543186923,15659604967093457588579049094683117,301058836167914263832041966,301051014117890070554483183,301051014117843888650164720,301051013685478532941748721,2178993308330280545306609064435,11151728446395626302935516516221811304184191487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 459978333995287798452579033110713418001309021346821008733725354314500331080768065586707185776518217224946580408644515721251072273481779805260761465576126360501891875854179695355816538361365081303251066516030218979903504931710583993446033801660245204924490974405584365122287069360288424315258884678017056353301027711791326972190584201805262936643371535812380585806711068397048007887015778360092190407030979813407869520044839258179083587413193906342699153330185599805974633937286189870458722457345285581123507774214790824309693883679177324012272358939424561791450178832221731889642816800451986664049215165470507880269611632763391979885604563577440816067521581055859859849601281502017291231514391717258922956779819381853477542616505806532751089790764760451864609345564582912585894058407571607616596684464450926140882878983016028916695099459402071458350785463953533529445216202904985116410385209267270217631212665920437792148641084346966350423818806154384566808486933819532472430590472093730429088396525374039349873611665692373063485299625027725851437944433086019273054643190019453776019570069932120025802341461196454337616252354599755049406675147870019920469362504757792034400367750396629427508058408915070012508959249583127803687810423822031357833678852297435741536214387509736152575424474383983482365270192136541280700917526639866396827347481792439932613527921427225858742400564751924573106095637091117306180380454675617703743222176504676678320799210461114036205403010128925967661841741569152622737733330936122717581409780411478259201918903540738941395678420168221212590141843489388765407800190660258159488636906915183239892779024004780547199879845413006620289079725268777604428939164509279203653228215992221638529153367197922266799812408686835784156702144525574683384480449709308721331249648913535582824761791954921708427723154805946693222875057712448606789022743075527760389508171328736556632527481581033663083529045585849436301434949646799559336948181371200518740163599606538198095394022427803303100335691951258193624001062451219814374882495676951034060818107298986894034897259610396835786350622790320501888748011749808949681461040317427952632092010626078466777623626169714641661335791307879050692591193013685746316912842261308636244651095373298700235226758233729212086078824157431087016730803768226038166787765537254792033165871622182766997769416045110292681523171519024171313115413968789829335395949684338705987726494191417525226001509677841944396440556715584004612345700595047664523114069533161658975340455392731038709321727690587134093538577753214953186167505631588126863698429088015526394034335931109624831644302968417386102167590227061375859045846046547239321331123669717607696318025442075179609905995295304790978926251638427507920481268040522597317920504121793757730201511735706134343827427129397469758557834718317616748113234016113815208527749978745388856968431542013)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20284875799048671740443613452081666,1225159429233894267728608712877960985713166,745377902017732390609997131144540583820864823575222828,2505891698054791874441326795313,115168156210,3763492480381408725489834433079,2466273990020489103136084236875,167501226145666956591578086739691313742,45200061467431305103594845578803645989449136972102274539461263,308313423688925805147921042,2466273985887697764501454625498,11107099720120176975757126215014334220005677794,353823857967985190987099283155985962895739972157193966721633229592,3855294611787324185,742384746039769238539968084660934438083442932709989205,174612417843345736242832063153846616040052081162339183122180228587608261401443,17282524576943847496705151156919144,23855145166766374873241207626127957218940512882407584427373567851098676079,49820327238455373806506243804757059724101746678015007417211772,93547211785441432194737451414709401635160091401097,295010370147111160102132618,11106996258989318128175276982759496348070189996,409774027372537691974106437821995702823391574289539292587138620351,27499267237867574193494066357799795000277934515366387938312207852657351655,1355848462382493110697730643467762588064748,11107110603837383503385668898249786633925467119,90988111940226920554666521228037585231289181314037,6179683585938082478562044472495961191066606296566014843902,291385067815231059233643519]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 123520761421604422937914443458100206757153468685418494241773026316656844258633268705557745590871534328298945858630046354893813452653800835305772921483832132487984082934958543426564164231705633727330507290029134449999975012132558444977946023860405261192314130060988023940858946270530423445251035548980386394552173644944402569227750459171935939512953522837550748665696944058182719379397219783820379931143655628209748482197679585840385042685844142935639529027649461290851834869421471881615705184047396143884336852883175653334705081757625115273307288707424273372258513283665241712846910547532539689640985823993085609968780621360337247507253174957974032949538934954685784845861465440558393280128350822966835710841004551595876130022441594221292809400641229645491836172051506874289223197347653749946696475790146287849297215662012106130689739008776003362105652496207143947976075747274406375321264778496226188244485746881119652692758415169486325680884298379902014780774446638572984313736865810954277151957026223146837191127141949136644947682604568206632894452078582808400780342260219035577395587245587685132618087305336181888740456115803388345978401777955146475128508750787660336874720143929581917093494516435538266232407510199387242412140738096443697895580116683419987923286947743013665827740624256414699692171756832010591600215967133447839443717859849202995121275048477863008475039937407783844772836275542456299875441134187829673718228367864717682030371722865353631693793305260183145975898411337156362831385503941787190868473930145739552203323317307797216527844993927550832946459577751213565732282311993944426363648669061825070671845705340612562610190842107323831793548074857824289514930094752241282187974727674139306243944664509890366311065556018072163923042192272500464596692146536063769126285005773356588296049623622678589708472108861292026117541413320546088157515795850251555206094860578738971945124690204677161722946456369048230622536785050204130262522010965226755497107515586016154527958914022213408555513070192144648131964554940522582311579826859876869732604922326023495881349771927247685242105014969231876120285309286213793894392239337274194124320487513125313798794312516300917021471488218675724454778980112308175944176338549989657515045684463360001619100579905976702844156812484427882203360863373123107209686338783234385854232635982302690237523399822648027098983325645108082920162207405321211899041402475706998232376773923971370341804211415508511973643614027104880826551082493996225273460584735036873579549725576502160943729144636720028633333015620850922290034578698006297204373028225109933391773389006169461111837837813446210080651897902018600903822160007432304911200963196499513661068909313196944529304627127996273759198169295278709770138233627307704966140903690669929132123347953692984926010491583321749119460868097108159889461654891145312486864)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [35569466286038946716672,114094939137,63143360401922691580040147241789463610,2456345078130338049196224715849,1050894312021843893385176721890033802320978,153468778915926693040931471309852608379039347252350,2525631025554398333770639776900,15254194488525728526929091183090822,37783417958417406106765,23192577515828976167803343211942262224489841636953955338352479332127349962,261151148903849342881537229,272040188215647987469950160,301054408534926234663263442,1426221782360233415902503280011,229722176664692030702525836,2505862676308218940559023152526,2228553221272238479611954765200,2228553221272238479611954765202,1911565616928488776386426609043,4630248034129550740,3855518929074494871,18824215531317459691448955432082840,101209513369,2228553221272202450814935801243,17525913461963341441844470649494942,78927913255230380716032310205893644699322022239654,5517516782851036925631941360497252756359489596547051953576,4125695326173928873,19797899898157845330518907764514220,261150558553991390600928685,3367302095947641991225313729966,3242734684593888687,222468621638926662837902768,2466248598445702087253022088626,4100212171067032228439365918131,15659842680596105442085650321677754,18256308055159443653868521228508605,1911606725867474842851360611775,3724034349964639044084047814082,9220166712734303719355570171628838591084468483827780328908,3459030610936110541,21990698862814687960528,1667601506366559374115210203732818839656711315326381103117221044286508152746450431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4879514631341228310495728605494944198825216034482748785985447836726530048733346495103598829878409908320006446232377833705761620592397795797824750734942966243381898135082280922312453115097381200184249464907739872405716522841750777319886205802073768382894100798647112895499509065346811873974634426149861035346507352641721901230279128208755480731676721841863195026353127329994217146248327295560982387263282580008621032241136848592122495570423315263749494212028923379101018057542888248612257735999781821610132961982325588101430669687343455328107167345418102240024019179541710995100802401708813533094911024835046375131769871367394265173336243041872732276483957081719740215565374307636287729537232732702958173789154981478574729844498273821096774500062737126278273108958676784479924130462502596314403029978224397441346519648398062832820957787734884302216463242030396561964277948041035175840969293119596438805221519629009772590352147284585816936090433967534876119540991748822997583333259368249510136541599603185149912245830202615360101484683543424815741077329859744383413929361501131371995495190286405208134947456175705577597441601918446698542688208870189475537304663675388484998598296734940793785414416346042322864847283812038366081665194868167447319946495543771854991386448433580320121852769059031913101500024953418260640850161197050654146657148829760543461293626593601280552862255336929349082973226947798214094712568625262123397582042209076816989262272053146605972589736274779078705648422261824161217251407710230084579338195047754806942693244889041571257978244266339323110903417587320927357267753816753483031698311579432732260569126566159922338007111060861609608296447812432507764702099567086399713406562311985306661696172036622516067858111037776064663390297790294538801302819459937146904764618951450760096673198656869091960558774920287642024458068970570029063492483064362493037432906775418144212695674178236243634259060542878413977532553298984583093505882537123310957835488609175739251620665050060924328852641370284490207170133423249248038854421753574177869438378066159761763623312698616305987373274216039383483461422266121117002675530476016261810329086296313083587243261247523662210918171136093766819791531642643343477198254753783077174855405746990964888568164109710554064446579681213379250733936634449359513257461138590293002021716335647696423767804932526378127827126311811509371927768485770613079582912005908432388283359403044607461205921191298869152857514601881529815489552239577868024658563646421614022335885263374457873298266277066430774209784475436174710802771819136199963536258690159486410544052425451185827310982734983226379383080637820040950992338984619640155714449907627828048445299559973103943809748236891779015010200495551018230514889247188578431799796334876340714011450647463992572320729200385249283491178356075517932774612321804411396787154243065673214437345300101504181599492552537383456910797292022385382651233085178430589528441928)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3260977809439727111,455778612383807453159628296,309521760131561166825889335,2505891698054629703074910248508,115708173885,2822658050524411645567264464446,261158970269176840963726911,2060181287704392399250813886029,5296906269002224516197221066009885183316497092315386781320,3763492480381354750471275683486,2535573240645719407059767664287,2822658049934151910196073209512,2535607091896852215377641348777,305894982168248144163708586,2466248598445701970702373592848,370281917653427024246023095539205620278681360835604363035172708308,128285755728279132626363191233797267415,128284944194141589949274791971480510424,296213539789848903067770841,76513320922,3855294611787325403,538817876074460,3019869498896641955603515872006594776960195538371177437972178081030140,17038749390556519280174693125758975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1897918130776629512389742257351190303819343184887869832349290246422322248011887596642387087339517751843356503097222449314095548939768616074669888346014041830838078005264235053193780294045154784852386814741876779211199262524374937486925912208114402768192731774594954243287178121464388516171154942294727313805717333331084370544347600219410101245210702508957143852627422642418559082640070362115648006757405473154294498975841929355942583723477994309321088305630876219545914317299545033692438940971813303131935644528677788392201371613806311738628228940632765215071091131606452382896893090119654038898008878053923691147848385850014558699341847415161763308689242085120888222146881013568926184148448477658036210549359865664020416649206353029312281890714924571326383400985261908330640002865142242902576744512136718885644022457822721390856890516235054887573171936291882973883777576567332320353722963510368825392488267825257278600688425064095219077809780195915083785212558421870611578970528949932251684988169995167769143892870457737484954466010824434728557928416206624013137974943532532799533658356817157825518890435158175133581661048504452352859014184731479918278030915846970243206736148288379383210440197763216587536108149571593781203598838449241572617039981812615440899401217122162369128870996939065286010019854327473944355310642091641560678505722567192406691171517144047063614193125150450471515762201212398954613730160023016759644713779127392108945984305313689260203124131536016726436017131918146871341942204193467773651259802853959965055882205367004102955891091909853158583185905305461600653874884685443550237504920661391357397959879242594241368295756794977355400445761887887420263178726501730710467593423075017493625663924483819703152841636266584132985491698028603687820312831774102623557108312065054220862611498314037919380586933856888837653155454563256509031102092582799708308429186942353645204252592750774891553942423215343880275036092576198388319437449519146268380774119712975532232176186133593074511139605789744288080896462383535740616419821678750950497215375363481392567832617120692501537928808727490171866654947432176572951163781972922007562431408518840988778847324645110711439736146436409760971448783603091986509145717747921884277936300936870966777428140322381455468040733782773394329698232556134657378857269871962073583223371881411189803043053770356367573732584924107671759512554243469748141183107848250683542933329909330878922576058885378480623376411240672787407097440806467702957338001858392756912387365415949482539932869516275791369867040025179942020982660594216729831241848742720239354271479556856524261814450297657941640007117484413776518283218637145508354449518095437398528320065929233871916627522917026951637781539536942313243464261639812869780982325070039467491515786738213016335228947604811971786910468059700245428198856848832279053250228130218972703866056408249640264263694197984445276814297254998613077356397000726703213534410561)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25070296340731645169339422460747787,6179740458813511414964546282912144771305837330633981075468,4630261234711535637,3405119383649787926,14686049306118177408229581032955928,3050432971794649077610860650521,17524942806946713225198703554502879,154208947168406564887460705820456657211,5517633535277922159051535611952539125997808576707101499769,17282524551555076830994255248662909,4486062470865822082,551988664082820,133600070740886115539156060921420489197,32027168790795591131634,2149306930626099992402819260923,20320898299059743660306780730906501966268162697044041916927101872996917759]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 96304968333363842737948342683926422326505468166923376608189313941374696483064700117117795762100031589331252427219195169814010522958703008296268861018196109081264831073402366129419162757416131897830000528038217065437278938385106173431839632540928836415735694937097777077466210169396995530302408346063841395813121608493668044729878079137277515650854747079473946548171255504880945633137308481399359415246775282530932846779987444687079158056377876003194099159606154086563680435704561380851257601402474941840348250675161949280119079503397356322018265235399678589142904584410500872423406215282637418561166497674279282471617624272219573226666655124474590606136452382026855110393936676724799294030936122910435083080226460256118784262568811808089661069409916931561687849073439593899495711840052200392176001831238103820426188713151269423482268142592787958400000997534426510069153063528127386711735850279890138962405175607611800703017919137266136566006127740584466617895520223022435560193532427538484062682159368358501292903043622576196367533531041502978687672389235466548017417578809235462820372929022234548298387340205114646226080020954294017729672143797570543462422416788585898240715345004337323035021550704365782046412107496096346193780605136891755958604635126843388251262057718427963107430001265166969050210914009690691308042767534974161424956385825134843452357541488856255740119295797305932686683337214583596188264919997825406881905338236704071339589049067137580909172609668145150019408776598749791235118899322032140707087823483459291397018564877568889585411623113073506886877856599077363095630984114184913360546679674854879457040652855041040734254352262028941144998268669029508661796348946878120908994620403855031108828477756369847002396939300586646101026162140390156001931803823955260761006161778845714137992894565435198292708606869193877102606473252856557811656205453683594343257696831128884907685913663958876528757488481861472829088869875434306715073568169284847287602656572919349103658915910844788787186105925110036212716784292481861174360710840362250328142830092640750904333826084244089055888206013442413324876455208775938578805157294301110785884630070950331583976521622784533545411572407293785270911620520233315495337874663633071157540923226317958260840293810572903065871254819861236816596641405199074316459192365965265730642845861487473725557682825488285889123539159301438130268194690830316862038318723720324115951703551019520602435429150964550413940470800047561026139559850887537603373819495925025804476527575693478787055505273342695077154069003297616934322020291633743848558296646371247720449424286182485310482999210042570093161571801376501534844068866354151942609228826539815665878865682172999977633762300217111972626510682628646314262684413534763075022910348345166187190707814604954986511623329554648595828076120637968)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [305886717450398385488667246,70525393905026970064341384231878509212588499673856,3405132584231773004,7707929736562828562016617925616635,34399838300349620723728113476445183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6801146137098742756157226746381386862769260780912329425248613315231822878013495178604830076715036356235458071508662466506019272898395569118159849035917617764769496616892722172506064229293014831215629613267403272024810541552833990681598860661360574503908867526200655575982188224804638778985203157263898301533281643520724039816108612485995279609048362290943177344512558550255706197052659237960358011613589197106185149618465423204853201573985400906400728113495046772408952898411678412344432596813553635271980077129896401973880794429139008800958069702525130461618570571060717180705752208214317894832484761455717851165956436197083082339760234104229996162864168620176791502350057040607451186915078564368423778419565876984810605851828992973797586870265716118069476051121637399759970441110768225478838989304092019015370156880229511946165992623410308123990650509007356016526858910680293459349057993792586964722442934999607169918115839482677753281888455464725563316985313895595333904109129747070535999719978783976176296658563211281949402179574314977999744732332067454090784569803948951887326583923724107810829668253930863928289984959190853559305225709504434222248292095620336938030259118145078735094303532132518226883231150204685806455435810944150866239358472182799689223458441073286202383353985998960518955948501276653403332674753107238475035783317470403311464537844740612468626470442055140261409027305890287191836118506236789381532687426927114320667937186803540339066913610372019460904229685358797149562546814896880643582366516486058141786605279425383661600499741911326264393473955188320012928650086738248784109837079602482066361496870436423542330985834922015232818580392991677821061603787907007679625543071620782010699917906891474559651446313699236854628059351431963868149022602988644417705751061717283470683557071159130898374429016681894244058368952037208933399780428560705171459404855018634408061536691868369333269980208354332897400286867934491610777674705992672475425580734402693929937848913378069854602147561073065564991221238433898176275870648050678509443378460429232747334483031613888904851893901162782687741245221652179787552944425044457861046441362166322371729850497392359298700468387081248507135270865686089968929169456189859581342132341347769051322864379059932706991688542362067779112276912725004784259795511672612847685862280656352613713821497040956706921814172190709300349105407215518667588470975758619009518859447074411491443987330525116749862984933933564633454140919909033789548138362437589861417077039846370718143350495158642155670366777260486509910157812884545431881818835007201363281062580144824515500021497992088385586525780235415172100305283170049169302049919106493620091522381693299041674981611574868173366874947093232870440944182546864375864436088485791010975305564968)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2505862676308110854167966262273,2535534550739288597093896168450,3525928884092087371734522668112,4630248025539617964,309522350157060982103778479,646577465386836356553291618359459477075166010496165045,35274390528624593085622,111411504351,10036511496778679863754281144069436757753767151,276875892503038181134443783,31878640050896728401167,272040188053505202720515509,76512667063,500940842727612975655387475453718418335161,45200429257379087890977471967734419004748682587938000539395570,261158970233148043407828467,464033369695732,43391079193103064955262471870603803953045273658131147984643579,3405119387944756732,2139420329075095478661362460157,32470161110855148250622,27585275527173273471049207911163391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 39251126269801855996246081989655401038763709487793373217913403074502551242633263810916152431282629385195527230699232530733371794259342586124143658514399682027558378551714211875434896060891062535857204172247552384373875335291177255238583018391462463385190702521174544101876853462725528775242391862392248260335412022871545324293522212268882397708151759178820368116296332963526082421630724135273830997492963301565081138458548336106709181521156658109218480325032233858463703827979328499450701700327198536500310647323305817065224245215891426757758430021280186700657308533550778895666225459320118264837800221036889221833951128763770831094228076777550276700496171017320763061876675638261049161990881193890308418318602262213172467860344012311222453357937549329818505297841607871290821852699360943325609069481591693992135056689873703109903522769728764117411612859865649307530067714077307337880886182728658076207433611898297325718680131932615161510853813213857329673924988288986480087834173892330162440458764210973151773389450108876069230441174831226524406843437920895870128187808590512238487907584278621044135164113778637087031031370083865196639001482270596376865014233052687676526424814437145896591892372242593650049649859336615852768999862127566705986706167318655165724360799622738524600714437678955593808340050062282870120103335759483931685084734382357417829609286158109914077076534196293663188488404483151806379765149467299860981420553744736119514474751221047007391423723739393723210201264475970887762671668929376179218853177479231245245550894943406166788291971102011371899598458631263098573720134442005467536177697630900214554279525262188572690562322218783541717931496349881885648631091687586681709025482356682307936720376364812774088050703015391628926624513573888175711278569442829978170809585580804694790229527174703944002089634229210648394924902857882074014266546917021415832560714917952685613019504778322566635810439755633003838567326663509833364439528991647938579942574617056650919505409737966616366954604023739475930191737637168245359642308308169197714858950206818803111337792066425792428132844387969283843806943662534907705724196657091045083633543440243727031453995774089202551331655092075240346343360339054805175907726667866815960477366063630167600869067283173714391020101833300494557929891397787253882701705840489380396717955630415201814584008566138148122054811214524367414140734267493344093214993095530181074992176507943684971121011954398386901719452657476982925099046687361342498911357283597806231842753123731699812388412294931115023495369195219830122590603089001078968346050667979459279490878420710369440487454699762047655187476374424175914345671610686720093987698845041118169627336614689565451973063385405283814573989511625385169505907303559180880432711112119380896674650757720787442689476982416112714251867791194)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3367343204000643734258934490624,3367308140872104142332653872667,2466237714718043645774659855901,19084645312568884083489588911410950559921669818012180003595806,301058541290275644221695520,253902021222753659859346987,3763492480380868238557358761517,464033369761326,261150115777978264850507312,6277847113288742956127421769932883151098824467804774999617,227301668694507496554767938,301058098532389076026009156,16949922188047217948074878024024643529871337082,252578308395567444243251493329087112828,78927913233417742570659448823817874756916310353698,6081588883621233554078636180656919165092344662106675783574,459410703171492704633399191,2228553227175250637392877234073,21314668886574560166021779899053005491553966390225234167880283946800555963,149555432050354591664331365840530319298,15659604967093457588403105756784581,49820376254352823360026063363073672561855013544921803073431544,26947397129596424748493242584034523975992389882800883460458006102801557503]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 379648558141347139815315431635245240280821532648648925533183821016425292694485242076335704759092617575663780366429123676952620494628423299800245807420591495078698772765671510294833737849745140065518717596424456115978961202106713694469239096548622384420034292919662172479876838607331953388660870242684745473383387837447289500230479893680431467639637936766845280254160306451012957057586904446190237668847985301611429591905420901898121484561145010860958641519667367837871339950359678841663110626326024521741719037485258564007418396622546822687657082602765857441447452466016644497859420023605092372946187730292682961430208540985623841362292275114519774437436991644142406940716779911379562841940870244677560207986417681176090650662803905096450396714890586396683475313743771439540968789683783405034904844560921810216489888921163124039512357166574720564343953354060858175347455419593786320392460111506852126784055981724184946881170908125960145112496893695435629731680808365867808441993430405365685209147887072755297642534842408837782080837043848081044157746588836849831946111774418536964713422844328906333743115401015952693662612239053075444913704173514791617392626244048613040875751638558831261606280022583067104027460704236142362303667686774484827914916661882370361014355780410977626322915468692533757338057148303646865621636726767024993400532982330179371130752826237634098795588904289268407600982162994597848334703957168150331736209793850676843219083598945352197527264526336331636676435457929158064598063644027779009677145832714021903769393494806331096464745932977643679167673250517294632050790498712947649815035666885033473674598697424992454667352282709384948500340919265198998954473563915448996898908908062506705249646466702269097897985707773853684660291240648030626586964292269213969384145223515432456334092293036616301110587144276899932756626899099871520628058844225107646334025260407748955811307652874235488403634013053884684588067854387830334492836632049024543382135590180837574910802592024310062712069812929939925204882689504790905409456575988819780749082496659298158402285825408213904472202132227044901610085069679949586132509615136708585842789418887235829259378904784544787130162379808236000949828065381025252087721341087489569973563628562077170762736191371575544768639470171337100068846168304719110679601756090651722477649509187228278951760150732719390769492657911297722342752715858360112965496003008550809572006225549756230535106021861998875268696468727703486936849673851180572272764184346883903667382527505833055676771973789022747084676499043092014992491956452394696748464915133657819928561070113731347290974890196417917546032074796528601659534653267301581772334727538768835461193754053318329638001748189086851752491927703420736845797327559997385270396607533155407273461698822057285418049829312331000224654731023024377950556405632360340849738538305048)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [114093631564,19486453443291104271367869269432236264109962859231865722808403,305890112173789270858410083,253902021276796855387793508,742381455519876089671780306857619844802742950264219891,276877220307995825177274619,1851340786573205404646491160347910930573565,5174273840196140618331341941049137205503994114,742381455520170111581377940786416484664959311783569747,2228553227175755047148752349525,2505885651211994240328923130214,50825031288104267456328461594849431983520744401350418705557876,261159413819881673613486454,107434022906127599257036623644341818163353243063449189950576016555087381657974057971395049,8564117781460392604287824477269698420807182826,207180599778336737263675004995319431062301147649379926892182946607709383174655]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 115704776515264003588698237842136476436824730517057705081816431380122176157343383496852985163052857204399576110387648082842266371696149022902912129519511509229511422598424004726563422897338505879110540124231978936328282806598915476981917600498290153330249212158571112544224367706271675515852104789323483903744931149949384882260123463850728139898554303699403452327023384231394772750551987272832769086345326291993138732267875434070518318887734071731460229428348874635659384782628394548405651103431112839618798896157826896785846626650287652038434634505420631871951899456995294539583361388647015955353304728905093048195891669898005749052385658394178710527022910522942603681318367378565295716084324962174817756948853834808290741079987493265144816689677697893033438258581846563736651377337353484121566298185513192649433115478033002191928337747874891474597000116207232028780943232988285196648707607314584689963509447819306244522997814990960218499983523617572634836625800318942855812262424865236018152002143585259385361733474295567827488218016547234863251449154889028651042525083482988429482706689049933258088037851725933435407306354668768123439400713241638809568884669498107598957423268939672041894231528968496530106234131528400723434427678497012070700410176114098282979803059879870392992071610996665413262960082514525215711777734220081129108528382579955443293971289811896470108025289069089618403409303551848771580279375485247289588577603036625277921868749929993100784989050827394738431207047336038302443146142892185456879582149682914195488351614272935446919946952959534650980442084931616038890111122353516630197467451674818811779172268275652542172270117673157046147172876908831217726687792919503708156808660151648553119070230469459248260850671809814505190031204087281487140533459144218216251353216297668820773126155895613267506933699968400552610738790806459302646693364296325182134772364294017711362926073988468759054768677908668212589348786807336125139273946547305072564556523490200709983194707478586497652634745208335369759612200698362324138263759025139751266193508499159794371822594060709393189603039773645099429671327518298496303658406637545165166610429087227744759853276158035428704193816207185970080752741458300326923625526502831778475920488650113187799328329415101791102836163768544875686862402529758838066326264144514079052731756715237436067893768877040556744620115645681309337855410487848561241331505090029840556746943902168962963867020359318474692861005401714152513693851759219212215712804599817047515958664981975044901797577120180983955145065399428736129204032476213793391675449249888246806576062214756717487179483011020830962287576451757830449626425407012149214165835469748960813683094615365757886760865136713931788907765479810754683539572573392748378940267165472909507074085802144599916421)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4540037459091302998,631625224633317973171051116414000811092568,23041728506157336133355975471409753,90622736269516123740684884309362442358979855297356,3356830961524291320270486391323634352635648865311022416285177867316063,6106192649492625049891095365016549808610063203336517462889,4630248007016655740,6106192649492624499928991606717968589978121685780046162829,78927913255195814053599510485473849632549475888125,153103402804251161986563561513268347884955775675391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 87809058476437365541189192272493033480708591067643964559338164923640864876147136926819454213898753437551888891885800930943076588334845810219110907671978282093650481560538754114659954734440392692132120059429267947595515197278399159151290195759189107963853958491885107718667128772659110385513283993453193756126084992577326868855976295465208118892176297905944803267864274795195880293596426535634920834276018360586181658627237257465055611266483460904877531878477692641651820949718469545309959028973786977916411020212308053738822808845499444265328079999492495958293111453356369344075627541555992307047982846677056005288565126723917573813919352058699594611889028018717931640579798934644585908657469372332047715004747846885972166212255420321326955217134409988425827083928509401592755295148963928654326602491045853612180849062820429886592564104979595472696949910775886107459482092719097354366075869421764090834403353367658437930576958812610943112848333927276707141133156598574772550010448569609121198927131340604274936648111444631167778664294736961646298922631994108667395981144862622038429352382236463172476294460626481775902591483914514718346190830326080955424235520977055567374018352724723144441907802582025321957819564332648476314291550963162065926522180047883748057872806313248414671728924050675212739531424395531664342802707775213035468429058262317773867896682232605595287165613401168230981576789435781251991256655755528316383346488083197132517501484227049872259608178342558610067151532128654461025193402155531350960424558545184045742611817404374938882954978155451175499931747791172518710989631886085709996800328672649921150589271806210602539929827658134425522635471157265489116118179943136561340016143253827107346628897096299574668883158777414559737896742951669187432380598130970103826275789164790285577966043650010285181685729234061376165071413224699576110382406247168318993056897602525470950891814865546235180314027510491560408918434397114277779480573355982384347310859737677085311968991634434998189264235648776827142091768216681738694157003784577162931160020323587394051142726913813962844757530023146546007949743463933320337793491660096349261915781197349030631252324459525557520556159174772399253643768118338448923787620921469017862448902734808484812887814958641951966864726616664864394642729656383823968083182688909819089990887944444360145964904064256351142434729802045148146803337161691641866534192481373802175815882955457614573303742401661362592178302264144001692675718515799003910433417095472799955461278067855398820397233119262769973883839248344983080010933698863222797875255110946038200824665780843952373443467402943079075403892113198566365425715815299421012802791699309306934734377132557676621625525645614929546558006220632874700640620505100586435328255941202691491560)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3377240671420984715371491241083,4485992089236024458,301058098586432271553440916,165507141783267514213567019254441717059,45200429398061775426060544688973123214569429974424624937741656,43392231758459862225752273362882339045760311839416255059766627,646577462977903956866817698751940475793202282961743220,646595003584618041150594107211026002690435286529387994,29517763210385475907035,194659637484260699365322206,646577462977903956866817639317519668173396421480984063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 37649603167101572121367530692552289481050888624433942644577058436690360510962261667140771856958491398534152903322168522062610438331028754369591576098347154504360108231685357729067225908770391963913384669409788392976810173101952270928933328518735314972829044589500242309419609990288500734804109669507562202994116898405399834405712288212552929926775839087009417223301087155083399981842201908275083255196981577760794503899968352432997257451191497535472348688404721036969659162861511240887180245909282104468799206270188149251375594748454077109094088604101995900632682120439496035873918057014505039996962593664930483499299445618161335574078940371512416739125588733749057850334776240575535489150846891396373313170221540586896320978559743261166693361411118950563098720573466035161519640988053175866321858777690145203706822606190082099231223406644991943472580409520113433411411819476414651405448026916399510893780411805096915487676979671414350177566438927213491515030659104988493799641841584861014433983054470794255769491956256593174996847251735314585727493194154971709412129275395475105391909665609645436170714580911702594693370564959179737111368004070170966317700730860974510432306849386583158843234954891911884638057358372939455263872677911272423329059455223847434186185946762047297905535919271422158730301449561436479377310208923711061910746511399030582582374512664028695202372184694312704029412060706014755031098127954996832780281884937986662417280801911095198225440682331923603577466998554642830072097697040393832777114061998686666384641058690271581798142386486412181430013100398762272317314445209132407834020546326646874704701104627045991497237018214060276311834225451133919729005504167591228153345322380792462877386515862157941861730163055690979816094483361274405591645361139532938050317786378393826029626303018836425236646829589210105317435051606473933082861731625969878981445397905937081869390716176310629677397595453611562437848231805640720508273994417841872928798281087392535796613057347903523329612256326747298512454696330802499720601928937277055979986328199033613274310330480398978195900937739400412485107366325829555089057817231955279131063822257785212932129665193534070515269027754990955913248914378548793955031892106426632139862838100003646185243704636968871299916641612339733608974454983440888130822107489793277110554500886059121994592136316014947604993872556401742126588504565141753950988556791495407725800002175071429539736840846567785918151843666391360261113085790192806478007777182783929841202460792669606788490351937769952992903033797191198487472859200821936982158115681047949806979802890679798765115487355050423039944154153395595108237324528893481454187129986463537163304355102076368295695895196641239069587564671610709899310893495432318412765745062124075354605)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [36749247195020614610452,301050276302176912354684438,4179382293777139200836807962187,9634755000142812056424680952895140312037633747,45803153812212018874504323989431710922491909462046297550892767,3073789389418605591108068645082763334076352565537865020444795487006451,696981373615767782922593417164850370850552,5419550830796021552959839837841738820487604361680977538869,4630230441943576419,3763492480381300654496773189477,646578561691339647889827645608051649068207005560385507,2525669720921750189614031712228,3981527350535794661,5296855385726639083611321384396266857064606287165967740909,658573107904025998977661707825155874086445779456274419,268414002115584923433709556,11418983453245470540513087253738460734912507903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 76619842334729316201510251451894265621662721722939388797298342614344996775617193453968583113854423239618145807303066434373584600407635579265037944540728138919406146137411737365786401881818059784684123833486550569602692388140374698000035157061997687653006961901566820304224791383618891348998354969077070224822402407855747691222836715476449054609395335414136011638275465558425187838082668895084283810235291378422559604978346167423117545640713044811763668880585684425071219160776363563693007794115420186734731018177703558272825860441654563080316335561514182449527588482473865141276931547007426235551700642132863103635613793389481942288113390773793748246294847621293411951723996889377072778441728145365740927398471310343234229661246015905576942210098490145741944501935796559156717983246356470420382094775936777526928570772403169460594902243477494625599932915403656126266323584588371118986703621374509665861912044734290869218369701474959480967809950383210601741614234626582369945448259309091698787120222051590037919123146182253496518960382688199939005719890015170939187667767930273974391888269789102214012719939617785756977188621129870297954499392765573411342352959060951971848821297169174115459509982677021372104436467676314530587354050664614819791741455300992141591524131542277312370671495789968397802904080057915216650883943018887386061094587127546082953745098575413369032332003513455603691365495434338865805382474709579608045327492486666528620174612689811397726660141901387157179391978813748135194141923937312186416815353438011979222660057775980044569851343489359497507791491501774554422113487113750307659706967351426346523359125732098226052935739974290629085933540581855725263344656101817489907069050940281567443444076746366413622667139789035639075926834713529435148430641744261017182872173392190254678618543632926631281082560932421586787317465748533486878093852425563501222594518944769288178133342293626889546735974983650185818074108288427029222121767551934487129719191124063228284696368126902992084709652962481049679227341808807516958327617155656886023173504463632182321473604071406457835525132830686184192990082085564960082418998414244585186503767104747030470808718025187758390432571983767223589442308898687967229061096327413687292947208032513364039824432436281079601020785214254405348246072003882616994925166812033076071753036409317171231967340781348866218765906302664126343509993576959150002404681314982783975887645787289407095906937420034852375600824808033931850515145616238167607378858411581912422742577515636410971021383060717604940369428721329992469879305235065724760654109231339098752604511485310328751947877935557811155477864253809726671358526586534859579415887578607118565514480574183977631915989823173332976373976314069925445073285687367787292656693971911922333561)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11062345736024917448814072791670220014523429176,9634771372246713466830861982597590380657684915,90989360890887612697430911022711485025384006824381,20203419344463694096703812958040532,85080734143377154207030551772196123104,2466271568035752169521090179554,1355828522745413657689121459326595692999147,1355828521365972115316823640952193927852524,24297059144080711886385539431221115765975319672297616544823969909235921399,1014551349205326206350232775265948275661456486465313970639952953338994744579152796259556766207]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7155072966709802653009187868356298307633683535181236417920438424512051328534515841789710653079884049217961212028566011491569327753224106914059947683342757843852798562157142722051353166858082603870153860757286984289846851536711770622997048347884961175731263329231720070824373118866832240309246579355401322262985469205458699816762437296170592331191742039845821524756719735726613136204446868346848120508975691529627420235774699271552622229846827587148549649497722533635138347029057801967749965019347402773951623133159355970161619145432815925128435698384745447737651353839326967309826318278533660436568291492055077585354942526143662353161406359782973747161059934584063644150647521905223623168059331415181521049958101684301429208269678801877771157427886472909289875557039592102420871034418397805691162662263152992524174097089617122730699091015185058294713743027660281346779170010012660245204092766703178630293481948593011036565497837806816116436018292577265800863595431776797214520693540005871160148542114393283212691805935185354744311177390769385115955842695148891609412909019452994562948000259611625525411370603414034167863538225536433928747116535562466915579152786983668337650520523644685247989083240596051891382121912651042836756706789782833881074874358773526783793069266612110282239610490514229311501111974925585237824253330692779411979890524767861542653886366434778885767700845023251912826287281921355641621045617391855315228787008834163356325280406726311300749209930141320208531544092694787217178570011864763220107546865428976313272515410840858329211052668472130383834154071261825830625880307626930642991619317562337835229543595698947816441559761579260556508700836209402402466809746460731539440172084818955931281397259468839541722052692557687777644012339201495762997835560796997916344273457421050502174089469073034474242880737658667809991050095238037028260054615497942642352251314241371533796769720990043402005687398555318849849841225460855580950981486726238066628963497488799867765978022184242191972212134910357715100516111318179376422619897630933527977878420195793031647075544669849874046271420391888162508239261617964292095890960030283192842462915768197366389814634834763021992275159076141755978734245747020238717216018131281888106868077937901151117605747191884854576102068918749406344948832102116064214254518092894455017682275311564977143241021919614700063815244991512617483419251470129066205870045439293463204409648870735510396103814060648809883189594281869892103022475092443920538704498032602361506076788905033844994177499222948298593918225678498614286948109600781198689841194084608908286263170664396744617996006883506885536394643441633217250716738989701787798532663181025303284890518743769456307725059050397345684831422250646470307072002289659377775123204336103611017338284)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1176117553728370612356528436632707557143112,3410821631241829127565256510879324638146395490119620468584199313830479,295012731600610368238531153,20771455583313855962950521874854489,2416744296976547823874281353819,2416744296976998188235064914525,2069045075823688235250570858543370926174828,241813648884704646470447726,276875892503018377040212592,2900654636356612722,23762162853617411601012,308313424697861878548542069,309522645521213707139396215,2535607095586705494855033205369,309521317409670403855233658,2069142770024421090913625362110526580732539,275160580959274943605189786606227829373,27585275527173273435013798521614974,85080734133502650473727616095751123585,27666474501114692461457323891503753,3369037809536086666,295011108088938316237157004,20528235079903912113953252200723088,309518217924320462598320786,3109892780192054758674024444563,3909592909584806548,4125765703511388821,32470161148255189774999,37783490024808610935449,4053593749522494106,2535607091159018465829089358494,4486128434318422688,30830500685096632955806379701875362,295011108088938300935811752,1393966071924207005490235333394304406008491,25475914766627096899847910121714348,1709748103640169351111007550510499468587695,3723878398533872721521858097840,16771407327461332594139393022149968706108175029,16771407327461332594139391546356399613815599804,33798488866542830006978,10214966459026624975600966478395274782433784538,2387020436816935488611519836892,257530865419563517665391337,1393964077190173596047091837218573157544684,291385068013400438760289005,199393368086580535796344335724540637936,93179248945156726300742228523175552580088782009109,2535609509748473419240485958423,3367337155829698741366789124888,2535609509748473419229479875354,37635573774458804384540,23041728506161468240077075444708126,11374420034589686723558148967209359306843009833,11419310163534727928392218196675337698314859311,162184477164676966329528653120705016625,7700179592930818284975712998420560121403154125110058300212,6253339164198835988907020181909733256934710342706004800329,251480184870609704674931530,37635663831053085717323,20771713134087215055784415351223118,302259497341747723753042767,37340551996411657499492,301058541002001273374520167,35274444571820121535336,37340191303813672121196,23041728506161468258095874416718701,3367345621852282965716307161970,170161873984538946456008863840242545524,1388520223608808888810476068080475593225123,3367308141019678125708655866794,114096780203,5174360963117194696409208404110017364249686957,2436534410725430145578361467822,472846642590639,4269801720039977905,4558164054496523186,20771653705711036570010122649646006,23041728506159402222755218484409271,4486062439458419640,23041728497696921485452814261466041,305894982114204948635268026,3477168185886127035,1377620552744614954626352334337203759985597,20771653708129330787032541903139776,124604433789145928289377679669876065947540523725775,309513495017344056692618192,4467696188905010129,6204287331711908259391521083298141552084195263798402069503]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5488182646534784744086407696254392808814684568603306672277466285240173570887094484650318168411402255378073504517862398321354612012769164019275372368589963226388956699736593846440733631004966488259689292020171039543047682509694050195709116579667715529227719946353729149578191447203033972604221414194760940906158736407956386809110640787223912068794287642850100419939333646764637718181442761064029266074154869448112874448814345082377044785806086720001915461365374258208558480061372993659831598610480618286529908762079902735205900646697445743685681117171559606002435055523259626904478115379844520904410284646126226919243823673558645003914139839716048154237908411318628040751539458798752725652036572739643841246164605953305910854335196471863457384673571639765757113871248809458522668804396112431390623564887461400741885757083290910153357896700412750204642887526259900161532557048835072654757521441463721817340142483847824339041751697655166511311873833585761734067777504304683480934072003448780320259869733420761614655479841180401640007453631512386549610828142191780276679341039119600347189232345257360295655267235422603999895715409693718301306072229469962864764965142141450668423901634141777804018104843104971319678522390483469032688475745580937832793056748496834736057753408388505934808078880458712748848397482077509628904789807706993838332468593389138671946767255711451964652475225036960816181209820981448524768392763844708862394898655103303708207844972268857690577917679041667728184541798244617717632199041498890912797939271164802085929174641914862004397040185523241409492629334409176272574511343870781232366634379940610033798118633760945766769743942961608472214414899909848402526838013335168503725845118903478244834357087989335162878337527061055195715673465345577598509289542487956940793029654462950445507024195093914819845764611279791811376452216992390871194594998426335468350198293180898740503686769291517663364797586067184330657995094990428169715483071404351951153517982569362183455997335127830673194574031155761473988440762538312458544509781043493831168838832628793065232900973883008663152718031199116503814211137996164512734661923963578440173253319604689179311539458175236901032730757289877090884573133224226182002008022893355679024678909834411257847053105062350869553237983685771066894530515021760460580669712294443177524144513778915113944813090927942059959318089003748219975480185584946213051559373139954430642155263902868770313703388173505346906665439366375656219207307899278154922976008632136688156403760863115787859007410097189368340815421312437451595261423217233168617609068099076045441379432370194703657615805003857125171303210724841426257856422955959182959237747426303533246240485056440124953438051002955963148882847088869773912150995817470684863982633134627227258761561074451301066301611718775338684572191920857834377679371354191329832390917190272686731497709720491173700835189892757657704299394483965294710337269756195328188915462080434341466823282559892631454966173170284887678505492568898915778189986009831486702285668605605131206812)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [301058983327531287866422283,1393964741804221002479084519859043618010140,3050424506805154581182138692637,3152895787706758175,302259497341747719458075757,168166571379957879907669758861290484848,3603101826064495729,512428528088180,2535609513438380744113234326651,35274372424054317790332,5040556489931438519799631004106924892566893694,1377623212498373719080254356883194757395589,4594223630059451527,4269832506096923784,93547390327539894691097195175187858157867132499081,27747218134252147848331,265991427100954327112660109,308311653612226236653712526,19797890041791246993900453969015953,1176079003439165252421740715343762394625170,261155133526670056931210387,2139353838155034741221621413013,4107742508908590232,2535609513438380717723344647321,25475914766627096899854507191481499,3477168185889272988,4413996042079155360,2179007819424666690570567660705,2525689064472805861821340202147,2535609509748563508813944894628,1388520222635273112263164740024687335879890,2535609513880561791650951247062,2535609513438380735317409576154,265995560126508718927525085,2525703571582568847682469278942,20690563683795981453724519863497956,169497097697633707674127224990917899496,272036794086725628999677251,169497097677826666750340911700815558005,11374757676455985554906660014104336429778711988,15209739850620408682285936955627833637412156862,308313424697795897379829184,5397281291516832871669747691206351211614614980,295012731618618159744038341,19797969284462345950088678071252422,6277679483067572577710631145331251407357273606817785492948,15543241093600097225668739019850938419857732677005118611566309512292606635039085180398,20690563681375325458849132845905394,51227354433116865670104220529139976951858933622202110072305151]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7267186256079675390715963032799985444607027749456591130290940600830305934549991655351668287019736514796484634746905940183948771282452618713831597694995118771114793318965185650493867297834719481716766253843738640838171298332258788408682237969702321310011450797156568084054470805731227007362022806971958640362739211321919218573340586143502588921363179237912440050443495511776291006244027805583455279405382462835604492267828948721341972153488710144963127079167852010452232480340214360581234215547647330416282980809343551462899962728657490302354786483373508442115866232269020046479513049922729158921770372129509971327456550714201196007879274257468677638026095191973428098620446482757598972238509876918296439728547588253624329605459496169204727534869217166058730116530748443773358700449771978091762999554247913242878860016944240440773850122264213997598455074129066049895645931680326953716447730566243746946822743839614713285833741695739985635434534379797345348070614053370618857881542645003888139724370717097220923605994401313239555340461600136304351454658409917394410536419940684002594947660980916704102696182288061192176275615023067141628830329316335676997703756607207990880633754880404424306516875909734459514298340949208607024505578333295331371710281233952591638925550125858356503440498494030783341511243417242727186910576116559616306120122043061650896487990450280598132414271848671753060563014724195240038938888235462973293277688606758612345829798528619233857063704405600471090623747808706658673758624802149485279556719063853980839545668399299726150151236300742278379394264731651577366780322407313503402118953535948350363321799783751123906551690340017443781377197844167371197113974048689618262016429568952980581877214355073603289054679242085326921120046420410934310360921638814462089739399887334296093859013708711167592055278102802345929859913674533567734934034047830341014859210933693695026776504021368327269290344483220573725173404148425788651046932978607893851423186393930266812975343231636285693690498297714995304133936141232046410712390369137360795838652235828968900509723144165826560063595860412205668682344092394223994555008582561384844443229715068166247874789582557493353873962822921664090946593586054313346563277840992592885466143169194740892556860933101177697913550485899270167711604726798726486188634586114798574469484802143216980070414196031122376797874426812070381562229002590934609574335471035902451856003367980355785588296522059666650529512800035091069488573532260564368109004662922861392976409092592992610171763958249765503772770051911733415589085440477815693515003895327117818002503879626194922682279743644756989971646371195381329500621484516566451500716698317500271637476957254140980402373562219769588159741416837734471239599948792336553293597842439569263578617756292483653991025475540345924989574637920213251908902099959301716354587548112436097895201074196380940813292773055869647807707930244507558832264222029066731003760453)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1388520222635203641319982723974298692728593,3377255186353266526451082475289,2535609513881156660471224088352,305891440393341992135472936,763347065094763400436074082216088159389764948579039215,28272990841077760745361523150979912181693251830373513806342238517627205626,11419370059877283614381804487152016499917240319]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 297560238862090590510384156677305420384275538686036767747033670889435531787099683882059062907474527832875471866139652518273652454660314947721173256197663144982700942222817479147423301271775137339412083289396565714543753508781580335893393161491037015391487944660440985281171084984046087778054424829739788735684986457787686830270733549618662550202550969345901796366813397328662254616540407026465984369182199576680202392529733953962272568334915327685729991940702643974359249792670008551585392543816830780089457493311821278656317418423192103849605509430107159216144196701587311598605863704594281413210801446654333399038628213754760929900051324136213521181363682727897705369404177540325650551705517071896621445451910587569243218788669645154923274257351878752209744303209229686833205620131195388878856898294100844323265220577721762884335183282417992369010870088019299396455734877693968665360591809867837491925120487390458901300923617140713999632360215515921723018189919028843691122292244513848690104028118540009527382682297407860850005513047269605207890230256501601173676199595889752498149216832857520685505115335477546643913300723997197239808996006224430516671403531838639173861830719348883956686790836470529856496350476913067062893834956963340680402373189183777591293270787124572729336313578400004067612463300467930377869307739193339977317136276727352668574669321495052577614274567966313546515103625524097065611998655257323556261899371455816995012760917508691258523595196167159579369574955774015142050599320357309794718930696746648723927164826683564095524921496553979462108595649257480884790876456284467277635583712810998136092913750183723703019349222862623269334916694083783163060231369775038434021485570087777651418011846336531483371257342140698703310491075481913743910215418237664840488832984702879203938736666820010448463009321669738839574415218899803371920601192654341960865380109883896683397750589946619309914540762303472091330719959754293363090462992058825283488528337720902204564068281266406956956453079017843976120132005400204266987221783271151036703606659174328626494696538913751449666724592802795704446712317763275604967291989754276859587798774588704069985789322991885347104961459215314477393769777954880699389887721637844163533482394241783057254739443862636673187144105274681349438510164455411946834206822656108197237743317377555339692706642849901382761592860076573647416400276046919515017762260778839489406300448633702233767425533104390671576817087879840990205910725450318564954999036963875708414687142619790801110014313394839636785131835527938092230004609803061668002603058671686241602916357756667837930856319012593070681178064169575299297577888926500532740979458314766319795948767929714002638666457518829952152836563358223350432167213495075336674129156089656764638800518712073043825183114365952882126354846990116)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2476109802223597047312802494543,631625224633337783838457141342288332077137,2003732131537542069766782277191750594869469,37635916076618324097321,37635916048028336601388,143573987109859426783292477270082631993,30506011840789780482643030870505786,3260969004756777275,295005056854177621121874243,37635663806857926162784,37635807867068273146209,1393966071762452872272037522319671197088168,20771713134083672740419935598295466,1393966071762383533127007692584784856627630,1388520222635203641319982723974292786297301,36011359356102146701790,2228553225847157128276899805663,6423311598550435232545209456174082344277162465,421300393807925632531091691847070610088226593282742860509077486079]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 836736391263344278475070084637058096209696357921896956066624047941088567079490795790424361645037289141817234997177248271231546963843829831265896510020704327831992819365357328073297310779231226376988890692687086718378456068573105945675073400037984153307255355120024807673600233852519661809862789462195194817879401001036430020989422298153585230027814609149365811441421093383131706592512521047760168385486760766218990865681042362434706146934108567264182919147008084773298381597829379175398883307609754155086380590041262440896337780651403163266352038124297424626754314678553900694781714791775871597752243320078289802641818210813362501469700459835826613217707398934130169206041204349660717327507219576398264467910376507466698892394016180009558461295595597312712479904274251385648762255774344158168239711965875780757179810431618647843889931848822767450360675081990605264228170323968312876729472351305822773030343896387240625961836578667485230057886353777164080852347578562039576443567470566301620768028596997949363930108027919686053739464457259668326536860084313157077191544386235130458941351402826077433737363470658106587716358456685151226680447777786695785668385446597874430495889093569078269988235958244957318909830412897612639107664855009725311891551155808143024615450875737122005285610426067457591758008954581646922608367158274953660188748004943726796754963137774871648189019724076219492409305358461752774142964488710455983619191886268672173139169198827339426218157398823350569171563406027543183038826670079714621847711815235176158012239853360553229938137666107323182984343329195861253877411274532992726077222774248448275391441452741030557559404387302530362326900229847353953129770912738819678056244218872729739128260675251709554303387489987200362586593304441406179688356542683047679157340596843354275334107961145753523705360457679501134818099277646472428749975537095025147773438459121284292333148279600348340382797007413412619246194614489019183673903735940368506373398818477389159922732771782015908744236184133289780257097630885997538704536882166472978295570131410710953152030453027447556873632521169611610667717101258285473733536994976991108408306596095373468510895212606450031748319069234748810186462547335243778951807474416681269046608368751719077765556139929740034039697998127113703488074348599600273914566551909835758633595274940575353554602193135114310944305176911633917788598194395433522574081011015193864394972023030363871437810176480383515971466248004727356269185141353596724374080744355666835674105193695683538478788905458079354927137934441861422918198804375138037639115635709172944568408365835305324744310703333434517046353494162712794942769065288162959892131694875745174004042645314781674406145807890249321961976403213618808980012691618578053255129216529716072869321807145448191877097)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [261158970827684766871894530,25475914766627096899847910121716227,261154690570570116933532211,16772022499487229543104469770582475816322153022,25962752021863695313028309580298816,2416730996874286759706403977799,20771713129248412454085742837119608,2525686645587860679074663119484,3693384937730357885,3377386961038708142478320351873,308311358410295443220347522,27585225991437814761618774327343748,5174273840196303125204644886426800130582428295,35569538438201992592008,37635880019229707385482,5709671415985387214280922161650049456648632971,3333000207026240141,295011697790203145453451920,4594197233455872658,295011108016880720856890007,295010370147117771401083544,2535609512847940792173610351259,6277865079163396843243682580701588253893347169848894077596,3405132584229157538,37635699906023689304740,1393966071762264641311226637231107669408442,421300393832445561184901312090402801108403257686111558536041511822,83567056166547023100434597900757391340885058489389859433790372,684581324116293346842959716236657200917366998454018581409000766403,25256592967231152982687956965251132786870284049513252748906576531605497458572809911295]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 53565424466882154245493885864939871838550708230709650748248203339869114513550161567275588789249181545380079793247021889594417603083315172999298844774781820566204451273124578964172229462071195344184315926605254124421787805908643593837375782141407254268633032754069391445103331143961748586343887044854530419045761248295742482950018231414815653652774253494991608371697328982671019086151087848047155930475083607700864365346007394186529039832020945944877054747540495859073026991081516711442329595076117705691898127004284997741008240963013995741297608167007386123924823363200771909280207526985648908629973189802625133912534394946436865206824321686400825771384110047063415175738319683692721642093467543758180992803410950539288860423788326955841819534373104898330165103104308339862067182081482144465115549578114654141845395350577729483339371793867327298610843688871201328662709443312284177730116907307386409157702072156463149972950442795081021302371321924735073773902522470039462297621131202039020588430576908238253909140526598179482729586910935026311403239932736947465707536327031993918697738493241140969789290288150475152379245003394721583858204925671894596528034486400609138648757003528622568074359010067780195857510558470789615253185232448262432778157281894952232546886586770587187668293696757780047266671139193434694227084357364496198368531083956427627219071282274893490622684176268388804091855749239783468333959479016185638716413224149248001962120917440344682642310327232286001521804298235033515767119379201236919065947371096836136012368425730566999538774480697657068924386352417120056495321306978510972416910388323989807076473340919510952659088647215342486512555835923381971793806684072993844958928630130696800102581990041228164310478514488805568563134911495662739892918678739793530569505626962028859866042423363821869126852931282829875971691312966687915666694894507301841391963754360931857826356501618951863952332201087461897769925727860546038269609424838979637245149022690307861288363577922317555576558641365632840664093521966911731214707591396885978466605242293104015872433753735683316920833777541440831966336558467361806059863384773414881166033396790637621921690781758874299258918527112551915226028586029029305039324595214747410850034409539489697704661601930791433926272000121532082123300378230622866827728715414494849941247463738209897345098609768458110971238673466120296851062303171853080321003393177517914112081093564456867081981320115241948740875843071129547374278493720517946017359873416805153123961450850151914004273384199125544709147954295597510667715132428696461976330127797047815783662920375624251420651917544990145042676976144689095695586575231605713375466886524194774120171698495473781426809123294971131887846600376086994264831283034122239861650465309714267974830241392258767861412620325387041126140995264998679204940029158622455417316196068691240718062607755482371070)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28883300214535773545686455465163887,3367337157157936372267916508272,25962752079892577412450061363231869,3763488852275532122107911191770,1290433822012900027748731151259301368970485,766340951198835757052663700592530708394284788522073369,1225162753521036317641282079793841608310049,2228553230126801542246314458403,696981374021653712680776631060793294470436,295012141214655439283830053,26713858069393739005224,308309292032646025866493231,3621195402294607153,327668424523060,261151591571659518334745909,93180765891327873490187017376116584915227430272313,29856974738309073029393002677157181,538787542875455,20690543876752105810274801710054721,36602664210315654479171,265987294813891301225676101,2069037098021378679838680594260784024796492,85080734133488141592878647091749600590,15254164748946138554231537517641048,34831632655246777531738,332092512812379,433248119995740,20690286353790977679462890070588769,37192617700917553020259,272040188702045547884985700,10151980874821166886933178992676387484826501514971233369553,3723878398533872701730648800723,308309292032646041974291925,5068889622286866625900346057790427517666248062631671021704959326600674,419648862668953157474316777714201089810767189672153843937245838843,1709748103640169351111007550503902398823933,2416739461273719718719223578111]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3263220341712412742683134494739088921227398904441576597283588419083714734956858091912305309843776590030999595751994798519233701152480699900402940978835349070614608986238920324051305930895181676531714727375698732911009591181200209215618207838994155843684313974243456476615147656787957394829588503453607814582263948423287975402004116502475754391993574172498423250165915262016988786045683986937358655210710805937014340673659703350191834877390989292029468272716770446221046260535998225531856782770840751491356627201856462844436376496243828288046292782608766676202827128906929991754473614088041841653892327621490248346427160750239891168113476219468565874070475782153503637977822051705604595157174369792930169437598776451027606089283898208259187290338618406635271191132114989432434412993888913344829133351595415489390812331348876557780437590664520326201434964719998976760739903340192700515445157965558636574264768351489989520014251159564015413083827261637402844377972620044791055335241018023486434067408767921683253946830303365209995431960084321364580992384064811319593678213392455074073802891122292034313406340731095567710935591584837146885111405494518476965337289926106081915583358746000529607845321929952569772910795678921917570875630445985368770796233650230298484603449110673089722003719525686970149528554520304543611910956148714350284950267425560536787197551466025650656136050407549085861442352316892565258092537184193929419440862651701475818856484005829712648765329251495882825531140608028945946151909129724077474721837305186363276944734641113303048347948087883144313188930893255713862347984122079828581045555239845306830915375438113340724188158869940269546585876506171347869564804969208659315271100083192521969323388013226577041052270358835474915388322741762681230325376331097730703936857549885431551918839396746639933283339033545929707516824138950052573981260386627956663675743702601871818248055303160450019939333982705024471170052732751096970077430307982350687660141397339911889553386564635671838369142013332180101780208544720760137631595840476710298125183133778818407549678957393879085190133677219743833069040479343036182168032014948951417068617016917830027818354375284838808428938882324879148803701127420399906868700129111455078079890928590471149025797838677449234503098664566521379106202454557579025230452124566000127120858467432941694342396688121050672980288910952621521937288308312493248446325670896159565992667873503514629385806134748805675696812141065511038667137158615932166024514689908875231808626387862947216462235705818988935247351838247822101157982000836018553238099434198064484921509803207132972972499990226986169137152182654524249526349005847771446048145348427058611106600615581099072360090234455192229833984176726090417453542301090972695773198629005696435712591005102956329436795921362857372303496143901851329773280850024211106179274185008025160034820093)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [419652076643139349367378179513251273333265984332394116725547908748,35569466310229545762478,3773352469772257303688146206476,696981371668339547112164735785372838674190,763336834181872291789538754460479729673404147245956947,464029343235924,464016995139413,36011575443127452581720,295006827147071980487458650,3909313615108521821,3909335605877948256,3909313611885723491,295010368921859365391843174,3909388382436474729,3909388382434508652,3909388385120894831,481642735681392,3909335605878341491,4017487970317320053,2720464469087764344,543190959210362,3909313615106948988,3909335605876375423,3549128999011893121,3549129003306860419,30108635455094245343109,3549129003307253639,1245233383706187819396825768278026681136955356340207498,327677014589324,35702095757,538792912633743,538787543924625,464029343170450,309521022117658833593450387,538793987555220,4197618765568032663,4197618765567115162,3332927621004279707,3333035391398330269,3909388381899210654,3909388382436081568,3909388378676412322,295010370038993982719672227,295010370147111172987043748,261158675986180504375541669,2436561007091605847881825435558,309521317409705596817260455,538793986899881,3549056431244459948,4269685152475922351,538792913158065,4269863279803908019,4269929250501574581,4269685155698982840,2416724942208124122881864777660,4197601170159845311,4197618762345889730,253900693057180352771145667,3404994012745973702,3404994012746497993,551988125056971,309521021829217316309450702,309521021829358071515529167,20284846005062992234076530401066962,393660598140883,2792522055609630677,3404862071351164888,3404848875600494555,3404994012746760157,26861179837974454255584,26861179837989486837731,340889142706148,393665700839397,464034445017062,297428516934245598341316583,3188794843964260329,1822441184408178196353467170796,3404994014356586479,4629973125887442930,3404994014357372917,4629964329794420728,4629973128034926586,227298716170479831587110910,4053593749524070399]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 9205234804525740433643051911498142478657962465955229915890130021186028631366224569550199475314823457778981291636114120218987045941283425429731050604065070130013001873879035291492555005688985299138763254677259474940111961533168417315663463630298995235269753245933489823251165528376293490138448870772764308541337701920896667922173164482756338976571677854035831428424198965127223726188283395728062088322447709103245124689316802017689302791563679680113943974015601590404301311165158671013398253484183686698756887854685473147900723041582741191678824821237544600191709084344229584567103666725401938890102508196539081999988952572273515693088854669157039581600690622529371221199787490260916407335271167400995746277804776221666789154519735967152485414119247589060257193526076829954870977218989851912064135452635414435376851546886960833313889077156150050903531905941184418334905270717081423779942424481413689935542905039819765972236281576732346040162105763947275408556228257446263985828997608076912252408271353171603719308335214253207502800968835701986435435486214735681372909501780445061221881870613807455471126712582914666256628814873995778114770914907562635010116018813412274434538332938455041730924787245140673139802184156068519958534405246771711208212443719017250415146474817066588161088953723111465768513775288973563551861193964086649603778630583750306215647546946120165434584468490736923447889244628075448398281227112564615003069471628997811621801904115170798340252896708719988598764454788941412909204372783782701435396274289426568998669629507709369829332288925508235900811757913349051775025226038865294281178928913413287815282471354449615920050020347567503974337702279754295554227277696608315254996866885149759471407329318214066028354277618026920273938444348003361835464833090256676715041849655469964638131553958118603085028997048441246223510389296387448777930025196163394890420992595482686533347059073924970532601975750942711652362176929082203463753990162060648408561914466278223758131233688146770185111940418393550178068702560787992668347900861185271082389759988189352122643117186626231024415258729322978362125120566411788053750256400272194393048867318400589972826883707078117941763336475580942880480124440810914204883592549605940694429672397338465760464773738708535879094679445738493255769021325721029389121923555818270957991235417002235485746452009850977795591482354243744309127935119067481077239437114045214194897211389448778580884538758082365804949712023491740683265069580810882832818846067657026578673244442868088228023323742321070167153475842473648269012615421287383716112136148251384334132376052876830177655034953396639121509950002644293510225351898058854402368447158439981134383733711248249527411559137975620362727029845851831417829950718950143318788596129088359174485067225106936268816322139975638739527058181392974194357812415346486853427235405933875277335121265923013656297560729730681552741689696074360050782270098051335557476464840581689877498389444628928861762083551856267395788340565393907486915145725082870689641772615087540555679315829758277715327731236)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2900529283439935489,2900529283439542276,1584749446703605406305039695880,2900458905031950347,3332927624225505293,3332804475701968910,3404862067592544272,3188689285478367250,2436561009454662877050690355220,3404862069740027927,3333066162691522585,2416674169685748197033971171356,3333066162690605086,3332927624226422817,26612115992504192394536138495115299,4629977526081437734,3404862071350640681,3404994014357569580,3404862071351427119,4629977527156752434,4629977527157014580,4629977526083010615,4629977526082486330,4629977527155179581,4629977527156228160,4629977523933954114,4629977523935002692,543192569823301,543192570937414,551988661928008,543220756856905,3441027209423044684,222465965343991384744149069,261155133346521670568656974,261155133526670053709987919,295005647204031185825710160,295005647204097173703245905,27747218096864454393938,295005056800169633320157267,130083280787847178787715108692435880935307416846422,37783111678449780801623,309521317409705588227326040,229723652944902799149252697,20771604159083880686265386021044316,309517479982482315373723741,309521907705524752689807454,309521907705524744099872863,309517775202462693835423840,309517775202445088764477537,309517775130387494726549602,37783219778036588036195,309521317301597208548687972,309521907741557939702284389,309521907741557948292218982,309513052187373504032686183,309513052259448690256658536,309513052259448694551625833,309513052259431098070614122,309512757039468324679860331,3404994008987877486,4269898481625088111,3404994011135361137,3405128180814594162,3441165773926580339,3404835679313477750,3404848875601019000,265987294922175630145372281,265991427100947726281359482,212794558642941571084337275,265991427100947728428843132,251482546378114711788470397,262354761052225871796813954,34831632582670418067587,267204780931709796950392966,267204780931648221076177033,30108635455098540310667,552017923555468,552013628588173,552013628653710,552017923621007,552017921392784,4522104459341283473,4522139643713372306,285334240503034159461449875,4269929250501968020,4269929250499739798,516831403196567,4305958048057802905,4233759698275680410,295012584026615990945005723,4269658764196855966,4630221644776751263,4269863279804301473,4269685155697148067,4269924872050852004,4269863276582682790,4269863279802073256,286545526587043738820198572,4269924866682536109,286549955228785302863790256,286549955228785299640729779,4269775323435253940,286549955228785302861955255,286549955228758911361663162,4269801711714320571,4305962459794522300,2540322667446681789,3188794843963343039,2179001769039697793960267759810,2468265085219913924,3765255598414250183,3765220414042161353,2900529273775866059,3765255604856701134,2139341748600321390945778548946,2900458905031688405,24794892297952102760663,24794892297952102498521,24795396701117885104347,24795396701105000202461,280502669871779273676964062,309520136601859309996359903,251482546378114710714728672,280502669871783671723475169,2540322671742042338,3693261792425689315,3693261768534933733,20810305314711457546473,30107626648766975492331,3981522957050462444,2540126954376937711,30107626648766975099121,223678138114762764062605556,26861179736819384500471,280501489100014571170840824,297427631382417280946880761,297428516826132819005358330,481642737189115,3981663682461057277,3981663689977643263,3981663682459222273,3981663689977250051,3981663689975415045,3945494157615579399,3945494137751355657,4017692479480086795,4017692487533478157,4017692487533150479,227304030166014491901706512,4143749286165004562,4143764709392564499,34386910944130993799447,214005550966207418919862554,214005550966101865803596061,33945342142012089975071,3134881389465747745,230931693140413786476232996,230931693140550125918077223,3711348761387057448,288967807336567059718848809,4215751927169663274,269622632606906276981489965,269622632606972250363511088,269622632606972247679156531,309520136673969689182355764,309520136673916904034287925,302267762383909433500451126,3134819809297482040,2416686261009979831313793171770,2416695927988831702742238642491,23761586234516103381308,32173914188796843180351,267204780931709796948558146,228505427714204695943627079,22286062947366245024075,19797870205722967851824703669190989,262354761052225875018039634,262351219097215336421572951,538793986376024,3981454772028719450,3981632903649837404,4630239236962795869,3981454775249944926,3981454775251779937,538793985327458,262354761052225875019612519,262354761052221473750303084,262354760872077488655483249,538792911585651,538783247909236,4413934498418934133,327677015376247,327677014458745,327661982073211,340888605835644,3981659298641625469,3981632903651672447,3981393199377564033,3981632892912419203,3981659301863244164,4630186459330003333,3981632903652065671,3981632896133644681,4017696910007615882,4017696907860132235,3981659311526527372,4630186444297617805,3909584125302161806,3909309213839212945,32025871844267962450322,30506893262559937262784987995095444,3909584115639271829,3909335605341077912,3909388385120829851,3909388385120436638,3909388381897638305,464035518759330,3981659314748146083,4629946733313409446,4629973121592476072,4629977519638987179,4629964329795469742,4629964325499453873,4629973128035975602,3909335605339505076,3909335602118279606,3909388385118863801,3765255604858536380,3765464512067813822,3765460114021302720,4017688098882208193,3765460118317056451,3765460114019467717,32173914188804359438792,4197792511221318089,4197726519855432139,4197862859297276365,4269924863460917710,4197862857149399504,4197862859296883154,4197862853927256532,4197726517707555286,4197726519855038936,4197832090420265433,4197832094176788954,4197814485347746267,4197862857148482013,4197862859295965663,4197726517706637793,4197726519854121443,4269924875272471012,4197788097068679653,4197788104585789926,4197814501453873639,4305953663701500392,4450068862515036649,543207871758826,543207871955435,543220755546604,543220756660717,194651372802360576362201586,3981536154948092403,310712679784986916157440504,269622631183768794732413436,3909531339078779389,3441165780369031678,4485992097288700415]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 8331021030926112410014618608870652055902829293227698398536788543805889253909460989183463394353117994883437136430442482901680972207631864589097174465287584245269737695538066051668737610662829661610083632205151075740314971876850768972115447441619287842568125550536845470239773098830457584177141878061805643413062877058043286358239817228474636427157594185163976451206325081163419976269711241157626041105186484793719938730990299254465667920288886612109007974933087187804682254148764651144297508119622591925060653410077872408921198861962835613876306446360109134575192550857395382404562334283079673875109155272975169414336147559535987161364326213633271673259337268333975700838435748137896311940634903629421393826442693110815309479482699125234597777326905194913350506146033978551425638159323275009144237379885401943491778332396206795913862371810050898941557584023732347101227854274246045714605575738198264008518446872803859701890874070203288148357819129721085210387055822129233990756178317071331536160190664522110911784638774575310137851364437009069185142882443278044032460004835935070361392676336297111393461186564369234580054540747157121931661640526657021231196298228924499859014479201779219194598919592527318340510952342181674267059140140956645769106573370530984346618615879737802374421021645898373665437680428491840014306426094924618691638318868599527971315052525644545831803380244828677426480004935129466091066148044685662803641033645568894033413812990363807026441448759541053613165109157290920673509353613202170867506532271224513449468039505563210281756905911724602128371248202682759907952514647274761952410825157144675029230337473314220794428422408341589562329355272579878901738394230335541927804983510938793140484413088305981355095830434132459241447429995169940133536111877802197168378340380081416874193431681474927005536245326006917529994624415933406407442093652249668922119147033609734484909079158483284094642404529393014125596596701286359240726924783959858882292657671363705208911882441135173368759204062177225278216516037608187094413993651252365524337551361853237777770993849102722135740362083689873940229668957419003820523634393292874774669825597597229367666818435986875012499570359305378149323722174395846201100568675399733537113195747211640409058102902477178949630404731007149659926302134268588840022960307189670373124043062314364216338492885020523078474405629669931911090136173509488440416596605268058128188611260555609459921201423910123262293026665151835556610764279944372718981777938178447692875021862702669771208148194286096047636674715519883082215957820884305585498677199446512950142220882240170158245479379380216714943266599118660986813035630716366181355279009802950841128900357548766258732158045725313819626068511359195979510333398715262134516100837895325237434832399491987220674957443903961965434422785661019939007359911833509396221583331226950457850349644877046180233087163100628351998355825086011851709571635078535282890490617979893925060570755804397070078796956857692641906679061055521812553375959188338530009711801051720123753675669110605162998140103169086394127948224119372442693980451967118911201925617926067637995117501444876342923655906321795060469949681801803812056763322346481219590365522239325089712731784248326977029700499681806681121745230148210591777827479843950244279047175460009030359625131619286919809074739243135611106047023556351865304758240093433757854025894153325309648483759262936621451978047957892745410167766077858368708480601264917689703357983270806252771280107555452302147716027869893906007269061518502291763073137080338657832829979104381654554261483292081176302065506710293932523958462336718654053666939353707666412237424115873083310352462018503239510084483418627052299916536706976796132794611663342349728505780218256333842029370932009980088657030093365413828310058028515335165)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3333066177723908608,3333035376365027842,3333035391398724100,3333035376365945350,4630107283754336775,4630120480041353736,4630120481115095561,265991427100934532141826570,265991426992848141084934667,285334240503047353600983564,2900529273776128525,2900529283439804942,2900379739120747025,2900529272702124564,2900458903957946903,4630120473598902808,3441156977833558553,3441139385647514138,3296967015181074972,2468265085220176413,2468130931916423712,3693384924576104994,393660597944867,3224940212033045028,3333057393710481957,402469307433510,402469307630119,309520136673969680592421416,309519841453954130643534377,508035310174762,302267467199971058545213995,37783183744840985625132,3188911412866335277,2972668238117618222,3080825021809443375,3044796222642995760,3044796200899723825,2972668251002782259,3044796222643257908,3044796213784887862,2972595670350185016,2337513710559445538330243383866,4215751927169204795,288967807336567059718390332,252695900208876776013218367,252695900208841591641129538,3044734633616622148,3188920201175384646,3044734620731458120,3188920201173811786,3188920201174729292,3188920188288909902,3188920188289827408,3765464516362781266,3765464516363567700,3765464512065978966,4197814496086475351,4305900887143367256,4269872090124403289,4017688111767110234,3765398553447907931,4017666091201020509,4017688109082427998,4017648513778926175,4017666099254084193,4017666099254411875,3585298547746292324,3188858635233542757,144901349133823219849134191889670357609,2179005396702870815664835019371,3188933395314917997,3188933395314262639,4630120477893870192,3441156982128525937,3188933382428443251,3188924613448319604,3188933382429360758,3441165778221548151,3441152570391806585,3441152553748611707,4161781306925269628,4161763684406018686,4161781306925728383,35274102256442300449408,3441134978205762178,4305931677227500163,4450082049675444868,3441134961562567302,4305949251964781192,4305958076243985033,4305826106662470282,4305896475406647948,2436561007091750084027724612240,34979170574622059414162,297427630913880183925654164,288960574339203587943449240,261158970269240612908384923,1862017788374426322114429469342,309521021829217317921047201,2535586537648440792181857600164,227302258882196275537265319,34388009956585591947945,222468621639056402794037932,227299897410698060177752752,227304324917506126621852339,646565770964805309643472009838857937909243572604027573,253896560878381844193493688,261153657138559822728282812,178940503226575527728792256,215210638998255837792584388,222468621639056406016049863,2139341748600753815682359771851,261155132806010540784632527,2139339328978659500904604517075,214000090081355298722169558,261148049256180663871881946,27303343091059478250204,280502668286327467560157920,9634733239353970389164300118090557672422294410,89161457982718273548535276255307956977545302000525,23761730499256014095246,261150115507762287208285071,143567333845580147722294597092966450070,24352170440183073260440,17931472532025100451799034669974430,2060181287704068120257170523040,17526062023222714032383129681839010,261158970233207414619784101,227305210361248067991782312,261149820359863701973779372,2179035627817570763241108292527,2535596211121753634608466641842,1393962747637560196879402538445858148467637,4413712368079193014,4413712368079193015,295009779653006064391701433,1176099611503523795647918760849948941665212,19960307770096206695849335431414718,157531448378753535090328526316418941888,267204928253599367701545923,69792323650986470628474871556339579978598083871684,32470161141624292918214,295010370038774063212282825,19797810808792143845019493331157964,261158969818808070590874573,28041321078955369513937,287757109908769475543450580,20771623968550035493797628031812566,2535598631334360073257549317080,2535603468218824695829374125017,227305209208150616826889184,261146573588835516111668197,20771623995127216659456479262950379,193440528647535644902179824,295010368723722972020098035,32468071220708540957687,288967954964510066754929656,1393954106114065040293544507804626042176508,170161387176995479283488264184676762623]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 265763992731050662827499739840468942055013285125234802727515935572148334950120101896956019311034112608007416214889512681535982057218921519656588238849788003228795626241542604307531164416182332946089923059827184300641824172744008334253454279176511454291464273610865941059458167534805663502785650878998259440845671127522819341870994604455562976764143000573856415407935003887293222088070756775262158248035134527945506060063149892158242549109110750039711421320457868015083998996344833010983192925641082703684283737920030324575998247890877094280782145356882668163552513158949023399097079962845388475857433507945527612044727046702671911811979905430370609146870759209801645584094931005055376529395967879797569497838452285476554888017216141235522491341753985412138643559109504960000102385766624033604262333587473823391510529527286989005972870954072819552069145933025499020455801153354390541486158221009190097009132738783259834299103248676728285857119290413010685502044036765535995297849198948372442945722522021665299665412309498280794209861969561631929746932959832993390957807282088021255839856427699004392772362407164614776831166667423043494072037111721698236303286863930514256214205857511103970203881040414955935077337204485780854891587394793068362830203267706269542763169750090331033151132609375754590331939109272339850863498875515203527375936938300117798230834726965471746263022607103661483320918666562736716455156753777107330588549800766570128275271136625900816607933755146243069964558863513979197835292740678831941379201604227191025377638622196637639820016896188843288869480044714111839970674198251528340134898646148290841711708027186150999287284679128995401160634787699937474536948266837611782860934679626249329840439246065311980961884702590427988929494568446857350127989451892870737594849718898927113274506365567396784557293826925788146895312308294876427866261599864395808572444069125880172659609473152210424803010193156832871186241022556039942559207785310153846116457526040925787078305068303909785219995056250992294305984514446917592527977736975325676345908311842286340630397732562428047035648938357554421160120305565719720964705131538677954097144902437111901611420812231812134690328564589781968950761435702856189987172426953617998643720155431361524527734411114656743324008087228469088972257464482783345863292438707938048924316228641061776879908884623120564788443183845843127931447958464524220388440760072487541322683024072726926290657999196188401911128328582323400349155692747726470701523570792641914758414994979151879904323876690334854856575306500206132881039839076978248616234835648612148444643971828216371557190255281614084533469333347830443997703995166342342665390539067817952485531784717766375820484816754202439887133451670100462519479034783302597072545539939323877335687356400690302938828423127557483923644416492273014265318645274972249150179943137015255398094273617631222268160959465906591221038423089718299223073285638624139148722272623828279871922877161776509373028930061608080032810955929953953208217817853990193849787399432798188835562925648607967820515122181345737330832156398795277842606967121756010262483746890624879907986805558274781715949985216063438228131038960124761804383142238126978511506248985007466080115039683355039582869484585129127518190650026518801776567013804271709673777060534466569192883746724673042366549827294431325596371146528350509047269099877483417597)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [170161143768267149908631502665356952576,2367204931050850553443844572161,35273904049691459273730,295005056259511152869819395,1709705562907935047005043887506470703383557,210371393944979154694849546,295010370146974803480036364,93547256490386307483084765040079506961152776913934,2535603468218752640433017275407,34536322565486465270801,34536232504485276042259,11419342826653051267887532238575831983011677212,34977260795473318560798,1290433157317732867077861960576318361453600,2178967919116730649118830904356,261147459050506075830666278,204716446090546360969355296932366566448,4522067079435600945,34684058707055683257397,2535552680641041085551484879929,2179035627816958242905461048381,2535552680641041085551486452801,1393950783449644545547652123200559959688261,2139382852079341359376980788296,265991427100947724402312265,12981980203655884484860065272218701,1393962748205616195613820747478534190679121,4449939106989622354,298632867258570470497600597,20771623995146403237001125813044312,20771663582629964478425108410549338,309521021757291681923482715,295005055701117575633978467,35124870803259837334631,2198842661361722366229431207019,20771604179638571621174652308571246,309517479477901026290975859,2535523666421370264075031692407,295012729672812405223933054,37044827386399963759745,309517479982480116350469250,3765442532842062979,4269801719767417988,35273453658931121898630,2535588959633141468272687072395,766326697141670824825667946070631791118682476278629518,2139276457161059078628113040529,24351954225629182444690,20365975776477002337445484609946773,2069015164136825738992925721650736446194838,15253837913429559394656975781250200,32617572777710674953371,261155133094205713235592350,78926708726395646494432495477199309312915186828449,1709705562907935047005043887499873633617059,33945288105411483813029,78926708726395648035895625354726261532906284565679,464016455681200,332092513109169,340888606000306,233958488471912458624851263858265605303,29856974723800044570442618959873208,281706577618392367849555129,2337443590943013993482053633210,2535598631332954807236491756733,35274372424055123100863,2297877871589615669211180844224,28558900509164714133691718383453377,3367337155829680722555200914627,17850550866327872476104103329416392,2535530923371389792445954540745,2060145021258005555851467179215,696981374021505145368362236227499430134994,28272518972893664643790365797799689681789826024776192576802953170434311428,247843961633782423637214471,3783433712218764044866278081800,17039163282459628463094450752145826432954615049,28558900489821163078004112544548111,696981374021534855929304634939154931467554,4683689542814250244431910305819559162874424820661474018747,28558900489821163078019504096724412,227302996751809671010338238,309517479045548845933938112,303475654573278418782078401,24203155159782993577412,1393880988675282488115675223072883993658855,243561192051141984842134438367815006555401508865208301152224069097,1393940139320787899279057916963165359490547,28272492026112040200740905954084066900857200343351265662120771959365879295]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 9752277453678407056839381751216664076671432903728333541228032051478159613183127505885592308810798839609610009841926946834985545787278408234341882003614739545445982199455000587859286534205257599760699883262568064060998368611160885976628422337661198774506483392418132618472463587526147876100716138067059006792725791772912584477909280244424816888107063222170382959620888683343849992390096221867834785795906740807768420690736091982502834644885134504598837723016076187302087675151738905018436905050378703752974378983808661532211803274973373557716661064788540590820872287154271130445752325224607125943926653578326633025042169758974137754171193114769476188979915166461860044079102746001143358282919342103573434366940770846862838071482976069372536307128053924078487942608822233214898669693180994450058758956791524101741958230002392329594544566018103695459888152901300149926920809334693637270348003698862679887803791388502572019061498004591050223782418628952447425296604551730315102908000341418302532940343886414271341320254201937625574000655878794641233850490419562851360779091163272098401963538280447403702244620772961714253913054134294900032569123616294243290683501136070744568375764241723498904282691229609464092028476559725771885942595716210574129727662465529119949325211636961807038037052411161934679778892004896712687988226329228417764485325860360613676320889943293924604009363345127013677543295534017352968692150987487864724186814546153515084955265634793549898167870612946192655721227407239676732504543744940467044437061556072847792079729043169133473624754233662388987094327269225921739509176471941743696986625690364122012468746957898879374455578114336573875533675663257042195692294372907487860658829537804133244791132530690170228327730131167475017315890448110053952910461666261263471290291572292686110649559325704428576656694035166530502542785483071100085449183459291155451785277372359688005031403951578085174936751196562071881318353216616203513539725451552596815696731914240199777245173000629864472405834294575960691328554279588899570015820064335668878472877046850291176524174330137119368314227566463308724630420391493850330304247606907942785440863707630594951203588639965352869789035626153172577366538410772447218368604983216543898041545954479054148591559367517580721848275678633893334028826427572245053116924938700110524281547498028776435016798378405166269172886304448283622144067291908686570017071126407053252698952992239344124280107322562267893521848564707809305636120874516561809344601907557460631903050298887896416954205191890476110301906895874900884921558525303012846052917345369557459969640319996733250466671656339336759024861981231061528245510760878670426508659912874940792657150436523893496955802810725374795950995232127978727372285689122456096799814544661712456746169874893207492302297340373422434038340685216166460318458541104319668027241426316718056617429013064164004440861710431271356167383500666210752658422087330999714697157051562078486688367254911212153219735186604188908327353944434674685574627745611959292689463812164685277828927798437416454010565650728465979972461784731645)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1393962748367885433997987246779476648936977,10304702164991035805320445764061048,295012730825764712262682499,20771663611646397596335467165927306,15543204033792645131185799019680184986982729835816088520147368044188187868870711232411,253228318989209752806616308317693298593,34713518719592351673195609892713535552835861792762,1862077027363117149589393524733,227304325025605711818475519]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 699863672907797693914511171266528452839411048207300039262674889734753660321418311297261154245613262206071311253725843693732907952011885635751558507337663097172433479915774326003135208476106473273487036718424065050186988280705421842056275043721186019605541481333307104492148933290936566436834909697706493727591904360132360831662832868224562973757396833446111114258042529458047301057356176268449621411265458042279785122033045892617377559304825314115632939977486211978003086627374460968949964146936981418664603065123341279556426301152401945111012795570536683804000409192398388630266844594562502231550998745289363610187869096930769202747808560819070122598005512752504051142338324864721159152690126099097421705049937692055977632439281611381859069867760181379494253957492328968212826825174471855643522506565738110236884375980432116107924348692585159311204727979141324344884802236051739804126177529436750001270143091223730849708712466987766664123140227162857689205761987295902200332326343839680990555132132590723325808202020371520596465795981283148176615078329263304890754332777580028779216501907063077395939854329211936780362089433867699970156757562322847428235485056222475398822595713553802989750050784472188650397788206134457441988933195797487018019204681115412580812398924436198092067643962991493294006979701471401586566983923179329125846324320669518043719255253629199995152172176180587729131760819423451911040221786626860778221946026570671917531026926448132789136649520106387618691260534668968948345763760449542998669898601646067204025796058831285989352956761576260867259365742438913331264354713069274207068916430509224180467008842776953103004699898040523138512156252800536039990311955224620616549512998133968563146378913837921649572499278378647451946849350741407796202992395157853392718355764196539739319339861750249343762089092244593710843080124502424819071222641928793943452007760588366078985139925188777896331635300119187107245357840070973066591512930159766891145501411222359595000019989164102000328138271229399301100217690160459774097923277319934357689662404284218254068994205178312176502998273363918796765150401285319851869854709293763494312071785205141371730921869237353386962272750247786862078637874533079839450155199874564050135648585428961123811369016840379065960830515337757452943040163418171035248352117132332287231251534965012324808498393473169779610694428572857271658028691365926181923652834185961521709533312668217712611525060585987865367382956714278195292413945001415535423728658025132127862536661690190105872543669962028804321735244168315661547046805926803816706035897975912723951436817522223113617806015735232839362736711477421905880257276137420309747917562523507185604769902856506483305803557416090190523573234303368251282442518740977496688820)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [562767287681946225236836034878582276557763715895281670,267203747914057069894879240,2436553755900015486608018262049,122302606976210525231227183333777131587,215211524946524076824610915,3763492480381300654491941324901,2535586537500866839592181188830,4237479185716264492870330234718034420834683109,4209121874843481996410426247398,3525789856442185996880531572968,114633656553,2476175091301586310109243394282,1290435816017202520108163290028941621217519,2337511293888632119179957651696,20771049441046023515519247469791477,37782823236946188093722,261155131941134673973365021,250273620558495683493513517,2535528504485741876639500749112,309521906696472113339320640,26122913731888301885762,45310788236443706728757578914172102153213839591866,362035310319627055170322175693625540628540791108047698816495962579,199128751814458541907603720911420347452923618639418631069074901490,288967364488604090190809587,1393932169145724113728011775906028481956351]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 71330510883186005743163039719868010844175271652973919375488440739489561168790478434286624074409824753807528842580197781299057801974359563426894566178789417489192770039485197679022852068649492737569916905721785894537376619141390563169220160663910395008404482621403228765724722403543743217959249979850772479534585231063389096449274139500742796842019651585415751417747195259778230937552936598118416562907090087049010230631822909805331569309913102623470563010822785076555977040987612509051534261615537247336191634664794710919086771220854304146055765009767202591504241477676060462299087606852548135781610095288723959217850326338205753202027523642395200523422065446381255021254009636801093463320551972590212155997885263062127650664588945473627261569259214932116862500250641256540642750230583463040241797889259549999023892659469196992105345976868182441974614443748100605535607756880036104560653193942840734120159874540934285166040280787933267548369358053917535513538926151935178966842954850771468748371205561848726567280874402145153496156288101092361133355067512753186400699598794463144913520987301125189264785769714867642796539820094205362428265050994652238762886652158872265635236877738437484264112533255604450931213712396184196207322420167639393443343835094453895610114431591484436993873620717714292537563573972449089832540483652750247061747088934953608935360718965933661889116580318619064308486053142256486777029732428002458939415142611406717182535637768624062198959510171882575527197931461630239849227384071363314774767069560983435392458272664126739745897057723396651027050376313601033348737685743707283924001210277276327103344172928971423162448251399346238630567900464555954451956251564903079092976040399349193372746467601891488001650727713693385367182019349539375877349790369568542223531360000396804758732986563476079407418987905541735708364023997949696799206261498624979061833852085131847257785666375837588629908453036311780786226276711075435134774380139352007030492380890883424546756866556250076562918335393754467698116084528799245125890011707603972681599199228172484882729539285033294770532887466835107323755212245071337944344055311750841992336608925207907069954073975981404370302745727312797315001689292847671414368196319649889705816829193556574171217791527014098523752361333467856872676576713260485616202277348032363691155449809541931739462442139549479638622767856695055355105434570112383428435971279771734351277358224906795185600270415349979104565895329375595497314901204698103736115570786281210445637435073381079647359486178715871689964011750616714878769432230721177217562850791960305143594746354657906041180954224811217292592834759881883184901719739943710998714822956611769424194349191731518442355948996582681729334649108265379061872265127370339680019768653222699870916448970964426290832610888924278603787583475093558493572240146847322928251223249293969503269492537260708380302010829581600294626984266)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [19482031767178800024070,227297536119247087384545800,253228318989209753544558128860113291853,34713518719592351673146088662446146062294957869764,950839508352725831081873558213,377181423841345113844710509055702381283894642744675014,28558900489821163023960917016103623,295009779274655323624327880,309516889110017677432474313,261155132914114527249058506,1862074615857860480610784922315,386162717848588614532271614067666596597556614491458255,170158709047117440191325819968521390802,27155877354625513442006,4237479185716264443349099967328543879930759896,1862084287411306759111644629724,25714073989596360219682510993831391726935702062969785015257934,17850540996659252407963183596751696,146231631844632595875175642670782008160,11419250258548051806451735543653071702133885797,41985057381369819755645999975498360217953636525478911634754436,1181540140797964283257385003646131569838987,19229903306032594525466783772101522,135591316833763334302910348138618866606,80427056746302973590760540080161868726,231608475156271392210470640072098436246398531720450343096245178248400646360063]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2076130097802664804591433953063542218208065057872609508660192964680317035892873232005831627707269569753850256342088864464784595142331577696298577795186447550162315994470271328337746550074422881551929588985174570325169092081769431535753658367637066187401375230347372438512108590053552428452420714555759340567830633581960505251765411363028207939138897037452540333062718423014934151881387556209039366444564781696231693187064279598074134372998540096554377905738166925651638290590053140593336241707379054356857664997629173713305305518180538940380512032252000836663396940211878551748823699751574087466795901484277319533259125698774874857453541836824308962173749878632876528926264984732169756687939178255724183598883616052489928249385617591918272812477683317102902911081327849392777065731632378679846182900442666061844583157105255589270979556297004867022255147621786827027889923510350267678477988871908048374009581778817306865974383246674618874054639845012973533348992352453397931607935077988299116817471394321777206622867064291670597601736675750564212968273529286318110068025971948148936401430857168650325479062054877259003123935116057966401771307011003656842659243090545867210758675903124215514836618004011943268027989666145706184176087218657799399592955067188897586855806271047948269692530505789437539745549321995539326946701982221367273537919962075348699372040514402572203684912998467339398599244921927144020713619139292644341568681360755682677289442832772367936940306602008069950858641694986178804252137721335389588653979237307437660139928073576053208679952121766024947018446421257662485134105072067622272343649373249756445257501253738488845324081780567203013798522502487096373934489464322233002593088963752236921961265787873921953435087321297099814542630438870673925362923978497054972196701133661025557376048705055980489263258906060652293231529421272031359981739532677300724411767897380297113458462449447613815273983486904729549971329820486988007718357341054949927839343263414546488090367659482980452534273142475149740095175474662708565920248052351020255555144134259338190226996366925510094268036595534455294187938627979848161606490773540464422352146808385068875275892973704763894032123200155043585667551973018685921219493798155318378483548618642440054351666089278425949619205322174554676708329295412757234560391438018637626108844142862013713864179619151906447745049796246201609095197322547865218547442156256747343138801025319677159763405622558552247555678969192530868127003795160854198905613648938887758841156579692067346438440730111746150023419708991297007911436275507786237150793023667909424105961994002698333662383903651655883268868632543779495271938467362332787883584895417563725190418552926610287938163177720136351352535207742966603853349934500805380692315535408895012555653942788548948646067505887616266184130022703215019408945941840321146966494103039376686677878711844908)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1023675710514405512932405553099498145336332,27747218061667197406316,1399324177317992033442748783523064127048829,20770772142470139824442782507388077,170156112898653103745347337465875025081,288959394504172196780887226,2367161405736433252528250473659,170161143778169461150926210684360346823,170151406745724802009860505818658393294,30506011840789780536712614140759350,1125484878598530002393701526003538914682619600655240511,309521317247553995839917378,4197832094177283397,309521907597321788165475655,29856974733472189069180194777517384,134469569977220532463045815274796621343597138562382,1279545450722970522794575584202046189522272,27586226269962689858565979925826916,29075095441968912059810,162184964378315542895138662998074641827,2354197534146893520695058487087197045302766873514457877981,227305210901653616742780383,222460799715027451334512098,83085918415786321121067889502779395559,3141039498899237627967593072322668020106114021875280164450715908099572,9318339221375714932650580287039584468044633695983068139005,4799410283675346157917623300268418834498120024621841884125664182324735]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 37642637536410688641353808786318279788056208634658850714998161928078684632979500212846318817105128327328588240726513132339429655599236358086466719327461571125212599892200753686389617456322800879924739113281411101736520570934365186660238033826123245332192190167967745713313382564041711939988833034203776395923257249122918629581503449012035068405803894888871635668063165808107945209646748841888303220859737428815407304058450105098562301224437996998768302373286577765126988109438958879553892886696293025539996019006904238134645494146075725564824465003150673248454983862208027949940088655856122620751141576387327610478048153954526052830771743381383617799970221706480281536035841292857836759142697567021730170303878570811324383691171418635328984740503033875047654190122993452393198409092354262647753886731363149580564232223798454904222261156603488521069798135778833001177192988873228443555317474468695915398080388128745670610781004301689594329728165196902112950153113083453687841193618348647612163802890098294368119057085126125143106880400535308223684357070627638229031329916970950752527450650560848739363267736743505659140672889505512223041090453975331396121483589787559870119793393534503215259050677462080307700030985347924055213944922623048145550322433288711501927484991759607080197836806227042634174484146528018959546439647134837463690811890049042443642215388711703622301493301006825418025481846044227559195066102421299363026599840417350305143229835058554573108007687448363959567258577776790120795990178873413837617025597488722163691466980684476516873044644192608953077712626057839554070557325342929807367191058555992756738958625954018264007082610982970578922394679907189596384777783573144063009435508970499934011678442850341011559262174680109707694900375274542650349124536238126379140853968695579357577253027292680990786576046179641616845324342011790859043435416478609960986017770399946203070951854850320696652354214983445894496178221394489227713119880261551680650108814882180649186681766739549565312357207614111341976159960287749279099055873512063583712351511969917440404854013249490526815391055630226121543230910410766383606578893182661645569933568793609535553816483218433439830068029360318956018827547572928220644726768268835472811273532433002015912056758711393236119080019986516687552036928405483320851106707154029618816199504213175453115402919850656647702356981241469861595234866463099134811002823030721105939706528869361648821418580993258503240070712771703093530849763232412953897136534481454768590844351943950991184113394680864501331489494853746385642619862483134582081672965551097081625646844521776837477759979444323576449748806135011154085155627860410245116657281071419795763784164893299251198457111555142293054684225002509581972196493274684624216298818269973627700566312032109439669426521066272328413142464033668148809)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309521317193286483294440999,18823264670040915058189967370767960,84775302320069925134352934378095560781051101761125,18823898505014206671286427134742120,11419310128965631012082543869572819622143250052,11419342833296431888253199879021578154138193541,34643504541972847946087474830397107,20771663597138697861373962836725517,3644784427818549212905823817486,30830530401702795198805484865244945,284383376888234256637453384322139264383581840444936171,2416739460829466498525267513325,1822441188097977434848310874094,2535598632220308038011507199983,8544913807162602706463290893492887480422732726577946768198915481741477244258332593496153033068543]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1651210039895863190039275679381066726994839653345876094578877727944572408769253294582562184646503918923826707479628461735474825584551155763221224515378735840970738216702867879487485026203011968931703587769099840107959321837222092130544037897364782060922687127695954911708060408017079318022452590464916635925276677475206299089282014780301289198822072497586476414178023630585079993591401122367374448098038213137444448218018743251602973456979725512661962898334702887166565648932882016792592727363355207039456298730591450079384690065736721877467496577636337988749661547259780135405175787990384460327085357773259181202806510657318330646305478886002808249884158426155948591074678244386563677051170883164639824745753093251593094060659612880194961480207085842566414911926092835945595812637646043419825068073831610985490564929753829637950850685899122920172248032394931208201847637076735730858465135741783783758404092488684489258640446344640251802265588166315274263266869625134342129582933681773192705659335532265989845718907460265827300172325047488082131506343983633948686103931087805550154586779070149057816045736353458769804856716722593821821370678167561949912992191568643230834162262457665164225705357501830730686704822020683345680266766863550758356360846133972759642333561622970859930002886681375650185996961271117406754674985080727595960996177537623032241049206351850879601873431367481303284551799497070929851881562758073758925872631907553792639591804481126643916207388497663073618326054135786895155357874409477182526352134579319103961360185228902087725525683729504579881752053764935676909719398996857020430168025856206363578395493348401616347848346317691702907675649709707139791448978186987286151213199293334293913663508650020112336747960915824718199213085804654186736289165917414903011586155262811587421808376563718624732671900461286420096611568992786141421510082652221611046035593929740247692536981366169396339051142653546082281547233500534248592887781122730082871933720192069278356013016264096317645347273294691806622217131234205573241314936862235261606405658132729370214686344132470873855667234294917954733464564079341712234289157514977196082196403330478682044145745628310327257335814735538448614245258767940211969243212013159275052924175631967732963908409935568961061219838128147867121753727885541122194660720308796534232308216970200264389673263477828001662538662824258974638236265707480509065553890842286271856392238086587308011091069238758565618736410420086980689923663156900653020552198370314760808549229884910125989788135288976200201478954977873259622807537754922266452590129925191159483158778257029345135814817155815627536348605190721980552602194835485761142755148630448015346924430352797848749482775240983369603980568192854414704525999752726089679886111471574725326130360258723711224173010556660114097891275375983862538528141197445564)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [696978715322273232442685178436080498790442,262355646910292372688457940,93545918293216596827508197420268712624887538700526,680631866995914133150873128832839021383931,355470970689502723289734115204068647963029114651162502398546071808,265987294922151439010517311,691536856232048346562072438830242864877890,30830520495764186554722439661015368,36454765969963087647050,47410435114489014979484517565508545684692250792963271603835220,170160332115212391907878313500628930910,28964152526570973050110250131804511,10304662541237633958188501883736421,2179035620733156281831045222760,3763491271455481086040643916138,25475964284228668315058910382182776,24989077542822864854470064651555194,29074789135630457393531,30507051718885703751330304679924130,29074608980639240212899,3114315319857809886921021245727359330718840277897553564102,1393962748367875472442148667154574142263755,231611235854754155053440684551339925127636713057525101749052250367233641075199]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 451309060292420566866955077705986070278565854845596718699218073202238385158921308999245262711823230407214182456860065202757652768737582346388443179084286996080180164622590789800105790805421377791525665071356374987450360861424982615637710645552352417596652607603337642962225618412955202280040108778458582731557906326900812511682219069644916490657324472591094921922823574312907635719345728564900193098858201835345830459958499832746499485947003604709138175024565992849309716047559468612305473586393802550053569020433668958972518355879323150364130119802894998995238913362667663833815271068671982075359001082442874626134062400497014285772833280421750607147441489517981032564216115684211624029840565626692060340872389261450842080399296989688922365528928959463334619486949803071805152856785275503987498188083928929486574259255853774323282915809916089101867373897081000453564627960154228359541376023996531789639704331303399940494088152774389920079316963242014766759115889431657742987815204915547921689419561780036643578336968938613042293421082600069925494851876944766895447283838669904386831723959182014491376158574381100829846609557097061180992628626190220880711184825645069928025354252923526404951881171724351460978025600392681798673897604794023877379525503310251166088069719139299064864153457503994486994504193398399970745724803115818403527102371841134809139153485424212804367643536136325632465129888261416944815137317529930889804013753362013397772161118062418858649633655960246598610051815928743633039996281256291642158843781002499098465398433544457558152618096801295955615837710763118157287187026199545560212385567625767002542905021396752623276359740667268949546946575661502355776860580180966718149958773928272820745171284806352173905671540893814954011854315011011436579158177925591703283114763946792757933334557145177023287413021892959257557323754449374915754050001435781170747275810520503184410489462248104923584093070369605618266092717301920967725000205386581330468347975111076462368296757182496436728917637468075773759659553172229933574174997856598885126047179680230507171375316062799643860782330891109396126000775902366781016806801464708269540841666887951962363028548896000945552562094770304440121980582150489853532810867617246476100040695473262257969498890171696195232903935708410887353943250774954294105083095108702064787215951648858298781277970292392031890885110597686910359668654579303085310070252553488519370857360901013681297238442442243502367652886904837427952734721742979135880780634565843562877900663780888277963859972508581270696390417941843569951729976909671750292145517462338668922681837266356867758564204701326179883569949718996941019535943507525455767366058116983219576472154206374873708089650270256410150579533024792967191624685848410503127177606597862605183257530465120855141957738159071566744049761231832247939065203940885354946523477371832871087258537562676)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3040755533896247221719820588424144489905140800032740659718,309521317301526822622417461,17850590534816694935412564659426025,4610030967742917412678767944226061093930729661148749288269,5026869754858439182152238335610945191875026702382689080268,34388009956583444468686,20771623995141681014752196869379024,5321108898704689842957040964823804555129824613841940698102,3644784425604849852068130214903,80392225085929375103134026126340267312760448668668,17850679612090334842163211281519613,5296855396322972116182938772303660763646839891385570087935]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 34406088931687846965603635335776271792843432987837892730107798237201791006984258560206176722708673150446815521193179615772380710730739842804531149728685957178035542904204410607881518948326277248467447373474362296834249011456345055116666680087226476873639661160810366939831654206311453897626252612648546250176946384495563618749079145928296039111226674534267529055656268527596402899760990107281800794052594477823819169221475915733142348223136233365198733420221152233784191505157418444331328138870655126262199249169231066767720250095683543273456668888842093978134928266534812912093679862175723714547826936501835904603142404057637151722527974585994641016900655690927497657806173478320852594101114101430505488445633189644490213414792801179241616868439009751663636848890228268780162923157411894427600331477195023804988866713254378317245565252212415123681342551621374594669204003902692483040105904595709251436519331270872848088982762104220594355099301711022361921297866445789360244309069961736666295599940667456722738605360268633320580624987843899733559814672073973176437994021600093333491219742386524389142659346833147426767762868577989433999092553370591083188713526329325104391531808029205537432394183389806566668776203916854287991401412156129059561660023808815889630648540985844553992389902375588562441962416772808050391708606445342373901420712704242706953628731008931180219411903800978086519754911742377339973757999997332099188507783394649536037451510714629822009312382646636705151884370078206829291291802333183539514529104685915019381397452681432748321974020334193889443522103816138239940649603587276567414349724484022082840153831579399437350518476842721019158713877650010555187779535449573725526062224930125278725470959026597403434281190774034440952308089279087628387275535536259222311268970923801558295420784774630780020513978573101261176979659138330548260354439283497748849178948442915719440068212935618402101189468667899729133314270028938767842059476894768916783264499871072012296086875835835061922423019113618318069694349007034765056852573762903013350178458755599828393128404241625835632053505950701789164222244485805073083462001037420162541977431290082869011660302773509924464592178841534571825930048343264110138805067234925583641759576610618442621700873575170765909560026081665634693476147410088096317539154720987562745987175497101479715501891601682605690048174749231272714080440918096314701440073678946931790036438869182193190617466422844704679634262255453411879850443519112771274146626269629037296232907509061276043290667322900104655913574637012769976010807707199702170129180755343925643657527876133324689070474469542962246499122119589911143798718633652746152216725365065488965867250989682332716992961457085191934369502994330664031033968184429250909550945271389353055882110852578565346465535453728622537)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [28558900518836120690575755157492854,20771544740387521481586836091720824,2139382849275256179978232550523,261155132914114519732606076,19482031696802539787389,2535586541190810320817108833432,34713518719592351673146089871371965672524743890086,1285044473919315515213890987942162798761131,1197932184255255158832721918733616949154989,455783925712684010339980462,20771524916418241695876078283936962,1393934830117289168279579051821067371828431,374179132675430739411816512785261314141424156540065077,1938453072505124126963317885601132298523958,1938453072505124126963317885601134714443063,83968790560857883665128205353010952274606923972343530946843969,124961793134527297363079825343017145671,1188538506989887027505585640776,805876383653021452009568135115851740763502,170161143490858551592716656074394097039,3367337155829680722554127013336,2535598632220019807639113586137,626975002448775878866679771464908098249658985961627270947472070106,3773392368014031749746109109727,626980626731930785332644168332231292318767813672105510722395624953,170161143708837558607120908470799455743]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 73662871188189293108421284419621579266971986368667893380275765724664591495734216419966515446992463866609439773791992706621232188550657720484755221350950353187302035604892729311868252517652078100618107753042547359548096367279112201605261810692917994089221007111894506261835640145744427929352864341071900605293166681855722439280490534405587917054072377514288755776135905164566814156361491781430079420552881311815191175948553175450888848295901658663480863082053568341251873604965769619800303335651791452906860171243046204351780160154836337007277624623753437695564625266588997882593279815782839327623476692218186885862767936057738177375678803897656675629604922194205958483901958351642233430462094481961623053839231152657134354660142311600153638465721614127027943686766808208761888423114741525676483774148789378084430519575311647031855518592155808315979106409302483529189985683581462681244930397480768295112328884961524780575810086774507539426996237130723113815483414309952872436574322686735165838322389185678199586886821141823651259208329745237402483292194810390641257312373444542067541196160310425610920929784266650230116620326927922465605298478632155048929157926075921821428424346890950836560635814590258870900091676670437559310023352093570973823448215720087295006225027555297734059045417360362817424206667421902126475755632202212684860035749062560303926513781363601077700193052716742560931201729853615352479622627544527855277476558200482676491640353517644442324291671024141277809333211469232711102659691187267663738467790396712655394125231384455675891328362556432765548911818056386404056420312005094608728440566533867449012074190685660663112541026603879805358633883350251780838890874446899271349715048608042373694397681696163663982305725632265694291008656125165492574458250836692837895631605121795123583468484650146197336171381400715815811849419870202737339485504144977252961310814121895132586627833211079719395296230026978349661813055511873700970452409326129244432105567819579970851183968971645260138344269843216549636264455934322691842091330269963952238260234524042998236121630728517246937938770775273208238294969636252350968833088502757056281204971679896078970940789611034852351057005461276458587505808370863467203617562894504483153121039948871779732317442840514128911156613912453193442218246033643465258725138532953893645636953667228336806677130937453826404450850850578941470957350746674124531002427858876778742992410050304199324172337806654917286011466984784305431274963400053217582316414634627247277659015887775746747157280219735308731452993037439876710053238207002708713982768608617883083942211671802863243004027599756634963277657115700925344533820793185264473636416513385502742965526586937696385106358472287853720202960569062090221867831247884749195752558822667481246347747519965025741756353903735529512956665297435818805840054202629410807395602762284897972723191091504436773531747563435089214351933492)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2307751163739633055309863343757,2535598623364970281461831849614,34388009956585592346344,30830520495764186554687263879354092,45676163656668791432106501863432595824901275965218,16770982599232943103752733316568403291256149802,3451175981590389535094787856490171706670123578371683261450463383574318,680645826161727565198400144518654738716468,500954136062493824407581913666524193281897,2535530922336930761329349252971,1709705562907935069974929644133794557384558,69792323650982480267140126903090026393982020147068,20771326824241697713866615808120762,5174273840196140836217252664178941299060692929,17780583776897003466866757410756338351010187594799977487394083292429080518,3163444984981013383138567391537162994121201143130567661537,69999232996772251123829158615365245372796458567877520923676455664986397838982726974214084418183813113,2535562359130607292729137059835,127327862469788403248161020773640926396144819845573225535774823570221773075297983334111231]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 11991049806240329961969203670830316766749312305322726983676637937839725316385470891831336640792825999031981556024092031153308997204998719963631350146428277429975036660192293261207170152897588288440739710240370097166648740974655621345402857716821393644897898042284264044642657355209200781965638371790641668152622283582565422257610661138384532296999996334459902217482094663521021480456114382902811608982018115793253774761435025529986072881731849382269481134218639505127049964922386404109638801714631796705789787718875924697449455411325286431871636069925737071975479328658324247774350874675243655215303503577479847536614579151912538815704821690429548131070211662178684320731356665224700058245460381271026446369951074835230146775387817290032775598608937364338266057216089153376858437722813974193465016919123115288566406616577557045622431705847673227067446630965815456636890285557852173781672010276289909952665244195734656509048146563985394840370248253750806836820726904071601777863620885878566447140230929831792176848142380196105150247280651341012280806589183671263768826734676269196269198198279119076374919714591634469986344315556843314777598038709905921426190638734426721336629010815547079753240063495668291443448777258185287286229307568596179394665740363542720086883424941077418723273123369197949569855140780157196293114484238255404323187352381895509248581054415694522346021236534050594518328305800541988504567560431396346966224650969073577694190968520766950537108373615675325383686709137691653847138529655771597526703304436604818400013483392528896352945122550112103363329736033615641533718771501543616129325254866392769096949847466054568130919724062026762500162904567593806459259393189237673216651498509639459932583379574558814025865050260902906267635614413617357575070058154671050939096279742645410511622443838101104624280266071311097197017325779618636917618721165553318159629125814837734290899388911112663716763567284120043721605553109396301933918607892937039113358520903574299819294824607890692501726592783685519451219438720582110494646545865387810542475519192071303746101626584072943798178950769159940145570625174892850506633848733477013351370320262756233272816290487670232365240556425109337609889476161959099901960609032155062008231758875396293512950573011204195352342582376442921751389341562695208762192409793468256756807287620254574460778226458850559904375148059862904784608561256130222261186221174397761714269227755406950015667327838548420508684640054557444171277719736594822522095185132467838527518432168600431903574026826711761154014128934607224148305815902903437757961378982475779360177492761920075777385723809497433509340195815599798354624469412801080933541810466584386216037701676216494363765481899020870703398636976677539157577109259449763823169151753444841357043087382879797628601135143988161295233426007093249805620510566274613039567276640)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [386162717893190104264718862458280096943166779658786862,23041728506159402168703226862950469,230923427017410153710213234,144753916670573586291702433862610321368603324381454346332042578989366116538557,19797929626853561205993386574239982,45719648321946449736421484708856904020001810729144201938269079969126865151,23041778062447780691442246074554624,5122692669328587834978784651998078608073194768545983861101719535671562,1897304054997618109049679976337836037402361455626410867642895543435833669966813454,2535530924109403565029295937867,11171272578293612589966824133669385746999813650646525085823444955040732825802453997909,85080734054251509660946404087125170525,233957190397697824917944151030761281928,649560388979514751795059757749739487877637566284093833,3289468959339473378465757799806017493158035815692318352920406145784216,130084529455329796669145105623753493970733078567324,265995558306801545015482783,2060125672098058715791563446688,2074446389159606294991357841660612915419553,3065353288609798357019141433140671698382210323227674335668,19797771156016109621097509833824696,25111374140291467917802246322030515239799400951189650085698028,137396409470041825716845828321281601306563267221998,188757839922474749888800805686417611248,696981374021534855929305049270319038749171,36963204350567109302332497240124294930915334373120679698127359]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 27605633219303624600008251003663762601205227700371680207433692664246651769143947381229104596470252516419602788196409261793594318367215140041834156262473215277356580201806967745091343988710954820462375737864875969119340015064261262642990439507420475130684607005885156333263980373905791817187075170169362938295038682444171700022592338374164410614959264293491879187901318005805554428805123560245870246676009217939733961134215540108866698349559738419119412209548458673621028923876446494484511026246004058264780158944427648006758197566880513165287149805504237103273716617249350831877935974747217451000764870855686719301126288417698611337345632440311357152357017754324414886949118201897062615217492752595110057342494815424747340039512578128032651972501080645889091029627297114504366944601680607236769681551503598563739663299580508124539294886308377954644767750331354621485444098029941362588650713397782236153506747342603464466145619082642463015371258847089534472301329309750035789065668514354564980259565827601401817157156265331479812735217386034521382312952963272846449469970012612306742615096141993924764386367278212179975809550760857647638623707960535936676693099952821537727690832461110475650873696219711132234818467034729064266449955390257796706419302368784623478306171979221619378591613589962310055401628870956916560775649824140749001819890233503781301610215936385557534133765910618540763035438370019918616540724031810531255454696964743546776295395073132824709103062708125800514290331043282125577231522428286729329785819899673486861174226310534836460585863509491179267330782845106194431669349482118959409133635599877841557642071866600278180143137885544850216940695022166485607187307888371495848893050947296564051438764060632005640926917390166120455275438101805029336191361606488679387731287771798573003663388172282998677884207770927232195919700184577972110205262145600524000003848445403209142212621828607844169829883265532813357365817376464911457581049181325695046702615522033508138303682806454914382100182687734971226577095488987641154427091127378411404908488561599234055232957722716490429265246830575384156233831620338957534934941428820943605001434493872132133417731742600760992074355355220686756924760412936986725409104885148681997336763811622609010622405665095792488982467933685751760095642980868526092077834112762521211788129062211309761736177733909055720493586452025684187306007546331785728744974581024444498451329420190350578651549923787520190182969714781568737696206353334512588180662689393735501441084433274231064465027960177524646022759322395269382595688613013764102717532353975495531354456474454453516031576855688264725496742778426364362419099445793139994095856040877406211087428371441772134686406597632600622915445788228329249120395162245253121032081072622801890458334724803960001934195224378708040296701356)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2139398573428091102713608952482,2139382853850444941256790137519,143571552982918521759669971539892656825,19797771156017880778713777266514652,1053669613641259913170790741251963410240296709375417122,295005647204031174551427950,295005056259517751550958447,143571552982981387526017832070968793983,261158970233154638063098753,45677323464200498650959133299853414226649264872445,170156113057168680307722045280267820031]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 26483723186388100339779037923083302944129654967622623286149051422466700842804342675139118688338817841738372643619759577177798082729839704960626819563976844618647812271359622669731797726179818720032380076037575415935061631421619766658734191629158912819311398020774057130982126760800314866191859936625004064126067959629423132465334487987436391985643280809774344869220555433783293080495640901955219728086021447600790342475032817409198542338229938080708206757201614509716732775269695050957760646900337041750740421857262786269358031075472982609534197275142402929999034364471967133319180772474064015793501125228546593408463846328080293210744370754153106203772768042794943197490009682135175401229628945862374719244863340762708673250211756259623098041519046653774095876953295618314341180653424802616214807673157097165552677641393818542134527839128763091739717932539780281525795731006505858436534568793553612578680027348464721620973648114821510255436269740607361918680499563912801716595648941137050940711194174575755462435202632993568097860573004108591437730788434903336409147354893657588090290319180075763887682910775397723982934905899688416680823409163081924179846891722604767927310711434157784620506351296459342611813723846266507948944481952699047870244235446430238584037928052490685974257058993695655288107834248837490106234846007820876833395412325460526825005887466837090056552546420125643880815512126378260173887927523534917998325197447779997128763858081415767847244804858143493162000583074218997718713862415803116450335952895437284572473006453596537462394659412860078422745551553787066685989965716406075749350822551920083303084087198038681220855509447847283459520075501341558767605102808568473492224085120315815945026434546955928846211260099497386403373132023074896049320239355297991596055149267103675705731040248927718102241390320116024208916129770683897415407463379438500611471860849531992210365068599707296055538509306091438518376853628878430426933584139005148666912465610402259898896415573745017903402271321218522778593144448507064367964473655454434363388883344779409813770632723931431154404417062686510133005775350562147864266892728360746304396374107106914291378232786556346299153398516203325284321174794997102170304587767627931073118041102919439861117978786590507400291948003579572189541229850318773551211185035666722628423314217060046092706039078635262587302266563298130411337072470528025561314443302343667649413699546510015513877654361083581705040155355381887632004839862015353456182853729294144680375326488288004053336202166296384514386700520913196867770007993993405371828207517887270831004044126741742661197278545607505226833504479023032711763905275222511906761802097350393666175807686809742413024757159046351625825798492508779728025482743368145567321598800660300535580344836)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [45676163814561139317085742611675249074034371124357,309521021757291680311762117,309521021180690184077532358,42388365009856058952984241292279078079973869378790,5174360963117194696409209141979780315047681256,170161468306616958448945057085981220252,277818063226809448945831058095985024414,680641837828663489052670360903226650942886,45676208426940572119802056513939781808573965852144,36962640374247311435569253757591121410421740622072079107251702,83085918346450797260202215567088705018,6964426052699727631668223222304714669980113890702791302655]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 39431146032558351361575089395740186742504338300812293831372543612489373330593337108015233630679213573670086065576401229708715189911334609083216993624519440740402704786094653910704023527143596410843397320022135229356589345549737750247491622344433272662582895164724790835210650519408699712973604614659218630955455191829297685439973162055319244806786619141945955642757385764927263764905158466712172671380033664535454872049565037636190216296623071354118738400478911992752019137346749896034503337616240067084513168654468542978262018874696951178817414628695498590917853047261232769776320366877400544597870228907875712722958725940030423496211590314577120131421603359168620630229533747475267059070589791697878391343009204674197016736123774754515650622234878586668495629028190422518762314590438432851505074492088234293854785109975165723526106404233347551730840480645856396509483776265994040762877540975282240554738535578972962108457861501098080894442126307509026772481697244012211028743723000062298866386061618743152395182986779347369616716936198824734275294606608705785533292327755661295046454212693326774896401700321321899996289938822046692403820147210399511444849234765469131598452794811769944201407287896542894451886123416356436234040554804445294444669523889000706010695314179730227736936072701931293491810314626113797823281765889527157287501356227399655632304017015351417868523559581319471718134610118955174568927708850451002259237175219858762221897540227314364374641713885557610842621037669643426913345268206317190326808874242867280519918724657105605108795607096163090595491985085419932199103567742636968242466664053256706471630594013905032166739748927085705045286988880083614128400742560967802280438750491540054223925440083675608120662931808839022882594771242404652342508288172743901546698094219546397996548065627963222595396409849570095334724525328050738998369737057189331994432554467519768851412069112355045823904256627607004512752812320651942369301278469602669513720538051148237727280548950774730453264735858135144418164338977352731127004512441403780582961545637444107064331094437873750666129987370711378583405356132936419207302578664069266647130361818305960522168184981943149212714371850113673104473468597640549819316338282986363349863270623905961744529024216530035669952097567326803216346335101025660790700417123287343119406902570660348993832618960077567360383806830414430747776213365661581680949686605349904069811329210961217233632480986412414821074353170660733630266358587641786182850389715825099426072906746113404368031406866074031154241141612318947439822861852522561522515633689288365434899928942153066767532940845751628594746126043113124111971886921239851449109826782577836051195413759889552609933816626695433630238642287076239077622319913337397839677123285590570764748)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [295012141034357510748790430,261145687928841642823147168,309521316328595364503641817,3763491271455481050865130692314,680645826161658229675129880873460645158655,3763488851832612105955277463297,5575703571370702079114563215751049293420748725,34977260815278487691191,309521021829358086281650104,2535567191292615268062612578236,309519841453951931620286444,43592706479603932555380413724962845813680213563015791709970415,18596551996449538072564,2535528505667036179848013307893,15543122490833738413245262461046976078735587076693659428572637223294086131623804952575]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 39912556602548210848326724456461027490953437894379647886353208753584634397011341384991643222054016680508522235441101021292496136296762104137522387792830664196042088684076995514402381506323863430977835840920033533425230574395096144197638600266975953927336910949053930645889118571994164834902368138766515764728025499712208214750838997958566154517740080645827101844146910786010221133408661267632165074558279976732988821599314810287696072303600586619496605304126918385199337346669676544472641289298027621516973929883212510334189039185788772986160028783873564811028542979075889609266525095770363948277272187827757346809553650266487466862302631578305816648064515137055990045470624262197439911335196924395508228920018344696246359240943259247842013117100387962366453986161799088684886138622674843492414069600159743527516923045850661237485512475756676886662724775853869810014902427017475566626816316407888047643130747782593014110919370570896820592971694336880846741158985516836671641016127645371008261086674352990803354550439360762883085830291646285316921366275243488939919238380757594133598247800269183849481655710849010236660338187047973354664924345428071439277745945176927042679861146880581084973964660519350770353516815755647088617460668746035730736680731064395645992770840994286101763466117168724456723980630758811184018649093688946282658748796960155014104579686264064427492085007333175896867251780236774596064536778139049305113301958962933162168198618547004957581591967923134174317575518207241868402694284315514800609527692032859675971442484778795090624815990431396271769974581510312515479687053129851902809666572177850161058966455146728503651742076775044744442211460249211377490353781212650002525781241925418457634564352357198899840385349725823378667624842094105405235311614056868626521367691539868978358189072573527803565511721576903603001862551017083212819047694931034783695579057851000488366226084531941155920001667494366478501994942362599494032415818676126722109622800748419496221338403298621761587061884430882369048417060521002902825453031504275155808011864010433039759731585177346746231322855284255495155615122596608874314032881287162046315379896049080077270691463875758849964657407612460124729605048107016162722302269289306677780292670000738449230625888437883878417534284824262227701262736902974148337009532023536136831539002800631807757080461291759036882788649535226838582364492023652158243885659947311911156636044994883089939214995158256824080918793922336486440690467108517609773510605188149807626284745595850735633951634486539066664146535413648025952863716960156925151800724235836732736331020005420285507009359010917055221584156520372811135158500169484384277914553675447919271835113504244784242222560269669921433924266328795904504148290898264544503097514685579630550416781240128774096205128189445954677335268225763598612)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [550786627831498386305336411756399471985832076629532725,18699833461619788959380785343803500628311446645016915996929901829269215425646293082211,5174322843515676861567346148466867138154094694,2535603466890064579184571408490,69792323601969191764565031463571370686732030632056,43592706494579209572907904844010611565893409522184257643143448,214417053162066042252237212262962265399825359840376273044008343051804459852064,166172729059495779901203433767468196131,357111451480915411474145422268980082880506865943079932881807794565,691494980519578966802224576124482423775636,5174322840856977451371709639765039052998992279,15542714850202166040358988812790684721011792845418293729013522141318143554538105397715,696962762476675873783705716455694924308951,85080409585220295445897991634620670427,691534197045701838723091813104162238030307,421296575662425000376434504089866300853148064893170288659792847341,127328105977826432429962377693033914351755441042560717693569214266855145810433560606335487]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 102704150749075633206802639094448694478708926627764875052998191328067729286173743158207030398294841951112901361249227265683717177170898347495615084379812001040520389209290715549522980689680717007436728574510562996681284186515875902131596641933122713278654209920855697992188634978640814780307412511582708834129593687200498365139430030787060470309299310546140946852265347039897726312231351565957854717182625849585246426995864916417483233520920673543548781010285432119849074741052920906827340786802578628585262304126263027108979710612566386115680506530075254546583305717737751160569052806876728333314325945752694973670624576021066419981332124880972751151897573847236416961863371481164876393872309043836818529135490710665412363563562777742117267925116640193638841302515375753643591970197059081379501391933116698081581435795563342035260566028780261413144071083262985422298857584595277413791547367064011574488348724011200062302379999101510643682257726836471456895990665993444821139282376331960456454455054272542243682090673515433469205960304923051028173564983487991901980701919762187150587897612056567431470913225489289941210098991720196249204676842470149030553705317370417830439531587506915948969412027425636930682210103150552125266995967070498970586430722505775839540370369539344969025252943143697386182999925050498964383317458460742765944562308540552916590810208142742104155757779708805021593276193449513063981843605801110103551301532151898662536613633486095183281298365902408932568301842917673151739171924382108908357447681121966398443434083354894400717375610362108357851708671127952418399162949924353039644229532677799177275231201984733385846407149359089206863939256463614665112561227353703622220978905672438977990619967486690831363683033398510762312866974660068881204767043858644848565137273023539610455501528179504969742181628506299551381227478898167424101525339347359276248020356652214234373433081580308188071114476663341659366884404408631037681775041453373057404078614141861998088721844011578547594215154639457592864677644891590028245964718735219379508201536908247454646371392182764042209693128609296262777765567961855131325791674078495071217240470801591825624946237792187353911047423162833375179306452281836897783095965783479031309304518941776999086188307371169475796297252292274615192843660441523270329736052149844736489015055078770829535634004947000920523921078653178360300211153361466392310006028423854156676910978810090986024862542606747591877248704404344128162951468236258192828996941198630239316552143190831915406436634295620226867478645279345227069854909455448348682241356514648516889662153338241402786689699679218661781382586320068698555507007732213757449036027037729653213999691223987038665123348624048642575108885252757905783522160543853693680739075003158849389257460505826741057778397807983803828737)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2480522449652459925689888382247297568787687593563670780942845592396377,278649010573108563590879066310861934863068205710832737569056491375504272843478,188763438184444053616819042146467865304,2965896931738005451323457902038330923635160357902543510955790793106182,109921610363365135284419889452999378472267641071480186238749223108424406718923124932535057,43592706404775047831948482687041516190120179974961182288306973,11419310086427982080442082600107507637040243486,24795396738501280457506,20284756968898734161355306426000163,170156112542091316681658199807118730035,295012730663685696769385273,278081128415299336834933563,34536232504480978461501,32468539656637070861120,15254035992299359008612283017782081,79291861122811265769643884452327923678735713362754,261155132878006552507343690,377181789171984174125138366535847041467165827622167523,377181789171984174125138366529802116968972729123529700,1862084279737208899713297310693,17525953121989682695357399925810151,20771534832029731627527569276625897,5296681772118969914207074006572083077576295215375247926269,3089882205864097540471440443377626566155789474631986111487]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 67163572827347038956732728809832564186593088356063833959727198131277998060506597948687653903106712018111038679508723140220250068900789476252152871939759965177000308671656823507496359309189499980461812911758283403740919501596295382368949867989763214516687551224873340199496561755410629261249287389209132408367738366321531285450368663751577271410756985384264199899789108173061649212496775682539581154571806148506023456928122991918581649685835261077536020419735409206662285108772305178125705901811044355001756875440359707134657526470079764042319687597644043369887922239872994530714725830505521071528353380941330734757999948498078887997726989442173428889909748106558241096215033597889785806599937912312510700116208707631405470354927507751481823734420078642111781873900010393156416787079569396684342629948678527630399903449993367258076596612036714176513117999661853313110037761849886953020869802978026824145704820384083845892865104509512539502239987476624389399504705823456773089232985686021671364737194471777962071074334196446176807851505082237107499138918782420203631095259158784182114116143543743743887061905423399230128831657166154965470279175962812115661111031633095983578206961619514725402861828802454520308963319375864521355023424989203552489873550410271902194892118722693586796388918365668630380005528148047346195838458315628650388151724371206878335658398414594031623922214988466019417301637666564605362442327284223606730316781829374738132705597006803385161472809604018535411295764924816621662253020444389294132514685648316586137507649131128075359559293899369047325910144762022910451168221407422423679757756941613083006950561675337406934754586959152009130193071672588458280417710453433336464014234785428398286813437770612343734534748754359997550919655155561674747495235198798806938017540628512596818316170592378038804230965575041135260567851508614709518011391960216406779956121037336703849135919895239477819305553409606240859783939555946664850561963348495252339498426464701823449458862635589726168942366359380615108905895134763368197366281440547007741854742006232680966211163250254438455479824279606372444074958626482454416942407683787956119091821189546475189211324094832404704136603233124313143296893373023065947161932461294327705511655542252155993667378427942365693163486580373022499445102843068023837652921544103293291559179132803086705510056273042029355293281397890181871355907533833860222349233758541031683104319028873805998010177351643267192192586932541725770593322419260864051388399223628833186267770085362505641164423854646640778934762448674522591634495802263603402847335086531257957892168510714677839453432878591738535913899888531748140173881337664913061929086517641546144503588210853852970157800254565884487948080130584319785058380703517250269412182566309958746994918828781480975383608676588499409974977568907545775483626850710814653)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2139382853850444941243904975963,20771534851374907582130056791614573,17526081815759922472238680201913606,30108635492477640697102,309521022099644417903322389,25475964284228668315065503156462870,5397297609782457093982277469569862401372906787,31878207729510750807332,24297059023944415067478481805739388350144880071635799687529094077032359213,1393962748367845812662584252497439267775874,766339125258518418349693129643087976816876020432397701,146230008974524626888741065815195411859,143572607906006375960495949702813738424,17526022453877025374696974108616123,4237598969762286605452850565461239611856709065,10884032354509186571883305230816346892091712972,658535103999146962182800182760850506510374487487342040,658535104222323195551732863441741835379358550796199390,2965951230374995896274298501675561822871672439103329646408892332303858,47410067025212174140402083223161424141732832178595179564033526,709457110716187764793738206475204763969055049453823487]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2016488584197594276853143367550003768656638142887553232668237283239771623458032484796749661980253688936577289452902977741424869059639377828951996607245199733040798102240077189238896990675773043862485942384666329283506333719955276092685504317659543503639718916536465644289042697102771097272140859268542820430929238522359129803472424909864707177579306942468859110452703355137180136950734114064193634773051703560885250389488773894248045260223808659067539149178746062165325801945974630600674224693972491210927050607776894874735263785190522299216049799737611193083762942846940995805387427139651437038975548475656284113845675577713349776417860444974576418422455840983467646390361103597068379331017827314603439738484525171947169238828058275441756649434125332532560762661107200950154269965203668912286872271468763067511431282827412983448230566437162077103113426496620206603293489058635889332024264472228547293522802536102860598032891451206374452069822189587780518142281808498079391803837004714897085376256541804963651442287953608970808131494023313765252266695371137064482091510815305381048814775342202168336570161707539660935291266125881527832124835336592428368340259035225682233747961464763240149290199297741473720685310023732624909101103047519202382540744437502929300024425864999003806102581943978923164541066715876107009963646191567433998591859973483063373965990880208995310238916326717326268675081165221262560206418276193425883920894869516894246628480570647407135131084704037610698934509105491303024968594973570367327281558509475167474864650095662653348707994208258391621294111044882106531427234552324209211295405679041422146458257659608875546095675232945153567199609771160623188125042612959462127173368472723706557611828654751728414112584656843760963806249286511526456894558196724429489771430459431400207039348702165298992054275029254159727886146912924679399039348205032173677741500939570212484513047620332652515961317194692995355885967086033741527293098463752825055956377331371716302663335869916738606953063429842457690592053415213808159814049057387404201601337879509818718716067894885496955531126163246166708963713366969990819663619626040613438622791516979970027977201611818189337139455355100758077862260555663553201019184716342031690232202651118183441815507198096060696414479014014468187417484761163089054911042329022641295839597154357589027663998657205907153150439395125797558347029197868581687911761118249158939993872690037648641999593275922485478233258328526913599764093172964878054097766736284257536612711413140959767020484961856663820814662802047522785076312182605463939245023236172056732203112119125984926608196768642516789107981074238395288210106844919356601941112534846140512125982826465023906182281339075213108111359780680680652319479677026728911234762290613475722867835146564333633121483203875472464507632805511036187355184324007695927245208327917858659843681407308657607287488859438804)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [80386827543277735739444022685368815728231102736116,649549425174770143648081944706311006447104438684542966,261146278368749594198075391]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 692040200759386188441296107412591588535248406590159052923984462241710705309364665205859078673275008154681495031848074079508010648464352467344514164975517410480316700942572470619465877249919155517922623824815758520576132700351132230288790615572855982149065881824119693871272863486490706891638683591501171997223776637590808437611884382743235940331450095562680347794625020116692148663228152367498564782942415360226116392701221812150185013896995846872982736346869125369734165671004171742704128077188152848746258292853902289143403653746721607303263511330000622653742469432262825773205334807765672945040139451926786945878263440730333529916960450264787727751617506735087230885145321998547184781802790861068371973866545191032884507663735755929759759558381325112579117309102682296938266402551316590824892984364317370859204012884479911841924856686159594987520390414301850332548582642987166005333618454024920061759842324378684912829095255039201644272703855434240941712653220503635533754987314600334453592238117383555996872078678726649691641908766902920161043960905570748825467344069324580238881623107838660970881231282151279553025595117765819582443735212073896982690647146904353862895079735581653153223214576066613730805796075389690601673972503888818643398654499104825118443637375490261213777622235932810623188542305922662167379543523807912092557778347077277892065859204416217339730702135700825863889961106690115411224855874916732326473367998757514606823626694828756684189880673437965689280537306099400255813728777511851391093755908643185607327937192312021817605835661911875330989454435953533477646906459939226995536800212012780523140704873064123386402273889169630339690711879116233084523302795658775450797391243062973931902467861188944809263000300317114084337215694408798744794622674680158432075156483501819165078140362236108702911935887972915650602398703640437418529267854839242744855928012192919415704256266409470717874757696057291334265537702120229077234508813014285085366564282364831023692382273711194884409309777613881403168898702350904731092624077849125804860555345535059897589284528057176679367812216746438691273112298591678651442337669859398825708698553945481182434777329732990315082741515450560576082293489463410279172838876043562603963338170284927337543777002646114975844210598052002655513190246177763869817221924474580218544291515494616543988791699049437873212214547103522463842394844770341644018919980669348325645818526866050761289703083805833082604981089207910994923421844307244087165316662850426861293563110870377051725639294099053662798232550270774034555236668618013841887112407866661029027127506027515987450539363153449297881594537524146325341660760181061342647821745652145630989757088165809863824802045510855722978252544297555260787178119924590085511129)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [517271738046293730633647588958916925647106,302267762383839047575398659,85080896432359708217188662077546981641,18596480000437815929098,517270408412629936932410753551527210838288,3525793483219698919150641637655,236630168396481928782963299904695986459,4237479188374882773427552284312121505684318492,4237479188375045052521093828198625672010328349,517270408412629939350557792900738185357599,4237479185716264463159769439442847217450412320,5040485685276333459926422887411430438536931617,7895383986943517520438064398696168884705356066,7895416654050741930530556882658482334453655843,8430198956782621841231135154397831389983729956,4237490078075238241356885972997438978610358565,4237490078075238241350838982662072406292752678,8430198956782621841231135892555831311587273002,7895073649424885624559385801054191112096508203,8430356868404069400141228007522378687736637743,7894981072017886885834277915854257518090053936,8430198956782621851137074501199960538158917937,47139003507493654428145842876252078119755089897779,2972677039846910260,28927161102461859162421,730416140410965655722784656839176986185150200918763830,27156814112127991048503,14759124775379198208315,2178940106148169271462215838012,36012007788691680160061,739379166851960982773038925371999378709202361666169150,532837926312498974943758260827358252859976014754933055,37783183533699854133568,17710892081741086615873,9317956058026252165444506129805128107041000138689797613890,411052636684676875802011971,411052636774753270959335748,6277760309225424392193978428133671890045908615657861343560,297431761831604795537123657,309521317301383885305702730,4512193713694003720344861648994770531297926523093984143691,9317947074175509086422679686769329114303097126780408097100,9317953064871568032114601082576791626902797985124794427725,222465965307826231103482190,3525804364289945213765622589775,2139411868069124898237791005008,957856485331054313077618185418684508678543522245306705,3763488853161210035821708503378,2535598632217677814875058530643,3723878398533908750318340204885,3525783811222792113375952398678,3248549315490802066600730978647,3367459261470054914375728949592,20771623961282312071371008231270745,3367459261469784698387616655706,2070083603224962338983527737691,152006028284446754323858888747240253374661090535772,30911660032861337989466492813601117,579253160820134995475769210825080701938645197338257774488578091358,17525953113526168670173080490633567,10385792185695836846416494389258592,249923746626636680276862799100389779809,85080733846231645060448787113307695458,8519570758174300638623321105017343086571612515,68697178655777028787448356584016933888964033145188,10883967038906039251530185089471015302858565989,128621779008942860494481291656733814726587444914534,5575703572035316116623521441602000393112578409,550799050060056240798164987710085554593754327399197039,6277580686284785190391945763960262684442778524618454133137,111947934098,61755045715081151404849309389257156246131246819732,523862114631252100230467778390231312328913227209697687,706448610309229799978842777305101087186793621753096601,37780733498543997512091,21842746636452204702109,3109858921414614335080339794334,1822363807399419796633300789664,286547592640418585009416610,2476158156303965974915583076772,625321463201215416383399857456244676438108555644801186123321895334,10385792185696870026214208710011304,209004190031384702482023965126347840045575380531172625133726788010,2535598632218290407786259179947,3109921794411725509774216620460,295005056259649692946295214,28558900509164714133658722028546479,5983239774426486709321422788650184272993631493915297376689,295005647204031172940556724,5664890217281822131377335323658647695065246135,294999743326995349807458745,5983305622381998259034268788034244556557669547216568773051,6277478916811235732795322499669264742878714321089098607039,11419310086427982060630206120616934747031792064,6277748321619783735952941427139038629434765870807138888136,90255621222388823050582221129343480406132262103498,35274372417458049739212,517285030326251579792376374814746456811981,15543204025655762972704346540738749311676735016739429422021098172802600024588855470549,288967807390610255246846422,3763491271455138766296455211479,10571250204810975675878742802990241647868668381,166465264767320938031642795178000828629734328588622390125244787650471124986363,2534527920874753881633861683504524837297931139068754125358150361213439]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 818787903239547541535685565099630430271978709341305029473386964141838006292608747825834271287118209657061321204098521299191528019724750872194033283394976465348579471296983335748253473234615411930622992850478639071076843620274932247764283642132693810031293060259897117442589193356284280761757216843962044241148053915703768339856878514162868513623948815605357267644810916194912150331818177001544377053777180508436150037821331282545124843611467248662903023049684354627837817657105454481324011535859314920872415911286275821885907059061200780861948424186799622613957388243450805721073459016515311485178435399869286569198823946801451775750500233870853241962715117590630563466411183584683632536413410408527527488586922101286261319853591379019655629931598542755069290524765472621531954627831043942309593087058151674778972129006443731899068323734969406081825260665376704998841379102380306281039191489213081189670747478236845608193449749508640844392275231179735127299059048809174627619530078782671575330699344824437607604735680773815408756058650874786603542108188456888468466601801192986124990698999501673347439862891827311374370100981949634387063233328923273573809790246996404497048666435430729633174820371211151939488150255000829005658370724063983759568758689566544250851017236836971091057745566491658708780956120355957789421144619448900499131109324520912248790352682188961496009181250458733626631809846064352511630842947860192303536287724998256104871151219250463915300945891202406512427507554878193852151091615890781132720515454628746687789743689462883573592000665838349905373717284454452720638575238783232224502322658337087783093848894946217840885140792616886014407038128746840935570727417178819973610500248355038807511786056381103389034342972107937932472639604928527009203492122927834561789070686021298705388263601044543834803298862904453913566234004215383474698291095769789663431657801638697943264771448759719359700793566045534853922090869366711344792701752737045476701942807160264681296942688617974087156859905758052273667961235218644631803813298812134620068080321785188296768803444589034466048211159029216253099909456583771296316212455056089254927010541379546070167637765660033271784671950955271628374759453375621074206740396425059791399439085093658143667737986774608235624158150917061685485669930072673336061220733204652822009508670050913900794930798560833509069433781999491831931125167629614907910091065576645489502456703502504099692482972804105432010584627901756525857770601910179180506600154852778577517040103444398212303542653030101029878444455372238528025633073021582229314720434055808706103479973965792048858015896939432606066535853291526845907737044925735528219734324862977593824850442255219571968591345546063477466366792744586194502381616586880113745084865748197511555207606696651394894361708042756231033986620784720739744028095744772986700780250166794822904383492128183017758316180772829169196041347193888713096600398678794038255615876893451216790279045138784191891248454275496849524388920364456602294413232263503922700560861007837994442650926341107674551851486771423173620679333628239872776256105658820485531338418867089565937508276066680903865642976989726309939030668128078052861362545128241774194835690636)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [23123214749892438353622262155471376,295010369642523277441133074,309521022099574049157310996,49014773791891029153482053394594512907800345821657992121215528,3451080531879986733502284019091417880313740981507672082294636737129018,3163361167129978931094098608447976131703668450898192034405,164170043321144034932062507691821132395,45676163656668791432106501861366524453251717458930,11419310128965793558601357339487528098221321203,35080276786019745275129786824173472560746206522367]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1561793666586028814891239188354501720590684085437461204910884365196971503385264933856351111766213259475396781380707685713252376969538694437340726540943861785867289660415274989954819573656634204158738964479283361545832947163240026188860088700565860213081946355623885043268485556765360118140294706812363359720225700837947702893136246460399634831418548010441095225522370643999048833745857668131423742303713141347458886577117863970567148887738050393587736939267210217516191386566084302078178102704621859488876113142533651671919210183567323864296541601481252023291524769639576975480205626309257810935159358202510866981092260409023840503204116580466964285190937571164990861154521855116019488186050773791479175088832216806373210305499281542471056235443687424996782574989311973883353198624491911931986858455459240840547897447965216740075390169391068563038136007783284965781249642167453540134419016668741983967327673064768421976712821875250581906729801517748199474140241295840239002831831704276218849690284518612856509821163500327986080948107447153645226704380742359215851052634957759957885396822559468478642552081514079391520453693927272588689803246245780964904393354552779783498339796930556971141240715347957715208884398086451283994226322706366668768213373628052474644960838382225907229792310064397447281468474575134056043119268882495590895230943832421513398557112233616917956092414281720930159026170680762308170687486903237437149475114017793581418541256648509621080931977068812991742308599228003954442955258986367148255845012341022733879114168213399213006268068738510163566810205389052003516734332313403503054568713767575074172166359363083193632779881510988285715117109740218907016837165296914622414051963080229468559700691425586868858763872491893648689395721782185679057592244588202439971671218990255356161592402550942663302975104431896395141312314740469676423185960036124000130466780038128217855456288567605808900466212680756707299024319006837996024688424751063806559180155260475621878050088292784414138350740558269635691800388616286807010139429763860745760273806047247698059227224205675262226219705666567316681936612670921148388045510294506640217013267253288791446988498959497804118214721672883346129944255412649903851142776190395538789612152719071516489785268934144575478702842548460388942229918822278153721879301743207133178416479530643145686768851019178407202311781549375074859168142536403505468411148020861959500776644165199634644036109799246091097299764266158521448333692895675775571309368622072030662301723751012148872564566846553213400989095614928895406023911720794286395821335788325504611090349226546363003521499151389747709554248201064427396273401305649737193439471264488571901287037142240833054213074940623756956481759895891474610946129255530980765988453483746007669475713145662796607835453)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [91546840079,517270408412629936930344682186474722094155,227305209928726561501769008,4282260349855925936905491555685238348894629352,3451175978376219204429575190182885052464257400811777118101316686769653,127329623487813378707545813885627719562584141088369822225561972144122697699891544722697727]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 72835955200247542531048769735257872363902944176089878427174253610335885486573582849022707840498287126269481251775350680285857249080522750474457490677048581349318967358188801612722882354651173514749251764406168625455088416300647839228416628058931277241251702038705127053224839110208582051368652023887700656621587949409892353889977725648952742050331534351544933069493554305500413553608525153372819772338515338181000797405792271270852277917048143461806288394724300032752872100092326000165881406293462912498145790894461939157634272644606419102802657146315205103144586447249949433082916703713658609877240463369744035670410027799446266775683757595590298754368788153571212615039005168492649347721238407627875558548418221013095542498904774855587938078483495922743161237642238839075131799370905278499683200741089245120281127388470193641835948366037038110086671530200529549022912116563060946915918579102317191053284255788476829616151763085994037475922583035698233312238699822261765193023568955155129247573720796457811503680954579375567731655077791983969480805777870118856865905670175446265844187365639077789433812551934810089292732204343137082825739845769227902721049191100370090776124414153392932480592690349514336412162361042870663668764004053380043204896416780747362307465093007409433962311301437018441149721505877846100998139872568059238552917534583637780677765593212793974960930981953613691262916414315192525445097593067304541694723094019370707348232348539166830349879454318401279041257486529813823669453023696619381105170176261565473686060544380203279510172919529420314012775800016124832507607236788939461174174093361042157897784242263302904349710229783127647781292032358585093277802982206861195187902368837208576997766967155333558290559428269916967588821933029245015134584532629534546676219219941614293472469833620979327440999734428859083585922474147204219869346442950450584973492264590507635212673456985181627832072115832520125606528141351888730362175333530417718826190745113327356545605853863502566445991441966618444249791608778619410025683261880335633584732169193218337742788158382797755351906354389880191551656502299860993343721119280792373290806983152031182382022628523462729619424763501315057514099877028561182359140030894201317067044060663424434940842108154159048068655635228384850825695190459290510230379349528157373668535287355132750421601140544236609014729346537518614377099519315959876994761556443199740333306691943295022091533224913710973747927487145333913443845556850015500160438447714291422385717299643058522991021681296249576759813815951182321038112819226582992577739560015376107001819512336076320201602261850488665244030317590777999146592858803711717655264459270742717620736598815840818803335957278199180332699046588893761707063168394264293386474)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [295005056475738919154773717,517271738046293730633647336752939746389972,2436534405707068896059181264854,295012731402225464567689176,2139382852078620761445294960601,658849805719338797630441182453989667696602,22728766788543378649052,85080734133484514815473901388221542367,67233312796409909120142935902157577004003807653860,230931693194456982004690917,401528424325852805898195663184210576751083377208414887143767470064,1137444711604467591915441845371108052414324470286839795,4282260365142047888432024094079019542118592503,766282850709850228317604813707164863461098463516880891,766336926315081964777723873147899777210710452011724799]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2482584073074421611080078105680977132914756848735280444694055917422679830394131139934768952639450731785342112104224072648554207250620771732413054722154569256414463973001201110529293670575140614134672582748884039189916439228252326488598909007295212565917157171631817913722101828407034245733431707346639539964789878485143022199166012017985883306223313407364248688548755635240431113660886824163528332671513372880262220247491290894476563745129917118004162005472027112334313302374597999634850035189244433308482095443134415975840642780057569203584693426018826335551373943217077290099688089334153161186249585054381110116021700604138363233151026697317108207711062010945854235270578199127920296158813557691321281975896356630653923790642558187116492371261393652074319759493508357536500170927512056052251897461571827621694521870056908136463555091712019765325864208429895694593359659278508117959542885697125660254291139905487854570300020564374895103639495342543258206183604544115014996484208343239632375698875490694699625382517895404386412325899455855400149431549734597316808939381629639668058873163858819154663925959685753816979695847816230345542720671485573331709038946265494434876030510503583111771412947861462009857459728531243673443689716780062644010640023386400693401646515331727793844620056734453885583116824075506088283719006713757851170836902893267725061168532569186712803782423439391250936351950410218677136505550530233431732245369272508651548254589569104346044853397454733322220508675113293485758293129100491962893070424679992756767184051852613298816213200947838832901472163149201383213865710990650382147104580749773775204499697428935364894817972720394141441384891497375040429935889695612393351863207041004017887664362600693315680121225811267105137797571294026416858196643430562234879685745213316234998983818123359200657881849816253218759497798142898902327101366835751097540071782257100253600169996519205515684189223954177916083076165967848957236882587149960210866287889724235266752649319581031471161974345267720142367627771710136701882339868360942699383878096738625166312392079475002656878733425593922457909185174596111299469521758748179438347340678642755470106611909809942351576873196181093705255509042561536244040571699723559671239155416833760202224821728623300275754885292414262759065173713546663199268604263995614889651396017814048658020730975551648873933232331943492567213716712403702364795668884529732316279705763800196826998221350060595509448004067482625040071078945124665718659006698985873663320633937659827135883993177283845172505685199910447601603796898379971986126719514082194902697457709694305526735340704857981908575719196902155753579534838842425692782756866056191226027860616490168175538720600206786335618106829478836390238311464524519585690271566621843315816185633655814166139820081373570859089498023361400789945909471684238941800826317)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [522736858950963412245091339481282383114361,517270408737168307303167751250090460901502,2139312730249300666421401022592,1393960089749099711392450242079882007212163,294996496465969952686633098,3138925047558149402752301145037040334469118472757209919638,128620351630573748646313157450943194881916740071575,2159119771468162565584593777018,517270408412629936930344664169877189358019,25714074058439298853731167964058713543785306736536650797740523,521543382632047735491157890299795271438937754410539402834368131957231118158898219022448521727]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1673117311492184621405385407118279713002267463634343488294378393620373823367542386620782645246989632149405490724111953197532521505337090715963756266901170536528140919309983416211681493220236274952922175540275158013612135084479009499561012773138302992163450564768742234541268932993121643447135956889886522190154758482001383710720644913114081589860613581587451506674099388367320798347360959462172463092057848436919621471809411575041300972021824646706637489533624448077899142454071837044630349561141577013382768193680561903664352318377818312064123040608368229635285038486853692061894069327823037216898239815475888895387310842080067366109949752075720540909017986712156472699151915930996249013340767536548473682037648608910419274369620034523090863825979467407932138498910506630240628801019130668272019666121262206645335567802882506349961686443586538895445140529815621913541377639696908337481449477492008472271558033621741999989874082658889617523438456231746650605395571778373555005080178057796337734773046969296401261055104629125413910057933728818490381648720847350753193640881531196010867221311588970668895273026350327991111937922462138690624922652707235161637823931168368966675121510583667073206875442349623099470198329281017588274210836910727457582144063649831868781450305818242943022149273241697798732195995695409616601389744606630295236784682169344102790022296892025473493873445011565315146134594008610375002695616292970412454584500994782071143842628373036702217133789951980838635362971975111546690861991892299673276079966378131517388708693925737776034384758424364383167999670339319787664731037324869316492842137761441559950425079576168559785095336190680440980719914026421190684252925045157459719473161624800406249800996787680392728283729762009280593088412833476586839251592481474472882568533269050009095180187287593260668423707237990307246268210089638724264481438306898805322318705031137923910676289824549612544426977224184973918897757164208366214667882811454482323297519488096279805087744630337498096979627351456741781150152664050741315488092501656043209557201492170558338780456136093879662215546070293193178351869881549673577278566460032928804956663754190966386070352124663402515088355459087272909790242563130489040562090541439449726079629531459073758490061825421419372549405152547655051813428429101490781777485573662080976208546767262687866953666355585080831016298875652132042664751825552001074265298712566413989523542353404179154925565153309061197596619206906623990771683802917663249496825292704816950565112851482801624023581234788066098440931647321474950727310409449987038741284021010170717524274644159838097219319747576056606946740252335686307630559856125180619517925788309819152144467064488470415951322418995187145141705398736288690020353856388572622600931505834439020189540460633049376457918347939078217108888723566733126843737194415252711711555656376929599313)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [11419005194758802229514791625325689990430913112,696961430814483905538339138484148684124918,680627877202278859292097157327423809975202,5352701584506300517380817476775085844795159511,78926441111988807592844572630648507322452655928286,23964602439975353391080013283323545677457999938581813716182426446633038847]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 520682881558062278148445237375013570532873722613311214339281716820921136683445000434977928677596569274845908678718306517492926477488842621392144072875499344485008363176319638794442399421361430040678543074317937881889862488921121026219740361575527047239254123263736795459023115389668078147367760568541717769978545049735209990345558169133483047708862986521368504671372250791116999455504462155893262917003648317193897344766211402115570398116458482413171862305954960383058168456394207088579247149150161254651648794897936419110149740007689424898007321516034453104742929477924101755526336882345095454685019518377668421004809540781224566976569391730385973504699569022675688437802533442218530115490700001803725283347500351314672709639450594639702853837933087709097657790183177011634713671843684988046263766622272772516919316674662278491394934109000982899514193674997807405003373613088902660411952264613664546387277296981641525756969157048393377976125172036304563256208807033715980527507765420616916207210599719364644250391432951694473201229402322812642890007476180142068676444170789757111490308987804081867165923310798863102412220622133050777672001502207712495095916766543043726770421560961010216740607557811544461993158389550028028935724042213880548922056782746084754167819269121780863800640126228387443799900045419326634872851911160533649833447897277032613273548619613110229306076358627408763719977909835865508026349311121465395873747725237459883369964694432334854806634865000938659158866668091832625061369222089589177810083259614991693354875494002113770352039657114809701274746243617357483507341343227201102405391954342986019204329103363397711575442467567415724021254066310135050822448476077417520432105327323184284621500473763332149365294998995451671702159380863008674692806018785664070267116497542085649207980463971216878689123521947288648281581281965536348407320270891605828625255020819251661242814503099349689624725716744701406901864321938562767783723907723407796624761051950184160815778189129536726024467138248344925727064346542826766564947977612678074899319830673588609464715748327806855276468672658260058400958763566058547978111003774917917013532604014071595848161247008330827016210607243253264409781100142922925699017600825242800955121999871618230813830488863282098666561698423284406628126690756076411190589738011854456954773754349272233120019951545551538741380797003419024202441179283648238836789747204578945645905508556571071081059323357136184340149312642746744532367683296256244885832582257114447086220896209301849667491859246380119254716239550419679269132480608447213162022117756194725478653383603744986707124166541323564052804068389836862568443431625165102731215290798438422588771930782841001938985835410867319725960996324854893831441157888245523584956507660252509101596355500575673975566981138020)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [7707929736564009441887506187613432]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 249 s50 29696 (Replay.Compact.unpack 249 29696 557319163774324993246509063704518086860855309307520857782471736280191516954997474507280408429854410228698942887338529063411323189967119104522273873544915125559987385163320780048180490686725580025705534851680864352603756238322346048461849669710045657706323455217107338799999939382758026379281516043712396131203628163461643436843284171077162235090988591177575096279787664390595513180847019584316351598342888427223148266796011916427492590113415943968883621940208181395985104582100257522230443610444322905418052631413021690695361171663649511344530706937231474474080292447614447551497964798402192232739116232175721014530562883127252514800712076826065190176454980355764048463462077558011968535076999775153508842382993525761371808631734439624746758859476551394706211314695204334802988183933302217769477883046879537057099231150341645063986498592370925313119561590389171299283752563448618436307426809300349805188683588806585625979697754387857908710906824472333284076732172357897165267122923675893877412199029068227004812799350195953172949537162380131725979441478568598132882060991012448574406566356916004470192552345550789022648167449478835868770659408688206094769706470873773834612833319218146228859479293036970298476929000749220271406327051670726573936337598904344914098929966991788681618312610339496257396705799887660013047214649340672127815525009579676904347409958049066907084262912891633652386615593577027842264892752919013364990060)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 39614081261924139539934216224 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29944
  rw [show get s51 29944 = 39614081261924139539934216224 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have bit1 : assign z 23 = true := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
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
  have bit5 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 11 = false := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (39614081261924139539934216224 : Nat).testBit i → i=5 ∨ i=22 ∨ i=31 ∨ i=47 ∨ i=55 ∨ i=57 ∨ i=62 ∨ i=95 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (39614081261924139539934216224 : Nat) < 2^k := lt_of_lt_of_le (show (39614081261924139539934216224 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (39614081261924139539934216224 : Nat).testBit i.val → i.val=5 ∨ i.val=22 ∨ i.val=31 ∨ i.val=47 ∨ i.val=55 ∨ i.val=57 ∨ i.val=62 ∨ i.val=95 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
