import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,151735020720131,46182978195460,81367350284293,151736094461958,81369497767943,151738241945608,151742536912905,310099059052554,327691245096971,362875617185804,433244361363469,327692318838798,362876690927631,433245435105296,362878838411281,433247582588946,433251877556243,332092513292308,340888606314517,393665164447766,464033908625431,340889143185432,393665701318681,464034445496346,464035519238171,2911758290802637288882579902492,46981746717,49129230366,62014132255,49129426976,62014328865,62014591010,278079800105610851337310243,406864673280036,371679226531877,406866820894758,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,138553229807669,406868431835190,420063108370487,406868430917688,543208410681401,402469310664762,420062570451003,21208928316,24430153789,3268289863133344099724308058174,55572860991,58794086464,63089053761,58794152002,63089119299,63089512516,282920816622902522117689413,178141555494982,239715280654407,178141553659976,204529834561609,239714206650442,169343313154123,459650896138316,486040249208909,521224621297742,459650894303311,486039175204944,521223547293777,521227842523218,486039173369939,208928955142228,208928418009173,244112790098006,244117085327447,244112788263000,459651433074777,490438295785562,525622667874395,459651431239772,490437758652509,525622130741342,455251237245023,525626425970784,490437756817505,525622128906338,208931637792867,490441517404260,486042933760101,552014168559718,486042931925095,244119770468456,244119233466473,512434434576490,525629111111787,512434433658988,525628574109805,508035313406062,525628573192303,244120844341360,239722258862193,244120305373298,525630184984691,521231601340532,521231599505525,525629647851638,525629646016631,31947657336,33021399161,31409672314,31408623739,33021464700,31946543229,31945494654,33020285055,33019236480,22281818241,3664450022650534889795930886274,66311590019,67385331844,65774129285,65773604998,65772556423,67385397384,66311000201,66310475914,66309427339,67384742028,67384217741,67383169166,60941766799,60940718224,56645750929,302267762492004626020765842,274910391472275,266113223659668,266113222611093,274909316681878,274909315633303,257308539654296,556419732115609,547622564827290,547622564303003,547622563254428,556418657849501,556418657325214,556418656276639,538822176313504,538822175264929,538817880297634,279308438048931,266113761120420,266113760596133,266113759547558,279307900653735,279307900129448,279307899080873,261711419117738,261707123101867,560817778692268,547623101763757,547623101239470,547623100190895,560817241297072,560817240772785,560817239724210,543220759761075,543216463745204,279309511921845,274910928015542,274910927491255,274910926442680,279308974526649,279308974002362,279308972953787,560818852565180,556420268658877,556420268134590,556420267086015,560818315169984,560818314645697,560818313597122,552017925607619,552013630640324,295011697808224143180173517,398064284766419,398065358508249,19797929666750622442888318721102045,305892473645230301950415072,468440545136870,30506893365331175986269552153202922,2416735833167861125340178551020,454574999821002989960433902,468433028944116,3723878398533656513547049144565,36011917996005155180793,345287726633215,30830778016307463190435649757548805,111413072134,102286266631,36750057930947762262283,112484978956,468434102685970,111950074131,102285480212,3496097431895766654288593293589,109798592790,295011403236843491831714071,32470161148251430588745,42789360164889935380605791635366927029235067843230025116094859,17282603826867026243863715467628951,295005647095979992025797016,696981373615926283982748220930853237166490,1159815909783257295628589585833954167525798,297431763849446150641553831,3723878398533872666546276143528,3723878398533872686337485443497,249909873983393047769216939650610631083,101210689964,33207976841616005435823,16771336546733791791863159814881750127122059702,1941279804796551001788592296378,2139393737724758612013144609211,2828570663971066300,2109686799574493263019774448061,112486027710,101211738559,3733781915305948501027127824832,301056917436314620666515905,11151728447728343269381988608708802159084147149,28558900489821163078034899139006926,3486193907448872443835126157776,3477198968457204177,20284875877634163164006128634532311,110875087320,94768959961,85080165988320244103218655056420966877,3723986006510153318635075801567,27747505070471363116819264557584865,3763492480381300689674971222498,124968203479492135799097755817779908957804199449062,3763562598521722343127789736424,138852468925220766119874323716672135773411310178798,143573906099076552951251240096456380917,748379827763641386437403256827483097054560628766020095]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 489334250232819162597548106476221712205477677794970582751813121890125299355682106577942194394071013604329912261911222137557061841244098806234333723201077055946098849086746917210805836498780840248679455923023797226469227406802010895144306146413292812224619905662798428256601402378935757486417438978241900447914710375907928995500005315921386462289899064452789195300941508109211393842194532048587721136334350416092215760498503229387981996882583949457082704716749476000456019594882344240785742824085685150436872158512691068076210017332872834947321149305237978602011032792222260342231783966861287256105057156587876063523153025215528956788202404544099942300139188832662110038994168320060286390860855611891307265613420633629226197055442682690783575823340634269254007179861024676327973896991145917098935424860144478802589002037444786280410524673995249093688496039184919845073185959799891251504143515435944272100538850475643598017195076871615581100733060629133016965763328687276715206323831329474530947456430540529255169050798145664214007437539843845334393526940661292461922999181251251469932189934505713681427221087390317605749900113775793359668037496901096473042448744230573093030092222766254968727096570896842868210566066645268999730520048708874277300375990105447563178545761000726487056794572577733354474062291051199671845579113310086244111540324677004958475061620706931492190052433518733608228194068643084825433542343116405707680791893790907773678383628602415043804402564136911947256094815364677777415956836876366409186980953222981247457411046589148613405928597624916982350902197161968331614141187440298079298476324749842915304029440991560600111805446679929460769921356397187131793381259934125609742539055334744531657208065581047289006030425147087706978402098191378079160455270701108770317187747818592670787725333225177351677532174451509105676324873862142348614375878391804088469208118302285868760291251459844897923050544833539677408543022396360627702638182919570443430647651569417132571180578152027272849347552609697497318828433133837812653899227571426400501703695537626554703229652529862712543866870659326174402089324785978821699737545037518518247537641757886210565455667600081431511115547771448373755068068856504750910970271117759024373117905674273477966113231395857060885527361906363782741688417523617211871418144477631258141625162484255290585518135019382424298068476136476881474281612906536487657576893504136598331809149543802598966183026582307335264410877592914315174041953230988022397444232998323630562275006191583304102694145666261568001336364634302348324385780024795224061762827099627402151601433403931442897448901574479488334580324880515095444526886610378307524491065546632590886856463024542340622582796012838573965970974411520937089560813978041713272563351474128679689296156516138515349814146175413213133756860406595037174096476506666722723930960162922684873147469581615659934172382818668870883016460829067209893028555418737213326632431238191050876578448165861504177510992386982017009279813087301366387482282579330476174027964796006549620918292154377198478972238696159170487858093376042905403566696284627790970832374173091064538261059242783799384798259058635738065213151062561199839466626935573603930661508137115260638214971395477432373267092426422961286583706540213136572019555337594679019510453722375282266139562516858636238786264152244135883982882777248622784930734141812220424026504060556349348348422862837411356732498307770570730224703123335284224398716289075177821188921289646150169136747418646383447271001629915892827939895515677283748359843645948355157192090231164810798451628268129269965443227406913360232893260237838862189149465710144406895787946576230779186332392208665070564904812048440216306870523712321880464445744683214339609566923899011074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9501211932943145582610661280919228721252405893,32470107067667943395975,30506011840789485334709264214954633,30506972598331164416485742591906446,3909597323735077519,3723985993964926163634930586257,3050483746679072898637832458898,17850630138011716246667321731846808,3909592900726428314,111412286107,696981372966780231897218115868670189933214,1911606726309908463647973577384,350531844590639866944426862994895954687423244156596849884663288730,10151888077869715615912917946817079806382363351550868722621,36749247256602929566657,9220546842367237774152009616063133975439838359336316048332,162183665868291610893845926274540934094,1578655088544943694223075562243109592222127605167754176729820306304251499548939263]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 351084092978413466326840054619451637412451545637479470120500258514222812669849350949887772697518237904416764532736314599153991426284126967120559049394199576148864705933259073119831096197802445585945079386379651973440813900051962474096959692069760729321325959880944245722566819887012072539647927623071881549275793007011072617783053887678246395078271739367069186785981326765446173997167324009042798172041005542621455480118121815710781810662315472097844701588435994649797688774311488787650968782732271710094554443125708155177917912418904213600579967013197083343551150459370381880636349274881445021603469488412393657953006569571597042259535328711925712003916611473798690735235563480026199305666934562509462875563799656586432677606690908743570220798296915455934693791131221858278835726863696270308910281648568637933545700763299387575474436870052562911142549166220902863798270036729577557886906721435732967823538396577083299151403166278847765633075725540428210031022836460219837854240795452619108993296326286868081371584441214169793805534867479158553924445156787091721844830149475973890078124858988308418853023527691257630313942420924380222687229400612456145747574262644077399938149208506977758057551245505215573980486027213607466657969003392256137435126075285029402640957714440218733983738225502219734512907924405967434456461091561914198890096009042460959073586618639062181772905346507129526938300313977358113427439961146842969812773686042864202228450730078457155394407801720819106142812299264649587533984406382085189696223301164342455716771269013070996887280841753199391498072567420178701361705859804038119142704226349728618828904437017518304332156001258276435778939806225666641938894493512203764773257099203532086252824565544243951202468838611451546003362842927694833488335971895930955713927368405560907518907237782931630858651944076803098877287636837021684305150500701339122664475319536733050283267843885990176638168195172608828899842655547225346595284443682886228503948811878548846135452010179495813070487815920766732166992752045498285708022548146921228412376200797284075262615247182210111819316299319690418719159165890723801353156251642835100789981767206429604070707981955703188202987649796327152405821990335685390201138404694243742831929358015886196525354930269837488528162231474846186318910855663520927822520827281402654288960740873629003732084881610557989232721758268545433544508475429597859934740859477143737821537020528545773280548221005388965866526018697417325115426008744110834591049995109565476895094466230105327408581614126421543230980449772344206480747653091856929545098115048200239070859455213951908372880555987814869148013246286613742491507418846747124736187251649322354969820146236090857610445811204007201903444799033703751095660558691378298748730046767961310983492966058527793611822290225252866177326923122920)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [42789531810380843132864607299181635093679004848068423150113811,2228558062140731386156382590016,309521907741522755330184277,10385811967347694962967165753136336,2466237714718169757560147809504,2972668251002508514,257530126738967899341624611,637615174067818131941847188647344464996328201679934840,2468265072335000954,42789531804390512360201492553425169879421316395146853222880663,3855294611787322776,301055737060873274921719194,2828570663970149791,4558058480440055202,379621450422038109478524327,757359659332469253905541808839756660508968088326542815,2416686261009979831326678324707,19797493850193754778274345730053604,3410844673127304032559049722021538543864451082412423665246725716350461,2179001770663443881926211048959]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3558128444869891551265205768495688451341681718638063148695618124208881983942319232910254789709129261020770893664198126096275450900282669019746907137529268265605862658389574105143818407248535274752585610903087395835306995623067999061881024897326389360058788142984252515948361029586500987997272441453444145371345976148374108781252141859187757181969434517672600415264679797187356236683544744112330237114789089889013085793124963863367887349571901832909180682159008764025071593590417907700509810286351540473378923673463111132934833081518922479168788202111881515263437538032609385553734802516569433103973257596531412930762248487738390194444645369223923721587864933525686328396621491087348124596569885344282748605487967347323742853060396556633785820092047215245830372481197985683602430498878067295532806448758742877912640079284873412520627144263627353435831040199360770834311287431387671737974617803071073886475563191017384309134524232521509297024259462478901740003659633619927687933620871202222762275950849259928930372509176079011557888200404921313419073250817230572364493536195158299625609727646144196002347554252600856358902108812992330288318448740076667230653813147705765725812753068448764930752395973838683830082915072168507751784917272306244105869206041590548409577526261053141509965964483414831838693788666358221949098928361488987931796818575871636395651689284757623664527974385813148620131559937517083612110697096994744888005643077917405866441626276919800690631700060259708915966628585543671832080264932285842952995820441321403099925192219206469809018122140915709463903877241287695222048586174386779065963989571889554848318802803208792092884940638013355078496940080849527381698477902121961106671496261993812634107340378572510275172659000987168404357390224283800902464354148763178581917232146830593008077785535996084670698283735336411694651390165219299588006514014806303703820528928874358765855223756727768528527501268796472992102165088924982005012940976769949434850155899187446294624041303464510302415438700258818051017506332185103928531405958314175257423029595931291483721447949537907556237307235764446900495234715960149605663625987367817648399907031024264318611731887596873936942932101314427721939563066416035571394465885039253967393774558316466238938411101878181209684686713153045314133479219028679899885797224522747626937932717905946878934229916050131734351199851177804501472424116878781822993928938602951247601358294282558191817868727634505909998096397649647867703043193248848992489932159820306354810143409686986095135218195050690255225839877832857883328840309400059288445599309397817869883547084280511970629793288307541383937604705924254008697599414871866066334999278995472357392423877694527429064425260579674202371640452802374727186896721353892852269275642335750302029121967658885466134966909439765896934838113318477308)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295012731510465797989471744,25962752096817538851023880478266967,295005647204097169408267864,30992789678531565498054730271528539,567352831907423,39195907683,319167042423459685991585380,24795162540335207421541,29517817253581004346982,29517817271173190391399,29517817271175069603432,324003336069786156507731561,39846372423455736305259,3711348761659151981,3711348765417248367,336089347386791491111818864,336094070185633119124133489,31584104822205691008626,340930363327552033328273011,340930363831959589640279668,27451601799733551109749,32173968282603196323446,32174472690159777060471,32174472690159508330104,353021097515452191935174265,33649960036470056162938,43388579648772437710460,4143711926126646910,43978947499132458473088,4215778316257695362,120960507811459,129756600833668,129757137704581,402469848454790,411265941476999,398071264024200,402469310535305,411265403557514,27452034198080779261579,391704363136410020340700812,391706724319651455163307661,391706724463775439332185742,31289353326164871091855,33650536567599693698704,4143764709665117842,4143782303461774996,48701314078768254817942,4215848693592888984,191337842972313,200133935994522,472847183615643,481643276637852,468448598136477,481643813508766,472846644647583,481642737669792,32174977212080062011041,235323140445858,52243088967314674128548,508035851196069,516831944218278,516832481089191,4215875087778289321,20771713134087215073809799312283308,3109936301521524854325854934701,3109936306392582184694204405422,4486062474086586031,30992789678531565876379095108884144,38223563444901229500083,295012731618618168333964980,2535609505025602480425011156662,899405343495863,27747505066844585657975389919942328,27747505070471363116819277444060857,101211412154,102284433084,104429885117,609134273763007,101557443197612856434628288,4060585995976298829747195680449,4035508973682333378,123318403422882315544696518,37635699906033354151624,92082575050,32027385062549857801932,2416692306082340262381890442957,3050424501049752422387882792654,301058541002038669656856272,459410703171527897864083154,3763492480381300654490598872787,10385851615283155049269660640614105,393640733710043,2416744296976998177242364417756,547623098324701,3773395996563116707417011787486,3981650504696469215,275160580959274943604685319674409391841,295005647258146966304593634,295005647150023187554440931,2476113429001218344078231377637,251482546378110312668206822,2535609513437948295185249834727,272039746142385536235869930,113023686379,3496097431305398786334775842540,468448596137709,2416716486811801317281138251504,2416686261453242209024809801457,2846466286233032434,94766929651,102821304053,3793203032468739777818262509302,696982703330798930958641585321491863443192,25476885445823421776092824539731713,696982703574227489305465317472948042209029,101553901350693110162790154,3723878398533872666537954481931,4219006047621419924979259283212,4248716608564269051576838264589,3405101791461775118,309522645683396082896181007,138856662036971860673801454674907067695233898452755,4233764126655846164,297428516934245611226208021,295010370129103360006690583,3733781915305984529824146790168,309521907705489559727773465,110339331866,110874171163,4110115682525797128192438310684,2535609509748563508814213519134,696979375635865440794415236090391373354783,890609250473761,657512785385250,102284236579,2337513710559841927693408278310,309522350427347328759076647,115168024360,101209380649,114632464170,309517775202462680950511403,37783526058004213339949,3733781919438559667069225146160,3486308759976618446889656784689,169494257635361510844028435956245075762,20771693319789193640304440762832693,25962752021863400147132920974055223,261155133526665655663466296,113021458233,102284039994,309522350427347328489658171,3783299521305122741461758973756,2416724951801295813707712206655,3837500125806204736,2900663432448317250,4558058480440055619,233964330687431858985564340726730331975,77831965416837637632734010024373344749980605650760,30992789678531565876407676505528137,298635670749404501880969034,20771653708129330552812377542399819,268413411711560619584591694,1916613864160979947011366254238134029817684,17525992690126003298043480203368280,302259202013680962824378201,308312096280054001072412508,1911588588438081488895001270110,2060145019929785945975986460512,2139403405146746744934171711330,30993433484732839216586597277996904,3621230590160050025,31732021037371931006826,36750112053307322603372,295011697808224134318659437,2179001774795568617424694122350,37767629745695075701970107427597732900043910914070131530700661,308312834257920928134240119,30506001942105612290022095569295224,110876399481,82955900794,1911591006289756746950906419067,113022506876,91545835389,110338545534,3909566521305732991,3441099793833662336,3921946378407560121179207309185,3909566521306519426,94768895875,3333000191993845638,86177912711,115169990536,91546621833,111948765066,101211346827,309521021829358088429115276,2900667845796960141,111946930062,20528264756611389824956225522440084,279293744178296237845059478,2505885650621626557101383456664,111947716505,116243077018,4594091676042860443,3441099793833465756,543216461879197,268413411801764561581709214,268413411711560621195204511,305890702523649436389349280,413470488450011326327756707,3783299521305050677269577537444,538817878431653,2139414284149948771611616122793,309522645665377284733540266,538809288497067,102283253677,4053725690921359278,101210298287,2139419128709628192471013136306,3733769825604958437173826885555,2505891693922505007149987010485,2466237717226872897385677887417,2828601454055200698,2079929089491877701312470161341,278081423725371495029708736,3060342529211794655077980968897,393664624465858,372358007887384040822151108,2047372673909416101696358834950747172673479,3477168178370844616,4630195248981481417,272039746142106232361490385,115170383826,3981650504697386963,3723869932510838033847187838933,84567300054,116241897431,4053699299419363288,110873253849,305885389230775280165591003,3733781915305984538622387296220,646599390632283280168765286973482695849559587313129452,309521760131528172884662253,30505942512520507894589773817059310,547622561388527,2466273985887391398776219408370,305894982708713084797327347,30505942512520507606339600282032116,4053730104537192437,388074043542374220093331446,2525703575124884535462131931127,36601799413621196593145,261159709220025824889739258,295009779743183624014010363,3377255188124370147898277369853,309522645737434879845341182,309522350427347328757078015]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9330407243388378279814932400754881707316152935244286299131380583125472028284770224042090211371597173052737391099267109184984249428763073883592209707843838123610407444295388886140790866015413471972334262438583855318087913080598927502016099437317583936571324546333154013912493511234062692563142226386295911732025308017733856486909688156903256131032847385963104886843883847489551051644585891940461589728109211212068639317500171873635018552695080100195279813551355353653575711425429485370081946747621314345094010422159822763600601876346432156515174575434890864718188772330135498994251759232512938855519743185958758182373088214786728972056445472551960763421343794182106830335698591851756397280521438646645448835694581254240040130237709005219280715483631037895550166093862673280839877949636955640779307818283180393590362575044954372406970636845341976723797333737508263276681040174839388846190398645889976979476056590228663647123604422965525736741600683087152003914885122122019409962652678269335449377598298063626018874655697934805708808964907301070493766851892601400229955875737100135527580390561527447813856706263922550926200672313503519750260537616758485025771757443310433739018412875768770582696624088540605737735202439351727533158479021024012069638396070462488210318829615897019880576736213780824559101388116250912616612950089554709313203112524634146668985731551002287024531627185091490834559386371502389205723110950349323131879820281400629527800096055282149935291604151495762688209486581893753812672074392011229982526878865776299996041613385895826630299519722660105053512906519356429300044152477203307305815136078323023082194497654876463002590608491380381737167808460756522724308385049756435280738319067356716369789982584139510229070190930430687343482393473279068811800929061677045373367320264220963481017177282702176268859740885677403547480656498568335181992733350284777808011735960546575271132996173398603434299943933398580811951817532330102079132468803764192182534813224825729101980808730129676417823861606152739827734054163237986293426274687832954298063405236128942405203825629619261887178602919468399594315090404169964358421578055533109306054801769571703465659902500299512669850779006030421288934979676091151367250130606686409214418821337590747622346459032988616245346284769888723396641479057348268023950377538770945975568665864769985641018739870165243551050662382519640886234546879744563372751763635582735261446433353069488698066208704461877436233774195672433537399781533671159991553796452847948017504109913264740720750481221294957391560356580941648374478457804885467928387371895298557454852433911292211877835894976605958011851630681155077540890208086487519483099431430032974650199232397582820913487413711579831179666302035936363792741100293697570992572342187063376736347538055600867063549516118391510953527595970824548991957549228522033814164558089386493331787115012759022374801312873771953606841566158578799102512988724018352412312558978024993668934704001910177496486235037508807260324870093355154527586583645010802659250121787507556154016793337704935080813606354200755091809899676036912531640600690299171464708371004111119196610230729470174038916287043936058090297141431065975578209272932398432130298195113776489444979131833977569478484944708767737636832212194014417900586691804663077575703793554583234494780938813242174432062494479358953829733365029970988649791571719460856709060057520270121229385646519227236688857178217435630747060850944883963449532117079538222777330029801442511283110958770260644766707526075641916493147860902530208834791138874161579046583103156498077747606097473101486086328159384232122271195106716507895071897274098763860489104270861019751443611816202905978635872033703934)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309521021829358072054552576,116241766401,3377206820907361338047855204355,30993433484724132335303426693502980,308309292032646041167403014,393664624662535,2079920626715974224237244028938,17526111601279579430322238547597328,85075865770817532453668989702746282002,4110115690790947402684741457940,268405146561409287078221845,327668424644631,111409928216,91545704473,309522350427347328490182682,305885979526554850129713179,30505982130228542017157719531493406,2535602259293131199588933605408,2228519375481486008107172141095,301054408372735064688072745,309522350427347330101254186,116242683947,113020540972,301058836167914263832041517,229719520333741153487624238,25962752021863252519082159650936879,2505891698054791874441326794800,115168155697,3188933404172621874,3763492480381408725489834432565,3733733552221550857218802980918,696978715159736631650144885105955707689015,295010370147111160102131779,2188929472002876404135522211909,3050362845242548135563302148166,28558900526089675608296515823441991,28558890615315806407566541582211144,37783417958417406105674,4159633288820155353187686029387,1203380024952541197647945583918601238222929,301054408534926234663262291,2505862676308218940559023151189,25962752096817538851017276697516119,2466248598445738116050577987673,4125695326173927522,115707254886,3723878398533872664338930374759,22717170371062338806881139238246504,4017683700299798633,2139420337929748923379275765868,3260977809439725679,2139420337929586730020476229744,309521760131561166825887858,1911591006289756746950906517619,2505891698054629703074910247032,115708172409,261158970269176840963725434,170161387157154585189711884206973065339,2476164204180790063686679861372,2060181287704392399250813884543,25962752021863252519130538699430016,25962752096817538833002884093712513,305894982168248144163707011,229723652836803212342007940,2228553230421985696149980944521,696981374102783336584288512231770889918603,2466248598445701970702373591180,538817876072589,4630261234711533710,3405119383649785999,15659604969511309263837104999995538,696978712888096815043700384670390925531283,85080409377229438570808282338099337365,3387150241382492785279350118550,4486062470865819799,551988664080537,3387186512698874105117072890010,3405132584231770267,4630248025539614877,2047364698541441415170712255066095569475743,205376111140952779020607747143664015525,35274390528624593082537,85080409565408419409273415886410094762,3723878398533872664343494793387,3723869935315049426208776001709,2525669720331436369244125239470,28558900489821458297999871284517039,3763604910925408868345191471281,3773395996563116707419159271602,11062394778565036960462012813493161023825811643,19960169131705718057456368527972543,298640689741153570307315904,272040188053505202720512197,261158970233148043407825094,464033369692359,3405119387944753352,32470161110855148247241,3367343204000643734258934487243,3783299521305050677263940032716,461828554846755164491028685,3060342538067312797524101568718,253902021312825652406753488,3763492480380868238557358758098,464033369757907,261150115777978264850503893,227301668694507496554764502,11285532917590704403114189287047228752921434334,459410703171492704633395423,305890112173789270858406116,253902021276796855387789541,2178967920740494672309856377062,2268178188763101799856175225069,25962742186043669650287302456285422,308309292032635029942900975,2047288275071379202564536148503400390858998,212689218214041012613627259220384061688,4630248007016651001,3109856503562993133419739551994,4485992089236019451,165507141783267514213567019254441711875,165506411458017094789034281427580098822,30992789678532008598214867998972168,29517763210385475901705,36749247195020614605068,80427705743796209186721612236208445709,3179184782133857213492353767694,15745023091536398202709564798879574753651923245,252571250958863290673269543918372559152,2525669720921750189614031706417,3981527350535788853,268414002115584923433703734,696962762638974782829834699979537490385209,5709649634588562268607797672161985380414724414,102823139647,168167706273830821572112055185643936069,80757600544266084901756893431337685036722810919245,628619994813569410913279514215174440094128969337674064,295012731600610368238524754,305894244658814945802492244,3733767402735228284338795321686,241813648884704646470441304,2846404714655750489,276875892503018377040206171,2069121502376488532259658396730630276258140,189425375231147869802389764286326643042,2900654636356606308,22717170368646406061383309932534118,3723878398533908695342758238567,308313424697861878548535656,309521317409670403855227241,2069142770024421090913625362110526580726122,275160580959274943605189786606227822956,277154422952952317414545497196648339821,9590186214076714331875960629623246014070561143,3367456857047807555323187468670,85080734133502650473727616095751117185,27666474501114692461457323891497353,14273865431993353348070682093730044500532697487,3369037809536080272,83086567383553278262497110602514602389,295011108088938316237150615,309518217924320462598314393,208701534226686264848368706165713475997,170161711527160271948743985524848073120,3909592909584800161,4558164052883675554,4125765703511382435,3733781910583041524623104547236,85080409446555291025315261403993479589,24989127030200700483504968248891815,32470161148255189768617,37783490024808610929067,4594166460012501420,33208156686498232375727,4053593749522487728,1742395269847870307938294691155754140342709,4486128434318416311,30830500685096632955806379701868985,295011108088938300935805375,25475914766627096899847910121707968,25477232093217512236695174521985478,3723878398533872721521858091463,16771407327461332594139393022149968706108168652,1239248535572216325495913152623037090548841809057487323,33798488866542830000609,137392037848919196018428872005521506430338611321316,10884026937243248534613395312752691288968796648,85080734133506275479650433580506323438,10884026937243248534600095947478644943449496048,340166209639626851192560743627790882566706459503404071414587869584766679292410,1263277702091838872450727006746306828048892,2416735834052998446557106149887]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21940919541204175769797129994671388892500939344504257892086614441136732064916951092041903224358085337387405381268437744791269437940371639247404168425917978082995704468393060168566897357745204136616072994326883915957607678855223165501050270462018333476003188959687580296162010624283167300934058081723825284327933736622246083364677069763104566707739556815661276977330009092202619115582226906963031577976115280330416126373394255036092445206045840563778011002080117583579165732860135819544481364877921078373177355333395204551852133217650598099522287279626356726498878660764375558726884053885167947319449835270995139436395599454585874648887822856803474074943428864760943066436638038069897974191160989848327174984359194555764666943529269804738675662597392684549610298573649048874249355883274994180057931619238715159997259812018750661747199296282309133493390649751050608276942326781612943971414565364959051745304980759157391446472090316451770351512375876267854634722394874654353392593629611780551365749438680408250343329734227464945008565141670474972022436952494828876405152451153370960082120559359186952356790262297403361013019606636862162182916929112458977337522005214676130306642097264784883547862500809686322930340358112183835926647341492022495070844470449861868694952143093933849381093242180374509493776129993983926498216994629720184307674199441196754975387046791025145099111101664157952795424898005329148445985133720889300997457476006919476833587801417468896904871146423519245530088412788185336412629336315951201997127467511393611343416339761289913112641155414862242272177202437762657696944694651198634807730777088358651392690785122798588099800262753845791944141362049600588617997838840804653292400395561724852882490430194750909283758183310682782612622928804756040839272900780283660116501563847511303628920522842609666568109617345208683394429010500832879916860492412057613999043079268484513376210536095134504656145316491821445413332802214250520203464046854182702972690858579967355636771886063621026981533614666848601978072828657327954725668698543389877066458476793997445976650958018688051675577118311829814838965553194425379331442642517878290469659401057523323834926114854535651497676312482959970614502808084245441062328366176963203805237001632362729132413894205949058610193099892497006669739568220696343546105888550291521809391269356886872208035487299018951160184509162181895592636382317975363357775496650724594450524302344673853404257280637735782074533466668100261608248948360902059265850263748388470843877010343447661630638539768679325856640490602521119856257126294880504018321993109408123916011844469849691070621930608245837155176457116285063947859497230409905018334040766122700224569235115704884868035011429435902975937709363753705501268632934453503175354029850015345618212733317575453472614923285172231898967968413077183193173847079688323838627478332560763331517957314177410594467425970926868658342409552790417617735171454731750279805582914378605811713026085759659901918899238364554432629129992870927924349850916606412012186943057618234920561681601953635620798865614021921210760985879143809590195160614978499374305475251068303594365108189048043152311610304529908398805784847792025560712901849929586516397994018630336926236987193311441643278485590354403986901922541291896898373644070435655814346716467574710833412507815972480935800740620269940839641264533143888173180222880381110369599418700935791253118933678759435198783232121950096031319517912364061682729475274899409709699760094191613)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [618755717671935898827764357241747026850681910988116583862861437474,10884026937243248534613395312752691284942166564,19960208737324494452344765805173287,5517621562654724926774635813994049941473289954045398161971,5517621562654724921330117943259034526059296235137106778676,257530865419563517665385025,16770857370669050256147540917086097514274003522,10304702164991478401066422056655429,114741616453826454426903715431179524102080307305031,1388479008453439567994210603085241280010843,1039985999959138850748663928689460882872937,2535609509748473419240485952107,3367337155829698741366789118572,2535609509748473419229479869038,37635573774458804378224,251480184870609704674925169,20771713134087215055784415351216756,227318677565578017557153854616320645751,302259497341747723753036408,2900667843649477242,301058541002001273374513787,82955770493,23041728506161468258095874416712318,3367345621852282965716307155583,696975387951878086046353748768245974440576,102822353537,696982703330798934589699265315005591984771,128159419940173977735010948,3367308141019678125708655860357,1862074615562820714625625528966,30993433484724132335303425351326343,3486192702064917774345849051785,864220971408011,582745994697356,3729330174547204749,4558164018255501967,472846642584208,225993748123297664182642430146966592147,1916598574063458259509621684160089956555417,4486062439458413210,302259497341730127272024731,20771653708129330787032541903133342,302259497341730100159814303,4558164018255501985,2773168248785530329362929949346,22717170354137377278219939782105764,186110175490105579411574844420644281003,301058983327531287866415789,115706862260,12489468230074614684549103394635011351605025461,3387157494051966750919270111926,3152895787706751672,302259497341747719458069177,58441194949686898072250,512428528081597,696982702843813091484814840602585442425545,163513948826715592325604758328233827022,23041728512206245416510369722669777,2535609513438380744113234320083,35274372424054317783764,233954513109726622583165178580992694999,30992789678531565876357098969733849,85080409446566175637804836508893453018,4594223630059444956,2535607095586705378273240947421,27747218134252147841759,3387150244924393752633693903585,265991427100954327112653539,3723878398533818623346989603556,2228558057861086761056303717093,3033344530493310107039693679822411056613712134840760207209369717611251,2594321892443200244,3723995678507222218809292888826,2079954478262363281442927647483,3723877190198438995841274092284,261155133526670056931203837,2535609513438380717723344640766,25475964356764217491943253638814465,538817877646082,2179007819424666690570567654147,5397411971243194900738650048891019547103501071,4110191854149645906175587261200,99037871497972597988030377418301283092,3050428136091370625695794993941,253230022780947147556602818975894248221,85080409278156758284847949072724269855,85080409446555289696609179166680161056,2864621454982060833,4060585998337770336746838629154,2535609509748563508813944888099,142240215299652394773914240257989679909,1388501613280131897312077593726989168679719,538817877646120,120903798879048162997312300,2254245743805445316367904515997298925378351,85080409327713050205361769213288127282,2535609513438380735317409569590,77102688326059419759988004473973381946,11374757679780597096631719715606872438376635249,763347065942240739913346876990776303103305448710085530,766340221295467144683664981199401825370029889755421603,421300394028679829531772942166998301098561913556847288387668155391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14089268157206940824770807274360847040206534540619926237879552983164309758486232137564479503525133441761675893566758328509658652747451018616605005186212480388542115079033317687172321667351948686074419217365586394950162843550765981543348688666634244605390701521997730028113494370341428808809059893342605746561031666114043252350880760765861286591410899592182889168861493631353208966589080825992384794480959632365384146349052318869805857529601931263420589050714565935277041640561704543536525789636803501536813693626882400516393628136328636790911710358806470219722289161640758260683502115546488315206618977503236087203673289820866550845089838844898377491805613139775374378559190338768399464815560592329078337964210853619652038098123388425598923067717116143847305994066318441150564697405909523473627050050450128214506139545714270084247491343340676721078087414323838103748345979786704830089761804368446908949830182840939723859006043690383816447587432862261748569404610907650492713431267418270961651515829510104569060737916504815492899530601406959953204242159700390020214836316152080147375710037979813619376313513031379831581627547254159483558156819559631585420572079723698064499630064627406714045439950803458654590567821389924603703118546069977816394616664307820057660129761572943748281081126180008803112781645572267730990961980953660819386803115686916987031252087526054647588639171058756413619700727252697230569441927689197793319141263107385578241932844163434383326742710949168452337261396451701118080767240785140794310191687182285517890972906931278480936395637711977990814160761438192223704007242100069939806092732361308895460914256815150438628288496118098976175634125547716888098398012794187608158929948851227242442979901754313625062820551337645182625316327952970783731816930136574865484321609070020379287651072453519715341046456776381913043239372370614655392106372433247550916067930102766343407795825227692005679626858222946560506668982286872586719097363108314087394492712565472781829897931851956331970683268462811892620611789008059589967837119697133363324161184488999583359041289261526451580464694753568171612036226637558705312138807441941379446633866869266262101450354013918325275773557792099222426437079041944394523364687043863572435590583399365267338366748378881388555007264885598995596758848111988777904888315848006830810839920224748240105641700581383757797299628080281843371866159487290093881267527801934168500630477856363809540189318143424349132134882559810130014186419030490830036643128842564238786062121705536672970140510769466265755966610405369715295568095971435126887413068044471907912898535713906549318926443200111880591876440469231257243502505658410314895734043776720082588146572529301391537747502145350317978688797183483720561035230394789390475790242240210178962679905045416012183298729103448498573667342872343162078082400181706371879800395456882474388239670725338283079919615645370015183013523437228354464837073636856287002101212523408550763687783943687799683580417640673888615967928996522802370139988900690818557182564082525624451059805191025956196685850500085894864320916599273403243923296579134305788016204365)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [265995560126508718927518725,308313424697795897379822653,295012731618618159744031806,2535607095586705459666366143560,19473341764272217500552294321593417,2535609513881156660471224081485,2505862679702257599573681904724,35274444560822589332566,560817236548695,631625224633337783838457141342288332069977,3603145814046973018,3723878398533872664346716019803,37635916076618324089959,37635916048028336594026,169497097489648884654083895167045475438,123318403422882315544697968,3260969004756769905,295005056854177621122358390,37635663806857926155384,37635807867068273138809,1393966071762383533127007692584784856620162,36011359356102146694283,2228553225847157128276899798156,295005647204103766479608973,261158970827684766871886992,25475914770253874358691797645827218,2228553225847193157073919122580,421300393807925632531270097808659261246495562766467435922310732999,261154690570570116933524681,152007589652457156501589629229416287683902421376212,252570844993723508733944868938359676119,1388501613280131897320932553352704697343198,3367452008653097039534465260767,3405119383647165664,11374605215990840502853080362509074617657335013,3451292822257975366803503291808457029162310133235594721353707285159151,83086567334034467470276515978724121842,20771713135295107641551540827725046,1529994602086104729265390968916284338380029,25800472935574821026614766023417086,684581324116293346477495152886581911482728729633242197362211593489,85080409327709419738482046385229798674,49017127980445708872144522659005056609880106942558406804151573,1897368296564417099001564977177427571282206920632501951297428029221861956279246223,33208102968782306286992,766340952046313093876673830692162352904391867520163234,14719695152566210996334826238598640420344503736,1128513115656149547521669260328633063972963357056572865,15543241085455704875175517808666283482639873079304458756675564193122963682286710988228,18256308026139320808779465255460300,4697656367175579131635009132471643819548752148327421867283275255771799666495844809376666278325159559598349792,1897368296564417099014220595156942087282967201962303939084920698839159151218204159]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 38041428519446780221152901658377372280478567927402572836448871110357314077214830955624668327157133262346618989092936539697538776636656260656313928637405322745465590234459118398992087087915808871599401642519496507224881826004065337667880226110219524356233718985644169529510000438982479920098789303832075302462123647936804959616790804125712321722739363577056006194441968329259727094412460374586646839913745604169355304285181132179992858354229634720396414018446552663024332764758835670036131365336718168812580554358836128917821414247453532584350369063149206320667129828585993660755411741521222688997343019203758266810173673375525520945433619116680514793351386995001504648451870351620170158108072366649324067359501981947633154446651422726309594921214693881793934205295199951529738415782194170043411368577024921900210619262240886568124641334318992980438931756149296185557582167703277172348492639979959683464506691430675193454660919153478879718198250906069321523323246857261476432099596647605020444157313696964426848485046911106127290222272999223885818991090889728037489524262038618423000733153222866576757782986178054665041645468199085609287045683121612743228092258099735602352679283384498873828614829427254972926412538383830341352669780953436521606254566353481185222025882278658094768830740108769169960145050809819015809590045126817853541359423508621816606038422494587819921476425745704786267590100437812565977992413108813080262841545415976418850138151729177365228017350000573449709917925536646084883463536256827916485437584301946610752762267034009350236431622945941337921250564315518402660729139390213582829760321400280118905982644633921080064393450831341797102292183509135328983242198565334546189821074685950730169310345639377463641302369097070968353116021935498294868056936362324388568046195040658668782119187081356821012299208685251535993967049726028403917244857264802188122366508502732245941879885214524291124969528256240646329080041515113557621837518044666778068649719405874803318032742181742184241988026229477234374029453385003302937719847674470981793455807217046176342293485784415806969391328583833259369554724903030809387206990426717774475644697473562423379463123087342012060482785333192296132167007772005665411010396791987490608477413645245813001209436274824885508761935132635651923093853927154359157902993101356224003119225817064935204041784147482916726883604593692022007853949976577838576137865297415435884855048926051371316339747934656863639375763486072270371016617799572258370051141169167444950437526754772298640094701779917726670065402829234234184633485021985033506699881886704334049556402797571442513243438916940675486393094322014979551874484016005460518726886443455962890837085494402432637860376375173483079056186893332077384204756775322610977834339250965380213572747426606535633921399608007461848438676036891844854747141040638829775584570627520150226450149380068789855938118370617515625470551300871538704140758632)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [275160580959274943604685319674408869397,9220166689711816751271545738383866110996049207566411570715,1897368294466232289690327232893059993285746135855672658659723178710807068866584114,169494825839859850747184156176257064519,3451292826074526781696164640878274221969616304595583093977246547222253,272039155990699149884956400,766340951198340258738021697155256348053767271278878449,11419370043255929390374747372162514315795668727,308313129117545159704911608,20771713103860527412232169717473020,20771713129248412454085742837112574,1897368296564417107248172090196269286560156996338789814353279343908960654657494894,51227329856317529352726427335744739101735457312137127337205660,419653483179815699873649907247207295846769612036713143972968931245,2525686645587860659281306329008,2525686645587860679074663112625,3451292822257828244204077874377595708126322457379575287693919814197186,421300393342035015487652856820033279357643853176292279397332852685,3693384937730351054,927358230254379858961408478624275895921908400108341136738268160935332062865052993370898041208097796071423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 181980298820622662826225544607748740676029367012846639354309899402916327722436015851249010275930252707080495847479491011833539834535694424133066730435365860320427855485100016596963080337897125513225850516100447185159077678530112141807807872962275606214547123699098715198609325260765483598280369909034254668604193000942684119115058584162549205072169459433826581843990277778685485223117248135271304663695321436643745024832495038808460343076593327744651124278820308376754145846041146666816188246346144191171254279505738814690980073171276347830509473087151374338675139866143265267632936718235664048177026772034400842365546635937466941189801388902850436997026408933970905877692838756252730723728143962143486183526737699857922314789312247689426143941882875470120827253336182624884137859891866540882636319779570990949467869584362959433128915268873956100293223276096775106804413844919971039142636351713149831171122567084462801366534817530957125876883894245637579411020198514722079277400654270553587336251062777253724497528868300701608380629422682771854550576477532211903323876967104541568382066148538920219691145937039507394069408148440997407100593892560412722159971972704062286869691316448647870274199036315453204667954172512777428677873899122378699596846635424154597626124664028029974739344567006784005962999649593807647687852666249521971473297629930456295333553494412976920027765861341409279694654213048684176524693812810561403184325027478626347572818944307500179567896991484476660431672818491354804685110874883189778706274232491415897787122637676406516600705658298420658746101395467407646983684613747741560016255711750548724340344197717307305443071883945744232214072241441694814137566977869405923501317524371276663848666764496913407227957647798681199721688396930790841550325210630324908170634341203650846460515884223853868254836043267047703502939011851543794877900213399389110856713381284573891788068365243339989254006413977459260317545828248758720971045177420464245803300874915249200518367890140698698696496755321803500637472645338331653247791309013589064084219122424662848733911428230402287435431555905496994283231843389608477508502569415621105771835256285846731371121254216329649344772358337653903951127281865991277510016160264069980955307397749021749691704699408642599779247217745046844713169806934465519383445935635760649442511834085888287285026699514327890731592102019331222935956139602652549036132154932374936526245887026778359085739458901555697799075528779101970110535023094642634605389654830790953838293386647498310453994196432436764794324992793077166100751477676193592125511219879232173403149441851783650982666719904374690186185241416865189012501063041967486421729465194772646951614686094517473121465391738334707833825571849527155189382168104373407190781)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1393966071437825365387176421834016080830673,957895584603745436556447862552100213195339542534529288,308311358410295443220341001,170161873994446093104884662605880500494,696981374102783336584288458179772557336892,1388501613280013020013737289247012074168644,28272990831202523518326462658827294307719121584446073713661553372115149222,51428270749458634591164713919753297223449956730815612862636469,37635880019229707379127,170161873835960750757325718839895237053,127330231023936132940948878284460743309898660716151964541544917328684519695701483753054704,170159439827960023565021711324493160947,49015975367171752429350451765874478854769253902619686642328063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 71140986083597375283414289119407355932460508892847330057798424085090525602702773199798076147763275392615902013927530993292427921611734371243313324969078106823748774355322103935247819826366388818254724163255750012098939187281922290613472362814689531156176535660127080325731912813113420850668886446613437375120651838290254272388371096458854333120984028554287287613037859929745532249482382574551533356871472936144383803533474726942428562116071411241636267429122555277962870648165900486807143747108030720368703641093144262657181700874751371321521223902783245136409440545633500008830278340534457981822273063648443276716367279317934362763125373742383411982573541093961467092213635937102974008238062700393966585919338885591555950590137146833286924886093526755445151463307150962375568935219115306038911787936243294283482981969025468828588969143469161648345627646802284962399427183900516033925394179094398896340232955221994777917109091014215391558524166664800409271834693354092425062546400608527565095540949942988913453082586414623239864492850157275838228785709532425279504559790147532179402245976538039715168049326964952034293069621721573735280153756866029281941531434552756774156660785791969677264821331157508992567677620553822395871217036510639187725408221867189332501375581424410685746451398093655886072816610168478599024820190236077689754769359211848723721891818249645034761934605957882390870243645237810718471630915585696920875777214988936649969022328688881339910032099865219451242281306139586685986432529116509630204028868578634283236684747286311183081969016952884026146343241747385153773075439443995122249589154868262955462265507620292367400213848753829691564548688967835593815743241392023518148645789592734988936926534564499882453125090036256179935861082547385540402739778713727390598678842670125760169672146968949306707175453637400148322279300125165330925691051878262170161586010179107464678122851487109754779181093654952185832973289139252043799784363838298979315408361889716263931536607442989342078598772783971448406589143848953413210769452446649794350270062993999942640915818747629423973823680088406571289870293927591392730973129584669971191166576844134295584833334109089673749428491093845247320804055326626670522379902468070389245200204790081346853901935215282209207610747566256128637442839301743524367294183460052536134920077499709582652865240467939245409236057969629710085669475900491891766409491092439031187615927277850709731036240461732229360373315140598905179827529702165676411231154797975376486268450372468369622744577437081879440007131320964333541144718053856271729879555959637754301858754914278241302941141248005998542856877854572585849211166403446203541363615010591873262242509897014170395440187552211973102952919147271035779551950382553933324912649830445)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3333000207026233891,2535609513290770745133011083812,295011697790203145453445671,3763492480381300689676313403956,4100212171066924124448875192885,20771713134085296324112199046668869,20771713134087657903736380098126431,309522645683371894986711766,3763624253738522689202814821082,58441194852920746943216,2594233920774251266,162181069709958823165982806009686139651,19797810766472360037661335134544652,696981371668616879535610481117577068815125,1257205640680598788223002526686843217699548268873524002,3451292826074526781696161474101667329091606619254159681011152807437226,93547479525068860838281543822496307945230623089589,11419370059213399892184681947863272733923812290,5709655045209009690987849614106529327345476548,127330231009123792659088934265738029848817145444530305835205255841415332408264798820017119,295011108016880720856884196,25378009772995150405984486986077410086281861123962822302544814720484660668774847259637,33208102968782306288630,1137515965741808398540953747967522177425134961648378876,8544987154387901592200850038130028330055650468758906472542506318795215162488384131037932571501567]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 838899852375183574438374160672810465922104366434601901946237460929012789230633927132321911805839633287979704011404584344363983312557500557974611448483720231738715159961351224847193809655973945799925603639011497865065969902389249637643307451924792981562414405596060154040768761311952536610435929801372835310565485483773353079803616425887871483392100457945289587481525504387602969627889632900658876820756048799288951511274427186912158702161817533591942580328849724939280212114588929654195107246182973142576876339881675000339899533696628815478979475552456063554863831452514212952347144715889672623669550884815630466830240775976706597201134333696059993177175936603021454134155098512716378282845694990913713364630380826113508593086156944382071583389051898447061207161674133373556633673201128106099958861250751750640090470248011354583810883112117335200113567977266950714361271619240386595257303270477203257132618293828274191465112468741692768149939272664889421734082396577653370341758758731754739545879656128941098562738188177538099184270096041457548914139740726264131876739116747989125164656200392322508995424256568654188297995865646171568399217248058964031082375190636802394499813591487233444005758747934027980266588034859730390445557967203700911089837374543312468978415931634493781078928628122494986221306194199807952499544755516475514444079933809636909587535706616147704418156711262975048009400342070286518575647204758632594559114303296214687917391926909178800097154913380664935176611621091225981857355804721403795044065950669237465038393826099218476267354444828862346620379701183109937704521626091916022323904387234231515802408212215645765784152363763764268706831828283925027714654718839271988354782457796800884541048972689981794507154627993485532694020092387406394859784512863621504414839286684957533602325455619499904465422306431427473990190035934431768115417965649418199696301255221703609533673976182124220269005933852088809215172341156686611903515322087496169374723344960426097799235276717913217481518748184726777226704250166336409223429578699711484274736416159366573177987325997561185096836655469464455999565888422125245709372692425280279136470630552570657107957062162702011645454959937561787559886752405735579895706014758650977355463596495611783089740234485376477198087412823089815688154437466077219877994941670654683160476317132097347579544359652859729940326591206550575506756682177355709357954275896164022301633365027876449947658885658531635600591130790242591193498576568183677583645215104005364924959862214007151558398348018281577374448375096575935600637258695013840171826272158569133933657207428568505456271825858345144471553834019900504853506098507054158175169791067668888113271735378328456616462629933810201582347432481053255002548114813604988134138356706743899478823277057470678484580482599286449524441951385498371040590476816893090301031320368775788762220)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [295010370147117771401077842,2535609512847940792173610345557,250569863037253999955964889059222496451,3773381483992360453135567299861,3451292826074526781696164462472312633724631172309836912790354499380624,1361274370817997264504687130654354963310001,766340952314036387086604493055418053795068056506869173,231612340889211073063864956050990158949051357497749392602394603434772229694975]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 380791875869209689101538535393637424724070675574735371673888094082281258319692879064148292857533426867563161651596975628626817216284373745164003696153990772472064583548249756109194894348636550753693903021910919349159175292190877202495280530965715164902243149840390421661686533159811855555116657616504987775118294757341689371609924252419188159262102029424382066568685443546601247071578857410543263321089784190745350546716066080473661080208002497438423448407216105030157472807180930212142840124620930444245950377708341689545937804134400079152413332507158990700817982131533005842972584839221844355497985453413775931653683910335266547340341642123369706423553897901427044746052678912159820518037666048062285411841835524724491197801570528157757589019677662459211154597203072350267867746328378416309494824942714334780665394094438375974359121315705074038609291502160604712096715945505615834968898284424782828992236429377636745497886332278242670097724256627224423042388974895178086864762880779131805779366449542492547618582239999790112822228091335538691184460715619447795060681334835476671983917132964666370488165084158286562472563740718120238357568703406108757536569274529887624985111636778984320024790110454336031965838520964426699627258411102530833228319075985484816021969664473207418261553214073452131218947252414351892048625892514016871870363586382004136411751684090463450745554015523188832562753853167566566420254387034297366876499738362050269802878988465284789831946198231038686840133210578884080591195790634839147880601782019864425301221000475969158349308776841115804577997321925122085130430497273664008901978966054112453125720727444951623927281484808733974628284494842857201480280762282254408713707638852737868289562317495798886061814445055376382126497773677767884848264870786154309458518816292306069900010394076067134503924200225105598442902947119892709609914273624118858495380396247049287248637345294972757532856434767223797796938315396279678050559861815932585545854933877964224556160148547311317901434307414837905473753980790591602144863512201850113627694008695550421617968840531568359447028658888786357165386740693624031521833096629406090983085081492234294138915429247546864833787755755893586019800262922224672366626109856459830114116721045008484085135474137991388642874273904671056148744827835016670685043979183246841659952392270086714355104818848382694278297294286410954344994571853551888811696106172115773622827770188998225602346276189501747590513884288469587448725269333584854295169494500809874510554529112092369273523266307885458609691172482130832451440375666047791368500337791376759591299846626986289401905376689146950379726803579537342374559716595452906895805436668944182006497961190922362674554318770921560616206458723944825344094680669277)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [308311358410288846150575701,170161873717110042143486514976281896542,3405132584229152351,295009779797257605867546306,3333061792829810371,4090336455013078189851198170915,3387244546008696476932430702372,120899075936034172304500556,22717160465124173262914251028998084,275160580959274942571667651546674276294,272039155990525414162868168,5174273840196303125204644886426800130582259660,51428270671633305778482275698779578483250413417773536245098450,25500597441224536245120000734784172021358406800757166402847038432295356700981809883106,149556000185673378618320566381085599722,37770130821820228852419225229350089543092889836085336862447039529264064500,124968336984464995608372643133713360916092486756351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 227834858568708704131473671898564348682070828584350888646557280015547679515974433086101471928966256961724701634693979030482237948594977120463273179638127151980949039439946493908135204953021522382550578779330424862663968776635660421171767583570581634785755679753326243210570068682927361628605000113077745400370025202887780920914002846443067116411725263788218322012571355446566945152233776862937890005761011803194365493076440477068147945946814486786605402222815536046228811693178490593499582737028475003343206896034001390866286363012952408151289018146365520299760420566476041412716666730327356929220333510531974534332318042200736199730005941103003600155947011493356642515303076001989191144971821957137184057298844030847532508333537975900610070302382670893288736297315123731759125157558300429233151563682271106685069460190976728822039541368117582407588120506146522816216815740914416616399964022162118967185222070188157795211622544115175626734915989823912234726636551058716625372762461000952980746113007820989300018372998195144621356344905194108502190206704239845742765001446635176901990392551614781662994168906289298515303501356512423283922480977775637738583427667702526679344514061581608266839284558840303066917490596471292818022967667704396567657785616609067845368872832916522854227050096857433551975360261439428365981878552374840102833619563628607945537243502557372267798572763032528349614998099082747167607786916307057990516659026463704231764813827459272186087929285646557043834358033800501264029319458468316335416727408330316025933408048892326823360337764829027528565229097849455121130264544462176547293917416091137346340283240051212891053103873577267745346291940030510491579700680817775959986914975130983161824915110416021531671868724588574102894894687325874703780782036846816600676906156743582238433253297032740019413955489405034146584929900802854525267966310255894551930600778136659012915053999426969516487853330139936098784134988518468106635757308781016098143039150548251533082171937280270334693395159627052367531852631496208103039997991790084341696176082523870639890253908422857307159115134737158919152350010448808111137400510819265954262899782171492477960657737265892981309181409659983514596096814645935108507477288891580862959425575290024763098195985089960585163136368799278084112692599842088805165101801220724753693766660893324391923537241703447533049084182731869651132702650173938194463289798369857649189766643891795252618770118789856142014059244446034747584918788006176649156700762705986729876203012514966739258059046749333050903658005007925562276922512203926005241644145991685139773270334210165174647432288327845221602179654711460779228241406724550662668707755609605118754289092843221696110687462256735320430511013077990796571434589416021645649718999671343229332126832851884759323645)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [419648862717993006373930107519191082947432789621070701486154360873,32470161148238544119854,2525669720331399946787579734066,294999742732520198994536502,2371675310937600755829551349191804172875079931845598291473947537221945230044342338,673538885071468252455087234710882126481992918233425988,16771336546729897341429827804033168796922161225,24849198873208284106023679768894787172306259529880370744750472757999216731,19797929666752393258261807511513184,3260969004756773044,295012141214655439283824821,295012141214585053358762166,2416677796463207175065404614850,3405119383647168711,3260968995898403016,3260968995898403018,696981374021653712680776631060791145670860,1137511580746503236697226068556746738138432852785244409,1239249994932720803746507193856525703910140692605348099,327693661153547,2179001774795802811204803111182,3437784876753069934907625918769102924916484727254631710396373140941174,152006206793912006289231765706030704313099192904063,45941151414917126099381077788566016525900270813938808400003176092493687177,308309292032646025866488203,1399410588172666203953331499065874971797909,21842746550680366229914,252571899154132694743624995774196492708,3621195402294602149,33797804233620110846374,10151935942045171105106172798553392566247021578701016476086,15482362219429411306768719722192734385715257119544202281062832658223876926890742032863,206901948753161168188982107007491048916009030725848949484254237969303144357656030460946943]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 25094844668418822908301151256424864927567256164149500825396967531571268646166113053026182401667156818700860587772998214831826816905915977477292158667526853439230967810435887440499802405153996255624342285297827096844942194295883684218403208391021525056991671338787565851894420978822988115082757014207060481606511095955579938899185967245566384704991770333184050047694575002335356258378136360828495182581561275785887031553887058681532259569182070174965785971573642959137869231054935260908449521040192156736544793598474304984495463051900467256276457750479635005696869506331841500769540744089115722285875157752179506772424965168494842781402500184060425674751684798251502823054333329758688458624809485800151274275521980410414883990389432156142664085344585062100834032528553037285898494679904713665633730526098917201574419892176093458029126561562330893387837550640878006965417169468162516354800074868428704630895895133122840467966898782716414328776840728094912089015786804022323161957435717677213659219178509700849932403248637702133360200334660657065081668953495110861493236219797418995242637022730889596742408230104082764618861965696162473752282998339858676449395074456001838889327886415198695683625941605225471462348063902760273423637714002748829849954360417843397070334251115952612384459212372652479015224220268376013904163844042817649617487638289924215938608116246083488060419505221859502040620268900928291465734801781746050446893270903277025229748175531517461798482142416329469232215556658297437310958756584287877934322241560890246034394840536124937305073953644826302205048253795298618177521257776166252873535847765814801852285842966412214566138989278909463313427024866775337032500347299965722534834619670550914154050103267596890596926190961127096371159367184040155723609711927803770792290737454548377661302230299493613028333421661799439407102664810150728903182671177513157367559048627593672150078068091836291129106276066762280135468015151258108840605861409680879932642391338724180012079672049307724519774942927683991725868616761337806121327470681567353316314061171231626621899165242571653832898796367385521099516672951904818345524638348773051329863466976405196847779501985256636940231311567133209142452027950439554420283633570586263842263158827217309731102198243329404955169435133732848931618445423783965064026332072325856040267289763826185987008299074194891955613541252525833841058530019756602947249093758443673348920970996381880345887599995784439672153730779591125128766122449676438467240764536667763927777294575597564748698614795863619470821895307736432639499614130288864715147093261793511013835588711905667914816526196422535204917883316187032297115304174354660785319594497729196316178914576024858319528518727318918961715249606686474283808542001368979614812461694414825554393863313410242144614881842479187440990505584961201792085397732)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [327668424518257,14273865442630990773737380889439085324204419753,261151591571659518334741162,265991279761195515935075029,265991279527001735822715606,265987294976218803662629591,2416724943979461872136324787008,538787542870850,419651474213021232288528554537243684741911441621548630442695371667,169495880515330683609313323178800851860,220753519361432048715123474218341705708290104996942545433013774594541353348009,419651474041354784542977249010794079525355975697029234260533750780,18734014473693969066604190035700695595318422527]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7250965199238229995362817648898856923688145783327284035470953102728193309482224534187333916977314249937577517088853998843411952739517552693231454479791136919486327996425192143405985817747184650130341189724135677593843585788848303731465870577368478246872673110013568700395379171147563201494887914044326105367149590342056260764080235054860836103237962504079728576835051914063183347045491130872987778212954596027897624264729915470825947436079607151228809430543182387929013232304670352481159762518069107934794936796724392691401162960954198528810835498027643259767555334508514375695329370069935915349324410415673663802891196725154332435302736699958144309232120078948535598475859967012545514328148113801847981642182930209305087939115443136480060723214882806622818816222414573213736825225458461358774079445440391758655421060958469447769345270945505987639799708948669455929813245008048146752157094098797578056242740536549523206191327249571142263043186554276334934083564730101902895219781123447043105613830455869552944257285107297693718755135325145702385388909691617536910272388759741592173931104734717541449399889808957257371580174329951255261994258708712000909152449840347466389683721630431946240508325156181868605619465393854809045439994790417881389110842207143430726194669647039182725077216460877228000068199653438498537921868916087663542029914441604524446056208791028086900251301029800116930634555020703133844274905686333491794910569339635929038660412880271606309382476026415527173445503398100515783080101456596748061166875424124396991607697801784904038638275214355469658406361958063449432014378381874477707081277955418576107674389672308161768983566651338740596063333745741173764738562379272135674056794369671924722358233826169832551229439953071747372710707312026284694059319191816043428479026205503681175019178750586590474823016536845462229197532885391416245817922780714882488736302749415912382552717985617619186105498310954662202676098769407497988745996921952613174282284266122132794456444623255843391848614591240283728592778382766517086585037946409099248941787152279288642778143591583777040598754009540346214901020254773063093887684341347226622572106524107606266285727744005686302265948998989710831402912569302467138016523216871504136075086906641393227627308867822519612373733562727143636490437530257358028984878041919608971917155268568457155880684029994025342688924100864025391894732403477969577620329889740305747072937757716988865544548998272135338093342711576893444197329775904186634357736841742745728139163406010352466363604934333083640606084152431042419912583326102974000113486123579626718158201001860448023411088513940691540851883209304633154710411913143713875198264880639752306026151879086940761685551433479631357576333781447748129255809321781411919348581729621065171282380314470016413)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1137492215939044319927246967858733682173736159868234797,20690415101969076453852086120361012,3050424501049752422387882274196,3387150242710658358597712031128,299847991454552811915324825,265987294813891301225672090,28162333712006653464084494743719795773945646426862721139706837368880672255]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1824435543340067675149668634492608255481196668017293229117233590166510773679641297623588493509930274115449747672160839488797037292122834324444301447787217694689806360698803208223456180780921584464278263740355228949784920401755132291737302127378726464693206092697478323510053252785003707094443287937164746495067917953003631550078085269026561240144879573639120555610389822783727922867813527678353097532498673726955800627117587532010427494382040067453541251662127603407395512200824382901127848212693181187467505890336761198246486702717845092789699056013309468176869483123559893677691216761913893032598361982731519536048680148919292013738534355048006146693742251836474990492710179199972046771286685626474506991002739011444248577509966327291299079252032979284229801645132051760904848370312154834657652909691263113463266648000392827558511022362898708925437703883059118509363631577149972666485022519115501978318457011326838943868078948854144051460507977579398868839577624339968256436466297142961685724508375019076400273000013491323347318328928781387999107621372934017662963423131375649649705007677232565556359181124357156923373712600469994059577302266422526673910156749264332010645665366910361094073169267711678761065552618013496210825658891351344954743529451587403278565266575678359887403842704723704200364670000328806191082567778859604630709600079422465453362615573871703956678964684881584159078416447610528692107577257128132050655293714961592493517888945053495065233359038207055715059047580062303750459478183079546916972447322771642686561504819567662453254587017147498569487019123765742726861607693385533192208784943478113031790994257587186555982786242180507315307676931880968246537464307341728778908952201835618660275053106163278975420006239695611944199933394115871056499213896554399922685952090336790775499055246759640996347859115383413444660450573947224267030674596357992208412329858215685807303093761089570848758178231798626680208658729326777336968647870660534605308909968792111867258288050151177024501503867471266775927246750821268145159456165348504041612519404685558064272979189121777913777600052299204057431302451629720429127428838649884338470408417112409044710969125208330033686895953151867658267883113995229051541712714777431096268715420932193290097078196851619911680411408102725802281461394154468215281318753402135897797279484523134012922144715282917578853345924323649466237714737247768289030636488977251053400746089148369054038937748232039451054598154566921198673817189758191425877513472560357859380475450509797325593149002915922266696790050839384087928154131617771281132655155825420382823553317537535218952418192164307236371241672485364257500193837687082016734130647289916131652221985022667212383554682208563287958026856261884396)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2069037098021378679838680360073602058825221,85080734133488141592878647091749596683,297428516934256610372693582,51226986577313816472270056966845548273837193746509453200895761,2495989378991852144343685410594,34831632655246777528181,3405101791461584758,18466193160548954174859594373927987289338589063,618765959523247592837874434884314434328724584258188997073075744664,3723965442225992714942181814171,332092512808860,2525669720921750205012561244066,42788379280934602905306719972177509856844877746681273559625654,230704402030263892185055906175242583579180487454675120505192516851557181337533,232516966694217391906612334073269056195316427606097441412474431917902092742655]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 126914177582587253990208369806667314579958777407236616681388062158168609385511729912528695750214855434901667347094092703392429145787855338443191082960763353530732468899396226822134433079333430362094115050284996504985201253031296462869371805535192935006032833488391975801600350789911014746143416355472907231351948042950260501632348415066373962251844520447229985427903083836909704930934759249900896659209600175446755751470117456014352309471104107059021095875434709831538918660194637610999930304055111745985048544892450864556090908254576241496693864422711593266879655413450923624773250576996829508930495694944909252058747297716834006355082107470826172538297903227006419236535954588628681125209667289621337566802139964368603368087453682448321308468247368570675390286389354049829514397942824958974915471109114507698527108968716711540923045707746093663158904405715080159365660912469146333962112872863402242608547832989012328369655788223809128299106397331368273479242709188176137834685158995817351460237628985456199513376063774327049589280684533837454131173339575583501216329729746270261606938350093345360801537118477373084260984782265282874270222744195448618338906874590474180763273237597079758873816270054276619272682665269375922675877876559701799402533706021630794262117652407521314393131433417273877769883301878411540230937899039349384586194541359201664399264397308061630833931283212505150155012779594863062100395051627943071546963477670267406292678338663137645290852436558742296201193974911642140972380402155249732143533290288417107407336557792015404770340284978311376364834430175007285202000940662692166058872155978807968439900612564629653444850540374642550335678822696794771820663317211881650531228832565315095903333802302388037810597260479518326314104109188990518889020846142095687901647978177354727009219922779867579496266932185519421193868063022644068794888999292358226345269212463846165944374066425567809436205832156246777807413074230607480797606002208758354402554974246810881858037447182381133383117913536922402949561860989041831912061009104066255682792748453049094817565767336165137806125169020012002335236684808843507242719927456560205922557115869086529021405522964069322392504974160431173740647647658677551656312291116720774552567160151513233591148099411655236531615608401654810797281081156562790054357709653980010617382878425918439855404653128894488831118607255059276716513245535317130492424412503623392373138316697187549846897831106293068812069117732963217953195718282785151255034862524773410692775753714497105447823017316775396190481238064957397370813550688085936978006260241441051291486620719803300539008069594444462034029577206396117699558020448123650644410799361267803917992130673343540146954471177431603479775574220973968678687008654123007263944269)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [18466193160548954174859594374054143058781810759,10385792154261403776670171677896962,19797969280835569518417393873236234,6253255345616961139488743862375202539917616724165515456974,295011698258590702987817423,83165027326534999137756602308004966281743034288726131230716377,3723878398533872701730648797659,308309292032646041974288861,1125519593589278415697215295698718447612728544148730337,25477232093217512236695173716685286,19797810808792585071708579990483441,295010370147117757172429301,3060957574881564260229594232443798944376666562684889775330457173681906506799919615]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2209171926195739222113077241467781007540708546205584329252715423592313005474066698710032794842629134023524219720193181998453236502865086783368127767826454734467981234285516492277657782016794198688092567165206906486154258920253650922294894457591668507486443232650143899077507269286468750189522960781492003658187861808045548097459614479823406200672317528611101251839377744164247956308068846812406397130172354979385345788742827031757669816722773297412132606028014407907236500817551184555443460998434126123530664236394250146644694725423200064732238846073843230578329796501058528448195081259437440417474618937842061613570869950029324833341713804990986544756940927328597321106874685502458734078370107761087005040802533027855415156675725819579986609270928807144448960988539622359222957032916184374251501557349918315620159367469905085179123447941522944890356779999805435142432093676959910466925391364176908452402973324868620941343206035708529303264667368064562263995257736803215406694561289926766140284959658211864046938664262016256867251627023791046069753924695836101875321093492436538277233558428765694952271177354359859928653952717958186947858786012111164990394960894561091702091968348180405373597141461028829296024811818897375735338332524383086394161099308173036189195200869300100912891115241175340785414819316782407414744479043027695408091033877404018151448212680552731313229915993869595074955302889028631126357754247305744823369673340052692088115721918149762423243072015236700661114654237054104712230202781606163685523363144285848860670618025828596445203971071840991139309654466669973029991610121599334927261572931034388834366717009007773368588792604132513179874343264570234706887101581860463311300668706123217098807173983084742866331577255070827642842801380190301881469120025567928037312858040685657511984748413014510340756998102275150360318554103945425566843456886257519394049569374102395527867252938138373389287950438666563208432566383580522335348037657500022563863687334441474446910710947024883507106929648432803356581722019746846852870968979632785727036730779617651700460247500272103341246858010944613321976287277939373740709276902656309441794078612599936347714480930031257952428708924210331452404522319164134581683951815247593040613497631293501305769811616214007300328847119300616219678995349679892391117782480761928686360322879565861210099208113652534898083135159232720158452268787319187056392516819992673125450989822174764481989209230344346329648892954033816905803620868434834765608394983926960428447637280225518920175069079601997053688232986554848334086447070882128191579297741052007524381623238430245349784042351604685349300971285179878825910328261379074216501324684787392624780584307067868095666012629165243989055769471637760070059074543539966057028256035253027286459489708)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51226667791301818538287776961303946072719182758846476310721155,33208084960996975358597,696981371668339547112164735785372838670984,51226667791301818895170499473796443311203940502141814580884108,3119749143249679667988829713037,169492229374514297495761654409570431635,3774812182263734004481471109817043555097599857241583929097174999544495,236971303337042981392003760,30506893262560675186564740404753074,464029343232691,464016995136180,3801475731665138357,36011575443127452578488,295006827147071980487455418,3909313615108518589,3909335605877945024,3909313611885720259,295010368921859365391839942,3909388382436471497,3909388382434505420,3909388385120891599,481642735678160,3909335605878338259,4017487970317316821,4017421996933460696,2720464469087761115,543190959207133,3909313615106945759,3909335605876372194,3549128999011889892,3549129003306857190,30108635455094245339880,3549129003307250410,3693384928871461612,327677014586094,48599969954175010198926722757527383761510369506033,538792912630515,538787543921397,464029343167222,538793987551991,3332927621004276472,3909388381899207417,3909388382436078331,3909388378676409085,32469800785501563269886,295010370038993982719668991,295010370147111172987040512,261158675986180504375538433,309521317409705596817257218,538793986896644,3549056431244456711,4269685152475919114,538792913154828,4269929250501571342,2416724942208124122881864774418,19797929617176841428231210399314709,4197618762345886488,253900693057180352771142425,3404994012745970460,3404994012746494751,551988125053729,309521021829217316309447460,309521021829358071515525925,393660598137638,2792522055609627432,2792522055609692971,3404848873453007661,3404862071351161648,3404848875600491315,3404994012746756917,26861179837989486637881,26861179837989486834492,340889142702909,393665700836158,2792563859868562239,464034445013824,3296967015183102786,2720464469087957828,2720363298985620295,280499716879306876570186571,297428516934245598341313356,3404994014356583247,3404994014357369682,4629973128034923348,227298716170479831587107672,2900529283439932251,2900529283439539038,2900529283439997793,4630107279459365730,2900458905568949093,2900458905568555879,1584749446703605406305039692651,2900458905031947118,3332927624225502064,3332804475701965681,3404862067592541043,3188689285478364021,3333066162691519351,2416674169685748197033971168122,3333066177724298108,3333066162690601854,3332927624226419585,3441027209422123906,4629977526081434501,20284846014734398791044142944170888,3404862071350637451,3404994014357566350,2900529274313126801,2900384138241258388,2900458905568818070,2900529274312995737,4017487970315482012,2792522048093434783,2720464454055375778,3296967015181267876,2792359320372523943,1862040760768021310176846820267,3441027207811511212,3440890868369666991,4629977527157011377,4629977526082483124,4629977527155176375,4629977527156224954,4017487967631127484,543192569820093,543192570934206,551988661924800,543220756853697,3441027209423041476,222465965343991384744145861,261155133346521670568653766,261155133526670053709984711,295005647204031185825706952,295005647204097173703242697,27747218096864454390730,295005056800169633320154059,37783111678449780798412,309521317409705588227322829,229723652944902799149249486,20771604159083880686265386021041105,309517479982482315373720530,309521907705524752689804243,309521907705524744099869652,309517775202462693835420629,309517775202445088764474326,309517775130387494726546391,37783219778036588032984,309521907741557939702281177,20771663611648759644268030440977371,309521907741557948292215772,309513052187373504032682973,309513052259448690256655326,309513052259448694551622623,309513052259431098070610912,309512757039468324679857121,3404994008987874276,3404994011135357926,3404994011135882216,3404994008987874282,3405128185109558251,3405128180814590956,3404835679313474543,3404848875601015793,265987294922175630145369074,265991427100947726281356275,212794558642941571084334068,265991427100947728428839925,251482546378114711788467190,268409573888082164520530935,268409573888073368427508728,262354761052225871796810749,17525487604537522976166258582238207]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1821437447123084898520909055444147458769577539683492347504384333327482481805236178970962600731701025357666709452327503076599142652409435547950804826575763157028164429282848604142839938149130554138835367387026090940438379047703791198485807861006509060868119078729475048806565838943790074747434314873121320116315963382708540860662591128927067880764071260714046079881863456677834374172733574238139703706546854434280806745961776735740706834435130712404652076784322047122886388689914383490398753438441422483284178219174766061193189653478490392567820274954845143563374397547403347448296941909089619302717119245406890384806072471661127688882787385105021300809216826764516130305094579506343285892065551251587332886485723604017120742108503975917121955450961164482673504858644980689769900565594383823173207991670543336298858103141086164705413970756341894380858658299921390028350675270831155428899994821237006130934974991050175781310504313465816416238901262753134413456155521701641312996440617385407997482790244633643882075963594736825138107487852790289054852129584989957805348730168355361046391134360423480280292541680318127742472233800651720147959314474781369032135536270787702590285463239596062462844762869644628224355660373386178612480677203381697097484569604896853195309746355890668719965177326433389381814432090443605151777834218057846504131889060356143340434793561501285773635482563853157593730970534076408512872198123484007332839392359769859987546476423125827797254915838087938667296499512173032359709064098345194561990569489053416824471521687742947025208656045160777960453623449576598826561251755202187498090315703300217234878426938803252235207248704703464104202518896673678248383067217232873548944743159264457869107059818660288133426121690424992917216525300730421821391977755364333044121644164526027087430550492242238762547390516515383669817313406507212492042156388903946467370628000707870444971358361757793930492452046443253450351260401773670865516038550132105392466093517096865782211023126311524785681333262114421625931483033398368474601726242647584202375004460191224940959349878582328334651588249353470646119497658914901128951442156208401427566524042324095775327249236782168466606663977276135150564813821516155481871847083034162516956747237969709533176368769120055208717518700904442186373426743524225761083101040550881340021473465688319382868419761360273904781637951396346436605894342214414187347750074081223095272757423815332630757868265932222382744390872843607866515830040862566399934025938489420136334915721263588543388272709046306390405069381469420418518178468442530253587677476373934390797847648070944817999735883623610931795355461867672237285288226853661440040769665890165331594963049288228453215803687905059395281586333649826476350519557001630760453007222603954787768206420856002455629423585088975940324529493790895420880064511324430231425832834104067731322939760188392149939444178351764375534414300091068705197437504160683590412863444444778596136437756055433468148444823335072709762217366275770660491431190065294441196472146410077635005697000128764248618086018367357192733448334389999132129444564375312028415069926115301504175252212548746746292990236682765341515494869896980291749707624286096970515412905162194885150074704698015401942141488160786209917953435744131830838215624644562510525159395322560854500293716833067328878076199202701916427606849894154795553734853836393768994828310919666926617981)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [27303343170230489756673,34831632582670418064386,267204780931709796950389765,267204780931648221076173832,552017923552265,552013628584970,552013628650507,552013626422284,4630252431102325773,552017921389582,285334240503034159461446671,4269929250499736593,516831403193362,4233759698275677203,4269929244057285653,4630221644776748054,4269863279802070040,4269788517574784025,2540322667446678554,2540322671741645852,2468265085219910686,3765220414042158112,2900529273775862818,2900529274312733733,2139341748600321390945778545705,2900384138240996396,2900458905031685167,24794892168196845515826,24794892297952102757428,24794892297939217593398,24794892297952102495288,223678138114639618760291387,223678138114762767283827774,223678138114762767284745281,280502669871779273676960834,251482546053851139497538627,280502669871783671723471940,2540322671742039109,3693261768534930503,3981522957050459208,3981509762910925897,2540126954376934476,223678138114762764062602319,27303361114260523234387,280502669871783687829599316,280502669691635288582141013,280501489100014571170837590,268413411711666180753929303,297427631382417280946877528,297428516934219210062247001,297428516826132819005355098,481642737185883,3981663682461054045,3981663689977640031,3981663682459219041,3981663689977246819,3981663689975411813,3945494130235159655,3945494157615576169,481642735613034,3945494137751352428,3945494157616559214,3945494137751417968,4017692487531312242,4017692479480083572,4017692487533474934,4017692479478248568,4017692487533147258,4017692476793894012,268409573888082166668014717,285334240503047360043431038,285332469507516692287599743,227304030166014491901703296,281713661005989285024019587,4143764709392561284,4143764709393020037,288967807336567047101920391,33945342142012089971849,230931693140413786476229772,230931693140550125918073999,3711348761387054224,4215751927169660049,269622632606972250363507860,302267762383909433500447893,3711348761386595478,3152834207538492568,3729294959841916057,3693261768534537371,25476885430105614927380589228995741,2416686261009979831313793168543,3188924607005865120,2416695927988831702742238639265,32173914188796843177124,267204780931709796948554919,262354761052225875018036396,538793986372781,3981454772028716207,3981632903649834161,4630239236962792626,3981454775249941683,3981454775251776694,538793985324215,262354761052225875019609276,180149575989614603318113473,538792911582403,538783247905988,4630239227298985157,4414040056906134726,4414004872534045895,327677015373001,327677014455499,327661982069965,30830738376838321070445464707151054,393665163965647,340888605832400,464033908143313,3981632903651669203,3981393199377560789,267204779508510738827097305,3981632892912415963,3981646117386990812,3981659301863240925,4630186457182516446,4630186459330000095,3981632903652062433,3981632896133641443,4017696910007612644,4630190858450253029,4017696894975227110,3981632896135476456,4630186444297614569,3909309213839209708,32025871844267962447085,30506893262559937262784987995092207,3909335605341074674,3909388385120826613,3909388385120433400,3909388381897635067,464035518756092,233961733657485314798940380381366465790,4629973121592472832,4629977519638983939,4629964325499450630,4629973128035972359,3909335605339501833,3909335602118276363,3909388385118860558,4630177648204592399,4630177661089494288,3765464512067810578,4017688098882204947,3765460114019464469,32173914188804359435544,26861684241140236858651,4197792511221314844,4630212847609853213,4197862859296879903,4197862853927253281,4197854075283453218,4197832090420262179,4197792495115187492,4197862859295962406,4630212839019918631,4197788097068676392,4450068853925098793,543207871755562,543207871952171,543220755543340,543207870641453,543220756657454,310712384565024142766683443,194651372802360576362460472,194651372802360576362198333,3981536154948089150,310712679785004512639497539,310712679712929322119509320,310712679785004508343481677,310712679784986916157437266,3909531332636325203,4630177654647829844,3909531339078776149,3332995813542212950,3333017807532864855,3333035391397410137,3333035376365024603,3333035391398720861,3333035376365942111,3405128181887939936,4630116081994839393,3909531336394421602,4630107283754333539,265991427100934532141823332,265991426992848141084931429,285334240503047353600980326,285334240394947768404555111,2476107382894164710101504374123,3333017803774768492,2900529273776125293,2900529283439801710,3333052994590618991,2900379739120743794,2900529272702121333,2900384137167254904,2900458903957943675,194651372802360575288456576,3441156977833555329,3441104198589953410,3044734649991181699,3296967002833040773,2468265085220173190,2468130931916420489,3333066177722987915,3693384924576101773,393660597941646,3224940212033041807,402469310051728,3333057393710478737,508035310171538,302267467199971058545210771,37783183744840985621908,2972668238117614997,3080825021809440150,3044796200899720599,2972668251002779033,2972595670350181787,2337513710559445538330243380637,288967807336567059718387102,3333035373143799199,252695900208876776013215138,252695900208876782455666085,3188920182920197543,3188920188289824169,3765464505623524779,3765464512065975725,3765323785583474094,4017666091199182256,4017666091201017266,4017666099254080948,4017666099254408630,4017666088514827704,4017666099252245946,4522139652303304123,3585298547746289084,144901349133823219849134191889670354368,3441156982128522689,3188933377059730882,3188924613448316355,3188933382429357509,3441152570391803335,3441152553747690953,3441152552137078219,3729418120178447821,4161763684406015439,4161781306925725136,3441134978205758930,3441134978204644820,3441134961561646550,3441126189897168343,3441134978205562329,3441134961562564059,3441134959951033821,4305949273708508638,4305958076243981791,2139414284150363155545570817505,2079920626715704056644019041763,2079920626715704008259601806820,278081128469113808173676007,297427630913880183925650921,1862017788374426322114429466092,309521021829217316309972463,309521021829217317921043954,2139411874859382312565744088564,2188929472002606168336065115638,227302258882196275537262073,261155132968157723046753786,279293744088092273029690876,34388009956585591944702,305885389176685902729721343]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 53770710281587389240568669569783833712109367971741003767987752996246777571816182705577626688012627461481676258511948632212251513771060579959376340406628608623444872262956131625119179629423405881567762680185496340910587288311542642939225996480697910465570471375238076224901991063326851045864514439956326633287631453978643198385474725130681817345459890358567220822850403567701484191545831358662130645972311936780603120496072940165023258082154816530354805569044018036610026141927183159870857987482618039711057368958467176168735918541797898902437037116820173616986658319956248410955855320569840366200607894326970771102683768182274464745189744371665437798273779413202495288071992795729307713161466231783497964094976205031391418404677587779364013447048226847070205251476737786009160081552565690727904102753586912495040567372759643556924264915825089420221148199195459105544659727239920084969547691266774408123681672620203321755741354397720555580435130232012900066905603724585698460517291145113942036437556254080055795358117841336652064992563311749404448369242377174104882023804006626277043502664249473834852546738948826173089117041331156013358847805754257481245033052360172102653032612519498528450316906808251241234850801488880593484450143015746354105429034895716011947847545125767900904098697073972898173196367629980310109365042261158687254810462259551757055837481889389592291354346624313114284176344027076230593768808031246440514547093184543814501076804346455286007877231792495046247182453954070259084549342437151084366866605447439409372778539695529222427104092844716455445566806515631118699935838110677972323307191621597909020438484232202641355768071252122052959353763925136032298585438866379007958779753708444575717042962147876100703856529268309709046441085270490038752640405332206955867296083646880647203771068497336854434814307617115274385398828782709558025997863642964585955505371034875103085561796208851364107084989157444971440967974116341311809411755845917389209571059241040135469684630402994922517311464110549784908338534855989082641046653914883785871952815477163410883862958256656404891117826153660474034291605941354499455083087976821194337549442172662373530171059134949576128672581201888387995010032285643570659678158201768928298836775508667389131206202035132184944738997015601277578778189367962300485955653658614638686628997718667199287505231011722475577546852974340286677648729042591560791846097735414707340936344950870401733737024421879259624923591943644623205589131598491933310692621200737878346320876268365286491099954183805450215993340223440210942514731982306920671359117495532857704237792762684900688086269884543378659494847305692481912208765763815612564149072256950986810188424686223400686221348808520700806258663903757941204426712415024062881764275013025907920620739410000254616404646393969619387137405583415212479140868624095689890828212413022397594437180068654758897144681077985306999349370123863659918244019587566170310470115913478494601020795030842012217092245454745572656146426182599015896792584418982876956874514446748370356269124078206434309236842312483386309668329665324488046613879937317025724018497247918844559595240888113774845867445952926214803138959253255760069261273575945640860506603475587778014863521083347744741602902991407696179219025930253221734818007714093090990010675361739575575979540972203450187529403826640395063047529650087916762796439078179624495063830336685566800710381096137732116798538101530258610952533351487973513446908490148643720629082572431958505835531080416640148925489867396952359895148875792858511227489600033352739320469557895803241461788267929711017989374064682693676340041305856269891013555515314958142963616221057699184689472775897190566911211614819588367639578133489305267631512509527794386350991283987993790244627798274843889258288457176876671625946312533876387465191449636638595728957866702814504112357897000596937214)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [222468621639056402794034689,1881862307326966142293371598346,30993413601521029019040277572728332,628617437096413976125208966921281306320816194844505614,253896560878381844193490449,253896560878381844193555988,295012731402221048802194967,261153657138559822728279579,309521022027578026697700893,19960169120815644304629995424495137,214000090081355298722166308,261148049256180663871878696,27303343091059478246954,166828499292906827820227497280958903851,261150115507762287208281644,143567333845580147722294597092966446643,2139339328387931393361793922616,24352170440183073257018,212689055726960237283932125160844867132,170160981231656687144048347234068346431,2060181287704068120257170519617,261158971134057100184598082,261158970233207414619780677,252571250087309975635224767052653672007,1733309505859761724858858747466,295012731600467404611925580,2139414284445511014554293712464,2139414284445529079530338072145,261149820359863701973775957,1203318877138182205433531314993798633633367,2535596211121753634608466638426,1393962747637560196879402538445858148464221,538787543922270,295009779653006064391698016,143566847107384297063343282104607061603,4269685152475919972,267204928253599367701542503,2139310312545325496947902658154,1214212565989171554516800363926843030124140,32470161141624292914798,295010370038774063212279409,261158969818808070590871154,1393942805972002060325963785051956774319738,28041321078955369510526,20771623968550035493797628031809152,2535598631334360073257549313666,2535603468218824695829374121603,3114405127674107913521499331880022392119996431629738915463,261146573588835516111664780,295010368723722972020094607,32468071220708540954259,288967954964510066754926228,35273904049691459270293,295005056259511152870307478,25476598186909184560250470242629272,295010370146974803480032922,3723985993964836054261940631196,32910720952708175345309,2139382852079269301783479727777,2079954477524385385892320917156,2535603467922793871793639012005,20771663609228546569633141534504615,2535603468218752640433017271976,34536322565486465267370,297429992673586770173769389,4269685152475920047,2178967919116730649118830900915,261147459050506075830662837,4522067079435597494,2535552680641041085551484876474,227316080436573298571631918611824424636,265991427100947724402308797,12982049528298380028404998834239173,19960030464274294592935722260117195,186104982232517322365671068917446620877,208701371739604289151116393565360371407,1916577303738237712725997696316850756925136,2178953410826303723212551108308,263305840349385802334265856792003996202949683781845141874427737816,4449939106989618905,298632867258570470497597148,265990098719082874792457953,20771623995146403237001125813040868,12489457272583550074175723276909843560140519141,309521021757291681923479270,2535603467923172352289665988328,35124870803259837331180,163513948826649093879038051512514000623,9946829340583293572720397065254828850918602481,2535523666421370264075031688949,284125609867331494414268152,309517479982480116350465785,30993413601521029019040276230551290,295009779743078053717391099,252682173885640734982846205,51427314098055787721128466931661778078496919439212970041063168,646562848184723229382256418636040301744085765556975363,16771336503528121457112771398541736318577948420,23854430621211252308024871951138868338791188093274972046436051932739450630,2972668238117615367,2416657242362676021826424551176,2972595670350182153,281707020430324315832629004,2069015164136825738991007260256073388799757,19797969277208054009418049148827408,5296681768098903785679976744574797786423638163599311419155,25476598186909184560250469437323029,19797810808779008123937548155893526,32322586938345965369113,126951497169917125697488933090860087067,5296681768098903785689946279061738313897143499707434579929,77099251882127617103898576995494902644801054095322,332092513105883,340888605997020,19148427029901353967754076120037341,11630806090119578036468827877898992914215842065940070970344430883159508249328702715570937488842073524810741864876513459922540558983772155,126291426966682051686297432451195975679]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 17260139170539261883531397351296349417711322929732428279470308337018798600086300399455499621185429447660795681153052798723288951492114469250160545617220359222712184884882108294907030671263827486497687138008497431475895180575469247628181961531703336794808813401855855565694086358724590327237950259628430335459531047264890356895565691194728176605268398248963781760884648605169065536353583290866533131920307863613915800698428156773774787660532275295561955364556589898418807863166661706208435838021322826861692467600386165867075726673003981776307320053011847666383644184268303241013016311063448216170437777461289413418584633028028996352677278774579063974871512745493188061572678828439836263817647224145740878349755385540198523517310006345018429265559499060794688716147230948810199538368420017822965388114764860145986902929131751252250111192978561655790478832090100605132155515746085319463622453417397638296293582760163024981308495978907484352673793560593525265706337622459183527568739253552348475501914816864292384538348749971669740186397425980416570642058575013971228003357068917340235486107925375219654256100984417872523944056102074159664501014280527677972965410166284020594148850928995499376928688437843306979796812594509052442667361831218042126714901475363868078517496030351851418719114987443589536967648383362194635764118245920904231395447369140480008920390995579269080578142655250732503683286021124958223145310697156101900231723889038507539038466544015266159004104953038395377227889916755049361803621172913486015143888988663996287037478988535233761414516007244940368356279341792258962411539657918886516399747717179739386718616442666582135133899573034625223867946119168217218459515014849224503470216559550916084179088067111951484399420229003437518861861998918907646804036938729962621005075374631680946241671091689783065896377435058109856349244831570355671001361267473719081153057020855229690236913077603771222449615475361631919463548146348110264584608340314042624127540267141464728767708544436298784872402834670330964008769490876178557708095455628421810732434620116214572582395847091581007872561925475870254737762833373465546847678876135786286945753309649877581948371714771103337362662457831830601746350199480782639664799933801319850273323112787117610119527921227376457072977571140516150227331349614637713608691671284750034507041506861531193469222694523482226871436610389830488252960301528438888365196690602195752261271066539116254341724091541014958468558785844606878996219853326916887634106280614124580634825591186841314086711814384959592495732621832402562026959887453749560929030297730970512964194666249332005245226740910226685984737735318803774986023733177995392842974063383190415617061630435810629100690059457554135192735857531330738387534266396860747800289135652370795231634422210721734291556917672811457194777997300276559231774812545232870842169959740095600994069104996011148662924175036448065368694200707260335508523315749037808297959915192807997851891715885579294853503835587603853467031550401002587829003036813186535167192808898564395295554175370706041505575945731740671820332984193659560373522067606166074870072248931207173144419939975470445900042564645036029)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [297428516934113639766046780,2060145016977928338897092753469,13738544073474069125600190647202798552849463456,1916587937562065323425029908475153155405987,3181657151070557093400666505395613943798712695295931874360537008355549,10385831768338971542009828029905128,3141197484412541467737323386101145200855138899098230004545159071971609,28558900509164714169729300489091362,3141197484412541467737323386101150518010550571713871475869210244463047,521920954671493655272548533931492334563951962624192909450576869002440209976815473068835907987439389948415]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 235060342941372613836262902585866936531581402996722446312912489647464102151346323779564357347185408627212251217875385787620106008406630691808310494664805449381451671126341058923796924933831344172798929628519169887401465752660097622350868629819625617908817716759986872481023031556233598593531147322362270121636715660591234948519268809956942874692254994912382778319564398411219188467954653891937921874007916772642511925141434139637623083333588790633033658446203337309847801039925495152354567318323839744019079181843494074300120830273951252476160250111857622935907370127586520089466106303149744274018569869009934639159220740547919238857380563637805120054486994878437649676883453446565089819447506041142572391485343843523736682839919062828121354314373456204135728902275676761701929707643745127191191196617654084291788646189923736226816158870167296895663932441283629128732133535804419388197683230845792277745664142707698340691579385056957701761866227789071300726989571834116156147474432533431860471326386360135355059462101489709419434074670703943025849994534293565264138769503837854296344734934259866494396407359869627298722113575987720040636298877972305048679449645440411290452188086754613164212415596683836229898248475574314033576468494919110212690294798746772639359280536528317597729659385581863994950413757121241975535276138115072297996957524805721562164572007502933388012461745664625702532592189814373765152000638047705282114705788119899862143146734638730297436155692140901551422865662893383424667810412287743906127921081970013947809019680072155650488341750323191751252585794430183301654628129842681562176887750269952592965645522384994554567180652511283555995102535626154848384813241399119325917679487769366678578812344171061445242281258143306125535609979073536350891658113228429246511956711638219491933843053919548264014232276377525820964227686735768680918106765897724533710503709189492913332133102420317358925033233663483934554286122405715497009427771699113342361378223535950877809051855904449397907076004612623796536844901109112115410556463333151478984513015043779831209032000930839746129432785540169294459821498147750207378779223878124770828060415943154315906687606653624810368647396104080816867746645914935174191537448809339689251471356771510606725020489794995022445747988872199074712201643610233514474759007888109210259193511514023170535025667796065372916972854289497443534729978168204112760849213730926697287202563717404777303187469258541763147288332141495446241063516168396310080127038092980971213011729285151131985606767252720561341192140761800312533624784213506014917993346017259957650108855052900730964630369502770766197594833052722490257087653310055140003444839882471478459770122572443132438892524717283913742567411760744495676629548157887652902569557139911089002512734104916685147329)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3723878399419406515654096599718,383446958546452815885903733654924951276262072643826904849824791286,2297877871589615669211180841719,2079954476638653215677201791736,295012731618629163450252040,28558900509164714133691718383450893,199944919295826933116353031431666814559202191668225185548147543570172764142410,3367337155829680722555200912204,261158232363391692902644557,27747831922914379166236754385320784,8600751939835201032889619040189268,28558900489821163078004112544545622,696981374021534855929304634939154931465057,28558900489821163078004110933932899,1203363411144443282389293368076417704147817,227302996751809671010335595,86603829964920094075601389447665867600396072926116,3261488774058326375249336189761343998271617116154303527916,309517479045548845933935599,3723878398829110705291095981040,5575845163399407196612639170314716949340797945,231608475156312531633116339083045351058030559167797004197919527861192588409855]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 35311367940749230261455207079208580336711367828297330171187883539282027469089996730584388060377756723788521899039067413365870944162111238247231124960310264134298467591737182142989439695282725860667590848040878069875287270171519238351058399399574274171850360473285656494810271637841439103383398237948082781939643711353085153373472050547413302989736096600151312955509248119150267293909798363446957081813577120100804773830162582526206603129291942435620872423628388483350951113827289802136826394751328609748258520890651763791789785602355798282585845058973164643410316957023799075248639442695846845533667757089559488432726559903976106138000986972629873797637787654587935920959383902448775539571773913043800655577213303838256292669661878983008193244732836419380200313663210479650212596659143204627959422644336502402245392235384270174858635881917658611365736273863244336404578633899752998101416348224874812010756714413718570903885073952207884719478787619640775881008617144663368194521278968015936461764624083648735230618086976793663387907649082975111026969018490738650320977670118904883147656648473606663302800941491250136608691059521805144886258291098287442314840608867522039370196152057259496117916978355488510781898448439871675817650075558748550522234474122510995672845073748507875165955119987274759058126703096245848484565808955398363778791090050552887890688318743555154716609255183446424289311041593468335227585133654758530872779977196526017151845609110300178569786287831405589346145863216471350499685679585029517236011915767570618502789686983992629895143323243417831632483485965936436849359079669819345322976192743742087535792565346638129844014708395431086529306594820576483623220150126855081588878150450165737338397593615685874046483968157949511277896325387862191913059038872372139341819923505222691563347644489818855874088035080743937259600747984685561244005927429486030131824926354702006620239824320681904011578043894530629315207077477957099044559174861588740453897662149909162992807133354460784061521172165816640517539190396210332122465329112370380839225938719209857155685187594906208405887324569008721371087092612591649102732742740639318649564234997063947384660929287890395331850285948015917535152302482912755760258227182502660620253936343944044567978386673671489129721613793028298061495796887661098646262176709899066928622439964908169352415160240127612605772159020504036622771856121429565436180636492825436398352545956266378462422183790582805826794276241576314702718888977188718817722153479503215895544535668264068100934672448223083976191242841499490723463329348313602090950374201119176978518619885385772197795384773109745459584063068593187807369817336882118147886174049394981587305857757318849627586162564168647394850972098981998523746591741955020429989848943412593803446096051988861833543912511983159625932222943443790407181732266914627916)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2535530924107241687664913038362,1257898213499792208667982183556,41291881779351986484238378157564042235017876126853,10304583310654611597380836070145158,1862040760769246302469631130760,3783299521305050677263134080137,137750454706977905481740853226391956353606583139469,19148912316904749350100104012774542,295012730825764712262679696,12488896484582947963293639652468517227410832531,229723652836768020453735572,227304325025605711818472597,139582773647307166123072249124260756808947792231578,215211524946524076824804507,4364990335613596728830167833987964686400248217827969645732,2535528504486444589916928031909,2535528504485831964019036929190,2179001769039679858728206482600,267203747914057069894876330,217232315640460636230267948399905933099277692249672090446931082692,15745219109466678000340734601351829875852983767,16345128396303115277497397570412831810623512147526595946676054567567146495]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1106474542310591174115291476689459186820315624195377084339252655256011787731166531801283297430410279873864328439602480793950256550681847670483839062405731030684296370089429663397953436194187851293319469759107869568757545710601022481372473365780200735823364313182118537238240075031506015176122933858487767750892897690484866832877660237046739486515751613265257581341935717230800073985085778481031323188397177312557267888858883061764085781798373496050867411394253121767014544005627317031906113531708301472855882757181124126790574360423487186768946986242044211290625261242007662569031843070823554412500113658956614525836714810983199494676896771222536252989023253907146664737886346501076389384184684624227918402846997590632493811846386794504053610463710650111939666242113864388781836319438313821446907773950463004109260590734280397047286328096637615699437495033557502376975230438501751201465723521024341821590401248911525018483207277898427057214353594283479700002563215874468084949646811346600128229574803210001345455790442394919221445412419020418755915394214217377915764781698069893597634448009148366154616009166181461196769548341241377851984108760752016884806861474601232629276245396106862488152665419249898569775031446818376878343413558158579865124987739104510455427053628333494865924005394327364683654168340234012726160278454423210143586881102822841954425011396101648881493453674779755238938819349286730486137494123298437300452835727290034658049201959566708876700448614037202861116218911087755640026657047653477006835487449402451618173034316421325297603443766369260367399404364253743367457533263583689423350975595771081976187160774896336721134291978135642185692195671098166416359611107835944748677482641118009162034195272639485260856388627971733550594799168349274520772270867270766949916833763714349912852944831385246563787338029900692737699826347707932931950500030612492561498804764208780819099808549295025517550120144061056212850299476251632466894665551468436818516711156766649587162775403060247998995470509605640245989490571692815860124008615320066051480098805934483997235507286011053995105408862658602224122651234070401641924569685355135123177188442095302349636694559830720831136337092142547347896946394282222123813319144908046453371139932325583118878900169760932420510310496771203426435027860815791734952077435718781494042897578458223729759847671438410029012631839971058002507566385294089833001761561863458694140718672977475854093022595626593867123829674030428474741360887616073412989516219188245566671259661827101511023471491012545567117711591618506859945790741180137146332786005365265503635765148073937452208177935279578208860100966439645490043298041964552624198173299880779192297460668788838310136813684522539202749135215113972665766548546296467321783740771776270523041793466354035512683365790685494213265528212849965252200757939195272)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [178940502614072778361290295,11419184925000570179506708031067646754269445819,215211524946524076824608450,3763492480381300654491941322436,227304324917462142935252678,3783414369405650210799482781383,2149291208982562845188321853133,223676071773181737152855760,28558900509164714133691707377106641,85080896402660028639841881043818790613,1366659066207492733503746379583384257019610,2436519902286258062873483034332,297427631382437072156180190,41291881779346669247706970647925392253135631072996,2079918205322091903617055211238,30505962323187913631267886192148199,85080409446566175342656931329540636401,143571390723706983691033610798794292980,2476107376105762890976389381941,303463109778391991545773919,3733781915305984538622388879212,309521907561303985727094638,288967364398536516628856687,278081128271184132114956144,363681417674922179877416327451848724285665609313656557152258932647,2060145019929479540642561933224,2535528505667036210634339336105,227296650639625908884225965,51428000841638843867324745512077585356824650499974674079170488,20365975771641299059039754670260155,16876549540894263308899413710618560,1328619228186388380266877085837905879646150,822207279377142393703076369439114132209613,3464754697250837101217389991947503106713494983383217754200327261536212,3179184777706134175465432170454,1328587320872917871394964495868968494186464,6277763291415858021922718490424619733043550244302649835519]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 70249277199802947059168138045155353473482794471124017934839603397672841026397256996029627813891583383322258539131505935225773753932659511199817938364562148315471845672922424890974364149861689572481456182700666586114605909199316140210230050817391560278288976670893689376283198994402803067538811844495470666823697905526608551130381084571553915528035192319309240631968999703244473834771539914690221689115007688005358801819282114081582702634759611030467669130347953150529754594853296555312377281522885383936839411596375072762727210314519819021115325468394697915819612544846977866151847072304993507151699601429148006606113326141029329698179679888090661134879597899051224029967507239038431604559809000154234288630818111713493525955520056827883141423962989260141479883873364530842922849427237195402429218721845106801870782197349268349211667991258381122924181413497589077598419408596518802764357012957862681727933208895176197773548409198725597489469464628381460978567678617800951324691883229002815769157671487171905349317052696615282019603101519966950569009854393456255839089667280718870963453503007878980534389481104634497894521827856341636547956248076289472997395305844934614493984122067213564980878120939270113178083374371657408698863444932243797261463132083121697772788415013094863076274939332081591483215045041411803438768926454371473525181436362355080298034309745622742106359175352176883327302301742162880386700753562406260237844937774060019246092068021880850678772602552125790404968794522718361479833187239328188711016290578193032356730028312255524779917756385918025033947460185091488789185973442058746915268092875343962493546246053778485128478276931008301598043395226946193375599322493789616587306935207558753219764567467408861357221742921688172305841849866340041004850267664933418266603582919855083254645298041152620888947683359592815997292916887840636661067571735140219736166153580160298823260968782906824667870861097884010430016433386131067897508231930462479054435134968657883862871582784462519600303996419868516596986243019394162945913738105792001833170208987105896033851118317431216389230263570267572779270573928299866330636148616258518900789968278035366251890809876668139688269484001130990276314406353019188802694375263356869436638405837823504059574293847779108462205516276688555351784048954116585273804097520176203899273129737328444005569719356339685577711070019093045345957905055616649318186230447957788607436275432069933408024515151789630073204848789918376798751452005252964701777820023360589580420067737810625424836495293076269309261095897345779839923168813516359263728730449619926758894365816742812424204751565282558278526726165247741387452978024426390275329073490347629353862312623637060953068954194291186502313224088244311301136152299078378545629627782235303994844363516838162515295176058289605605023375056221641415962353914450737305749588644749693027487613499439873860901262728560833444662227033120892645268874436760106769)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3496253383621626832231899873503,696982703249649489134168797501668012835043,696982703249649489134168797521465664585956,250273620558495683493511461,309521906696472113339318614,302263924560206647998693720,2179001770810855476200010039645,2416724941175538743136236749206,371192555685236804552666458980390225754481356928631197,2965793262138458401729378498731627659348801691710259105518614175203764,13363304328943167051595992222765309654085431060526188823082042841400525268,170157735154665437418877463789403128290,19482031767178800021992,227297536119247087384543722,199944919336299766221553043228156393393520450613323527267229241471890151457277,2243287588208154875174422536263480772411903]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 30405674822842194477735289989900894885522597319882862395811701029523213610284179601259807197748809562585497262416175718033374231271835502357841209401150971533856556430884478348029066874259438471775048416561591665268179590308192452076718572023462877179274726746793707080128403732269379788209100660217161417374423927334611707077151628827052200951665042955812969057772929073135314552725824437921108968072209798338263624952547413890136641810267348736926883778943598428730848275614048559474300425446693163434252717051955203928853131547293432975009158445415178175152699232010620856978421248427607141148492349891082974488869649401649069902601660100189209049912298817780409890318094487558730879469578024486773818207572366929575898513646420210899286289182428098886381421374967508669258910832890900537980272913500501286576376761942683487619058505851965669960065185434213133460279763860790340008055913907004760765720961912189492026633631460949624559376338105048544392342284751095841972829041314870251095091406155416295374336789531783173485336693101829461782324952362585305597176285161848597651875359477599958360814895572545459828215595567283294721094279469692595117041708862434354301121079493781957519830588317992020715928129592462495057305720992807906598069750303016162832493125905743193564289654882687618524083630073831282032530675788636227699462442557068946640165022718148185079739725190950236058505497719673855954379420639090458262820104071982278325103866051646008507479672027910314951454134212558925592863808666076341848610070298450958432795169871537115342107392957718612871606707402971638031389507507838339836149531952956879546450548375856615116081183464347148015123307708176246372565739807290624465812859990369132465375208863050318039472371616287371092168876040802791759465466627326737377016674986246910904292589120309790962127494749663467989822987128870945796066596628952111710918861717657487422125561131498835861800725377506226943404236521707462867037462814243721520724303240448893670578165680038993207683850854102325563721989477493044795596479893674472652946014348382186141765856938573346903510590730476889695650622280146413540694686926160766441751623052506148347623329708114023225955809682685932877884501545671903728642180342169591186974365358694514737706629596564292770629190683568928655808871617218243981432257386671037059723583757003763095771109793012455276628437768761456805723190342465191139539790510321143514836644468225903918129685833101570137145582377907334619671917632306275746804439494966781505391188375674517031329065015618554524488376917488689877361151006939556828768103911690767028872789930347334872738696486936196748046645283909974351697710529192148408452782872459449537920532101135237507399069643179848348125305979759395296347533599998735954303380585658712071411775766424258278656560753178504914602324663873531797932370350744696585884)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [5888093713785456937789395595372426417846927985,1247959625923871986751011308255,12576401373706770079071150592115502,1465890275757773586184419427185,2535530924109241540995827778453,2967249630211897281255038481938239539356974006219445814229,77379812537285981045015516,10176321190401167930884217849266311232301047478992050602982,42074838752450745760664797853096484539361838066911228705319956902821938175]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 25128606839329743322368205874450221104468573176693884570937617929406291551306801268608807391905468988565200660854175786106024192778785919835461664458589399469133935561797300736398366203574493234756493292723218726564134090835157413007136425552018008677385336124523910750511879808267649107385202775130602075749619452963619928958610819383950149869422980081140654298837911022562443189912250514274401641851543099244147046821400936623439401250281881730339804298334678878697383148112755360298056920520425297227428313830545234541968528816747939358758980561347356997174050254033298917588950979263735318711185988419010548520313715414726130671957841981430230375505677211286301022891446930343946966826069547928630293421471753332540937160471598667039814616416251146916758955608373491996824824248201019351958101355285287340844905903374949583619551115009776149181503753915400820254205440819193973589066614152383753820287089993677820966815905182591227629314574364680293263426796499326424496162763486398295717260041922919452333258261680818470049143452988848324376595000644282114238069212152718866617426940074730675207192800905667513222787270391600881918599054743230064583954637272512647924813120981090672670496941840099465149072608742591289004623314692460616256560882009956858072240510758526183198623787953975955901937205779545209948952729627772638387272951355008691602439118652774858063724511997606750712236435687956479036472204577007665586896397845055652033640625346804967327984760362729068999160094696329839679465775327446995876025967105920840154797159351794968456283257019715608477185455251529817403130058585591436691547124609462983602297792404508234009628369829720675696537291537672735704918118274820090869458050390117029039571807308777030133664587504261928760901810861669312517865771462311173661704325078778088282121627451829312184739209830585648974997727792157146357921986929224510533698982347554188497265347055470074850629775525714845572026793851770656095004454204535787764394967802044096174141862352977343575674446137499584042257886643820326004815814371152247425159366415673615762252959857191078488246271248892645831482746231767140743793367415809735345219418997252117106726309755407244107482578681955964230951818215398052941740747482683173303879317812862734108095843816864166113358866214289707095854535260665201594242982165753806134182036053872218284713412575151936743082585803738087312680459484541793912331458679643685695724107692486856243209915452452291385126104624852812155689525631942231951509765073035642005372954627210097460441864382021326399443769082022961136261373187247746624399162895608976794333904036677893685439253978512045686007901047149032154865821398439167295714440040019015981723300420587501543410397033651111196668831167526632321996056628377958737008273029961745660)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15416493375809273989673173392966707,338263095536451473278637375240959871095065671992001709,383170293469286284650026680444930552832836030652040382,480513044811856599053999381687391852821660453378826458155448419532,16771336503528364846031643914795314604437947611,2139414284444898456829077341407,4152078635728169402324518028775181258239076864975419737954483005998335,2967249630213146150208745550509242616650210909005237634359,338263096740800612997255634973613301188198371579839800,1096898475150220280503207230979682270593463392928289710176114989108347911337854463]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 23589839858936106558228055769547391260273255893835958796006975361355151711006230438585595418509838223514248771045038225812038170872325397954770091372482676884403465089158447133398744851591127826891954599954061488526061251058575781050102659132949829729113171103152998074330680130412552525026307005676116479105775056614982099158633875916250325173572975838979368761340020119270619468476155772452994850642032137696235028504523497829261134838157601688698864515396457540465151061439786951523652669344908096604151530011355806900373973575741959829428123269462605104761051952029119325713659495824748783515099784639649265815388473707089331916674470969705626524870977831915601101805240330266621559980392314870662982579532740808475952866805055326211812697240895299908026634744831929710581374545281952576531674264388921951035802690453708268114411505822748772275518929133589580015606210534311000187028768942495617512000178127450138009058732071265169833160749949090912047809742449192159941073158698083927370825637727762420128682433367006586485609917432153924253723446312320795381312519472582785380926877062904263282414721214332318837963617145981224695832384688765361644450866980859833120741102613714392629591542080873774084104990779800286498793978663908465514764310505154944718176938831156879143709147974390244338167987857356314045120423651399627679992938408705234975216597157995299317689600022637151448391714947139161707158111072031654275146867429788822887016106187539159646564878699357122826955978688857813324203879270034129947341718220324073309788022471668880461112866040688424985648815116793026659039702379221446841895512737857373610443773783457285043596290319445796990941672324740729057169782918839891693258891383608224335112898975697117389568171323142058558908492131912040868192204046817437538130324977675248369758827077430466132921958578180438060528928208057014980649341378275400107195801178129301758788197940456827308659588837237126079537047153309790175373918755003045472367226470059726439722164570628335466588457864989884646601552663477826890390029008237857339220795544409223921446727171720008397403602668746426725146741567826793601341330461986167437196703602795249059066791516826293696809993189314589366335596310976133887147087709634943877697917247904836656156865013590973920766801677679510597177497392286592795484190447223194140505578499475157718522442073002308933105181057137723113324211960495932272898954644194715051696287412039670483906084454965505966447708195999549968643723367339397831660842150612801215758164222329570853932721742093787747349031773763888070649863423040998062271792237425205316445680933817839526346044150377753901064875421562745037456742891835832322028400810721043577625687519489613149986903665767281991034828200069414447978505784142743820634210013879281668881006488260336144)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [25312216926780656087112893551404057758326032757206605489423880,28558900489821163023960917016102409,1862077030608663110708699842071,108725519896,297427630913871382464185882,222460947289065810165515804,696982703574168036743981425088598362342943,1862074615857860480610784921120,25914941313977884243052909261891338628819255849793150255547984,57850827002560726189649,3783299521305122719465619834457,28558900489821163060016111441397365,28558900489821163078034907997390454,696981373615817339210677008224256149931641,233955243335930953367348563525986174590,41291881779346669004288342424720346817975774791333,85080733846266708632088552369308714695,1862084287411306759111644628681,233957190397734095791747765663678088906,28558900526089675608296515554821839,1862084287410189730055487112913,210649694515107208985262328575380558218322902760380778847737923571,1881862310573683169057360005109,81488440516912331826547758967668107009205654571002,282921554708838226303338491,3387273556539072474077889087486,27747218061667197405183]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 38908898531207217878296585765063580686219183357074463971508257053947528797648234237016988649686447302874735925224402421242653285648069632705291427290429563487729942551059465465502722613560491918465918016513639469184329649401323773447402088466967234863995738660492721227637269472881508069690683964839636707861176063893195199746640779148074128211507704953876741358521129409505384939822355974303835666251964665353520944617556954095999369415773946735032529288302194712068648534404888920310957686661104917273214678057415973186810782518449010906026891665201404801073211496436791335862646946471061411893839135003004991760892857170254252168190936295027323708825552022879979480722140199298529539155851362324060712327648911804701014227015560675370569628612281423224798444229972039325115812894370389484581654409748363900182310389949504161345348177779388631988457300172484935857745651133566686282157230643337014268407100908942232911937061580072893570717521885265313453010762524162797192427346593820751885660255786837316487801479882556601150126873862197676160241017620618409888835578097221389349948530344608559457506408046433896765471229591054784220166754370557039802857305261130914556209438785012913770898997483667888698188206345224464950496324527366450614819083050349591513479410270083179407861633095244204877013667166428402268293018938648772315957568251235012672401966008757318371244201191471315302812158410405257057995991767706015360219417885674647829252236508754667392409033616581911326878106437072609362257904818919575257340040378640027165309314750824748260040993039794626912756784048018311371196889014436936066677290747830327001521125103183961867016243900225772123661082503891961304671732927566888284154297579347686645819054606201162200825424031059641288355698776719298558228675789490436979991004911230457574784499452596657999720975275598428198537370994180116812513677539802914228241371008752143102894639350649868401495809966920275602619839049945330981477083881697776337622445606937514071225044381281907037904361853113392824610267563189385010122469905752962218270139872078365306852016926746891586467557141705950325494199656583548656023678087131983738799115911023404854074552349523286833686102569318827000099913578341162579575028173753863403273046960099696405873107392895650174669635365276123520948444000468587647570136676711637543413649106963327131565446456009705088103964913092835868776534837435069592292790194237854647533842424966371386111846201074796549922511669134988798963705623853588695954792728795446471370277268428265767236461515120726466530545514131987676403570327456940805362312019369268698360205578787185999704595385966404891518195519540472063060071356272230672941425850367981925372092990305630614241630425095574827641302678724392837646916265809482203237198543066865913293960522619209508691220267144817456757082055948939880920414772365713912565866829366945434916747358944957660)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [30506011840789780536712614140758017,658863765047480833564429114803056401860611,1677034467512700373543152785162905922914309,2436547709794907636436384303110,27586226269962689858565979925825546,309521317193286483294439436,2535596206102581864704272386061,2535603468218554270910697523214,2198774960039219646396269217808,34536322565486463109141,170159196122080137613480484889288034328,295012731600537790536894489,3387157494051966757516339890209,144231542195280534395630971005241444393,17606389428134830858890051387443243,36454765969963087644717,4060590835221856577763650652206,866419994675248,309521317301526822622414897,9679155044045136116434819746128889754409289787,10142403245063541571758180453599294,28558900518836120690575755157489729,3486193907448872413047189719106,2139382849275256179978232547397,261155132914114519732602950,19482031696802539784263,17526081796417994928203347501467722,1608233626903297467582814786454922137379604383282338145745356553752995579499563096,1366659066207492733503746379576787187255385,44195406301972253376590956588629304582620078011680344722819163,696981373615817339214071695524770775615580,253901430926938898808391774,1257898213499503969488221259872,2060145019929479674795865426017,2060145019929353439854069303394,198285677884097350955354211,359219934272369068440066351045357329815572180147554404,3783443383182509027734415427687,281710119789571284071139432,3367337155829680722554127009897,19960030355466986186761991059458158,2535528504486714880661361870959,2535598623364970281461831846000,1039986664816476110624374850135957003094146,28188894899585663486084,170159196122080137612975870623984699525,696981374021416008849682349984063517509767,28558900489821163078034898870519944,940938405446855746217008318601,33751197367699541762222214712674443,5709671416650406979207696902906889940396296338,19797810808779007889715178863642774,19797771170528532677318195191367832,19797771156016109621097509833820314,696981374021534855929305049270319038744733,2139382853850444941256790132898,17525824338735171113240961443449005,2297877869816926798284115691694,696981374021416008845697781199944704379058,19797771156017880778713777266510003,2139382852374705366970240092340,128621779008942860494481291656733814726598719195321,85080409327713050205361769213288433850,261155132445660990427252925,646588792515158420909567342633931275787280998378260680,2139339329125873209517441566921,261158970233154638063093963,2535567196014909728527961311440,20771366353693719840076122569885916,309521021757291680311757021,309521021180690184077527262,2139382853850444818098602658017,295012141034357510748784867,2139382852079053137811956058343,3763491271455481050865130686696,8631661474948665881919332286806226122509584748165840259310,3549230175824267503,18596551996449538066676,144231623334843022827551643220410386679,2535596196657416474235917191416,295012730663685696769378558,34536232504480978454784,32468539656637070854405,85080409535697858466352200908467620103,19481311094466365245704,58588696765509108254987,84415795379338193840325076679113230606,1198462580962195445604309551376,2416720112407803767952223389972,78929295961323048859411079594142278494795546249498,2535528505666423584736448104731,170161468306633891232992272972762728732,5296855383898468566515554498640733554190554042025097578791,2139382853850444941243904969002,309521021829408666232441131,212794558606782999480813869,1128483881385618805554069287878209042692444519894796599,696978715322243508581787191930305257687354,380174945328244379479147906980710659333254964016925005,2535528504486444453575875578190,182568018140783022021822800,17526081815759922472238680201906513,309521022099644417903315283,17525824338742845138919611322616149,3109858921119466429900986960214,2139382853850480939254598355287,646566867894067042598560620510920602586122851692497241,20284588605422479766244762825148763,303476393019532904718551388,5709682289068445465075797019453562279489751392,143572607906006375960495949711672101220,34536322565478410045797,170161143213603510025399855116448647530,696982701302300471814699727166006836906352,28558890605644399850649522950130034,28558890605644399850649522949900659,11419342833299028947884925535744638070156740980,9679204061322215352511293220667277058555824513,268409573888073338362644866,454574999820965605759797635,213351479155282400882130539420792572299,9244779440161534910760419624682398889352559214151657867664,957874756465781101858724820616612526772784206997014932,85080896155065975563353879781588355478,3783299521305050712449117702555,613532320287132,696978713618273499355357021874203723975069,85080896432359708217188662077546973601,85080896363042316620249683705732286882,1916614522040920727313632339872769125566887,28041825482103433349546,2535603468218554270909085993387,2535603468216824822681478056364,261146278386880553826666925,265995560090341356329388463,261146278008532001342769586,309521021829217316310239667,2535562346144171509243148290487,2297877862733449157974850947514,2139339323665582940298316532156,2139339323665582931502223378878,2139341745502133229442694793665,70712140173986981326165926151765124126801114109200362042444235,579273852305409103520542171847436029429700557512341635129655577052,85080409565402373894641550811883784670,3387157494051966750932156598752,3387128480717757740762035603937,16714448743360997212434284463802850,3404862069740554725,3404994014357113320,4305962470803556841,3163444982058233094151339505561969951222295626184776927722,2972677039846902251,319167042945930021203921388,14168612792238378764784,21990050276291109505525,265994672646913230212188662,28927161102461859154423,295012729708867590521506296,27156814112127991040505,32469494366986883975674,34241048387993196055035,120906750159906395529333247]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 13199077727485200376731907739055718669404503012383257735915065792016861734678485834800814852994583025831821559705910801453891601180686921017678660003063113586649033957041533002667469225027974369302161817587509148594134947394874992094002337677961565622020391418589691330597928890246373576366393376340848960343516830695900293776985794135118548354379531774862791429033634880475439090451068804156846140919903916883747819978513543113184619198817809467512246100722172692248857056968871540826150241983776167479422916795252703934498787633476513122182462989763745110894100044186929051072046953125397068373003081302462074499083313630426511065494518604788655549784956610748821017005465791425449694378515546595387519424647218157423073421462037375580418152766516061526760378127773394922980218985729953014616551712696030967817295856494124669942288616657785609370366074681340231556594505100499774740817917281686479980233890597450266710188092695017944913316076989768644082553331773674320431508412170562728677950213057750456763820690468838448122086836506122522274297226682158220805174603256211219641551541245290548530650242064516971922319881099207629987721597153812706074069417379875839197958910507611902373728813756590275172276054122527485497361394531618155868811440524508189596792363037419209658979101264965119250132189110822304286177447985093374893990093579689913142896234361317417060085576297330634428179636976095787139616131257678873599674261969751517145195485059427002576515412151478028297054736922175168352377862207789822430144596440388027276315502053751240273289192737581246049053143250547696971045280010714103829910295169498062788574138919742017057618862195922229569078148242382525072388030561994392479926669066750618940731175062320380031401697498399716324816123716143514390301816716396838608858996160647950235264225247673937854835336349718596393669402153413439568838771866565729040962178094052243647014743962251128959490001060667138108217927607650380024827933518659028822975234606528059981281468682945091285160580765659105064224171378543122003514950448312994489798153193295191518881890483799935323573933406697253124596866466845171333327671344811386946461798120545228009034846825146409412356627230280319480628566576643543484614026718286141285403804322589682389048374876979369148334325901697242129968952306683843105389328737693883955837450792154319747526414373145878602569877907767914617257150072761912780960122443189205139789684480937886152666041513193854927677365156448780374098999568638768461636631830902220596423525167645444679346565531695457213008040543889646268821955733662485895516123690214459103881923233212001487031186027241262252540160113225222923235553146839117364519288898677845925627625904789217245785392753826386762497451126452283368766451218203443877951733483653783284495484939492054871029689966032224646740740098287040267769399975267223453377062071759321026277471152225841714747297282143017449898453562381958889263063115660505869561228026945091773602217155521323893948078303026791551682859284832042628577192293823110052553025783006207302126559826718932566659131192962170627344929401796895368004233486161743753755375513528449986346225862569538388561690289243063234028464213922990317385154889888385881106975837830830869223102591633014129922741777525167387652939479715152028804943650479317492876797517465985613802420112387761522416776036423575784006966725594899126387088691102013026705127376756645611309646)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [265983899748374183834044928,14758908595999746705926,36012007788691680152071,215211524550057768519092744,5394722566944134282478522925233971561508477084099756345865,37782895303323702413834,37783165730425295489547,22286135026951052511756,3723869933544035845960016644621,295006827147074182463670798,295010368921936332549573136,261158970233192013135497745,3723874771755891354516119669266,454574852319145377717307923,1881881654272096603468232804887,411052636774753270959327768,413470488450011326329342489,265981981647278481251650079,253904972629681872006564384,261158970269229623964289569,253896560373899528607058466,1465890275609551053671992543779,227304325025471571130567204,1822460527368811834259684084261,2535513989996182022297066818086,1822460518218109837004176771623,2476039666224727578467227290152,268403669200385184256379433,261149819783396355015100970,413471373767621662277945899,309521315283707463119882796,222464193916022786269399597,309517478252862543549975086,222465965307826231103474223,3723985993964836027870440344112,3387146615047755792563785484849,3723985993964836091648558123570,3387146615047755792576671959603,2535603467923406563660082727476,1257898213499540007081870248501,2436527156283483226676721895990,3109852877228238113106425727543,3763488853161210035821708495416,2812711000025158366473415707193,2535598628087192530390775515706,2297844012811094458693144169019,3723878398533908750318340196924,3783375683778881983151152417341,1267801729533547841065360968254,37967368943821935445743923859708852555718590881857287160777283,3367459261470054914375728941636,3486192700884326153643471718981,2139414281789306021509197711942,28559781940611000341638938524404295,10385792160306327950535919768586824,25070326067007295435862680506354249,9817835173803248191738478056163914,23123214749892437849155330336508491,28558890586300848794992708804332108,27748544975167638985794910595893837,22717893338930337202840706654816846,10385831803404314159293547470015055,28559227342262408222011327688755792,20771604146999492466574563649800785,30831451421832417063107173733517906,15497008931874649060930056977271379,26043852017422370636793523790072404,85080734133473633892225028234083617365,17525953113526168670173089348995670,85080409565396324542186070927821392471,146889511369403379688679748809947761240,2047223800130499284337253994523660445862489,84415389731118311823644582324145375835,80425758533430589018134332803845343836,85080733846231645060448787113307687517,249922448552422044208484159472370600542,126951497169946143606652629514202171999,85080896155065975120127592458498132576,166828499292906827820281540474875923041,85080734083962077540762162490191432290,12489457272583550074175723276909861153400474211,1176138825676867330785133067982715604191852,16771336503527796889041511400633962336591039085,1181524187789909565274829165110598243502702,15700900757927595275205235797941139492991421039,374185711038490499711647241252138539286694182485674609,338263096740800614992152383281064416997314696204175986,263311665499796236423063917529559291582270272306556552180916472438,421281308524963200079555699928989156367661002408777019783423380109,34536322565486464944783,855424878398097,81484336727840998954900377937368416944176033778343,59621714433636843145896,59621786596798494788265,4090301396164705704361229634218,111947926187,105503967916,873017064442541,881813157464751,59769360522993985800881,31878153758902320122546,32765308862096431925941,186196418318654434160691894,211586223082941356891851448,37780733498543997504186,21842746636452204694204,379621450313938518376630973,43392476766168379277783987383635978063427856799493264616377025,303472260372298475667933891,285339111073832814094207685,309517478252838351339834055,2476146051696853665834601433801,261155133040171328833473227,297410510623926146120338125,222456519457936985014422223,222464193483615634893589201,10385237520851749567098264539155155,2979411472317904168340163107644737354569902766017864949306635500047061,1267796893830773849479407356631,1198462580962231474401328515801,2149217459489114976323237366491,186766919199930102154062224684907023068,20771366446786321243175550312139486,80426731950412056162511819416334289631,5122633426544356691014638509350000083272514280316097671690948994058977,10142353727461674522191672728603363,9817855000187427831535869195471589,10385792160306032874743317551565543,14136461715668630917533726234755825788448775772357812768030919331781462760,1203382021391119100291639982768276772768494,10304424831359697510227923646302959,295005056259649692946287345,27666464563740175296339029747747570,1053679842546887887496870159776635170196754702405651193,64284387733541290009522179305273311974866540075550400120507132,28558900509164714133658722028538621,297428516934245581159385854,2416686261895964027211686234880,295010369642650810051087108,309521317301386068491062021,295005647204031172940548879,51427338767647690805914857017035160892226357274117577949104924,2535528504485291532071268731677,3387157493904302706545837001502,2535528504485832034396907981599,170161143659307871615044882826491808544,9946829341247988720058309941968798556655373124,1043069854330617871437665017062820096177722645390092654762581913438987794972379649322672114521,948683696300758378889134579119069903071410719081117421165672669752436079699872623,115805894361272512017595860943193384663235316813450670442823684392521036123001,282920816586862700989270906,10883972486082852686502793218097122847910480774,294999743326995349807451016,2139311517338515957516159863689,2476167837747515523350016707466,2060145016977928484033164495755,294999743092821363323718541,46408252716072062080319375641638059791135080893327,1238086333625235969100424727442,91884855868920124072414100,84416120086069619604328332739973499799,33832327020620519832999479015525274,10680929328265796131373230795450405353511725804326403551969253377632117469874075764131233968606112,309521020099782282841574305,33945450215193973836706,20771049448292494523170558873226150,562758883735255790927723546573799581756056374625618867,4610120775559215439279246030349017221609361513925420305341,421271867126348220678167668484467631581826010107798648248309566446,2535378580268996095571789663217,990435453803832200587188161522,15543159546112870034710865266059667520290238705726010342412367292644382052226714651647]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 493870985503402880138274164703008786382672415895214652193694497029886504724373416021502401252188036252853556428788545321666569707313622577251745635839808418335619659231788759061298611883787594402557942967738730829963447835496579213447399592521914437436729318594546037531914677141196197642231120928278531086113522067935122524612538453019493354806359314819022682185373295575303749458322640939447650640202391019424959616842399550708520408479385410838849286947445134030123628767771054664503487259840282132220804197208173405864724472642800223295221437063025374830955772304204011639965933692755498782548101923826569373734071330791100277559030358343908816062308152713680846548716600990794935220136092328511480456000177982211545300102183314873563016574548733547111869327208905959216883312956855155796049844510171606106398743359431424921524242162084534069795217500817506321406239845819954370371314280125841921533188457123767718354169461515763529740502345559655382983440539245938448477308020738857378768749106997146900602506903596587497272703947167676298785130363824132192812656051953516049196550176104869660080962133032382550034359670836153291353729857700700610441488581051781536631607997002838554743763260028273016495697156157295575134276891185413112490877839118873988827681862772974989695312754600043336156186495019094954544190637198323587323579100375837264166602138291885052564987493751342788092953677680230481930215206557524074733944707797424177505342631119433510206724124129218508126480831873370078460979122647521239336855189993778522697688552821634563381513170713700482093938593061852244167737368304561102875602812904581321701805079576609894710415628938887870424399916211431403611881282466010215704166837196298185757911849256836261765328204696806331887306321029079777783264634315455438795669396478364282517082609942896992174323220566715461619006137276989035720298230574991644750360312345631410849762027563520039417254107102237390544369792200566217513574093869929908721333679905034065478527406047569041624929680568876973203331175247424100006818569925107280862956943545141214257354510875146847084046317901264176644010121749149040441305606423708340162198811247977799414031319949024293426245333928135699949578040486428095033153353441322362609699308297263428103681770132450331427967477183443212669976644731671491538464631840137262095744918949878423140069465139335762585118747575944850634368367609061337429717256998374383118763781853872074579967992830654189847547189102077836426869189102992532846426607790625463348449620992982895423515667425940804034885652721302122428892363759886396841447225715399652886565612104520351098508299714367107139571668786138465941250328559079998830932147600854153257904484093866499822908938965563452027796187897955273780405936937515475261918732027457655660501097791153700492579309648755910641409511693662514426507170786241133048919281031422603873847466571738176382510851455980972686382355785176588338310294880107946849295309762870781543542052133627058146327474660094948402400164418087057207364805047220435945542542538735420514665636885508515053360296674644429125649681646886398019648461242138499447118205141303796479393770317798381239159274138418243740338822132605313445886020175406701919410977627352063816259658826599864720841606710456731156970406990042625531068634728319234791408963191393528230226194735374771436391837137947840922693930630264937450124566666958459879449302942032075525820932081848136166285880860273917304906115362743704126)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1128465244563435613391245058686224610120783494052924488,295010370146974807775398985,36453955102086224301184,84416120086069619604310258960319696040,2925363216571465926062444965188254999636444951759440714283787668245692,17710387660987414498666,273241439523078646429666669,128624097981519265922258109448342886109845741784432,2654280067161604426718857284978,1119215073272769220422869863796,295009041476857592047619491,2416744296533159288207684816292,227296355059295987581734315,278079799997469449261698476,2771051284115464660102264134743274394669546017005723110875,2198831785457429230917679336924,155537363788557405020429339067459063262,121360105627731644176823565929517436901800067675244899821046912943698637786532140600970731,243560388606651766123005910009170064269718892334261393416080346623]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 8383657172119099820901312221405875229901374324175873289508361305957609017725349076420173718006139460612513885470338409720657969827829043035155853813196548411135207362079714897024821038566783605256519869504361798964352780004821936917066998093920312469146597989016553741281697573057673476196248855202962121356851713003674501662423549445177080643188799336382226526685037768594671436497104570878399071229124755384009990389283372850374065770078491727715553932386397255503942222052979963068928514469803373331726496303030082613525714190056221724621676448151541717101889003743210162663563341902934183461063444634988093752493168620977476438352765986154938700942010417468448523690723831264122641688263856125629937535173035455303640410625623336183698208803958742454636524899412845737719093508650239906109184797696870131385267593368559174155195016906435807722155359736628369055896011005962948320273848439131373607764499846940038227740030703440912534622517896073448787958511013348891852535962024833918329881297296081743276002611422672667235817690551731483062048627692283613537608612362449156408929625538762411869259355243511529406848777772756343209602152318152418523114782067500071083230132037024130986246350244333077025714657587164435330482795277332934033600653381725074420318274664678952382962061124966757569599429549765745679360079752435312084149529555052864503179547998390447046828155338525128722229488803455703656500260010074424550177276950319824309573707717032544192563790561135581182914139439514981397722002277089780488587620102427432051866254658123683153836973084687168029274052336667265386908559855197748063310208906534458160925022300281928266424817500505254963324482843387554291066442406894169970683539357164793811416490959174621280182056228621167399662610866734242170969420280081802221975970231633165694918602248192215416990457551721909326496123667305423235332464479024344302700292455785333668587287124954583596534103589956235991818845908487478132218651645879080911906007522680481510389780001862072081438400014839702208335650045994968872585469346462873407141932376727574437450288417358306083747374683899855171447538600653052401395652559053373424656043437215621934381502382229373836179129334678113621050069381368667956133340630245809073170149242942693694986460513439921635386998550838490209853756149735722881607031489899208789793098168072933457383676632466334339806828377590345113692856751273867360378698028421674851656452670830518089601184152379713137920520014620983879073594758113962454862455368400721809046142168462819981597073691826673392401792380077171814205236312031095621147514829865426749765888618460646361001387194697814787235904412013408390008584009091039307065318727945248149562320279082595042790838525916699392640082482236228050623727700392457791833144034221998333423580117572927678132708567902850792)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1941288267277288304177781952093,2771051284115464616543462712871581239611788651618831355508,1832367668261582994059498638967,1339496299578436233903888876517266375560824,696982702843496172789981111226475985129166,85080896402647935396644543494500568785,2771051288500638621673518161723652041436543121360157069171,525619979145079,6130631732987143330545345278175324598313165420246395047811,473909547856602555566313348,5321162780982571617272004788010437594013523359877627826124,2967249630212566330833583754307562687975140068203614883836,5709671410666933460969606270585544211870568447]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 89814035799256042617010726472696864779618282250901370335450804506350069516206786530165668677276206540794352155613271577703071939892514683027908983093024822162968079020017215177945704708285122448770547292126749312367616484866746633561333447100500270865974396970729361585276215337002833782252679021018395485301786659166927941103179905074246157576302231475998187200743273554513875905542037349280553655868069252051118582800453791900519337362039234402676842524374450738969798996173333067180074402809055310911580011803764421757573654350012053908796509188338766795753909015315232371594436017483067197789358620805705951289157621731057475138299141582897285523436527817783060159193850903751806005905993046831497049510293625958084884005637734620721582011725312248922837608253080992263022624299984217462306001353736021051117159250525099391320042573234776659504592803109130756397618765363150144971865074755349301207171647009331103503556462209812218371826377077917410021436827642181628468930543345528440001652012250318530135936387140331527292413736527976386584019050490704395009464180445465413284628394450206253035067870754002505393680724246749696967881629424324468588015647288035235858243190072904592845723055160355962279007626152858822564938925498868592223197250788871836570639344704668333852817161500912794965414010591591313813335102835080623115461509637732702121850201667442451533477637276546310886522148014036347037950235096181062865159993051277886873446537487589040313337923718607765738167413182915797875542263204070617891925544801716387700077917382029353438011776689849126662314629228929980834451203719475882872978906063243322679469483172109446049036383554204977726939358951218672843208435194206852533342336901139148508428400353980241863636464813310892094860917990026104714436125324895798766356937031203072383329847859010825645554053536318378640735188402176420855032336748701425528552841924233710001355216649418143470807803904011398610850958301257221253126496871600220375264875579069037612461959574302939154915542191957289120141698928597373303567809895409305827225374640146924088809614927469224866403770959493053756209137530837623641230106591404739188159679452257396907259371656903184820927511791731808763694467287899660916901670137571790145520437505292101513029840431634279394400546434067298129108643356855271447670590427001610937322610490047020458947839778965736899878456732822998882595203278634172805738723876996919710273140591997913899210628223139541441360079376356660917105037316420288678186059797787823401018221883617642676637707049676909888207816268068994436955196373020331496399772916816753574522520115715754993264246055610655758447945395444833933561668665026039197119821518158977201910224119730663457160645635858546333714977585070600349355330059452463832027245610434726054478466928331579105525216655277)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [18300971765495556886689,338263096205501051823909744564108489261127656161071342,1862014153184009048573556347120,10304702164987346168193954175963380,279280165302692056745267448,100367099473929917360499226163857215803,288967807390610255246840124,209004190153984344288633688819443343796649742058259645967137952100,2178924390703026279816122225012,2178924390703026279816122225015,15542989097440544386296621375975772853156051231655134299952791666411741188271177650558,261155132878085723250512255,212782898895321977332224388,3763491271455138766296455205265,149924512308105381229777305,210647283789188948124977355154262657006236448450801634030003868093,152342363298803099098304970,28640030157249989430477396732694990,19797493857451737310724619433824719,4129908220029492986305797837264,4129916686052077215054167691729,85506945173990494226147525361548802536444427391448,227296650639581918755443162,37766182968137216292262377169924307284793452865139238798938623]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2949900563605107898388351622383551552088527035004219926727558229776762034502276798238746932902981312009812974430230632659947007756515624090974992068165686663825477457950098080771013381699398170467682518797180084760978616255109074950697159653027379364568815808754491778275177813572490882291744202475111073324769502928619717206348866866978198646478542854244321552221464009097258314280569124816466317175624421961180548371567887995524706856501803640554445562327858416169511289788099836276865260706284203537980132660888052446921395071058537461387764628251323969629031734022814838185122607057803820843053234895532802682211557504737239760062402202614868731419077433214880953670518980178287352722537073842889498704382619364715545075333158002924599877295048094010077459464803884091636413766686562866665760710097889817324595612201149723793396277513066652275970165069731220820339164432042732634849127472319180042736349478903901425788551271555091937086606587330802420722349481943040723615256595774771141983471483609759664096700502970086701988116929475115832201747057996367578739749710623011765783335889248279945345164785894935519709071771239243889062235486887851441466095349362453356336802499690153564426524445165566120368363067734002491122568206999217303176541682119136040769886035386210098729239017250931721219693075144245711291404175596552735292083727310378864579487982339740727615871147199267400488189380972464653490527031652473402839579907957592431074628901909635171182662990416785882313938039196529067223565996134434221134345527712794922600601393193837901408497515853305801442135254448751105897069237515041602983238306017387335414005415267517601901707041670709396118239793601624599374234975463344868125163477278544283200244051560580205092820818951039280383687878901505458781802993613185255877730640296759307656255597941751773276614584440330943036646717498594620488156155383621084083040254838364258999849188602255641831576792701614502657287232014334406310568099671392327659560647148557994510229712690895297383238644881291872439350379014464354789820196405155831773031614742222587708005217361806519156029415058877331766348699280389218288303369038680224673988724397285021915405085448670809826848259162334113916600324466624227954551848029163645536087200107632914750795109606351815869385278947384803420207152888587384787784986097332043347218669045003587261599224616824651000337844099327485874330082727748290664618006625679437778326482910250023958605045988532001809099283058632854637403433656955253108434158279008400881927655929734169046839623315039924503283716781880890721197370769096100829485847991558263270121200479097406396423259290580182227030702410632931490111887150889599336350951550565674145667225099473338709712911089460379752395713981571751323037292001403756047704437835849546417741167002718679192352348220861531104041668891944831272883026525933791990042490847763688)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [14026020290855036286434810076413214863268155597027190748706928677670539910,25713779759422479019140494068921977988114990901368979389338340,23123214749892438353622262155465454,25714074037488671722796024648728405806527298734485935202161515,295010369642523277441127277,2753332193642307786440767525821,309521022099574049157305336,1725640651963200931806609272134687152419158715066397366788096264688639]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 19879022430522812726642444978949555571988687359081709997612291812824165514772379693337603385571312975786714124615993380184745300011729544629343599157795006195505277032209329561322560551766122638712780634269047760913196080006935260593211052402993699081015121575667693322529520948920807436630579753997349650207402821798055085816692032415014200505672096999024056628439631778560133700846545836072530918301622868057146521705986197840792654001797918540020776024734342085964546323407411606907437546302747148991655179936022734104035898478507807255865451258085190395938611303012556470959213980201403383960898639907171440994220771046025361602203487502161531383801897184187144582149081952303376626849223759670547643945123935602550989439854535297984845233874205844390897859211704625442113877353022868071076822188171983186256589814285361317057955293512734277203948268394591447468914271147469521616263597938384072507993201383525325609076988726339567730971620392902895477323170499185748500966665149897229640516760643255004199267098319401617888263056228588569884825285183046728085589429029283384108581369289464278429909521459967748581090687306532275148462650772611925874533799202829687097849793367914873799060187322563363479618913877034071750469986550716686812307262016414938504388517582329603495290054484971764993730614159578530732396443729931710483228395219155023620692722125078167008666036168636481345361284092220509455967491514716083839225420183819541232789693711244498870421571656162051500615840933485409623981883722399839142386081703595980782050076397816120059654746334201443759810159380628229464575772528071485343707902472538956206292913548583427177914867603408339187573591746159539953143446081415889465192471709319851670600760885326687008970313744291934467797962351652065585206391526700462259603580626019175619311229259694136565033920778221326169208945648052784662685222468081341495149543953659320290517031523468324324918457045626876641317909057344573324827266515189345162033836269483010604085887137631991049039412532341349008150689604039855065221663656030419477490273921446012329934676528336704112030594061047630354726990449763961581667563901418949520731582520597323792986118146885170434265932161898468690470820231821246549827136988744957377759665085158412652959626550098131922346930130615863434254264474943415300419937464448826512401717213474319969723251779220588544979630149853961297537221727006312703417907762844902205627870124391617691702093746817264093784232270030276868310713446870656943596789261792419888588743355508143054425448433636556587594169919472025189144623578244826458897554741240777080299852466439033298080495012331296229491525345707546837838277698883809226945527893851448024528796215381983932140454954503790513005730158270535165169855200404729659837416327837598649)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [68298005794083119439361260347000563501426322509430640572191753,383165177098251561258591045130002016269519353853433180,3065329344827314173634490562410874742522585045545020478856,338263095536407914477215503547804813355716882632988072,309517479477894423046936022,2771051288499969572094972889354328892818395075973520741883,124239058483274987646810723649495907920498260334079]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 11662010280617965914588890858164078771191882155938177455458017049172814417031417482401822156925969694002412137276472193631074498472968434861896374898295607449679883359518442797045619334645847830772529459489532176175701371053318623029087563648614864091619062729499920124466357512783263356807966794936164347280747453782000973735345516125943164462019100978589820463658874423116420360573756003113702189655617554148564510405748361616285698203879166182365744236877821642814283173525145993486803787995286016833282384369651747736548291369856533467115475201850374582302861221194600277330484557857386666584068946840581474397327482580529840575197277431296055421989178695950503919376533923026327750008440533631540600523835848671292148642835075010014134075583416029158577175283237652747998264226157724478971975507038886026966963448780507624179975141567105527021669309272681721290360583011935961556025729933224201697643843399386030617442306388992577704564669711752729399155223596049531369059275518488424430071754079287023711150805586591058288358595945944409502324493558130118031286733808436610532220981757130289714900621041469846495388597413304305734246913668983006163161695069503141718534655769345531741743641982338779675530826273634761731036726791248985510410092011874038263064118163830310164324926861850529894750406999345984799727134289334785626852025903647076614028332404998984062714698194138859983773298738945319558589548392458370529680973581613176431643277692520328006452916734229936348407908295603527538170633587561625391018300623812269111992167276375263805603415099425906036387163960637602303056578471129317782965875429300665354529225016151108698478225271618156909495754305165554895797471449072959874336758750102558894255051980788117303652977205369735921680114694556343103810762068704861835833724905504961088576893150606922639093507110566582356943994181989819846605967238849099852705502739362373313106556730003693836680799385760791678787204676779623041994336446126046456315479670537418580520324863542659540311575228792851112901775748208181313455618646215778402670764667866604306085739328756350106542562471793078862467362529122042343624040561143413786573509010451675857898573521021073879762848428062874959041343491152139305905433724707477945274543265154738197825410951055841866401200363109979575294596241671077471649288818059377794174530980211272966858237362922786694196308353291827710646809743224115070097999833932711747491607703815301383842536657816315176794263736295994867545619122794787803769244797833357741103410211172011719210432930879508788148543145954140574534027273395758789254700943155888514767233862251987110000988624536418240843738405344583851041257726547001322072090931724695472382655317936530146270257479932617972121972962170614300772298374790498169994393035932908592966606648753913685305806252)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [41291881779346669004288342424720364834573307532836,691528879971508937412630708768822911063589,15255103678543313638742456420062008920461071910,426769706041897716916344361,2535596206102617946289123776042,295005055827251350549714480,3089849273482372739063424862369999345918717481092890678840,227305209928726561501763217,338263096740718941906124620282510851174120490793359048,2139382853850444941245515847372,2574885556608562741188019930819834997586520198233043222690077637793493,28558900518836120690606541483464438,144231055348126614515351614927445710598,166464933402598347515408202802358538791820655817180582974021359201051306546966,10142403245063246333712832389961554,2198811229291168968606778939275,6277475921097719254334836050733505754399121629926832658427,222457109357386601415333885,67236212361556795472940628493887400276882856105983]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 41286125852412809098300438862527075621740576686749708443104175263101596745748800422766648428453765297509720124620716381155573351631247349195460237735404610183403321330736441889504548588240946952249951918387034826140461760500784885479434101526355032904648635127009766762821612644516699962333947486915566717789362341489591626214256759992389201349888963429248585365211102638659989306890803443061413411151546636594130305366908554565937917509090559094824104739795346584747625060744553047855978435974634014742288025906114988424794989146752349761576189813957788221004912108932695465051719235560726207407828791882538740321145806203055301088576897087899872684307690411277344104127759835483428268374985475459123525276995796983778081213901953229770438047489199300524701762132589591780851059648534662647268884995928826843484948945546281691511397095186029994252446286257014991189684360372665335479722432495644786586759053422087624739215322507966723406810342213571188400978904554034020081973558266190521248699874445566521148376403806376698909164274089444812738087171698342781987811643141028169732545459348474659414160018499737384286681010755211316163850997409914807590767459452940138029272431779428135062749981422347628619710969437583505205045292332063454499447219632253406574873671834153365621908440569256389306442363618148877211163269563600769906243583890558640820417509845108950704613683911984825594168611987915827917210182691021551568951293702546105537086518164035772067225657483747397589012527691686815419421817520051593745787055205265884327510434137969231142137236650907624663340610019957998990042197025647649376516522007340817783702709958129403171803883196766996237059073879081910865719805164940737642909803668341478127865493169933449389567988337068664067231354098840706647031016483571775183526488438862847322094729889412189070605922421137029343131930898546013959552168708805407820906026623028787001112782200614250774116439129348182688142881265345617021462336692555547381368940641415236629439021451427901924322623128492729961970901428362323028820130844136648500508139733051391423562960433438769524850099874984274308123243056384407796159351707274423043944128948561146923451920757300093395213520798811288398054291979925469946537748163991194254263328430646279525981927133664478511833995620250116235404539739775948241414012120110312086275925684747522637938558881786043194522041744619253417569111803118913991297897622612507966590142256921991955529876776978319018730072600366840124563940683695086389302556096974450100188570091769790246138168970341404891122909140012270746912253839998660736712997026872522597707508812364890190337430078383871496588020749424409829702253867752693810514738429066707730712129137906091737992063831129382985661241071272280612629374093659285049911293081688884095796633985686381553447732627652793986580293642787998321922379368690101349029197305207118925)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [295005056475738919154767932,10304702164988674459927425531795518,227305210361142496621647984,17710027346626797656269,374185711038490499046627525839338296766185462798145800,21094217358242218388426725528708019548704540604687858622377659767902886179,377178866391744188223108672376741244390440812646160679,36012007784290412419378,51426529421423093530593267207202509031906940554173738910144824,1176154114070726064132913324680281995106750,2967249630212566330838901234227884233098509500362103642608,3451182565215949189023450902900075529919981344963843418455544259303928,127325919815719373861631030613473953170201387107241048380658566387869757317417748172036607]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1485130832073312346031447184036413145794554282896408313377617868576686028008784070090428569735026883255821402360601841441105998130616100704217420671453273188992637535089315561454263614834029035622441317229851701253015300636008173601512925490190327155321936362883318868175625414952640924545897745387334999745727987543249388181387772096514398835977543227792256945909166595010553746286394616758133646471550254869243031970666742150001160849201102304419271536837695951394971581661247836797635347048191322158655138466514371952409501317361142713741296350616651379489596127778756025236201178179837080324872547712270752348151427621772436286225385686188658436282421969378951856291176562028939234143717273176747887854354944769950760081771146602250559403674958063827350399047548976310774128292835032674192556358726982090994080461119945839832716306597671651117555269710028840267394639143776120920125454655573795127241379534414993522390274699939786348910578517802513467015528202719512818250975005516952559554537789703813195878368309749430256474826084867094123238820559959920859620614947710218187411567769172550443782514420588962196736316514752205481735124520223680046473551647940943013325235699793325729866580728342821097787620235657405627096400693436414450394262126333180009586314963373183874975209909094439413174439156424698039789495659963083190429193811375621208414685165054631028610194774615607886592822638090492648363663405150402891504854577010737980759285088712962949791391037724480741013571112560038647447553665036249902857078217894739958469630879325782098624334325280973752403907952261790401649817071341289284697287237255235218131000983198143503408325211851095961669389541455439098143722225454042184242921428232251363327908650574252465197206073320695940767577339929365783954063311425684850721679367888056922524187332157492456500579965679868387061345011896877841301428118134227820895332437951487610314421776120308740841201484086855373778362764463259969934643543548638227279051685751257047153995595277655617468949201579194193268767190412619060109232829156056196769746000042460772368222259829754084655674035825715562926102987930024904489725822362055636763802754228470705486934802878844767257344077098976446544174187084166023148748775140480290198216631738258954539810363686519599980474014678165686409848981503142141599176887628442900558869182053162858605068694541763547544927589070332332711509722769644000076203404305676653183971635158178196451523296899740769457010830731963054173726184834805694308584477581738689631567270779874431766838118557201250599431945120326088483259283005732376079050731461043308201851658051140504330731755870522096140405156607519792338241507079021061066864596667779358658810970917263944500466249123559617555820993297094827056226588362031629236813815438845817115291555495898086323650775572101218312020)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [41291881779351986484208663969843734266731796290273,355465947585686165748976344089665960808022070182761250771716987625,295010368435477202705603315,1685195795448803011489638440747907749040862719783734481999693567417148,2297877871588480788506247715647,261158969836807070031829825,12667324224241945682103595378206967505166457720,948671028779975954796022471900072973116364528300805646243568202014374622386379648,19797771156017879625717491373464452,23964535031878952697665066485502278961281418411279981169437927647673244586,253896265442083553451727787,4512029085398802356420405481884893483972002441047002504187,133898408304611397686908574243324376255265500947230973588666265336466125544447]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 3847664332630946124115986916545512273918186187077122788188880060549210472713131065142739098474592517922293202921798196898902700819314769202120487183951193474733216888815597655015236821474817316355460598105048477558567824171554890922512298329537273602033680401800361958219307825335372022213920409758038077096827129223969447204092582753953291539670522526312524734161367098260148546509200241155572244721478313572769815575474815002936497046328892764938853172786917821088467277376538467065394712597709250887731529871602021597687848653548529362769232364877362962276851025580657663317645526837066512717720291064602003931182376532915375339809104448593850475838974984963506488815382841266595187395591389708334116043393981751988930033872483062208990228045027978586672428943076687304560985049562028873173746470981570527226151626424377941484376787147145554662004190953174679400551533734769545762028334663262571029393020177193937162815407240573792180421160170573331063983983484244483623584683442591195054805542452958325846458520609191326565987790452534055550294267023690737468010351245686179167395958912891415930884415341535790930896311367880137496918890729325422546075356832686418452289378086974765655034851588812854282298873858650522818443626427573154059451527973546887382882635305317141737328051269518076685318538421455779694559533470407133247386936113935491487854746013154093121204880183519201968360495353420169655286211106143514864557555352236903624268537267497566100879233138864231300794739357234559107785667964697583513648061617462464323234811990663824281020433846620030398606967816992902612409364225835442174482212863689949417892458388751030776576315397158205473359456442483910208802034709363044986598721470960906896235364438070516801182327630564594131847039912375002150199359126542563680833520302826557216453091966546476890839839686541057597270328492288150566959117630029844607281555731621162737743219651332956159638400955748255808753334569391099733282998788700133145005866161273398085219872985280419227336065805115048148686169920107111481086037416551124836341897378090790645580000938047047023357332116077779332864904723904480276766229606953167141410410700312487675279969335964339640438487297403732145174528265877160367088247833870306910409701452953448349509627767135116282321244173464272131319894977707743292897965579145715432285263319979681032859280407481334751848937257282574830466492903882460404526459663511875577109320966411079378788716869944648721425009359273055112828807209488001823713244688641882067054946838501450373316740923079402900346136295478487902418022341217563674518962589788526917646822885327293690429270042948914665897138453379385931105079394610045679493998988670180869245090567361585315620471739837120634377851773522884796563756761090003081155063220423373586809700312305650081855828872958592164269176715499556853803139724)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [27156273680172707109897,23964561991825619848301866170331667118504024393564031303577675554531761178,2139382852078620761446905830456,886999074507023491930095388287820911000189116867416412288471641556140523500519987978725629384587005582425,7771616840095481396496456888816071312518626315705743376824777714020872579216686111893,22728766788543378644148,4512005135404713234146698916519333173407727322014522203437,198285677812033142665960823,19797771156013747356886596829601148,550784800463720980803710555535873830316951622585343365,178940502578043981342203302,49014381401188069819566829078200355543716579354093212867681721,210648891046085070720088763208197394883861005370199445330345778624,25111177992834127032518948269312199784192287592572841462521284,2139353837859670687442161917381,18823541949264540235793133170351562,14136461714022523439674869545693754001291815679004578323346185782959726056,294996200885657632695410153,10883939779093270933835217282598767036927335933,8386294558555488595609702593734521363351501071937742593535]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 11505700930241315265798319697141532890491657107064654526383246300507464405378479332524835284498404956688950413523800505154133844543824330415746189510351502135362189255537121889197805712843625195923960821937071930218556706315876444008592640253857509850478428028777669797339820975597794548053645493909067133631648738635944546375178064183278333251901532830403396540407122928951042134008319798493284925509537160711698119114361931507468190758466116305347518534940315375199295182946003458679435998748210592351956945964649133669182925183742217231403788168244720493099766453476777640644085273066794959986387700308778261117824807440716381382023166522399290958763839680857630648064474700405754638838924895997841023548891462416789632359202928295003162725535998364136380039401791695279107231983297872913614417880687699615737820747919404041501497634162136578517265781813616254707056814520828863328548537995947606872434671804111295249673108921971051020238684066030676967652642645124472565646963406439896308934147726419995242366331412752235100186601594727039137615927707655658610946741048226715281652295184532011565063423607194930966255719684189062429562088170977418627203170642789458329545553320332228224639378324798486294045628813886726372050360072673850136321670974178129380380190822534170649426415420088001918789150796550581010236903655093866846428004251110585222480089927914216537328075242529228336073532597052790796583929222258103559203570212644351021115729020992216458946494856964999676838237725700805671843352729342666080399921766442048754338819239974435052868129128765406156167354811274238232858454452557571143610140500044086555320243766528009414975467373007866280528721317829332014041988852426197153148824052462202573135830333438907795225545103334131436024178952809091511394923161152533178959368578821165526028697647899534446265836650732368988704745631592923997755808715314083879450916229867068901677170108439808200804599870522975666758650329983303888839086133475157773460539889142189686425071629486616915561337243451091376311016597596492601838389698767870483748301303014332229882309516658638916097893812714198977363899372788340671008801624660697029062123705787350508333027335467431900744946082050136953326360467840472568917724607229540154942696251789387235941134117652996290174442483691303665290525360748798565431256967272815830578429763849728067067622563166659550412739372084582803017612056578372487115468423498948144956621018176358941432360966218698978509841960216029128433871563341310682382765706296386765965329770068023213274864670588941120678130040075816490355013036622230824838920728148293063804871559835614137419079226983563635861110261025549469130306867068191655184295601374832311641988917445773027729823704616650654614041711637455449538100004288500761410992340515737095093875244473007405235244880190596077850124294491153859867462242374118820819898020)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [17039175239502735727575826860629528,49014381401188069819490605828010065327900783442028496788315712,14136488680551811740137139028235820355751500924450442905504140025437544176,362213089625475737023466437996404587927152666264133533,3089873223475257561198073889509591546541737162560116285347,24517914961350997069038529885554489016413057211925774097036845817480535979,25111374191176936156913662753352778469451097065310460165152720,25111374191176936156989886003543068685266892977375176244518893,483835448755907857783718898687504709788131527947070566493025870740238032515916888326763156860728496283638,59060042060682474518324354953561581795937842452561423163094513066300994270124460067932584000572809215]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 3678773075341640529484693646605070129532755258419555142381547732725852446183595691473025622625773091761274903557479598151894514816204217949152771997273290289703137307047714383242665891303389585987395521004931529744822255687315502804677149713831893475438265634027961530365543382850702932049844041942708954925123443303680053817314728039816192124257954435157252174696231838986380731172803596636429763415561431227563725114281657748458335941576406027392559692766082542060325707311217745493136326338006159365978253439817225045373038898295305912752699148573184309978286978118996017125403500589734317850838149961943214441697134822535681106101071820095299615259910075978425857014439659250629029713181166345342212771054099529445300841393595002063068461832056545265018974530007341730389555430893984999286656471662084825304576396524948427796765424430775674630756125350451343782713494992953291491946957045083945688183152170771810333098752698767425151782158463092864573220839938899919444474531788166246245178757937593933619879356351167321245528050016042130834517485696635984320539202280773745373483061772873926964760684177465509138186213027902354249495480370210714771714680885128372192978404837448123494161741148824158027272516849253020814186171880637662461818575246427553113320036120179509422019984145702033169291805872073691693701367615364460817477769100566434414089297287836538571174675941558747878321094501422163430133955542184061187814727016861692203754853877115009911318543501315222797575004336106659599391498219081962277245112733378841373876472584441164580232969348036511985556230098084676171142519618022395348195027879656402017819764127454581284809093403749670408505812054230756792339921660617787877777269347269109640253813210730700294584616146323996882750486215669990330193679846297013823259716999708629690975638424073523221163818388989213854814805497725958553133366465344248180700219457781842709038774170547255654066281502975207111108579056155382652906404139924975119384377154904210638516004664760654603606388321446394898921727719246917997800631446576095509380325286744423955143400354551969232843767343519638404289552437120874384237986791532283164863770908140072296907245638122080013173788696525429823631042974387986747196767700583952807428373774712793548378958546486658068943297802402634031701225444251716257106898211689363466882670757972422974013275184554370741944109108346180089933512396649200113988935555468204919066038070869819866421933601379855401846357126043646935422202791678016049152353460209379369278957734820125847833573304174405394025388890327947837394992649048672470853584569287689214262120430947337336497633227457678267902749285136026422380611158764466216723411514535216682965953406903220120437023220210394145096691918791698347649325836765887633888318052646423951826497117953182152312045573611603808)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [44215465042172331179592653731467453967250550612348,10201463776480947734797253015637597856510532772040610111890,25111177992835223827791089114208978011161629560693109599691249,22700452155398328384092385010841303553368420602575711881322996,2156999798637611168514338800908524226971341376785876133540387719930367]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 40087289468128961221769646445862073918990294118520635758802686886374921669948233957954012431563372514598714621198989490532325463325954294537802055733259897775605519781597394363861862994886223350839536184001972209685425706958879314224478537993347083114206482560296153426925006739078377695166480420097319912607011642790688297289649008808647045648880264919303771511246111230057392717121783913190755317257099773788466401350851325474932273361802213184479930589671731979946705428125609589113322505745073661636560560001984470403892810224682762588829728614484176493074727381356145377681986148154228718583437479948639811298577781972943973426341085812675900298830775090305237781668697238868809028973708440806209138734326387382601411055693538250068694292822266474399326440819749063543562598889919465633912141826852020645911616932732182192083880544352646994903725212567319796912172281988176312676895096109093162206486417014945283622633348527880946567237316284106366299739447234361118626962979813782863445575800643687722178441587414203380613148581031462859542662349847541597601100545262242006177667949280631953384832312697870576613306602467442960991939552153592827673894454906442181755470063570954780136262302088557219842736925375559462281629083450275572311995496332502953973798989766394520189063455233507807956599518013734808258572591314086531194634659771218082570075958081916630079025054108224969385599887082284281350812070614185381402917472374636128204213620552713396011002138989556803751007587768401796378691518638454297601677312287350164576328113121040983969386563255618982416072040822709851860308385783230245805310207506851432645477559706154485089552750375384682949762342758933670160139374764008718136924927710343565250191744441431461247243573877377575343701730878253963675796008441066660565958433725897995079007570776366495502303334593778528782301011872718850659043929285780773181528943638250610286478935370155766936918505667081071865394097914989430885392308151636360142066989958974209733640217899850261023825169777464013903970198565837433175296161490722906215910884894278360306831612175365488066399737038298677600032562603352332212910350459597610798612407127892281371064318494623920044021905230298865936549054591244385619802818441175934683187069690745779761562533446099876433629418231559816396626670633865748629483302438364706870544701993440390645057577082188214476520452510591609614509152511630395269367812217049461585181445718351345131105619500251661291567222954613119408419436088489926173634032987378516355636849395253937481789020988292888258787415342739607609374999252409972385969885882356642031990489737449116278505901726363805322992437713660177884040211569704865866280107783129517164555526426850041371878202522790839096696337388804488045431577906049630141772703003718219209705669204)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2476095290095274576570725327376,93508907183219789051726115578894413248450101121418987943156819252815037114270842191158811778643059319,76332622458590014844776463206445360174237639735366623498265219,26946129900194495209048463708271543080595074613512753106170603574038815414,41291881926357292064043542475703824194906364502953,25714074046472888911916175302904481678032023113797716765402049,3451274699207720396450497331562059885364543267471499059014539588068342,37163507602833978283618724418080085528568846680238341581366271]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1411856384159589856796972099262767321271798727707486270785189800411382214878699292481023484742027885593094601399315143938014846320457498345738622740308793080553704326435903781529569324184104750931877118619652837221107652791756918978101842046138974545104558945837524519047220821870901142301803481223798636946157745645384697399704753111886227922102087873637581257618894182701040282974473837065946861497644152448737073321644643001116636241504024844680713599774929619107716797268195902249179133673202348956440419155538619621519247949742888463647155736389617066313678818186620091176448460003230972944479165649256850089043377459578668246005819150468186248125564886423652299719668802379155619445665388968156329334354451836017120282627273720251036280246037929276075027501132617250936585727306312702703087591522692966890642888151443466797095324196795830312103284876624066921010136955671802576877928360658089199432408016680748542445736430584598573803760609561904545953110544453044514656381654513792941988743021267385476722686387707364854178757764179688528373123741965911093118357907889519595757089266453817690301042659553338471839708714839103932720403691295746716040373270196160592185702730742127065039159402197590607732559616114741344959446254846417309074707022850682687738328304296372544730950473989367938763908241467933848522088156175667573790543516168875427372265181748664052584100113022572540484740802260116077475856703374352331442084935404816365939966147906282770656574255224261249020974261209778554458563407299476630895528087566246699965884805001905130823761682150528847368352491155862142803898935937124742699868683776225608830326850358955719885628345062729484071337617052994449209256498906854419125662524740915378050354422220684159705569337080805592753096536353464801365827991005550625562760103801636105955286463904472928446797157955386017351969473840449924252549999902986115096342793130204469582914443021727160795384781129755956131406982540820562776669792282766302538173717840651409424232801508447503817056121783377261475300188222954753435332348167257996948134400618028338175574091330747667193256390038245524468562048684406358862770041108108242432691468369710649870439922371783069969067525300899029076273232077791011623949798799441582135292102885143810618713851597841045707791658077301093004807296095158418163816302760082521571662506214483183785602861576505795021484324120099911440251460303593958825045155695198937079715294170477367592938694715742012082173904876452358991775053000390483275097144782709188114991293274739881533408335220968546428258797087165455113212782309684178255527739523923897571093453199165542681781941155887175032806736250979340688552297017649899711405815286181990421568206213120083938669169849557121576947940001035805763249378210996088376131580933944755212520832969718953632505406738020)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [41291881779349992642214986596034378556141375775777,559494249941341506687407541508140873929396921273898874285630874660,44397009370880563900796657598465222931217814089534456845493307,35155104826593290316156215674090788819973499274147762486568004,28382461500452450827396239137315292694080508875521807925704053561437381818,338263096339305523015093483413322798915041019799463275,2416681411728744586536419091820,338263096740811512003261828021390482407594874469016961,421298182796583781400547725294498425837610444302846064641817634245,14136488660802542661233739713116051257868914938900816060800004435732784597,1698662602134449247462373665159621433706945323653125540914273586701814,127827007832823409573264095263573983639768933865439148060188481457934733676793306997515774,748368131468157144841961093527261303505025075713467903]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 266152968925798682515686846212344519763801717503116558915260087832500954234413427883449098826145250731715639450516120861634684002956600584883235124486249259170594693532997463383424470923725502182494616580987489938338177372289085258890604115005637975357341152164963797333666050564894701433636717724311739125403255175375388177140710356620385228472039047915940118783553568912541920241373231509987842168230113709784073099696470536034399069649484000179342706800374399407753419921598469200111264791463974080814604111146046089883400744636318902007309104157551872289334215735662433865229904993140272129287903358460473812526334325146251299144742858767733468003051615925262090586088805140138164989805346931013355725666740790750441154689495445877655147432603459850435535217688188565222837635747389686604783269036430718989342182842908205771757259738893374767650072821537695950794634051060190472533763844144841132926865429979541917155401854497493473420439404620839864397429566653435403156598364725626591920462938219585395725455579505014907253661232323190179341333836196514670307883183650269929886809647318526978248004565288507069391564472722363337546153828340062196299517041899217480664437350839522854516202697801334641792783028253815632390005898128415305908554492347810646498302578216993315186922731259291628021110649978958493459241241147260135701326673751720228638414769055691186853950548342829239496051680779522491761836109409875072736395689251816589896926300213240518816374243823434099802676608413610796669002940593213450342813252069052197851992454632229884231538686349261277545752282101481566568719578105895876521693434192106727654587188065673466082141183100915016545437436161108001986255154057129414225032402275203996754304114488086600409715555171925713358491633772925369784430540759360593399135085363598658984981698649487239920240687024879193035358456255281977665780166095982378004309752103100027242997540077355141595685155563912129592683898368410026104182404558715586199545067096243041944455895909660037042733501072803137012386787993420351719435089049848063128739694390567148945013633083960419669326163073658905747544742386681901436903069555160461246056561429785456547762728764184970817265726058510211117048821668117123878240857174335407378405768077652743267873074221347872119576740659513806384174254805721397458111128024258589447204897137741070830559180925153960624173964389383139922401427946420772202057979985355614008552860409595915124068706242575029849188096782428230309774770941319633517133171268669497546472907817265726562193613717952747002992642516578719843496496056174180699569639191254155870086276493489107686722884676804176951116621915922930162591268544961592738149300240128798306688090249778335498402117961998395489628529082567085231289915207513350135698732234916253371500167366649764792828129661969252375246)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [212686865177167964631685059965526795854,49014381401184050288558190077271673816886837163968397381658254,2476109800747425235229465274143,49014381401183319002521639861077616577613240478897893271856997,3289468945077211554928367854119065518770958014701431840563910033205124,649561485373487827235755832063880149168137998030137224,3289322495171609967590616061861817914576014551209390451956072007002070,1808322356221781076293091294298849126048003458262744204004133779419923422342735847,3089849273481837439503581312412551801727182023154777647085,770069729402378946308731443294259749418428602374834353488847500842556153474130966211855837183]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 12749318077058209353344521534607280206695547987753129419222223457257010915673858800901549873012985490334995840384076720812873880074451429189841501510316220033780211836293137700276077133548868910498981275943288949174566691361402388313819481114980371371457543498196807518683496254478139011255332172889758590523432821809886072278432585681059624442556829151690361697248311075498335051196787365642234316550116067913097321918516962451937873313127574999658307958537712741203048076467219597388529499964798638615684913233577699849913292508730908348260653963174861409720658834045288864484057055907621817974722188029686064851771916470442777931913233596465410444373360418523887790307199447917491252640089008269844173675365670923114119748754834545809819787359428651309438837550441923711286103394591343943748721010940385494942968609830059106092057877583146048485248467317807159701104460018267847173896859250188759849598790916287599796186395884779880925443149708369167635141122867958486490416415274081371805557173801521778280244458407161381371560686112830626591601983283050946265380938248663180749004917175769840440998090272141076417212780543339554802122851471537603254513177257966932248647889590540325619826935235302728488976508145789581216462349897329571320809998498058836575438732909166257902714095774548598046139598817262866097386201421568289026246630943314224636308219512312330136613417138072073886410503939168599888553453224180203047116255412024414535090666994132749688164665931113858218294412562238851400085753904917028776691598983596996212872811691709208189879867894543667542073911252126038971347169507548583351355803638998578850749655901963880972781725292549952651466167299035537669361760560742446745634178167171784783692046508965506021158175389446835065775214701266557993705792158781153822085756024442700633510795592263361461431787171626122758570358709949610622342010277768038924823810064314827793057298457608345314146313436324620637705693781630599487536763886825107186055410760647009337158757604438836096041748622766556225143197567708196386666799046209391390191111100121060244179148147383396186533234944694370185041838326742302182856723764713780687654221542768872684879172332039168582924549316356302420634773376640785233782535205820674524375163482307083978071263426422880148694248124111968650658600927906967414639774719203623475938089386641598846062714891691111061440171435787788872460487764203996176690753606517684933134913696873491171243718485745008422241719450016520799764101274411513989145867746811741349292457615743779215258736027165099092796928443398539420232037652211274230177977898175724098878414645360139942734200254818955992154692359802274909432928298000122362444017328468667758457031370411394869372313974840478824003099968824804689157510676340479499955666652684695057403966933536078006646871912)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [338263096205501051823909744564108489279148651740325959,3367308141019678125708656044162,19797810741079603956450006169184462,85077488393303639970873769544018356434,2179001769923538232430102604052,22700452158384906132457197483133055110442824259938334307445014,2535552680640932999160428194204,1128456109642968076929983673488016945219566803480046021,249912469606897050685832703600873990620,152332475609761617923697121,34123959582477126937466958712190095442051536135990417048384082892783282661,25111177992825357710413746687269885890745164321115987293694448,948683694975339972885536130648105128495628935504395695114552201550934002329119231]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1767139607947104190175198554388194445548577999453658354570257049204671349916608643893503863550215886935534648261748802516007219802350999101770749786465037057902175203274618386527204030059805295995973259307171245050510575274379137451016800220796761929777965689916638797560115454280022043191766565893586092126959148880516330361437824601986125670816995444746047606071287270822364691509255769969999893729204033894926799735229494502936141812772763729870623919162864560188233404077110005762094887534047073064597181975154471455800173956613420101218443372069867003131993061918581383798941048124143462662202799422157089788115923489344470370641202354192099185634109516294150194400285321148834146363630113449686516540829835500611916919674607208752891262277401953168053828884845483391424648086044698244531843672725155106923807650347107906088866263685527835948092584700628414816017835508139707833813683779883168161001822794614713134979889118484072773202581434309951506126309656490864488576918022257632079915239133892027094751523811274320563038338521978573352624671852162345835390510836160090003843631301793396945468623381950529671000780736390867047855901561573461068465704088199622621783957784909457503952346593887546026538921986803630773739793983238388628639538500808897150162167651214055086707848894682692814127499344746853781435374400960581462054787889720910620467761163830193211584541088417087523435747400565534703401343237965047807533166181125112656766234612077630675840783230597507298931483564282477651683884792560537547761888060758272107003974354025530132931259893694550091076275166881677643789402071991819220290520669847914244869092396736507652997453859606131183540605603717954850808066553511716773282200340857981019605527522633670765908614430033131672748066966045957527400016561700742036266655352569096784020343157216894041993824952336912658581819640235063661410459418267960651898286474066296325512291637960261356022856456771414071723978768508507236015846070159892685206339308230063431535263727973628656151641075342400339716246416886546636488738335782778900891826948189966598479008821666897029857591830038038642165966154026097687634717712586367354249111011495842160471365434354327075453240789140959183280192759507450281264200126099404507738104137027574699668564056884289313113320191531935436112504454460937866899059199663399855064626407085427033916507257052122055477575296431677297182976299017511553866500281326960110309686305863758301062801019261288825383377616438949003382353673927483254994106268747491879931059193772744448553610112586619352841934357261796591359564240891255772998884738372847836799865986994163663727429337202036875375395830541024134275330873806521679907816098060237416793731315417726873627615275135538861803889316111938018340780154342653608097097510274718228018206266379983895158060916421318847103596)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3050424501787622185336264354321,25714074037488672971795658083700518533241079257204250714237539,3050435389646270299072333769376,126291913704898454970292506001824082823,3921930668718287733072125717481,1881862310573575060661037984746,41291881779346669004288342424720382855568886787051,1725645590887598732857977292892143798651706768341574687346460012768239,404819031583432402277436384292015178407371212112267721872362630136,696982703249649478249851419846925911845884,102316087788627415977525823898966767873374648724479]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 7591334573308056759193866438383424106650456275375602958258850841039245891821432426653414259404039721361220136091799697529390268467480436955478263045482507706050207776147463853331002680077316774240787753396631621725924569814130659775645800240352648304221463907046462375298826659830015697643722134235340095912957144715255365504244504510107294569849741065960113520898363468655290495774370656854105938365718670655421430084662509074622006139637171320336737506006281700585139707215610601986815663001282423495179861713533387678024319588082229634745650588457760985063696405171873701438901003249386611291753991559818079266946674336784297344905236713808877957083473036830706358146367793228326790930531574416281172878209750307498556250546685939992955399433387875728342557486355726092201544304622232285187267014147324461167653736558548279114540264969139610706743954725768244454187974844374365601862184649852104424120911319034983378323364175682679529387043505143335128296999557157772792853318397493549521737198529265252092670474046629364731666501480894480335977958242293990350417567022652227020946358044219280952538842945824064463463258114490698424388782052636981201312647434848534790852564656075163131028901736816462571406951804807885985007225566997746607800070266772933054295322396507062529533346517363010550222101631275945523905086702117336380914101989497722087367485654941067810822766765520475402493122638120528718567109637868311802075821276337320758481329781023535189132567177784283953901847358221879174485988533161737247447034278136331032631304181874563375320767057658348421081213199525855821084791351249489133177819231844189417832378068312176692939461940795861613306722585581191371570339603302073486445195883968590918073168563260511700708883638464382366812397700831059816849587640182009946875730493608282671613794786075005642413601143240880380069944655620512451861172438632511121044174684859940239534738383868724951035063824058986654948107989628437706911101914161335861035161209378393229964838595776190897874329880669940877704203688912721224815657379963241443598453597165232767530502670331147260539923905052544345333016792627907305158325037612158076594675200874176530487318524083141444444650103947603110945253184183607036802331837487937464943382352806248770517752544464316144591427567406792816065681166650638800736014831652502172409046681102954654709865674264755926734849620302494829165134992598993280514061288072988767871728693379725499904644725081421513693970473018431088953900639762657071362298267975669683992703366726501340889987416759265321930244908941056876675552590618711573112839401565839145601673544516957638662250783682369033679713064092359533711615220957080888032760973322070634925484755644384740174588522919134170734086106861506398814855708766040221827329607604319755320117895555196042509132888)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [14136488680551811740137139028235820351763248999913813655092564719827348538,461828554846790351815928918,1698674123277821007186677510986499246372653536028419463096962826824972,20764349011510087685384379246387193518440432003023705401587526896844451801255184362779,2535528497107098428902290648348,3138910087627612691086667935146694467915981648929915071812,3138889130789590484466097776512894391036805480100795968923,7771602015089003875942018391289886359147983900673014141243813148594046892694537956863]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 21118532304495924397132048453031016927174230384098470509126636298983025704165471273939552276977355971809136785858066565481349883679215009613688126710948083044444515080216824764736150288307728395823370005967666279559828139475581154027578643267739937746678729480571521117670984737460108985784290814514665246001209205286842499633834197415249011373881139103616295563150380594591184022952816731930066987571606522378832139693047339505778225036426265923892771028372663127115254983522080179945512819052127466252497116678881270673497712016586356298206074409877600481253481572747825634864289769467016746382536767760370448643085553312269111852935837947235280953891586338834109622338627216847420500652260791333210161120515846092708100801160959865199781040515732164956371553752906241899772692136500353324411341058785752171249702798561099943430601694950265616613304089449639938212555059429787430056477554393952312878054723562299148212846489219922717466395884404381888573706745512977917485940108835282004074502916585977339799212781805866546293706912801037844738394479953605393155111938118749922684039330752049665919514182002139859325460090026885757310593886321414121074987482259794390184920999651269504717383682502762208405011818815279612772022915636790916617772685613093432549917874978771665708764071658688231604221302114759631032289397907042309663750892012232875591992614378329323119697240303975739318772637956283760344004207693513808986671535689870106497534376915129659811031192119355201155225392092520951457117538730035198427981823975052711360185673963661515840864681749695175187507108036272143490561215615193419134378823879717753705101259311083313183596073028764504791387456378036515898942422954752991092046156136924780196316804042933399200282547924970849547504189522314851983853071310803973360720974567197366955706954455777593462180263643121972086313129255889767106688014350256077077116554583129613690199606401909706647120167302756274673024536120624155890156907985037565510847620557541073373533944779365106960899355784427732928283080312734204720528704552637768588224073768662059848705422992783317872695481178191435944138405164548436485956270912454041187436939489240901659909223962355211276912898908645895631870775253408187667639567387479589884381782975005575648429775314901409783138105199786247623507689342407631159337360353886335567252561642269021035948735565116148527396034448133824174896152810217962972558991968746422067862697080690425821985131667856064560984622608147674828290521660954959837997841847194792970614373432060743008414646281038539776157781049074916228129445579651841582885999579707579342975009527602992881269502164094939055301745303491894821906031162110717401456215188952576286118105153893259200006912730605010233557862532363819883163323084482398226062991149486425077141081088)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [46773092907501411286449102188720949249449409310628,1563862868798573445847132977355806195279424881070086505434615929827282,45676966679503234097796338564183736984707459903487]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 49294219891076839774105711395712956359650041962159967662428185528114037951335155300299230145965324912210694930726338892174363118255551516274940682343348330488177468130091456580726408549458284334507314546308252127177420475309192268445436209013556766829653282719860105863318981099764095204947141952122516486883906349364368395602001213144584163749579076836446783465366605557228120187523333372393249879724710992007334966711718602743324825203441200503105168948812988275434134654481885333399754121901632784580801823098887096988440923409024473598911665700986233627667685782724813032775678032423226246857004345106574697557220017479187816496769976064597212652835425098158912661799181856727593469769410415929546357049627345747106478635055978823118533867821838811922315067725260356750683175376736899019208061425596373204830387371646250656687900140773711740570208814966435426523320470911294161457011178540951706497036563975710596619695419377519652225981787915913562943026708157830066467086554089657485055847512307381286141459101294777795373032948749906396311159973422622827727673306633709930346268355212928406037634471633981498478841797511244646881925027440713409799919470451853764139125844323644089974724141144663936457073809046147646875929772520786925343309774045494779572465612247179435509239504312069753599694469355130866995901138533101553111490785256089733815202973719693292489380826782430911862992771510026333437023256805166640765665442538478440880520747947247502319283940293307787730168000347655787579029110239706378288000204506139231344949171337560581565496757374715670176913071300134367751013153504336478149027019995765386410370676936078116033779945226585288108646919595856325741613496893359155125067859528612129360914685993450334019326692118200701551363527177941949377128525076309353792239813041881989235253576833685496491580893519281147158912765891708103249171888248376189136348288760572343794759937826309578649186696557993448562304386946449783712746429670304289412396676797892673786449877217611474127216431620857242684680622491620830289748716134988204309391384345204850665584881933828731571836449320904977836481710512231153333408580618126034155508894817916122285193397154976387877012051905677652238867128628693063412575756220370313331296693837947446214062745170278656279955349399539606286040199574376564542326402617017341620171139677421702618891347554008801598431193349340948703722334139202927265312286956678965890382739521118915789415597455364870311180913033659808367694778470253257186528761891002577091136420293673380974330684646445211928351292758009745232253691203569660124515916338004343408403784438564781283690244587068301272040494268777152252870456766942585873260788299089751592023169621246940206880255622175713369659905840537740801258501387278260094668498319825557847517666832117639564)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5040512912517903931187541799892620459567935526,5040512912517903931187541799892613862498168871,5040512912518553037623127926006315215153983528,5397395635030802145946368863704523186408714281,5040512930463536628911565243616189473964355626,5040512912518309648707884105961227848138551339,5040512912517903931187541799892631454684213294,6277478914253072600584139404364767509066898626567358312624,5575801596619047131078654609885710078456557889,10927980444266396685047226995321316839891857731,41291881877356631227468021445307691724378684715435,8655873077906790374551494776308377954838913997096748511682,49014724719101339140292570198860167919006042103814587104555519]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 57095270204951100220364142959729083391806932582972819600767662253278785053300256800482287119464935188083652617044765041465355567134922222099727299073329481830951030378818543873308314779162343280404396967443907383386790629138529319577956163579860763093009644083525435263324415771079417899061718272896356152013854667795776556162879756572755776678360859329555116071099348077390372147961674374101795142816462905867334323940768717590169050473236322043183623724111772575808542523226665386577863249028408655859564215525646294666458591714565749138936705665304193128801359941222355070167626898861258141000015525048219729787708186262073377838438704747942086322801717003033767579665014637020453969636577451405945578059039797974370136241183489711956694488610463760060453674596062921347265168740797642754209244181723207197032988342709659141706539313137496809725356387992337331519642854709638364683131273968045778287004837865035640978584237902540386508619242842050547072322242458389016960151453499794613144074001255671952774922753434415079189452534182672655385462793632373144536267359892845071930038535008441810984621193278384283012653376450209400704359031457636099680052513622215752439537162519134933775872612159224053415757153257414507719555446654176081600220417456520171164599223917940308243155649006032443378343356587268813158466986065091348037086783295570713171358504403691601008402871418075186247402076405922875639375021469022756648974418695992245944111362426435489529761776580960431175410563429068634931771138447006034469836749861786387571751188153820138088889467942557000461780117798017229007132247039690534206039158498098702089189076443161101766084974887142449171759019422777539436099563921298104847521318508397412818658392686983290972213069632888505854654617773305769687021516308263976051211166234140955473190843407752637753403115724668878004017290539372815442911469912655751802532864198971717678440771397385581048041984637163439219901667786892589466098837631335176615286090739880580508450282668425233677467996658801814856831307978401270254066757468280621425520414681008278835746071243012337485041905091923526794156915206701354730296651125139601154127155566547646917061347314763595377155527460890535068216624481700324923365121629083637935976819671671714183666676983567182155452814079464426805923444464030815420922578217470734366494489829925633932608840261359889365271011377046593014546262903866014430579243793211473587567205473730726348037792118692443678435499053266016237761672153970399433858091384003755166824033507781700508392649203063565666390961245707673445501618067077176951691291772500755028538660377748830138163480315567216483754635880035668488304867431416594658209279172879462227467758136341381573983784412721180796992024505056680252345007237999130270379140290454253362830181947670042096108838469885869898)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [615296986391345694725041723619701961454250]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 171 s49 29184 (Replay.Compact.unpack 171 29184 4845452077884355561403686277088959543440830032386514584318997271245224627184151862232213291420837148965222951432425589842516763669835546248550590773378196924401350196923599701466967377665055064389992308287672013201996671559129132021690018339717277037060068238591898161168811531002400801130201929494262079453268239719086008000608591994746076034605386715326876816935027261230136889392620576081815807240946527595662750842737311221447593603974563273747746022392594635388751946649363273845247905710419336937428446727259537073343955814017058476344873958607831498958780725357708543335332540170599290502425103833922441644013150000151272342372793078933836939578244652046836880037968943704604364927712526669871033091033766066199356541547019763426586449018511262858648747066363755997916820550292581493630936049581479517298584284062698938469385745537681227610080150244927044523032485103686117368221042529313454071720083778553100)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 10385861367670473854982452500766720 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29354
  rw [show get s50 29354 = 10385861367670473854982452500766720 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have bit5 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (10385861367670473854982452500766720 : Nat).testBit i → i=13 ∨ i=18 ∨ i=40 ∨ i=44 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=69 ∨ i=100 ∨ i=113 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (10385861367670473854982452500766720 : Nat) < 2^k := lt_of_lt_of_le (show (10385861367670473854982452500766720 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (10385861367670473854982452500766720 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=40 ∨ i.val=44 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=69 ∨ i.val=100 ∨ i.val=113 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
