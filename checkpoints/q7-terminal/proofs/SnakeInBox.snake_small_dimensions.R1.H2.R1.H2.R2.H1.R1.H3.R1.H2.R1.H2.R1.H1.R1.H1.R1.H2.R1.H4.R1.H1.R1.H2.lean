import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
def a0 : List Nat := [39464374272,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,59379802542093,332092513292302,340888606314511,340889143185424,393665701318673,464034445496338,464035519238163,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,389272487235612,406864673280029,371679226531870,512417789546527,406866820894752,389272486318113,512419937161250,406864672362531,512422084644900,512417788629029,389274098044966,420060960624679,389274097127464,525614076891177,420060423622698,384874976874539,525613539889196,420060422705197,525617834987566,525613538971695,406868431835184,420063108370481,406868430917682,543208410681395,420062571368500,420062570450997,55572860983,58794086456,63089053753,58794151994,63089119291,63089512508,459650896138302,486040249208895,521224621297728,459650894303297,486039175204930,521223547293763,450852653797444,521227842523205,486039173369926,521223545458759,244112790097992,459651433074761,490438295785546,525622667874379,459651431239756,490437758652493,525622130741326,455251237245007,525626425970768,490437756817489,525622128906322,490441517404243,486042933760084,552014168559701,486042931925078,490440980271191,552014705430616,490440978436185,244119232548954,512434434576475,525629111111772,543221297156189,512434433658974,525628573192287,525630184984672,521231601340513,521231599505506,525629647851619,525629646016612,31947657317,33021399142,31409672295,31408623720,33021464681,31946543210,31945494635,33020285036,33019236461,22281818222,3664450022650534889795930886255,66311590000,67385331825,65774129266,65773604979,65772556404,67385397365,66311000182,66310475895,66309427320,67384742009,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,274910391472256,266113223659649,266113222611074,274909316681859,274909315633284,257308539654277,556419732115590,547622564827271,547622564302984,547622563254409,556418657849482,556418657325195,556418656276620,538822176313485,538822175264910,538817880297615,279308438048912,266113760596113,279307900129426,560817778692243,547623101763732,547623101239445,547623100190870,560817241297047,560817240772760,560817239724185,543220759761050,279309511921819,274910928015516,274910927491229,274910926442654,279308972953759,560818852565152,556420268658849,556420268134562,556420267085987,560818315169956,560818314645669,560818313597094,552017925607591,552013630640296,295011697808224143180173489,398064284766391,398065358508221,19797929666750622442888318721102017,468440545136839,30506893365331175986269552153202891,454574999821002989960433869,468433028944083,3723878398533656513547049144532,27585315141255268490995351576252629,36011917996005155180761,345287726633183,30830778016307463190435649757548773,111413072102,102286266599,36750057930947762262251,112484978924,86176993517,468434102685939,111950074100,102285480181,3496097431895766654288593293558,32470161148251430588664,308312981921943310526550265,295005647095979992025796858,297431763849446150641553659,3723878398533872666546276143356,3723878398533872686337485443325,249909873983393047769216939650610630911,2416739461273719718727813075200,101210689793,33207976841616005435652,101211738374,11151728447728343269381988608708802159084146962,28558900489821163078034899139006739,3486193907448872443835126157589,3477198968457203990,20284875877634163164006128634532124,110875087133,85080165988320244103218655056420966690,27747505070471363116819264557584676,3763492480381300689674971222309,138852468925220766119874317671600153695302872109359,32470107067667943395633,3909597323735077170,3050483746679072898637832458547,111412285748,3773395996563080669823899799861,696982703574168056091517481936670884892985,1911606726309908463647973577019,128623295813567179870875692030694344934688121721151,2738401896146440512,36749247256602929566019,162183665868291610893845926274540933445,309521907741522755330183494,309521907741452369405120839,10385811967347694962967165753135433,2466237714718169757560147808586,2468265072334999884,3855294611787321677,28558900489820572764194748492452175,2828570663970148688,379621450422038109478523221,3369037809532735830,19797493850193754778274345730052442,2179001770663443881926211047772,295012731510465797989470557,2179001770368223919152820293983,25962752096817538851023880478265699,295005647204097169408266596,2505882022072919871009362547087,33207976830610420044178,138853539469905245913234529062049234633521312436634,30992789678531565498054730271527325,39195906465,319167042423459685991584162,29517817253581004345763,29517817271173190390180,29517817271175069602213,30108185121534821667238,30108185147923100733863,3711313577287061929,3711348761659150763,3711348765417247149,26861305980577678692782,31584104822205959606703,31584104822205691007408,32173968282603196322225,32174472690159777059250,32174472690159508328883,26566410312165588341172,33649960036470056161717,43388579648772437709239,4143711926126645689,3351060798986621371,4215751927441756605,4215778315720823231,120960507810240,129756600832449,116561923379650,129757137703363,129756062912964,402469848453573,411265941475782,398071264022983,411266478346696,411265403556297,27452034198080779260362,31289353326164871090635,33650536567599693697484,3855534333513404878,4143764709665116624,4143782303461773778,48701314078768254816724,4215848693592887766,191337842971095,186939257491928,472847183614425,481643276636634,468448598135259,481643813507548,472846644646365,481642737668574,32174977212080062009823,52243088967314674127329,508035851194850,516831944217059,516832481087972,4215875087778288102,20771713134087215073809799312282089,4486062474086584810,30992789678531565876379095108882923,93547479530522019664624067250888598668719336362479,295012731618618168333963760,295012141214655424519868913,2535609513438380711120368275954,2476177509891185314930331718136,2535609505025602480425011155450,2386981745581888718978416480767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2498373116186128570588720063775032588245370672014377958303711625568357211532583767314376990073406161477717167433316839100082172512554231137957525653879078138144049380056937632670499113669824712170737126929012663678491238549658299467586790631159132436668812053469203042059214007691230580657767044220578479302630247922446155063777772788066850085414484829788643623581643296225240973374773550614943557680186092061747822591931277942593712104904213130789979660530870819438692430955443100880685261694826117710297934763786268602136624805222404829525520302993532118488890195705610873433074140541029564899290901423074699783226303481671348298422734883162855369806059023074754002653993066978121009074482611065892310597975936731720406435292487229989924935923471250801448919739758752783225504797907704532090456672092251411744482506074565422608463759463470210198846057934473058509307537851961180594630607994284461050013558124542966583133662467199166046125859178553239458771528852020242697060889103636328330795284322521693159740245620193324084009347311355270795640350166698764901538576610364510595475122544157239236298010252071853081954723153232580212376003408964309927219622726657193387760558863587787237417017686895675244799704865470513250929395297570906725798034381714098786171569113200059333951824977149686692785211340777899129814270196825275821127128238768160673564489483934691523232211668612829332348187600669515633505034792029158420330585171157509314987668029880559643654414011582930492667130704935151570621803349170157805588662297777658842346075068673756664721889452329828573128941125414216969748860361109792360574514081476034854418828374828690888504937936181763893129991220112139418409628886622050555039405849500315461285226842486696385413968811779775855074915185269901168163228725236057024137170382435248564969377000933485567675310051984628030573114216153451256706707760429354195236620445359042289482939899842230504986252004227167012888108860115051063582686740667558439527180257341094181286805337154263971316138874670188499624805084335497239092957632040694350794994057731150909883500888207158499940971645270813682872352885308763450541562383684544124831978046529654198021471658658667495304875104339158414573818249640156319166946851048949473348601529363183332839371495531676831072861695707823120298967527454391881267247027924758877424503767655091844163547214959135127497304877062833562374940197392889982353932084026884915902347292666328408503413034966010097803161561752449174570833243503226430245599575900261969162157535073061882962855859626147038774590862373982854867225348521972879968987205422471677995504352227194343548156057743152074006810356339652767803799141284171262923077327023311141605369951941681570802159979823828569409855653917525114703354854313403015157125679952476839874589026933291008625903983067956588027417233374783255813842779220780994061143580917804535117216085405273509638871009927698428994016722260728727228550396679186804131328069830735729414214146117812583464007711108646602448972670506694982460670834161191855472597281587428244536294505941696071160885713928231757666338208005368048511235713110406582995039400833189129934084999632869713552918002206194246041378505486213905506558305244154756961717343704874499842264717330809449897971350478903426714045049339978556203353371457392938423631500886524646007877687995204744582718272327151060692031810235772927625025214955889814572647803893573067323572053230078586415747536874884637161890289665653344204091321219355049938166094507664067609450789679946584699400668724961014555359058786943865940109756877395732795598016054233107979871265131255078812909931937185887268406176635707544253498111333610757455235679304500570633536574139013231491105487826193074701542988998118461236026867898927532918892449563279312249732700599663255078507541709980541164222632966011015940555425680920713298712439199840058107358866999838041192977536985507834676475644428362722119879769566917896810541927675037437113106230508902523439419394)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [295011255230437562432754176,10883961595050997543516239848597647362413990408,27747505066844585657975389919941129,2416732202847186065095292228109,101211411069,401547308104056527483254398257075869583623388062014794423483142802,111411237528,102284432025,5709469946223156043013043959928746906203984541,401551526389979493926618490229699327352429080831466905642744779469,2179000561737624267297036571343,8544962708960446317239275292283310783046055655030562665350853624137282701785799694372061594850024,19798018802064361204413032713818859,2149321438326321377866848047855,10883961592393190390954299728041028269090018080,37635699906033354150690,92082574116,1897363773877926153129784774308131723180761551236193077132894044662643257835819834,730407739898835033814234972511647387161502064994325493,165508683494016832111194725208808362998,2466271571725857736330663039992,1137511580746470614783996993217667969980851711389373437,2416692306082340262381890442238,2466271571725911845520245134335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 97202437469908015714075327280213656667989574678308073247504113254906030130513433923199575713677131185210561791159079959092455040228819060766980180522979034390794765491907203490316395063935962455011472526295495834022767303462250295647016960086049431095489532761512078210283087383583077231463515341448907878583840429914649773730107274382901687129963748095291220420609902205446817192305228686987948847292559759089690860469155035572486072441911900502281475776126342144132377895148093677919014619025959110126686494433178381702844519837046951808972094644791829861453407843638481815021736978695511986476716429032667227959744300552870855890052994679412681130911142656721990097790094348601733027098872482126493222237402918277998162813980665298107946057244600473493970184056237381726597902509020371151700483219734804633475568494160080289209220245203431427674193286392731681831500512417650427715542425713438932010411830972829911984072399819497737698876365555931426178992203730794023893001106464838760204305768898577659605883330346057783115948257203256043827112020303983399253347330863101318557803047657041178545827076453700231162844632668651195537933260361667297907647576636271891118215560810218419885764661466293939830091912979123354996797148938941105495497228133120769102905080876847050440446832664452880735815172773442754546667897034041743531094709113893828586265976584097119392713619648884350089465595757110698872344097427014492709095332691948381496334146328833452123838410198120227118832337641820945195560066320592509048996287707402572611453574405572160407063016253609837660718911212570138923858484688370465259792211155550285534438118820914081662535680081632471026164178126810411809380689496564721289614139362796352376866765889604521983740586828090098327468183327352615464803374939232314162483411915909485142473740776533724279927798084585196292461042467525076653050201922829194809390427103960995584974682879234205804584724146738135829486814079691935691632193564717836850187587354064137238457305088797722313473146992409141427265390340105723973077671885416951617887884415490021598799268418239850335716039783652649575714460272139275818269602298234614775987371494663725888437838563533642701693793868263172843943223378222484912704470607455258437345824038993032527596816047739933894238558961906700970078685953984834553719807634951417455655529793297063705582598900795588433419374207422285027306772349451328311683117020851152257079959236988155197337265483346363440213515620487954444004546311699834163818366596306940315450293339135855565564093488286679928138497198227988325474489939604509319068225061522063894244681520329797303746198483581874660878073884200181500024223934967579756731593553385258097630610875505660062685651933722343871274819036372984663099218017668971705657972257021791993925676734648148082444003322622462269829504322818210608951124968822)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3050424501049752422387882792052,2466271564641623431916009690229,301058098604371898172445827,233964330370480523301738883669832733833,301058541002038669656855721,459410703171527897864082608,3763492480381300654490598872241,2069121502376488532259658396730630276781234,3169357424292756897252252849401,10385851615283155049269660640613713,393640733709651,3224852227480261973,730407739898835033814234972466916098746024068641101309,547623098324478,4060598090105047969224826230271]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 111874644985995344247373146703604727232307944608460696680472545383693014315043973767309972888532617849821339889348232630818228687379445251330943876167341513081850263135747334877215537334724165753227867217804694291718163937531476664923988594280538614447632652130191486052443163861739897055623130129292770839757275873184167503371467920479347215556432736597665627329397918486949017964306068638771993814901817500111840596880930752540333019389813682606963340297506337237514478003444780448424156714900410839247739740401298133315932706618101521685025259984701175735953391351900899513410170713220539084138829881597450887013947594317268998942877747446319963618589242680000469577011773001061007449510804252061430017877193996749394614779963439754988108319596533937155938064132746244986777203205885995749596464052122362534814151466519206665390373421434941988993550443722497726367815436382673319008806951824672568744529212877355108113482553903416502562609600601650148859355208282700767570515522767385563065235684247681308285859833456003104218740404831414524910661766090116836954150822811093777960432941768059168313628587827110462825122736385031744447984864280752777884735457298163035924626013984364755770724291048632604855567609635377425074799975718042621501068302791578502080932864227130002971623733949359273590069152047189063648972753514030942073409642420171736274894457588789006785706031772024605890164733740105600632970973138085490835655516429158677580120364499683461273777208655229167304382074754720708321510499880139989663920113852301659682195089755537929415938929523124046733427337718095938813911927198199080441783463296884611826383921623986646448605056596948248064538932544776742904783742520781548589165803393358227334832552222074045421499209186921535736719523629668573873514872489542347470927378928406734324819350945388790935339382392930714140787996923132227449261133271943952868083849670139185549533217556769133689113226612661635833477401144236366477687714684944958571255856238246216540480481184248690680725607845295176804961095659599826620958407353369786854444444313204223267825671168167635140963814034588438302013504502818583986573745488075011847946886402057269063865141900149231482642141178974126266222527950761221620083496509602341470310106562734731402251214965169279069558042516385586366405420260532131423867785027893242232904430157433409168440158598905908708103159358211589686003191707948575732333085419446875002984433883864087399924945496876770807865212554281152129406503077657406258292441001509200790573951296525331998393249604576717282862676710174522358884892024261163669761263367448454222346174235877258620353848259152914260903900982670613084055619929073892373402405378949135062007960391311073449825658174246165596873317606591203452831014914320911691066620378362932151059724497904138334556492812010890742719308644298)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3981650504696468992,275160580959274943604685319674409391618,295005647258146966304593411,2476113429001218344078231377413,251482546378110312668206598,113023686151,3496097431305398786334775842312,2416716486811801317281138251276,2846466286233032205,36750256177291491481102,102821303824,3793203032468739777818262509073,696982703330798930958641585321491863442963,9087618921352024811394728581338647,102823269913,696982703574227489305465317472948042208795,3723878398533872666537954481692,309522645683396082896180765,4630230433353635358,297428516934245611226207777,295010370129103360006690339,3733781915305984529824146789924,309521907705489559727773222,110339331623,3119755196439147967406891865641,110874170922,20690533973234595540424794495194667,4110115682525797128192438310444,2535609509748563508814213518894,696979375635865440794415236090391373354543,102284236336,20284846161032871924516318848423474,112487011891,115168024116,114632463926,309517775202462680950511159,2535609512109710710468713059897,37783526058004213339707,28558900489821458225909292165797436,112486946365,3733781919438559667069225145919,3486308759976618446889656784448,3387146614605051960193750603329,20771693319789193640304440762832452,25962752021863400147132920974054982,2535592584787088904005767173703,261155133526665655663466056,2535592583753909079911220319817,113021457994,102284039755,309522350427347328489657932,3783299521305122741461758973517,3783298311640982981925326919246,2416724951801295813707712206417,2900663432448317011,9500972340922482057935469157626966318520899158,2466273990020326953752115189336,30992789678531565876407676505527897,268413411711560619584591453,302259202013680962824377950,308312096280054001072412257,2139403405146746744934171711075,301051014243997462827767396,31732021037371931006572,36750112053307322603118,295011697808224134318659183,2179001774795568617424694122096,4610306365441293415206130008610395246917153025391635895927,308312834257920928134239865,30506001942105612290022095569294970,301051014243997454774670971,110876399228,82955900541,92084541055,113022506624,91545835137,309522645737434884141356674,3909566521305732739,3441099793833662084,3909566521306519173,94768895622,3333000191993845385,86177912458,115169990283,91546621580,111948764813,101211346574,309521021829358088429115023,2900667845796959888,111947716249,116243076762,3441099793833465500,543216461878941,268413411711560621195204255,413470488450011326327756451,538817878431396,2139414284149948771611616122536,309522645665377284733540009,538809288496810,102283253420,3367343204000553657863777162926,4053725690921359023,101210298032,2139419128709628192471013136052,3733769825604958437173826885301,3367337156567550485514051786423,2466237717226872897385677887165,2828601454055200447,2079929089491877701312470161090,278081423725371495029708485,3060342529211794655077980968646,393664624465607,3367337155829644656380692010696,372358007887384040822150858,411048357058066173695497932,2047372673909416101696358834950747172673231,3477168178373072592,4630195248981481169,308313424607778891958720212,115170383574,3981650504697386711,3723869932510838033847187838681,84567299802,4053699299419363035,110873253596,305885389230775280165590750,309521760131528172884661984,547622561388259,305894982708713084797327076,30505942512520507606339600282031845,4053730104537192171,2525703575124884535462131930860,36601799413621196592878,295009779743183624014010095,102285088496,85080734143383198393100473984323557109,309521021829358072054552312,30993433484724132335303426693502713,4269795122701571835,308309292032646041167402749,393664624662270,20771713123204816301605542233118463,4110115690790947402684741457665,268405146561409287078221570,327668424644356,30507289520649676335466994892281607,111409927944,2535602258555117275268959966985,30505982130228542017157719531493132,3783299521305176830838654834445,2535602259293131199588933605134,309522350427347330101253903,116242683664,2466237715898202841750119159570,113020540691,162181475298689872972451217160874792739,301051014117890070554482468,229719520333741153487623973,77050189606,18256308063624137442074996703794995,35274264416836689205044,115168155445,3763492480381408725489834432312,2535602259293131225977212671801,2466273990020489103136084236090,308313423688925805147920189,3733733552221550857218802980670,696978715159736631650144885105955707688767,295010370147111160102131520,35569466286038946715459,2188929472002876404135522211653,3050362845242548135563302147910,28558900526089675608296515823441735,28558890615315806407566541582210888,2228558066273594718585722771274,37783417958417406105420,4159633288820155353187686029133,301054408534926234663262032,20771544739177414800245473228101459,25962752096817538851017276697515861,2466248598445738116050577987415,4630248034129549144,3367302095947641991225313728353,3242734684593887076,2846554257901983590,18256308055159443653868521228506985,3723878398533872664338930374506,22717170371062338806881139238246251,4017683700299798380,2139420337929748923379275765615,658865094681134689894542967947734140196724,309521760131561166825887606,115708172156,261158970269176840963725181,2060181287704392399250813884288,25962752096817538833002884093712257,3763492480381354750471275681666,2535573240645719407059767662467,305894982168248144163706757,229723652836803212342007686,2228553230421985696149980944267,696981374102783336584288512231770889918349,2505848169197843091267099694991,538817876072336,4630261234711533457,3405119383649785746,3050435380791725033106872866707,15659604969511309263837104999995287,696978712888096815043700384670390925531032,3387150241382492785279350118297,4486062470865819546,551988664080284,305886717450398385488664480,20771713137713254212412011548121000,3405132584231770025,4630248025539614634,301054408372735060392056747,3367340786149004507199608330156,2047364698541441415170712255066095569475501,205376111140952779020607747143664015283,35274390528624593082292,2535609512109908829257280133047,85080409565408419409273415886410094520,3723878398533872664343494793145,3723869935315049426208776001472,28558900489821458297999871284516801,85080409565408419114035370538346452930,673538885071745976042430540937029080466568558887311316,3763604910925408868345191471061,3773395996563116707419159271382,696981374102783342633197795423546388781015,276875892503038181134440408,11062394778565036960462012813493161023825811424,298640689741153570307315681,272040188053505202720511974,261158970233148043407824871,464033369692136,10385792148216774912810595511834603,4129922732009881355036944898028,32470161110855148247021,3367343204000643734258934487023,3367308140872104142332653869041,3783299521305050677263940032498,305894982708768070848747507,253902021222753659859343348,253902021312825652406753269,3763492480380868238557358757879,464033369757688,227301668694507496554764281,301058098532389076026005499,252578308395567444243251493329087109117,459410703171492704633395198,305890112173789270858405887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 537277764645532711712655130830127884333490726737307772867078579160097392003973726304188114188914190241658518668391010092247061638119833920198317363907394372467818029808538855884021532869801775413792071029855437567456942482827810085700838266334361324039263581070656527923247233551618594746527290534691547108985363996476401743642200161199514376148074934950345170149947918370310696010171586329278424706202814315837834621142353886302331610677730462336177034853345045313812614336617815507082212239653811968431638146932315014904286797768007899547005228009575661248044063430848734742557186539337334190456058452530610731342544050176246349406436126186709548998840921829195146904777710532513317338678611091277102285701954059175028066098769306162192814623559275937407769298959567914799604266678436160858663454811805307267469908982251649302814742637739471755039271941799241897704021601118148881817760349829691614031280194704438819755598107746460330176849131352529773020901044105365765661892520496936104340149881456906219424575350139620001402394504990502118165017591265296935305131898773097076268159409520470321834386544806850715374131881647091325043893005794007127342671445058826751334683410050845156663236860865102031191399520642228057763625288838775293638747673883376157539461722195486190663291613022533929803866226459380730751854066065247768100207887790011674842252748714548543525385153509506353165944304852392355932705441415056869856400279317315745607398262152381321929318977339219033115534381993155253014852305056221675305224932827241368830008449424557171851820224100039883596361616876829825527675262516120570171772463896393540687068785067948744403096519740696648033092296698440274671276133850340319304933713083197174779388406337071303507534954566049099265260116680992441065851109781808048835638125025494028886796037991560863622685055799066415075991647633165721486858721450966491331811872403254218336445758239261916795437906607205011739565146813499075931091098199416468863754374227764556884594821405323457418549564748798181162945905262282367729063117886960867731322475070510016107996787098946722989441764389147416441629172592877284111994243317182559647212905217821620744758129033328789987359500726058971214756178234212514046944139016673888754619882679543284055968118636719917318684551597943633689153181600084352946774927279238777169315672877816321272345812803142440609485948225251335581057090763287708278101206122853014883159804060839799755726796191229508253521809728088037878321168452314096503634087047148190556331398735957769872544404694212216486478645848579098667825236090377226869362341687053101318704982366774900967318576061055614802620734250736138816949759528645622580124987685966691059366345166973096941588911687096323383383924438221598325567055191264824219881217882777233387862070644164989757992957350050339277090184858043614339560670688784608039259439348493672035201223071383633657583895876322851715176775026394333140894682749991884693131135709117634308190602653048052186906248208693110712988879725337566282167467355798439535026349302737304416022049785409412588366831152317980436639169089588206914905006166222105156576868776850941852524942388723074241458075817082674412639871835785214881787345531200836181715663744024757855635576346777285794383896694403370498265726067697875922352750051726763278796254859085222231522551717722892721608874188061065563846930528789161223387096909518308318332661618500222097949310209642390414151719192562083837875878782638464238766114675210118446140928418491636922100322760727267889281920414516722772489081264585071006454674746099697922164311508163681292496685535892136647024906403924251866777498172809215822933753096563891552961937987093913801266909596472137749533659680539045597355028138463999071157622013394219644002749911735477066461568339942398)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [253902021276796855387789312,3367337155829698736959615801345,25962742186043669650287302456285186,2228553227175755047148752345092,20528215254728656816774550814496777,261159413819881673613481995,2268139497825436967144715753488,213350911158652800849216742856032131097,92083492891,4630248007016650780,4485992089236019229,301058098586432271553435682,165507141783267514213567019254441711655,165506411458017094789034281427580098602,30992789678532008598214867998971948,29517763210385475901485,36749247195020614604848,301050276302176912354678834,80427705743796209186721612236208445491,3179184782133857213492353767476,4630230441943570508,15745023091536398202709564798879574753651923028,2525669720921750189614031706197,3981527350535788632,146892432085930503468685570847589275747,268414002115584923433703524,696962762638974782829834699979537490384999,5709649634588562268607797672161985380414724204,102823139437,168167706273830821572112055185643935859,508976661703661302822213749,80757600544266084901756893431337685036722810919037,628619994813569410913279514215174440094128969337673856,85080734143377154207030551772196116611,277818063068330149456789276096889231494,3377240671421092814961251063946,2846404714655750283,276875892503018377040205965,2069121502376488532259658396730630276257934,189425375231147869802389764286326642836,2900654636356606102,23762162853617411594392,105505986713,3723878398533908695342758238362,308313424697861878548535451,309522645521213707139389597,2535607095586705494855033198769,169496123834922489874507117809979103496,309521317409670403855227145,2069142770024421090913625362110526580726026,275160580959274943605189786606227822860,3367456857047807555323187468563,85080734133502650473727616095751117078,27666474501114692461457323891497246,14273865431993353348070682093730044500532697380,2179001774795568617424693631270,20528274693987530789730627412203818,295011108088938316237150508,309518217924320462598314286,208701534226686264848368706165713475890,170161711527160271948743985524848073013,3909592909584800054,4558164052885903671,4125765703511382328,85080409446555291025315261403993479482,24989127030200700483504968248891708,32470161148255189768510,3783433712218764044866279119167,37783490024808610928961,4594166460012501314,33208156686498232375621,4053593749522487622,4486128434318416200,3763492480381300687475947510090,7003043844806081562111574187984262487014283597,30830530399284500837685474016794958,30830500685096632955806379701868880,295011108088938300935805270,25475914766627096899847910121707863,25477232093217512236695174521985373,33798488866542830000483,500530266653338143456893285,85080734133506275479650433580506323307,30992789678531565876357098164427116,2387020436816935488611519830382,257530865419563517665384827,291385068013400438760282492,16770857370669050256147540917086097514274003325,10304702164991478401066422056655232,1388479008453439567994210603085241280010653,93179248945156726300742221269030194962366489598379,69792279033161854610878747357520046960989287389680,2535609509748473419240485951986,3367337155829698741366789118451,2535609509748473419229479868917,37635573774458804378103,162184477164676966329528653120705010169,114741616421123457884338242606159006992944555530747,631625222361400860412625312357990850501119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 475634178013532909831150292091539476503584582316612829379224645561160845872981249170599699289598890606782421500896561906364630000274222322676487693397637806499399551298772030336481306770380938172872615646091770771568537098234372046267354302291480785725944916935113600502840321255116621902430247130444376819455849235855882322309718157840070385501862732200830734606061579215084628496236816932607147482694430730302019813308306445182735882648317925171586620250752230798547333939584790116242625691869182038897635182285689359932602917186266529699570787328621531149530133327840253933148295232564946069027306702732121536675363902880155028801903742614128456664816550433712458745689940068586481674740139202804931024339219412818532235500347507974503488640417115196797467163203176253092053510876203868287098973886063670084299750367035693423785089391143602259766052323335155906153416207817427181210702073967553706064972637303574560128374505863972342583170164564783954609676437871316565875739114234219226113143298258379122265122459564488637944421349315785524644347629338240155300093258077515033251928638617400845695570135237147963659550393071431040495801102364717384547004288562810081684731496341401328755244735009478834369965168252223403024435525909108346114436815442815910562810104932562974359903107640487672432000394415957615964888624190729210967415808328624177284455017669108507700131468666111846116633916544263232171489547396577049983111252638083708446696905725237787364038687638787087369867791393730975804834370754596872734440246653685116423584329775395070693602850698621765974788260279418766625928761088399528717848279064189342643132179246690643282230573491257152702510049639266110582858313411401660409949960191162831346151440766610883310126380160889819127856700387059812870363102252761112926123494245691463084120782094803581294047263969862366178663844785724825863011347077664620213258809174365640309244765289726789209234159926496844584730006992565720184438411831264550196995297231799052517376126021169836044330094819929530920862570033644184485320826178859870057257263345645154776432704214215520040137757594145305396660755803199185390727655269296788916786229578042645628341536801293035662150047094033580599042448260806534618966329923856906290353533862342041148776412966308732986817099578549266895777822109846315853651734838910017982221293551068862578456432912507753785191681731835810295508061937561721469983168677830718197246156040253647917900152275481627138803894372297131406095017131792040732870439606072912772679802795723449188199274069483109811455083353993485337061875775246817856342257802468574662473090624980356656516997374661729752247436807977165401142097110713878679271956236180708876453889861228935808522100790194700646361117373414575086286345849702332155907287765302348487103567588974238512630401291391955627555493323830323635248791566070967445363791498267908401607244770571614714592605644578674706055640081524087164693797997882379825241578479881641385117319648191538716955984640860523635852243400850349090463151955005229965395549144886650957012526043343598977967925581499301852548619067346)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [251480184870609704674925066,37635663831053085710859,20771713134087215055784415351216654,227318677565578017557153854616320645649,302259497341747723753036306,2900667843649477139,4558172851126016532,3050424500902124420003460684309,301058541002001273374513686,35274444571820121528855,37340191303813672114715,82955770396,18466394634293757363995945712143341366406683176,696975387951878086046353748768245974440489,102822353450,696982703330798934589699265315005591984684,3367308141019678125708655860269,2436534410725430145578361461294,30993433484724132335303425351326255,3486192702064917774345849051697,18733644194633106411679046253890978254909217336,3729330174547204665,472846642584122,225993748123297664182642430146966592061,4269801720039971391,4558164054496516672,20771653705711036570010122649639492,170161387157184811581522937942889994821,4486062439458413126,15165900697084577683212991300057834766845221451,302259497341730127272024652,2476109802223759482598521215565,20771653708129330787032541903133264,22717170354137377332263135310551633,22717170354137377278219939782105682,186110175648617515027247286822346824278,186110175490105579411574844420644280921,1393964741804221002479084519859043618003550,696978715322035523773821349377396588550754,115706862179,3387157494051966750919270111844,691534195341860557127450378257168260012647,302259497341747719458069096,4558164021478562409,58441194949686898072170,512428528081517,696982702843813091484814840602585442425465,472846644157050,163513948826715592325604758328233826942,23041728512206245416510369722669697,2535609513438380744113234320003,35274372424054317783684,33207039987321870981768,4558172851126016649,33588581533914097254983533853285003,233954513109726622583165178580992694925,30992789678531565876357098969733774,85080409446566175637804836508893452943,4594223630059444881,4269832506096917138,2535607095586705378276464007827,128622001972838703565266767997045593858055806622367,27747218134252147841697,3387150244924393752633693903523,265991427100954327112653477,308311653612226236653705894,1159786659951737321553658097962012832602793,3723995678507222218809292888751,2079954478262363281442927647408,3723877190198438995841274092209,261155133526670056931203762,3733781919438559667073520114355,2535609513438380717723344640692,25475964356764217491943253638814391,538817877646008,3773392363734387113647961414329,538817877646010,2179007819424666690570567654075,2228558065830872860816693533372,5397411971243194900738650048891019547103501000,69794999740409628959107060961391291217817891150538,4110191854149645906175587261131,3050424501049698372588841573069,3050428136091370625695794993870,85080409278156758284847949072724269776,85080409446555289696609179166680160977,2525689064472805861821340195539,2864621454982060756,2535609509748563508813944888021,126951659389628234818737558537022479062,105019397459156566454308576113694743255,1388501613280131897312077593726989168679642,379625583609616523757001435,538817877646044,4100197654363700845700882995934,85080409327713050205361769213288127201,2535609513438380735317409569509,77102688326059419759988004473973381865,11374757678449827597987998877273241634593217373,3837508939080604545,265995560126508718927518595,1388520224176756049167741869214823433804680,20690563683795981453724519863491470,1225144804480041928744989557814811765414812,80425352617808407616936885752469167005,1388520224176756054018793054992414407302093,1388520224176756049182942202581308032064502,1856657694175027646035717114083580578274301,308313424697795897379822591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4129035329125684660715227302282295234074423164583462937138672903823658660188463397441624552163240207732673794292496714810676036204604536958516755629915544471422574507663555507301503866736925446474674259137544083230734458173692024361896243029881250867118825645666112180631635548184140105019178602066401571619310006471084027558696716497150940835579227995837583285871855105201978512997273442138690663912776920987971956094815372218240104499291079697619571891472992783968659364046616722174060249233937048159205173178875443618974553109666731370515126770896165589737047779790761553592812705041793032137187758616046378982833969762054583633230617565407878579297943572493809161275465656895061077248609330209913270473347713303667480812793824896435806893015955069832661597488284503755729029231124863764764603289899867928932215399835171629357886622024891545095168194192921015898805788286167430396315153708475007636877114067336041660075749994874449258832771365356306749958522128663350571381390459829121214337793905374813181648526186700130603958554944704387015601093032101531453442655442922109736470228474469170028051270120296304351576850836923712428666893495248559159745207632578570931229197473363131253596167205939648802810385674900486295413840317566076547730875784587128960752579751735418888215159042151120042900831344801107232114642371911231785356233137594031734173539179556239195982040004105552282039516218399391230885101312101028493961412017416508580955660597092522546774408738281287901830861035520009676685122442989340734077312926792449213762617026164052666620249037557493415200127564717635833566679064587455673062758290909704675804626813752664367636535509883216016907484932376954146619998777412058120114482269524571440393675989635680273509864251908450096242402201533077104289661206692144845821712817815292493651990885038121583982685673950130145600868917796873343068617584780595561479268528771603225141590489626411203667734221790747409371144743943976939527262295768712029234227826063492497386361012756783610791955305052555804330014660188713210642330357516442413494588176112451304411838579871011463189696116311873620847240324859303912250806287451774865249211792453943833830239293476474114376591189993154447483229276753561109361947285308452743925231809945124235622512699592740049125897578387152443950725947414336892981486593977700535937892139560433196792484947790802102120039535951484479515680785595470063805149967081868365197842628677909947776718911491211648146127804649385199692009634027486850212099579553081390489923725281648311425668920569498617350257894140781015673156786254583601599109279895384163116045181901173560338569505201377994643184676897779721906693034171374648927807693786872297577612220072738984715767281238225282443620181406265040097691563664318919159248004936161839977429223434365881950813051433225188501174835214478873394933495147227366250475860373375589387463112330015132102542202400656836761211027724637379768981022716076289121968142366484211115101279072038040240090580632067286009295151139504338681341609192493281904100193160821758899883603329800090165359402372678177715635978833031810395972958458395553363553380796794267040495758524824831397584)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5397281291516832851861497251232790671056608269,295012731618618159744031758,20771713134086034446171294494170180,19473341764272217500552294321593413,278086736225526344729140294,2535609513881156660471224081483,2505862679702257599573681904722,560817236548727,631625224633337783838457141342288332070060,2416730996873926539914798472377,3723878398533872664346716019898,309520579431803472500268220,37635916076618324090056,169497097677846010301360746454853229787,309522645683349901532929257,37635916048028336594155,2416681425749423072234569637289,37635663806857926155703,37635807867068273139128,6277865081356184566142751337950961747344009166211897368009,1393966071762452872272037522319671197081052,20771713134083672740419935598288350,169497097489648884506509942576294305279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 775421425195180067905522998777447312106271507421005944567772198588308314299622533780699942680134103353139209923796942366645836724487396551386885961003174373784857045805219745585561153283936034050893353209106352200214606997728933932144494829725939596070539411165817069070315290713120828410057463134605207426160193735468836706804085165084184266268402158966459087372127033907065476115343406845884652983558986239732030009305978706187282739943079879053745323416305985731907870415240781749330023216214383304667547387760912548062463707543507001065953048957035532974720522976447391798523126691438480504318122513556157230432150904747558884766606048241931492825380885301522961982529015121522136989637752514453420027418829810210376536444272834196681282884216328554675613566942628435896885576806825315051506380931344567535564200345978144521961970202879470495699373613555132471739601194115101977248814172803462555791795754856169658473736210842529529142155682732569695208679174908165053475530931387269246087475101979974734493070329402806107910617453985102679164264691715827662125126193949286319553395360891067755759146471605751339761552568983476890470199818408059295115371663820917570415439899778476734688512163564157096016111772883803960163552293421186395175768001592464016277908179488222395133273343152171728511442517932139884016858428409929454885079744373109557475271634213721068589487322932320571700229256880236651409990414637604921157685080201443668013965898860697871388296224872444542917660433770435370629340617187042907739427957700780963210826828606148391961057673069416288063253455376078524787695074018393952028564839367267379915162411392173663092479536998872233009554951178950914064642906447183454846673325521657726006651170377073753108024905252531306954296572446463616980397984163019394757510127258847329759499269115256808727466300862399995112592960630797124435784184537396703094981009636597066966238519017557792208519971275081414104983440897405907118303849354200935637588948410949763756755516943065327015859632700357134258565462069459533468999530013878294760927600516742975577848342197357197804785378881026947330826428549308195990769035604060663013902450303178648763636899793691350317392376214176464146535429242402482966499555824187693990647626993651774695856088922368581435133329270835228381373453014143222297900027296642215842790339320572931438898151931308082998113059067631244896855501928662744606763810486731723970340242421391987193783971594499396423425722787959389614266051447200625336324676802052946579698550628053319486981972711167211545425571551725113077542723675894852663076407351145766820715879817078356066272945273030143340693653313784095649729916029978395424189678468432784024596054257586459088707924284737050480582494382214842999822796898035280030292999598311026553119170262439597054200033577821037553984328503506231513106273421784557760522604481845614554433509153422)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36011359356102146694664,2228553225847157128276899798537,2594172349196967434,295005647204103766479609355,261158970827684766871887374,25475914770253874358691797645827600,2228553225847193157073919122962,3451292826074526781696164641248536668131281746662586879942788200701512,261154690570570116933525066,152007589652457156501589629229416287683902421376597,252570844993723508733944868938359676504,1388501613280131897320932553352704697343583,15543018744741609674927407212812648766518621817261599472183085054626243289387150777982,2535592584787088904004961869439,11374605215990840502853080362509074617657335428,3451292822257975366803503291808456364548312240777658197359596684091022,83086567334034467470276515978724122257,20771713135295107641551540827725461,1529994602086104729265390968916284338380444,5608090207160797723924309727503687739593891820512463246679048278810296,5983536130425501571306704345018424067772828821519744802492,1128513115656149547521669260328633063972963357056573249,231612340889211071657769647369776375435059389359182804486881396680281045770057,275160580959274943604685319674408869728,137392573279148135108542838493700581355850187939693,231612340633084996300088773546150737052306206870018495132266598664609697537925,6277865072216803399581873743095860003256461486316508028820,169494825839859850747184156176257064858,231612340889211071657009430809938266533670955358387743728529045346121708642258,8544987143942413525496184420477018325151307139961292150261628988772120490758560515766602038681594,41967201334885387929925330489361032015660243166626645550189937168533463039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4013085181803319857032740702226388450021218748686871340576183796641570628295858365503027267961744990537269124940019768577622092880852455107489751050544544932934956924046518736287877441896242447093696032093748416444170985824079704644647198919328273773667782153385139993091850446025060858982294585496408792100649433682711547268746705585792488507664883170303033292333215351793751503193011466778298711673134805809889970221570626541467675904522613493382778527109425613279141014695700261251397437801652910196225899756262800170500559531641554735934810622390710048935290948003857596044340869645367215020541750196644634041572402565754825003175313328194319356430008372449830429829174956109204819571217721495797908605502540691813128113723566798495799112193354785686521642071459558656462803714259452124529996867358361280427874908588695506525343864365078376323431409355399144473422311502693840068792383130645525425235257644231765283401676113635961389954199273846898788396058988549367018677367981842926323610779935871435024937890825892490586639426523705187495877260378466799525771259058411449950050060822144326603804404468004796389819842755652456688004339942263932607668731273150845205767982187923324451511993617699143264073681009736764843938832999268019945646690214641180093888127528341003865217452924460108155707803169533890422510364653209838689060827149771999531494574849010510435414388365137704048167430290596456624270280990135173207147822353038344484579775650622098055902070009577481714286472176943217277230634437358934226831381830240896821293817754646023865400841694558624852653783457410568876662512464102310740982347889635110454247348913165901414903429316736389704455652136305892635106918041041136111991305466723463930975524197176798302177473390541061480251814757022197469219878745977685380083860267211128411173104995264521833018382514186634377533616992747403389447876920451768655529753959073312309268277390511221811367610263323771619998488827067587019104274702171686916584546259542587764500502568519506261316065100625378766178653550771543707016905058086687658290106998205126275200176930547768200322264762281915616435344657353883082135178589330586715424329849558963766932120948766198341767663423484499733305856357357146782310671200053677720783835292016311550648424552743998897044799078104668316965918184369008630745613442706086813502252141734053283977319191228063431587313715355749919041179841860273337208368222893671941738675508621654159762006965830313439682825641700738942981383825785428243629959125266522977181312178799621712878221302053374641818644743187891847984468946193609949720895858735543104280442866278608774037805521806560925596958953627584661657256874099564952656276209050478489672904522945165488612950578210207287339664928375105798535810601532854843604637322962518226430967666303215300523304084636795121896983629368516680863211061249117447972863946)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421300393807925632531270097762796594728729449556325045471946383485,766340951198340258738021697155256348053767271278878847,11419370043255929390374747372162514315795669125,146889511369394916912506330647872020614,20771713103860527412232169717473419,20771713129248412454085742837112973,2525686645587860659281306329265,2525686645587860679074663112882,3451292822257828244204077829776105311065076174308138670306616341340355,3693384937730351311,308311358410295443220341051,170161873994446093104884662605880500544,3451292826074526796670710773777184181801999415103099062840393615188298,35569538438201992585547,51428270749465576946971334227541936480376344862984091667440088,3333000207026233819,1897368294466218809728043318437265003519828650464318227759732984802106279255777785,2535609513290770745133011083770,170161873934985070762307389257678889470,4053699314453062143]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1469667565784173025468620521534956817170827806710648504514449163747791067895503716427422842084257207588164509708325621294534870422220280813195311217577105031871518810782907285626173808138621428209636177477771809441652124022735028231892351643389780371494794661219771280919450348275169328396011763133648270519405790579368252315994866631911137180071669289393423725878102020707430779513445383462906534748149926010032431516046190037042846903189551596439886627913549596435315724266172139858127841450346583222049938957622466741603797662415583660568515020731123117531299573615316975560388253953327310418694637576803226791147234889796344659075710237787530521589518184672343062073075797758535777763767321618398354379974631939794344194075981942391182513839074827824689371486532945400639259932588877133715498784381705446880242457312045812034425203963478322018378672656507839980465560233650494881320097081607026854326896613618057191462566280356591027128339382925610188365342870605896405879861107340577255215571349309242261957418271944614588882635825806086243919279892757180796549136298480563564296690808710808454402464474833240756988417732188320182753394875337125406226522643171052745005440230835958376053228272273363570955979502576153733250993369745549261257756056029649175716021647718859876567663940101002942921658574443077478120752375349726328750718638057045475976512337504030274231394956108865589806650810189709962360453983344975287793744119411688997741784123913551462140508068873667833116606423319634959932669830792351747150742016190993025726626156607156690644636189954013280811047837234539114210996217021571576213031978091540607405761488527067188996849946974948827856331084185621359538370048322135156007198880491083773552733875578642013321195908864058012931237790645275583710146897492755949211071154637430178795315554495779646676161313497367017687633653846412969795396073599741990408886015287082700685245107977553003481752068665669597198187970284469058760507068756517627216846329707612300002595806234265169627720638978424447671745072847358276728108284122032081056216880884209599681840266856127933120663324895819079944834151470642304526897638087386483804630696327240457177955668075195675743801657049473464730133036951140649094479465353511129868809759710822385703592449810804588809670222915154799440880120795130232718232750820358934057475129897402170807705312588724447477400884666620343253157949196363208769922290279501740505409233294794262017472523256874856747437552440525646512180330424051073217044253311996342537452493179794840635528834933292665209249586844941879642165687751135193370100236441210962236493562171011714886232385652667513611943462337422278147848351694986957636666516483679792232863896785812942663760081386303783203064655719280393524862068346064874044859047362668742519957868937969477925648543294482456817161346185433056)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3763492480381300689676313403911,4594197233455866412,20771713134087657903736380098126415,309522645683371894986711716,696981371668616879535610481117577068815021,421300393807925632531269705749533316888333825411129004878207558325,11419370059213399892184681947863272733923812034,295011108016880720856883911,2476175089826243235139169100489,295010370147117771401077456,2535609512847940792173610345171,2535609511667114938090986906325,250569863037253999955964889059222495977,3773381483992360453135567299389,421300393807925632531270075984725111788667787900350169838780851170,421300393807925635089968562196942293516727150574346379700891722751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 49994369209799541749382011224872283241510781347552058444965577021919244036803650363978331423854764651243128284978759663058571660869070346491707644622024866117668699225492223655005948905264599058322575964233784247021381093663805152316390221235571293510100113950258898905361554907791893032040815938329208818648454010859055440084347750658933611205793462710858735090195857826684969577233705585698692049268985496028282862832546344034236742086385064605036269912795851642784012194168342090125599548225637767670829540095418262998341444587162685283802275189431418024165409642811097835989926327056450473602369861471124843272080898535100447336715630234909002986807792133242428022030755246400730611240010612948165310480739905439924276879518505882499041859417218961340344572063117745139790775407671781207308280405769042902925285918051138767207740639869732603964569010080400239540138682332621289174768511666728238451594145519531333837296816151978218511406973053686196550171231835835293018290443419652360689471542703502139423086553877743820632929716025890320114488210635150353898906393661359059836603875514206388692704853474924142610846815644375412206411243203569045035427099625011413157555798694560191730865202528123467994260042110977826793188136392660633011899839654772876350991945691190170740940863433976651064526022487195573081085718610175898702723581431168863831008138547604742720185746306246791435261684676036513940406901525178371689691138444179405348788699223416416420323458952508982081584786791305603701420443646892988209116694968527170602454912262569425673109884533388497578026504313250164656401818940399921043095234274260779227081235515529497097693523492504435624495658431236907497539498965311935826961348641387950582144658815868530006375923734866218814788656611506539497221864253537437476934849293104473797894249182273767742409168155273553488675081616168141525807852341477667369464803360366978018623131353083262613671437417501598439037983313813326431928225239273456997772874749246343413773205531045508472884926161137550829566957117267923050832001057327443685098142106228279871718276118280969852687629952661560969324853828878754465449585651868853752936229125429540506002711412058136342492446539336942122945755631049312471211464194902050364061151016397544934222217312118153155450752274241616472275111296702402139805030842246966869318632725939123840148989855078685267739718504662956750001378166990087072081463667638758579853011127144772315090442466495923414351319563458797314677255218677020002001924151873878789170678590456183525225093077794816503976095199902596664537730243065831418623914520971013930820569399757589955027725737174154944412843789126282817514523590369576007409929357388903257435655871659741632455910005367079974601623417744852270795831691211533375742961866879495045533502851067746763690663978054742449429)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1361274370817997264504687130654354963309594,309520136169443359844508704,170161873717110042143558576968635262166,170161873717110042143486514976281896160,3333061792829809963,51428270728506546939852259002628410347366951935427299699500457,37635699906023689299371,51428270671633305778852510891872671882553304419752083246720429,421300394004144928158618043412819718188234133094202179366450275839]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2656464061317649894125832220003887778103069460756541061826525514890649345080621802217947544636230122691201038933718664480682749373206841678934203965201831145049669983638641909123531929762361510125890768158798716186641499612550115089492448339020274573764969951868823735899500628929541174101050861886526202011058285451082547725468363057803833883631201448814374899910224477365824550234894041833202712749427101418291575462040983109766467691335602053806720355862103236001176054743775446142954392940637613150843911662161991261391863893218637906328698122366909701350968707073228997073720645371248503458901616767942238062683127069395087404272296059643213724488335477964879877340498925642226145725948867524826681191723269132205154196203874614546941226336402238383354987834900327243893740051233964651579798098645053059791576885126556145900722746635297516680686014129039212899120872863696745950132696627601983690969149304680808366282914140665592102736411658469802648900546945765914045789953073579449581262204950748935266573828593068829544663630833706192792084071683857677470617840936479986249798049228001661335534262612836913975304554168745978100929616603488950283114230411838612720109988759332243158113300437407243350260107265585943786518062604272382667339177632821374171339158923321111538557092075000417606730392940014636133366009363288236827408644777856522218468745787292496442773088998010648563414850130825478205959694937052600169634118044107202417600346577249831252845999138789298298101049460882159185606594296160046361336267123277534207589707497678741073326966716312082387660153449145464759242391068164536141059288984898213586080752493827522780947874657877266325216988159456330051315848787948277700118474473925201068788901540489431169592151258470520037475174189554379732201301291131360445935186981955681153102657071552035293413622271607188944056218642996278301679073998026225892039181615935687998585776659186123948394300312329265233122599586004263094371253436241924474313354090058269377870285713451590435559988952287475056087895046073578248810372244506000434012730078083700890876668393240377659501511959160049994845304473055109100717630694100595216206935525822787150682311984697042894293322235506646971288985889318795036403589862671678698584967864590561231709750279634790412168167691699707255125286931098976977164234254118900372363308429585043529365074498193382999042812789155762316408682383457008753607817244569465510353295275481568404021151182835194551379079360993364687496903884128913052634458315991635105512591970341427139954309937606942028570531563772412693612117341126726328346353017854624089559536269417161226085854398124421464952686323534025311361752336386530736316138134235096020269909200461385619182411159548679509093744802399961481167392304796012388)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [22717160465124173262914251028997634,309521760077484973330572807,6277865072220862521786722556253383035817901012732235654672,149556000185673378618320566381085599256,2525669720331399946787579733532,82219102181575714329891736824242801909829621687838,295012141214655439283824159,295012731618552189046367776,3621195402294601249,327668424517155,14273865442630990773737380889439085324204418601,261151591571659518334740010,538787542869548,3050424501049752422387882272303,2047343430893508856515712272018072604026419,34831632655246777525813,204710523310068134973398582521862104630,332092512806455,2525669720921750205012561241661,37192869922289237239359,37192617700917553014337,272040188702045547884979778,10385792154261403776670171677894212,763336834181757950933133045716619715545568268201141830,3723878398533872701730648794696,25477232093217512236695173716682344,763336834181872285808418411715701209432369947969234540,33208084960996975355515,3437789811860597550020850246670929586253831965002828187124208060769946,35569466310229545756315,20771713130459698934467073844192926,3773352469772257303688146200349,696981371668339547112164735785372838668063,419648862644433228085607915580566181817475662851682107707865081822,6277865076971010457507698964560765734226365482271391524835,315254382410355435907747141781161056445231911573978485080345441132650559164395439932223741806109894798990383587436543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 95699004170921143996833099438592519156036546583034090174177673848881627124003166473195241162805341934796978950560522458346016585809613849518465001523503091773098960171010188628441962570307923958491352593116160778689080007489212670519825406641022851575502981865932035714115260944000369914500788555429130143389995586199394137497770629239585004777365597285442949618779569573295606653607544138705742105652598720656254169064993640228724237240980690020896999075143548671846609512812432816055813018875155650638778785843486759164862628219780973686260255662773153516564694391455571880434373438300491011419256904435370971484650611852847820198274824895329755373249815708716927015091471382587064988487071608255818052483811107893173086664306466142210180963079357233618176046180396593544095856438271035361488403370850578828160992421926787904086796735842226061054828727237046442319071023288465818794902230304324632219186300449663362392275402050082439611890188843471596159182662583426788341348123653282902032595764013739716328567570259191264672381787542900459107441106376145168161451811202213831454685656670466395512451763243785699723852358274603734787705141323752245836590930123738749342793230296147319608424532379455039059903339934086653724684835389848915064551338285605013393511071181139560504573138330633922281200084547377396546457228262214989106948574161840040957488952036094450959743606586393063862877451943686710068876020577359405191747199090155154479266770532408207986033616606086863228884290211123529322470407233411535849818345781785209340460053450589289733101562391879830971091110077582082464484165095830246434184190218885841280395663949321163410425210989259386780083055022401149899693078577466792320579226240356343171647123291100691688323313109940149317760190373816835634104793864631124550339019440702369327937113799708114881125469702744745493490790002646814129659723297589575459528409442041487869304907132790362861632842889958338015084322670197423682769607040938900441146782529884870547186378250591555730965269367409366424079192034571954158798050610265948343445060070762037388174283026735764024579846531632647771279944286787352864155128577280497704216473961758945610783510045693271902712231481161110458865506060836512611546764232489536187336236521627784816569762585722568589698162025356072289468036290303949275620938164893215749553767220383340272985369733185905023438646954237971841858142666020544549296706792870054667629841477047174421527333179185244849094998526293470143745916414336724983071634269892655506587406466034137392432719838123351400888792215541054781486134200638642011114444182278166083911039550872581730407788334191351076939647390778248953060659714397061758092210368748145082185678857021227322709221936166094872955575721248864658034588471418837912838425155638213886240310396738922087554541178393186384370049972919982705162958962056460028208901552124)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6253255345617897814351202997539621418136446799398285256856,169492229374514297495761654409570429087,460792502717740967343929578834423710589079004322682569290297026747,30506893262560675186564740404750525,2476177490852416044204969437375,35434113216,464029343230145,464016995133634,36011575443127452575941,295006827147071980487452871,3909313615108516042,3909335605877942477,3909313611885717712,295010368921859365391837395,3909388382436468950,3909388382434502873,3909388385120889052,481642735675613,3909335605878335712,4017487970317314274,4017421996933458149,2720464469087758568,543190959204586,3909313615106943212,3909335605876369647,3549128999011887345,3693384937729829106,3549129003306854644,30108635455094245337334,3549129003307247864,3693384928871459066,327677014583548,5932608075278883310904029640833765217613031679,538792912627969,538787543918851,464029343164676,309521022117658833593444613,538793987549446,4197618765568026889,2416732202847744535641564784908,4197618765567109391,3332927621004273936,3333035391398324498,3909388381899204883,3909388382436075797,3909388378676406551,32469800785501563267352,295010370038993982719666457,295010370147111172987037978,261158675986180504375535899,309521317409705596817254684,538793986894110,3549056431244454177,538792913152291,4269929250501568805,4269685155698977064,4197601170159839531,19797929617176841428231210399312174,4197618762345883953,253900693057180352771139890,3404994012745967925,551988125051191,309521021829217316309444922,309521021829358071515523387,393660598135100,2792522055609624894,2792522055609690433,3404848875600488772,3404994012746754374,26861179837974454249801,26861179837989486635341,26861179837989486831952,340889142700369,2792563859868559698,3296967015183100244,2720464469087955286,2720363298985617753,297428516934245598341310810,1822441184408178196353467165021,3404994014356580704,4629973125887437155,3404994014357367142,4629964329794414953,4629973128034920811,2900529283439929710,2900529283439536497,2900529283439995252,4630107279459363189,2900458905568946552,2900458905568553338,2900458905031944573,3332927624225499519,3332804475701963136,2436561009454662877050690349442,3404862069740022149,3333066162691516807,2416674169685748197033971165578,3333066177724295564,3333066162690599310,3332927624226417041,3441027209422121362,4629977526081431957,20284846014734398791044142944168344,3404862071350634907,3404994014357563806,3404862071351421345,2900529274313124260,2900384138241255847,2900458905568815529,2900529274312993196,4017487970315479471,2792522048093432242,3441091004450417075,4017551756753840564,2720464454055373239,2792359320372521402,1862040760768021310176846817726,3441027207811508671,3440890868369664450,4629977527156746693,4629977527157008839,4629977526083004874,4629977526082480589,4629977527155173840,4629977527156222419,4629977523933948373,4629977523934996951,4017487967631124953,543192569817562,543192570931675,551988661922269,543220756851166,3441027209423038945,222465965343991384744143330,261155133346521670568651235,261155133526670053709982180,295005647204031185825704421,295005647204097173703240166,27747218096864454388199,295005056800169633320151528,37783111678449780795881,309521317409705588227320298,20771604159083880686265386021038573,309517479982482315373717998,309521907705524752689801711,309521907705524744099867120,309517775202462693835418097,309517775202445088764471794,309517775130387494726543859,37783219778036588030452,309521317301597208548682229,309521907741557939702278646,20771663611648759644268030440974840,309521907741557948292213241,309513052187373504032680442,309513052259448690256652795,309513052259448694551620092,309513052259431098070608381,309512757039468324679854590,4269898481625082367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 167665628745655692069704878242114144220605895259843162449571143240811892825817537016989927575108197960743504129449210948052379594349322363990869797439652088628447286422920825483085787306364953465450261370921903822881239362581548475130389457234960392069652581273502502182210909596694761757252252626426777381333153485267239028846370325453088019496420191653018441813871994769236109111484108889982871985103031183457524845499473027871088914156672942346568787574331492158690984458522707116922162292292429554511682519394123612039119609819770417394928916520572207511530632382229903676599101798508430260338911803761767997167398269580443250955167025692607318667002952949547472128892980451744827035133800898939828147969319584655964671475156557113336819266280825959224491221752039099640362263379589814418349194719721154364216379895490880915356637397077998445711427966462970096574530795395622702019539688592924113360792919501899560376262280673607979167866760561430158069282325035898575599046687256369494566696499077065805138349922750784344610378094793028173500616177282536649273963006063007442307824818572083420523862530125587030057953844390010398421955127217364350846646913815404512825106992335377001755007810877553635113611739178570739330593160430377358687170363428266975043237997332330444948774233151290356903378333224202263411206008308941652677009898870127511049570316779831832399746095878149258446475699887166952449711769743641697193386798108658714879803545135031056631173668578036966413034038431509987319445219948601391993236348633481750614324458618318467783842867439461652513905651453350252613953108832294462907781264470994960225531660199848397211338763872406715343976512064016219197660057823115514875927465921925511605567125177336901962858022701999211879680089941174442440970492686562688596963117431124351634912210076663584426652477717265507017106687012875138131365513281305253538764361519843902022453163708846408442116487022750475321939592655148626340762833025487598278797578399313470833344323933740219790980671310140879069315062484231791948482020549726399744143338078272655489446219957090262099026305069925453837969015346630000918310157172335355161971648310363020692836133788412389194211217452127718835250670144683272028179519763686868710406424310145317962375617794869909035878903052315634018955050688522650967421146882057498186206338815662108752003911856828141613097564920369878502879329053990141491896385773249561976090370639766459391302000260016092710494381657766033540780983049872081848138951551965559721398312253905179457284819735078462302497394860124745142122658520007561524805063875283749524884454093186200380236091630946388429141124571794171314978620496905914780711247873046808305002023753842473770511614786338323524910322556282825998656482791624859873512911690878881025197157871935209398853259326906298218221727311592718110662388558826084503056711245761074399462060557298718861300826822914073089864372974300384103806203240434950101581118821587301065788467553317930220161131112004518320896241222139978467172660040136272305029649724923732474030466473909104898143395732612858573482539539596750010462519320899561047299219698695447318963505852915796146104803924978616022356298961952082001521990693525375004622625508888200724601910552218462439701023391012412076819803583922180404197121095362734249550188057042180719649809842987502425781831954494756781319274340)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3981597727599241728,4630186451814722049,3404994011135355395,3405128185109555716,228505427822304283288054281,3405128180814588426,3441165773926574603,3441165776610732556,3441165772315765261,265987294922175630145366542,265991427100947726281353743,212794558642941571084331536,265991427100947728428837393,251482546378114711788464658,268409573888082164520528403,268409573888073368427506196,262354761052225871796808217,34831632582670418061850,19797929663126354065530604550760988,267204780931709796950387231,267204780931648221076171298,552017923549731,552013628582436,552013628647973,552013626419750,552017923615271,552017921387048,4522104459341277737,4522139643713366570,4269929250501962283,4269929247280343597,516831403190830,4305958048057797168,295012584026615990944999985,4630221644776745522,4269863279804295732,4269845698623711797,4269924872050846262,4269863276582677048,4269911669321378361,4269924866682530362,4630226047117830715,4305962459794516540,2540322667446676029,3693261792425290302,3188794843963337280,2179001769039697793960267754051,2468265085219908165,3765255598414244424,3765220414042155594,2900529273775860300,2900529274312731215,3765255604856695378,2139341748600321390945778543190,3693261764239567448,2900384138240993883,2900458905031682654,24794892168196845513313,24794892297952102754915,24794892297952102492773,24795396701105000196711,223678138114639618760288874,223678138114762767283825261,223678138114762767284742768,280502669871779273676958321,309520136601859309996354162,251482546053851139497536115,251482546378114710714722932,20284846138062690803795623184706165,280502669871783671723469430,3693261792425683575,30107626648766975486585,3981522957050456698,30107626648766975093372,223678138114762764062599807,26861179736819384494722,27303361114260523231878,280502669871783687829596807,280501489100014571170835080,268413411711666180753926793,297427631382417280946875018,297428516934219210062244491,297428516826132819005352588,481642737183373,3981663682461051535,3981663689977637521,3981663682459216531,3981663689977244309,3981663679237991063,3981663689975409305,3945494130235157147,3945494157615639197,3945494157615573663,481642735610528,3945494137751349922,3945494157616556708,4017692487531309734,4017692479480081064,4017692487533472426,4017692479478246060,4017692487533144750,4017692476793891504,2535564777426914143719394912945,268409573888082166668012210,302259497161586142177209011,4143764709392558772,214005550966101865803590327,33945342142012089969337,3134881389465742011,230931693140413786476227262,230931693140550127529601729,3711348761387051714,288967807336567059718843075,3711403721937431237,269622632606906276981484232,269622632606972250363505355,269622632606972247679150798,309520136673969689182350031,309520136673916904034282192,302267762383909433500445393,3711348761386592978,2576369085911149267,4017551754606357204,3441091002302933717,2900659047018474198,3152834207538490072,3729294959841913561,3441082206209911514,2416695927988831702742238636763,233959137509047581510133877564958714589,267204780931709796948552416,228505427822304281140046565,228496573277049315358845674,194651372802356177241942767,228505427822291087000513268,228505427714204695943621369,2416732202846951884514156227323,262354761052225875018033920,262351219097215336421567237,538793986370310,3981454772028713736,3981632903649831690,4629973128036494093,3981454775249939214,3981454775251774225,538793985321746,262354761052225875019606807,32174922995128408386330,262354761052221473750297375,262354760872077488655477540,538792911579942,538783247903527,4630239227298982696,4414004872534043433,327677015370539,327677014453037,327661982067503,30830738376838321070445464707148592,340888605829937,3981659298641619762,3981632903651666740,3981393199377558326,267204779508510738827094842,3981632892912413500,3981659301863238461,3981632903652059967,3981632896133638977,4017696910007610178,4017696894975224643,3981632896135473989,3981659311526521670,3909584125302156103,3909309213839207242,3909584115639266123,3909335605341072206,3909562118963473231,3909388385120824146,3909388385120430933,3909388381897632600,3981659314748140377,4629946733313403740,4629973121592470366,4629977519638981473,4629964329795464036,4629964325499448167,4629973125888486250,4629973128035969899,3909335605339499373,3909335602118273903,3909388385118858098,4630177648204589939,3765255604858530678,3765464512067808120,3765460114021297018,4017688098882202491,3765460118317050749,3765460114019462015,32173914188804359433090,26861684241140236856197,4197726519855426439,4197862859297270665,4197862857149393803,4197726517707549581,4197854075283450766,4197832090420259727,4197832096861137808,4197814485347740561,4197862857148476307,4197726519854115733,4630212839019916182,4269924875272465303,4197788097068673944,4197788104585784217,4197814501453867930,4450068853925096347,543207871753116,543207871949725,4450033669553007518,543220755540895,543220756655008,194651372189866627919555493,194651372802360576362458026,194651372802360576362195887,3981536154948086704,28188912916191249410998,3909531332636322743,4630177654647827384,3909531339078773689,3332995813542210490,249909873458461736281574923807824292796,3333017807532862397,3441165780369025982,3333035391397407680,3333066177723902914,3333035376365022148,3333035391398718406,3333035376365939656,3405128181887937481,4630116081994836938,3909531336394419147,4630107283754331084,4630120480041348045,265991427100934532141820878,265991426992848141084928975,2476107382894164710101504371667,3333017803774766036,3405110588628544469,2900529273776122838,2900529283439799255,3333052994590616536,2900379739120741339,2900529272702118878,2900384137167252449,2900458903957941220,3441156977833552869,3044734649991179238,3296967015181069288,3296967002833038314,3296966987800652780,2468265085220170733,2468130931916418032,3333066177722985458,3909456565845634035,3693384924576099317,393660597939190,402469307427831,402469307624440,309520136673969680592415737,287759176700890805498817530,309519841453954130643528699,4089701713528892412,508035310169085,3765460118314429439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 357804800424183256385569385076518460787643044162793079342151982399967074609085372355472871520095189309042678736108693696267322844015005593418751379467723233513817511769600109345535131100471702340608623160010388984071650953510602757236419751512834289170523391155496101383146797502995890897568543348158495370569016555922879545094776064940056648272733951455182652176338611391639626930132392435888161333565130978057220252520046077834710393770170140297369763853879882262429706568158862157152773627554813439563441673589429650227851774776315757203494805159305165310015923103838753122045635097816775723014915161725670494967226085675157496641025365855837132114263274918091840242017864053000722775060075732831119708071039092793946750249623894201955295996519792423082063987888472866945990083392458728518922767854245859824348593106004924699949728459899844781381983074484830611805169465683406419176677430531612176780797731553328786323831705811810275545983941787706926833501702388150813988100857222990337898140077220272250269973224338864232268827169361656725236409150202733448964705633251239295342160671442466500975478125621877441483896471565106132296267712352746306303696835445696414235370657909989860497096244410930666902293938447708405720267473628255087621058625660442760734749206150574947335798505447080049172249949339279632527618037180969370918435188521468445332012955823315192966134733358739719697476968116129874515691892512582615379833603014346304236688037653620595722583245733280245771689329634621167675981950667662032713040302595147136468023828402696058845929008451930183574747560693368494274397619067061414181983695834734721928527879965197218895039618417263067101279460139136953489464446603528461431695085997777659778503794665720082289405599315710465884411469017649912408639967791194556690844822044940331675028057474119909611495343706900648957892766680376356571554852134994823386455182957316816980278796872467019535195619665964726871062338614069649310442057823993908042234440712659129659789579994218714992085475563393585399995605261867246811040181609614909490942416545043025085488353125581788892906779130001451360393191951941824239520078355052185098762182279330828404225393179089860364193611831036631761815281934744801082208813120436577003360811144555146830320410956383526851026099234324488359424398722126386492709864903417485060055722509377242728911683458346813978117887211816020265015811624283047856968475064182407326640779690222758796556016836398456854385265675936571371128492133617970344124400691200334772522167179914933955231178125837551344839671141200075516721679985328052205978320548533949550001763542693357760993626703885283083067692076013566055584623443478983340539834512637918039069698735743505552734638522969055942470286010123930847943699636184994481270954002789693293246786018518779453095492414101947477423333811818861633301089759725982672817827453769999013393818025429774897621221564036692163997813535821336418705554190623839451407551637741205179300839606076951876480954010602412751636432867185570253989350370670280236862805162600384642859897888771829616281431592100842821339007464068764176431421509386685467326422409162408871728460777762733936948009178054585714495206004301756843997560075006016521205768828616705837002583651881353765803024756375547726352013059366280632487404772908999021360359293352596321986564845547565660963362397525771929303938027237717380058027739598014649285757953860425744751175527808338861935768844789438146489686596460496489361463420381870775358167571959840132379007383115284262462849424512390102940329597727537404748379581889416959168049638216052554409594938956243783310735786018101511162686750434494164946229249298365926410628712957039260835576386661240291342537240668068206476332220376375834996495081768543053704582024192845073297153753451330567273994881454654500395247506581509704642096143536600225717415464935166)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [302267467199971058545208320,37783183744840985619457,2972668251002776579,3044796222643252228,3044796222644825093,3044796213784882183,4215745300034661385,4215751927169199114,3333066159469374476,3333035373143796749,252695900208841591641123856,3188920201175378962,3044734620731452436,3188920188288904214,3765464516362775576,3765464505623522330,3765464516363562012,3765464512065973278,4197814496086469663,4305900887143361568,3765464516360940578,4269872090124397603,4630226039601638436,4305953672291429413,4017688111767104550,4305962468384451623,4017666091199179817,4017666091201014827,4017630921591041068,4017666099254078510,4017666099254406192,4017666088514825266,4017666099252243508,4017630922664782901,4450082058265373750,4630226043360193591,3585298547746286648,3188933395314912314,3441156982128520251,3188933395313339453,3188933382428437567,3441165778221542464,3441152570391604290,3441152570391800900,3441152553748606022,3441152570390686792,3441152552137075786,3729418120178445388,4161763684406013006,35274102256442300443727,3441134978205756497,3441134978204642387,3441134961561644117,4305931677227494486,3441134961562561624,3441134959951031386,4233768524702362715,4305949251964775517,4305958061211135070,4305826106662464607,3729365358919298144,4305896488559979617,4305896475406642275,2139414284150363155545570815077,215211524550189711525489769,2079920626715704056644019039339,2436561007091750084027724606575,33945288105411482233969,278081128469113808173673588,288960574339203587943443576,309521021829217317921041531,2139411874859382312565744086141,2535586537648440792181857594496,2188929472002606168336065113218,34388009956585591942276,162177823979665749057713384890320956550,222468621639056402794032265,227299897410698060177747085,227304324917506126621846672,1881862307326966142293371595929,628617437096413976125208966921281306320816194844503195,253896560878381844193488030,253896560878381844193553569,261153657138559822728277157,309521022027578026697698471,297429992673582371053251754,20770930606057578788956996522093742,215210638998255837792578738,222468621639056406016044213,2139341748600753815682359766201,261155132806010540784626877,261148049256180663871876289,1584749446704686358186202901701,27303343091059478244551,143569605772624238988365413941470866635,280502668286327467560152271,23761730499256014089424,166828499292906827820227497280958901457,12982267469818657986979681966959827,143567333845580147722294597092966444250,2139339328387931393361793920223,24352170440183073254625,2060181287704068120257170517219,17526062023222714032383129681833189,1277700417096770157043178679528,261158970233207414619778283,2139414284445511014554293710063,19797810703602904683453160223714545,227305210361248067991776500,261149820359863701973773560,261156904197888751336828155,2179035627817570763241108286718,2535596211121753634608466636033,538787543919874,538787543919875,538787543919876,295009779653006064391695622,143566847107383088137523667474357595401,2188940354106518711008780496141,4269685155698978062,267204928253599367701540113,11017771450274985278399935019940020696666254612,6277724370165843471061116714369663352196805929928472800544,2139310312545325496947902655779,69792323650986470628474864302194222360875791461668,32470161141624292912422,295010370038774063212277033,261158969818808070590868778,170159033932141251440337205470414122285,28041321078955369508145,162183503628755323419111549355014139191,287757109908769475543444794,20771623968550035493797628031806780,2535598631334360073257549311294,2535603468218824695829374119231,20771663611648611601989458031816001,562780440482922218802745601539586380386709708030258504,295010368723722972020092235,32468071220708540951887,170161468177813165923924059079623650643,288967954964510066754923860,1393954106114065040293544507804626042170712,15165900695090572202071140444275536405828611419,2367204931050850553443844566364,35273904049691459267933,2416681420877915364313713782110,876647803271389440741655637952982110088544,25476598186909184560250470242626914,766293813310365502725952112639147526124247179588447588,295010370146974803480030566,3723985993964836054261940628840,9220546866848326504032018803593122535940049342799601610109,32910720952708175342974,2139382852079269301783479725442,15497038643651601819860536080149894,2476109802223452991498623004041,309517774391616823043763596,2079954477524385385892320914831,2535603467922793871796862070160,20771663609228546569633141534502290,2535603468218752640433017269651,6277850110828690433699075037393116337434977442547296251288,34536322565486465265050,34536232504485276036508,297429992673586770173767071,4269685155698978209,4269685155698978211,4269685155698978213,4269685155698978215,18733469952116583471795121380267018381922282920,2178967919116730649118830898604,261147459050506075830660526,148219307371725046228176305033757535664,4522067079435595185,34684058707055683251637,2535552680641041085551484874169,2179035627816958242905461042621,2535552680641041085551486447041,1214212565989171578701220236793348524649923,227316080436573298571631918611824422341,265991427100947724402306502,19960030464274294592935722260114892,186104982232517322365671068917446618574,208701371739604289151116393565360369104,23761694406671751458258,1465838286044301806773513760221,2535567196014765604528758205921,32141826211531478720753370096642241672058911675797137667829221,1393962748205616195613820747478534190673385,4449939106989616618,265990098719082874792455663,20771623995146403237001125813038578,20771663582629964478425108410543604,309521021757291681923476981,2535603467923100116571523132920,35124870803259837328892,2198842667413119148725433806335]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 719605242412964851559098707297719158690551379471344320808926477828440803194980684681374575892379130158382934344501342681506277414188749631627473379767646360891113820507635158103622207153242247625652216829163498181284709132218374389951848386235246200727758386712085608096242016150402817784169124670146548512201033342187894516070066169966216579393722369568944361325732808831537571279357137134958302498051996528936191156479520282266262581888617807608288701146564737803227566477282163747793061434795028763592678358678081393184762993109447123814599417192246892388052769938329903865970504127690925847943658620528570982683661607461693732218414562703455234322750182875998190577083847074888215910019392734619360640790760455809388293008817061082479102258648282217406868088767166298705427347830991535452407481324834644115417455203376090271138856437861035158587921619337751914710554375886659668876527703422014322877851385647853742385485007767974575067910044717215943043839470739746811578463445793785583382917970063811075894784350076221611111213565778295291051641993018002562236819682918215414627335209104652417217738599649888406877104307794194265070447795699608202376977726245980803880142481031226376529326264542264737136521885283954166213445429911885294480964988228959252563527690617781396742775132445501516424012899672936569610121482958568799822352687635626671677892248488764669327469344920371519210348728983032008399771604488476934763811559300474527260524160918859174078785401361042106317117308433112144295926613844819132384078366292073742900625557443636910560743918560830860075246316008456830000681850013974942662236533249449860763511775787809546335618701190452451249350950018793318117988914816273086487717607061467883130577447874244626273590268531462258248400775815428039970159047415371447221056401788494948806924630710287100976012595437114868035406540504697312866959290015051492316918621528949539695722534328603808206338467279017435504042873867503409314037212436522095356308307165057784905013021284134242671147732856395437492595981736640104475981248685155630239286513426270959348844392037458281568270695134230897688308920048987316443592510417943093477583245245959671912819776748064262774174896130587487964011471841492560414087758302927350624881210368899529897560795235357554794530145675267761119728737296933802199273751035779036373367291911201340005075709178014541470916633366959626413215936125983367889428489843192658016139338554183846896781564255496833194656694388618875113666447011643899450889329089287130502299139749275885119184248897625272725498985185414584631712687806345076519526454415555472697211187299131726916854830704917356756722599837234913265429733183847426607158677004699734689950521022190063875223787503437434516555847361095441505829064352895302527881125066105847547051641938535671571501116447707372845622123634745247743162853062961409365519098611125864030540060015858484065638138384721269691318155173644532426320122826246497148802262819496728631659371868802853068360932011953028845417103966205614201121283878717235552502061854876907672437079780733796392254942119519174678751885187536966382148622268382806191163080953397140268473585939123251703346217850960308886394035722079945291181869405359922327139084713541140233838111244306235580060159353336787261812310380391073945764607315924715462201772191576101347048975573331139473152350776291609889278282845144549612554143871733654115698752551231046079789718496229414306061070364906101978304431705125572045966375653701215871167224753441725858933818046278934526)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2198842661361722366229431201280,20771604179638571621174652308565507,163513948826649093879038051512513998342,152007588950047889452217253181082104753582970285576,18466220345254336047934232628509693877485710857,2535523666421370264075031686669,295012729672812405223927316,309521907543375366842166805,309517479982480116350463510,4995911413480617323386063853095877314829790743,4269801719767412248,30993413601521029019040276230549017,35273453658931121892891,2535588959633141468272687066656,309516888839801699788664355,6277748302985281048061417668617947908304523470519795101222,78926084327308825275326185679438933354434661887529,14273816436651943170311017570728058301887458858,34683860315545277476397,32617572777710674947632,261155133094205713235586611,646567598600284225628245410281492202168026055760588342,25476598186909184560250469437320760,33945288105411483807290,126951497169917125697488933090860084796,646567598600284225629543514206686851924285277421874938,9411524326249660520983601691366909612545978107,332092513103612,287123064924724094276169424281807761151,281706577618392367849549635,10385831768338971542009828029902662,156865780270063804130955979597775646599,2535598631332954807236491751352,16877005108871725987103547402497977,35274372424055123095483,28558890615315806407566541313322940,3723878399419406515654096596967,46807490056940041001691788594221591312510564346091753934598132,309521317193497604560924661,26947599393375927295771407329323057556609388382175421219550148906229182463]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 38840835747191724028409398774694443383910037398973051497091165388577412456593128363904851475137595396873776311006457736988260545867519908256065695696421898685765620729139389049344020685654350332773310219818957345690090443611648314511889739718763401289835504146447373798067574931834680634109017310708850937362994200726778705503948977887584819351438961014310065947783537825480661333995840366815258346949465903652844407391152866067381143641499439951018341591519865318783495890820587147169204220928713292825614162725213791026608167093091161488462800481437952426306226923435536290739647504337069014696824161040829174917033825348912712444835593721751713752083878066474636046653432248873722530714798290370236414731384905567912668197670013893620397966081755901359980248209533950378386083613345359530516365635177432286197282549853148822737868811463696015093287034534697612679036693951757128990826446418271627193326164116573881457616120797726546113055411435807570751571835513817401580591752622528566307524481328831074107804534336029425511262359232327033959583602052038832033292854285339661410588699833858777830816443517692926932358691817913156736455271051070308164489687149869559819569303189432487010891117561000172050821381340992173288538189193203512603679294515297929694432905400230699286226828220254714890800038427159631081710854825834656200932281875966856882964330452136228757648725796690338664782290510701707941337001350304484894422379252487101957058705591574478758223364455967179985062082289683696161175095345612587503248225869451515442477936201742063648034241392588154113004075403396050556091505493449465059075624080394058609676220028887610558902683676593454113755694824496924105281191099107536610349491395078804826607892130224180927449271151051369486136039312617347044048602103980675937184419285227344910309171441746884498248788085144236418271887317767524767834086127463180816971125487968960023116195911976091275071552736291659825188630882718683969888927919881762675504753450618091790445028379459421633721878901012631097811161625792013583398529599203530464351318792368975889188561057600003903220622094733813105860229937312577843404742089235085541849349012235333237114855446885692417953578056967280167911241086795778172177506210809577785197928780354122618771993336257617761862611311888439546631579734846224150746944038310636350639283449902519362874827468720720589595070541744568266319890462458907441321038088135169829381565930269232699620034070752340201740697481515683410573129770565619141996869389956938620145688726423825855706417918314714175958116369843809722640103626049807207017622960170208354665820345842797224376275306479961981229980205866296940166935054331379983036430891767900043751284962447000438654106097104350925232417742852213418675972589727637667192283227285921246262130673430520764498349562941350972797247080400592376719105176063645332987428673156727871107863780458759165)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24407338781228873671429813041810475671877761001688520979522335248015077438,3367337155829680722555200909376,2060125674460034647933258838092,2535530923371389792445954535502,2060145021258005555851467174083,36454964027177931059397,11419114137624941900703133083550569778146455781,227305210901715202279616746,28272518972893664643790365797799711460526409730650025645133401499957113146,30254461931863394758973,3783433712218764044866278076734,27747831922914379166236754385318209,28558900489821163078004112544543043,69792412859413776463745675897662739878997283746129,28558900489821163078019504096719186,28558900489821163078004110933930323,8631781203356565153937626084931049159615101482900321513817,309517479045548845933932891,3723878398829110705291095978332,421287335915909808588854786222809348220221947103651354393508098405,3397021115976288838954561253737,1257898213499792208667982180714,1393962748367885433997987246779476648931692,1862040760769246302469631127918,3783299521305050677263134077295,8385842514888769350011391796464587887539433859,295012730825764712262676869,20771663611646397596335467165921670,229723652836768020453732743,233957190387823319561273713459530183050,114634502540,215211524946524076824801677,4364990335613596728830167833987964686400248217827969642902,2535528504485831964019036926360,128623563362609897829503705203651732124660272771485,12008493906012563448923536118919583,2179001770810855669714056524192,2179001769039679858728206479777,267203747914057069894873507,2265004514635143648297930482963120938234280,10385831805824674645782221769421233,178940502614072778361287091,227304325025605710206939573,11419184925000570179506708031067646754269442490,215211524946524076824605116,3763492480381300654491941319102,2831084039182522455194362991921686900746061863026977928124465108714245467641655745,20771663611646398244932978344473026,85080896402660028639841881043818787269,20771663611648758941677901268857286,1366659066207492733503746379583384257016264,113022579145,297427631382437072156176843,30505962323187913631267886192144846,1214212565989171578701367990889923564483024,143571390723706983691033610798794289619,166173459780890634394043350048433975766,303463109778391991545770456,309521907561303985727091161,20365975771641299059039754670256604,170160980676984584779034500592588042720,2535598632218290407782499496418,261155131941134673973359077,696982703249649489134168797501668012831207,696982703249649489134168797521465664582120,250273620558495683493507562,18986494603093320319665847245746667,20771524928510009045533165497102828,3629320636249648714750995410097325545711653924793353679342,227297536119247087384539632,282921259344760264836657649,1624356273226525499034433761778,32142022397903492372505123064205186755310790936819810253058553,1465880602580131108274844873212,84416120135610191061536125089752265213,696981374021653698172928871821921461383679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 83398051458482338095849668426758148735032713540615962341621747763448167867825795322205347200128086628337561734622884032298708395497936869807792446837513562471437116239627909596962600762166251648370546637418885382467763035559584228722811952255747636532998400753115498452319644527726396521767425953126769392107612787544820461240536758815051839282738646336684380225482950930913571743695828305758381243014812867906693083332449062489083798925531839059187528963400367835738760911416077072719996302806447794777200600425262663138326233088481818165395957192516458845201682952893609519389974705882270195666507674357847168114859593215154615674177702866092108620081506204987915618204115300573446560954894342499269948918248510029253472927365703783345835920595479011747788869496602761483082612049641133203192390290241309624761008451785492408176018987306539624647502953441035088580311746532946533853121254835265924120508201398753267827106888680958668774008640221418710436042510040825727492457776296371601124118961988875759095669672034462825711347221726008533627283808594765057775776679058818470456400294837334226562911941743531344277943339367891929888350627702030214916590208497850527080174448250533484066551199997832706340081548090892219321280758439351629958807314061496527943597421174116991349720666713376409583698402964068307186425360017367480952686229464129616323015909801936316254378526713105178813619019995264511694141858725826771401618916666543955661176792126608726613519330854794727851247447901863738713087924551304425759372282896230096305278498012179137423973902015220926512789711492241434623829489073681868169402065313319231096201602347810390540036564926776886019737635111729918598350946950759627757140644983346554831680040782774478968521905807337480291544443105948830703771935685378472750980498903112693634153143220426620297767073092561530477614900340430161719782803156272970807513725335702817197751519609472621070554628331723659743637792064415806746840610379333349849551463495408594728373410768260225139904558886602801762804444922666338464858188189276151760019648694920990831684535604746975517284324304701681755035458501454840605736636330533290446919482531766694854780067759308591762794034433260185138604263707490453786006160908325537292347374751715906294455217840528098544596543732773069656205055922763158792890090679449985981930401663152589466426560624204466578126964234757292346048976792204217387962873380676242235723461766111141724285908422372647097184198164384259840211519733747401733999820618485360271913063582887211327067484425100224923014159703506703569937971445874410342513187770800050056342769635347594963702055907604477921591506495145015137742299205017608218003566206354434263066911157438100803128488553648893555720650914948816247794708911620942794487514272830527374087471213989363818678574686017172841344461942389487142212757792873118610794382434633967219285359086302440906636656777874216579898034886761806485613028192892876287488976676286652029661856778497829113639770908136662234532857913265771975134101172052846687149899097947412920131389064)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080734133473633745173506402570383872,2139414284444898456829077336591,1685195795247935755956533771660247773372436639966619023892449453322792,609852469737555255528580309301057022243369,40926506517034535544461006927055200384179641954858,3089870229954528898175507795050314478063739591743894893099,28558900489821163023960917016097324,1862077030608663110708699836974,295009779274655323624321583,309516889110017677432468016,261155132914114527249052209,222460947289092198444577330,696982703574168036743981425088598362337845,3163444984616396346147232912389044517942644821979122020921,170158709047117440191325819968521384508,3783299521305122719465619829309,28558900489821163060016111441392192,28558900489821163078034907997385281,27155877354625513435717,696981373615817339210677008224256149926472,233955243335930953367348563525986169421,33913100087572523981766689873867343,85080733846266708632088552369308709464,28558900526089675608296515554816601,17850540996659252407963183596745307,146231631844632595875175642670782001757,282921554708838226303332958,19229903306032594525466783772095072,149923331716555035783344740,1023675710514405512932405553099498145329779,36453720791757076968054,27748544975168081707646068865151608,27747218061667197399769,2535494646298489207807038862075,27155408857102856106749,93546631851719430762876011671654853833792820359943,93547078051767582522187787124387058048439151375118,421296576741541313209083568470677227438181819121001012994123903773,4995911440068341651532254238135991194928853847,20771505126306263556753721259864941,46408074375446682775234731841872345440872441623448,18012364437589522808855196717822874,309521317247553995839910812,1393963412008169172878099115097922611327904,25312241455693160506132925393428351628823741095945177708147648,658863765047480833564429114803056401855426,2070073923553399467178153259975,421299389349075267984132935474863579123764506285719335492242912214,216231384753876926118010887303778765328907833213688065125641012388638172296181,309521907597321788165469175,152378361117937927463047449840988867131496192783359]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2030780487119516815459095093504822714324640030240030095979242799383141205186603485185307786785077234384735398698994074767641758943628334476630592861363689753557758357561285316266051387267351515269541181644117662957901964008545225579726141294643312427779172601038321676719375425789415095028605290077768966758294105909206341395236480666390642676872054951846184197373674015540660089585260636768793975214246683320510093215583433457462081285664075987425189707199644453388934776004699105235534831265734710450649303434871181650473680250409949481531130615608565715302845282665770450921838108581497499327859974758060762975111667805405187160109271090039232688984377940111717780873906794287654846970565277126231618778778652858476431059240833160065125773834937213122985770032046505530527591614268789536440382790385761554015851828318584635134702497607146119418262077903728598987705852873450533756349908241747451483546029692047066140603297361847855092983871287402552179307637480738348506383083379073685514971785893489943682849844632687980550432343983062385991711423324637290619351680009874119831186924771767836351842775037861114679098868194441777952163042365055840506814330433115945658517242369676684786465375663269889337977401925074299389204562707105429214288224896819976140848805424200524462609440715015913443513715352244540080933086347011666115717980647959927012055773502734134888550253102790797521732464840580163707562594592042697107740941639679189910439331201315959670406058977710509820149944352840415376450955396797609626947955134125863749539689037263698087568559635051667441895959995334033387167409298116631325670985401283910192889547521894799790012590616301187068601683521305193096018538233341534556786520573050481135455131862224338723183582339251598383061187307419760883507870131133974639248515564500321272349925504687878783616452176839096975489707204139901662692009256869793678399136783250238726980478861639259450025643101724492514623289474818875584239134027657728004130969146622365134790372644566003523676344724191602684378438265736478504609467615500668688580499302814442379509718682925254459005679552579189188891498967751460546371862243651639661325966820743552383467354355161694113546837291763323165756395799889739768031643188337896002296156836827940089329414470149274055443015085527367395427197974892357212865774790850739523727068565403846432204540137178387164972167411089559568386382085312190876366317751554471934010697425689924761727292583625121615799156171218620253950887287772586674693193670266721341826954383916781819851588239363966042017857157120116939994457125494276489860990863179925850517938750682566334335909942655834283015636082256256336174383184272849475121916736329102720714828612665817179340605558053634059049749967772668538480933550266545287778909426085099158949082550774214311997448598698386192027681155964658204059413138947077680749010681513997666637690576083586948753894410185890828145535300691831407803999375578658238578311696)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [47209273371380900669013376512655070836852208048469216739603503,1677034467512700373543152785162905922909283,27586226269962689858565979925820570,67599937363292345676968962969742933156915273413792,29075095441968912053438,162184964378315542895138662998074635455,1393950782881340830642710631274303458817220,46605739850488088163911457632454577244855824226584004597265652,22499584899867781521270567862583994576589208567692203051627806,227305210901653616742774048,28558900489821163023976308568274246,694457719233811179777962012922253123607529807338550607,1263250444722801724452028678094396886660444,8251972704830270848738650541472343243308709214,2535596206102581891103826195840,24106817195243239460488091463478956188086456856407854530606495,83086567383558113670627663942276396456,85080896432399607344208680686349727154,1725643942771448306712602213829620527149458117498442140004286252627406,309521906696472116562376143,7771616839191186983152924554598436541963415549577764434839554668755407460825311917567]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 138179845116994842728453177389535516613212764399152214032757436357198432863422465225541110965077007225161434890544828719672153160885797448611682812372515880217271022537698799850166801455359921048435916857735984357371089933593619457261820215389463704579785867814443324028694512613379933450028840347484564713142210955449869655529621651889926443667028645556353520279566518098325640472928106460344651880364739722425415553881910673548715490390229753947480893054294108892337598883247392634845931646191631470817782418626563436679319957872418519908907242615918751088731700317073736158423001304062752764620616774711315331702549728945056227458545916062680365700402758072978432910182359161490450128454664237143153238035054807670232471224387112957348755879370589780630032068957380583144014127275014329409862396741871777775963810894487975846346799666251018658966797059667640895327334218587669639441282214950926587622253650066961500044295154059934574765352356140627589041750159360015221113225835937909471282633281739197017701474445019816011909980279443720318276868155133574869611873517647086173849020755205255813752960033295971226497650565751796719760697431526602883325227193589717824293883595449091148108931008643467043917667026145337224414975943219621486002248048929353245173385210509479135968287816706951060235790365256956557343918313401851847373891380654123033613062526493227023108566834463865223750864306220248274626625752338304130372557653938492851572195440347989625634312784600612426420352168020975810112460415566090511058236987081307936983318936337411681619209673471298632017657923927856786821409244743447394555084145369348818209016520533251124247496036813387540212125381111983673093676201122504865548199271554216985800466582282363778712929885314178730056633916474268136858576795022395766932222094747658968420460241004403575898166256106339409286738849568601236701516432213100653663105886780027946511995174788804220194676100239493166342299349724835011931367044172732994505410364330864234475162873805289451581684594854238250664599302483652090171554863570465627339193437518061402350477206238112609922887092559961297000995195537310491332748485583309699352525714302617207894230356364300514043434364187688753541965226376890238038381935108467852624314063427978562241353998664640485626638242422376427403585898344218251939125699644037491639245380409378422636615084318983696698054237655997813907795449626995349529424961341015223091876567150019130355293758301937368083742977778518081213731709648779758208720971578081335655485967713098384762101491346468316325742832826144535081964835999475118042359744165679248802089420667896799649550956598301117491186100180615385766943538988272445999480305385639067002749360032194293393470662007960220092499494399113752930303052805241118787536377360759387330388580608448066314798458624082961938817249717357363204479392552317)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771663597138697861373962836719118,34536322565486463104531,170161468227340440968850270882579363349,20771663597139435731136911218783769,411048357058066169668941339,30830530401702795198805484865238557,11195671072365865904995880461569725013209101877,178940502614059584221754944,20771663611641675229852597520709292,2746531358385327358660078361517150253411949665962001086249,3050424500902124420003460167466,2746531360212204405323707009271756294307303440531916764976,2535598632220308038011507193649,1143432118660357444349727765742275932859284320897414962,3387157494051966757516339885886,4215745322583242649,17606389428134830858890051387439037,209001578364660101656370056437452822850945834433842762436500174817,93545918293216596827508197420268712624887538694115,6277748300793028592057752212767532362521371870614023354348,2178967920002462755581871405037,1043071844109467877648896126164782787793504628465840270388435206911553300427195496105574316031]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 37714180878161495819541649615036423730246165678602271815530729156662488557042476567944113025930273845770016204436597493105008347766522774569320020957903691717351450958285454119646868490605587328175220424524662905631046596365811911642455888182168810358258331140316593352873878387928786236928173075963832668194885167131290032302045931641442102708486582947848980362494883823974411696962058558719743713601084279175053555511102733347343000151435462198181769753300818012952241236031725668837917769501256173290839424449341694685660281738390762382007708447357313159994059945253440183717982949460056038108901949617058822322775762266116591364159630828430093465294219884491512491548611041335236348155586899381146943853833863457165268899904382397283447713930832081697272426503100549034714973330621737882924180415941363488870625477996666152173642172457227937383074622269479519944454826199749668267244408195958503087978333473600983323401759240839227966785530917642281580794477792417386895128200031211238535871725745600782663231979678059006476428865077080890466779707929047076067374494441620599845765000259122298857363659249082790233427276859267922410127270317681327595834451923534715252761794706123691047912924599872926895933949833577060040705219241421470458665621094245629008828068173765247810293002472609668707844601951590831555805804678205825703287469170022552832258975103969899488537356905865484328892382544920301082423141980089115231875016275736473625138448905547014382528664314191454571328603077213548813208889862620194532041249569596720467075245689664741727051065374624548247998859819173668343254828440960444133139396818253650603381104755211351747002606767430347130473110647656467714748519464844562357682786002769767939249516797458807893720547143750779461198685147301255936858133636759669374932384477223508845855231638194814095922066958775421513226728398921608839010958348996871500983024710236984661569244891885024077101694884984645714867471165207179225914070010032518592081341225703130003150331517700303389564878706969467078252148432785605425405564336892849695196599317608939841723220130049576510514496489390387083257412284578517509704546774044999832273977622165210729874038464334827239752008618303635315797026481941347002305677827862396131039689305786405606124621324514836598103688059863680254217677816095122916017184269026068477861979109694843374855432694043112613135902540237732457658944110374361163293791957618869509782903393859817793261116100110048705109943172449289207651934756260062228885078943931023704248201639620515911079553847102010643629268500787418256632389124285736788899888744329055670647760331029938955650650775420451094107720366460606358286989424325257062704492415036516331955863413285547158992813320416109417796050851542399562293952425767074021281954174300652347183544901233288274562064846355053717014717665647951397041950666589036025952913761451232502471130266276610564)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [265987294922151439010510866,268409573888082134455531563,36454765969963087640621,170160332115212391907878313500628924528,2476148492572930182280358279299,2535567196015630330859840878736,2179035620733156281831045216401,309519841453954113461598385,29074789135630457387186,30507051718885703751330304679917766,2178967913803419855137935210695,17850105160760309445463618707536073,25512887983967297565474859075166569823833372499538114274310404,1393962748367875472442148667154574142257417,24910286217370176212146623290538633847887546376869566961072400,390022345875697274089144178586121337615576465325485559523263822212,312683631681600590107860627005925863881387879640707305945879198091,9679155044045136116434819746128889754409286037,393313354990339686173454116951236038625541937056752719249961040319,309377356361253670227823165681757006193292059663696082163621870041,51427412279550839823124470619702010288846155692985577305061859,315253029392929032697030244471057647285237126315120083117928379157590278496230904780963342868142788507209136626645497,421298585855491300909512112276643469898737429655233000235608881663]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 335649120783519176647883118272614802662661063984686492829311702689270820522079813832618061214570142510818898427052949329940879380860245709550437157177439491875744617575790444443318535318580784715716752165677522835734524485946467635568702482692813004309736776064454676419892730888502275254293387695808618108923242354874601153437775235655061934090832548962838803415387514065431602440718726085514923693788863255688557298081298296309269593808311253509866447645462380585659689788497924729498435561038054132187525507670246582783820093394708205868704136463821865127623877382743664420870117010603049321327311091223493844418821036171450615759977604659354928454640441955848632864799822541656191268897463988318154299813225679618942098040206025938706603891989475295605423944433548839952600315888935844896431524331753672355229427332552892067963581149382717499560902253302687489142282372899236621333271954983880029053855909582562807147366699408719010734828351196348919477263220001651366235179537226116602195651357633015520741867679671086037991242794797709639078673449452997459115289907752107626412849975326711182813458521220509351791129462000520194340491006604638932174976713489206775074420382046635515364990887272127002699111506709563995379062743854475343194574684210255641538102631556475847508194671768650380395881246951789502572510745271859023215177485165684211809064480689688025270126605412520915135142054212062436415607582546348373741177507679955817372415924130391690669695714778838442901367218282823232212429307256444750061203955073557937918499779322390272665277585800548300411611766264669632951590436788444514347391751949573856300054125158585692960180924800530565719138061418703950963260402145473365698273833866767944073342625294770928627938014631890307708963916387983410603395616444938030925670043510912513664945926492583448277544762263106670527233259913927496015692960025283731488798971744560591951044042759064873371401427944616811775193585541059100721471019020629188758997174380869485201993071137016311884073406800440399172735901198741733625258981939914121988847784145065591976872663730678719551828551506471887716342621811631063617288759122593674795282560568266207970928896344916836160424290262276246470677782058591723253649553529656079137334627862447125713178494493160683267264833719746228858067428417806056178921368205037303528585300606574913735309269615891692359417957923351151977174832575434331939173698371025155796840075591386235191077177185823654407446752422237660939355708187896321231864410876033812228926030194468570925122430415260874846246832249473931680982840262201044463158225762715679974518847984922079297340450813034470599863544063368454135092294831726129290955682631395440367118297527260040005175457269166732641926266488499074367275126300743277832684637118925202232593857614282564868459364680299695536665311698233774445820639764212)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [170161224363048968507995225404590799455,284130922385447976535472738,34388009956583444462204,9946818448224076266951494919852163209087466180,10142403245063541571758180453595916,2535598628086219735279078095632,28558900518836120690575755157486353,265995560072326957819902738,3486193907448872413047189715731,19482031696802539780884,550781511505130495501346675570323105314200690243320597,17526081796417994928203347501464344,2416724948111604731999782222618,1366659066207492733503746379576787187251995,5394947057980846926673588806801092863849595440128160348957,696981373615817339214071695524770775612190,20771604173594680392864454817102626,2535586541190810320817108826915,275162771528850082796306746579377601316,208698694233674632574857093867522308902,335269940138596293705094982421694412745117232922016552,1285044473919315515213890987942162798754605,1257898213499503969488221256495,2535569614457565370476894108464,46408252830416907549367883729223946505039462808381,658570182937877378986816580942228696264553105737726786,3763624253295746788246847109967,2967246637057748403924846902737050786152971564093463247713,205712377349601532343359468867158073429112643927711467897054739368,1584742191379025358923307432881,335269940317024038682302827935978160042975271288486835,44215420440700545987634755433397072020081429887928,205712377349625479047687135711472840805096700224988530351771401178,5122595579135971162516153222727935180228079183261203916838271137004521,378175066554732993885798356553048006985857600354468429821184930256467578600447]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3003948754930271259615421004426206182575498907246090658172312721299182100186963772946056269160290035023173054199702400377061006924189071100434773984687733488042778591928647102991511047138606767773843757214747685733369297837558633930545939640694321814005134407588858746640527450915881093143927241508554886746773817728666845309699899267062339613637612520489897328854281300160934508855401308909956605004916645834529944086636305585310807508158117131566433216279603537094193623490391131313981809913144881746044768186487170631651446339543094833823073800694112844261037408879863886446321447316774319448976706435438492446357097422938740573165823505915125517890261278662556859565609080107486075116940896647301726131442782096602288965064795126584084944801550894983191649485777110995207882400023338978508669603728585378011557334443992040676193753194035874645705954111317448352695175144905729969064348468793050125013999098807647233245566919817239420244317551533797016807937399603448703088948615989473233804536105221780137384542668686660482634582436164003330517392778541984680079978714239871284911854236373348417854293367098671265933464867372026112744106236019438740015030640657709176147083660851249677744035282024276744499517190457255888642446054539642164742270420016930807148355556398114904448795013461832434172151240110469324786653715676846406017238836196091316450109093087948413893467437045977956729266228553023981789556874017262877633068908254427235159128612931438530779048131155478117739702196457127962440871240446351283834854583602746679994135055326444074836344121892038421476432774021455999862957952489376846418554129430470855018982834199378561378333179476291187152567277000845806055001743512203700582764892829113765286897548542322124872323828896076828275728987239564570351412814249882849982804980909249371386541194686901564266100321861090732531700953212953981644157567766269069577026295744659022128149318001708988670712568658144314380885832535952512891112293958085840824823947773243999867061311193229193900659082440164322150120624837066828937703181733711926041758537063263358816256589855285671429660692042224308282214952562768764102291983352786757281244350446285966060773127384977102033418973659929327962809731775115167597712857897428387530450322804768255793870864390158415423614717745231605676524975170330449359393403187760665970171935071967392166295612539365932868527349907094588516726406337809564987753323588127310216459894390201723836206346607379276417745684823550425785742731318063806457526895686347692165013348753072676017431035722281476336200842498999892287803911755031842886449832692087766362759964318933784370913089710271871229453534686760749649482541976285627470025338987521641869853951546495991190955862013195376855040915853756695682470483818214735599955869622533224395533509210173157570571902561286791534577735360809219951109348051057938690623030542713110380073634167769617211093385927532485647600007364302087540879161)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25111374188183779554769233158094759350112353883393823443696658,2967246637057436057373803225707455207351752699346646645779,20771524916418241695876078283930646,156864157677276160919544403385244990490,3733781919733707576651456396315,2060145019929353439854069300330,1393934830117289168279579051821067371822199,303471227354577568151387279,3065326351671916313010399392701667076077023145716137508074,2967246637057436171713995991073007624441179611399213989099,43850045031367155238437749694248140882692280859893,3783443383182509027734415424760,3367337155829680722554127007082,2535598632220019807639113579886,19960030355466986186761991059455346,5136179220060371999682053675485509532071983050472676881672469939142124,5136225294187976993451234014622621137886122567076914621908643700194809,1247988647228101380632052514303]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 22728735107913435854406751325522863428530840478290678297788187111619485488194376739054627963384636209488137292659736017845529993735933750881394352037762060002833444149817653195725118729952716380413542381847916444072303390914087992016113022071705827888971330865733503468222321439271682242843328595958096554744266345554359741385275783961426802217497482002972967020014437598502979298700029444833391551169070031103334884459431757309722028109686664030131785314677514750290056822611791741554270095813308389502823369797360913402903611358771705275044042600192207634983751834353469871095501010866522157988631457201405435746349280506804536450997645699776555679949468835290954766261888147081119770384414860219007134539878454395906677952042022353896009759036956470681780211494781280662155778416149889115346111816317450682683338192911247814003350230817753755925129079684322476804080228509596770836486402454010415683794092605328068090186575771157254205402635287641428229204890235137872406273229615855409190592214876390869626551068826573996995605448432451405779031004789439367951083426506627780308146325145471027706844036958709849553676719689719949521032555528214542510048161263420343856985111323797960856034447529087731136635339335346046665044328411554029540803437064527388672390436499053144652612847830810470432490141550893181668418850096262111692203579411712864226921160181314044485257983720862149989148821992477931918867742969773963010812130365776093697203128563106497588120418033822095908271674970535508760615387768738778483524273986321986707423301939177891797955830707456511302023539209303908199350029665885230254887491476918893191970680165438205395253540404120761571731144446075218431847713215139969641472033259490365360062521652717352802482085865337785749187069133142276136995782267689348515907916380862059924934101880665298065981776231428936346162819706276701980677207120479982135510946644473786244357289425611300661585975276492649192243592503465627507699682476782890506394939807981722903840715028005350142363910540695870971923293599476488715215569152914399068399694361087502720396262675702917615357557658035203548624708658105272962541563240772624804420240888033490154828641881815537343715941916919669241603107973683965261112741929231334145487875983613708413112716133859160135058094653457090951414520111590389551084813101245537247132346129701107585769364067323194165294270733678231590692082083977276119698175727629520258168956317172611258935476000969340526234946962182239872342257096029083002074469721783372432553988156548144825207600794096000228082534885017768503483121832669523311644277595802574728895775083601747518027553447671257574766222880920854031110654112632255597472462999481910758009703974557744168705062387123757457740374114237584080022970727688084607440327075818520794713783365393596819251014649013599638174307708)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1871978128940227150820040261131,295012731672595384574819952,34388009956585592340082,30830520495764186554687263879347827,3783299521305050683860203847285,374185345663075721803027239902714851275662031445212791,10660888785588778901054776067967741510870908542,170159196122078928687156436324649287332,2367161403964789185943174790821,2416681425307079708164027465429,37782931523471180512983,25476598186909184902532839894859521,1039986664816476110624374850135957003091728,3948082698616192927302064454857536221169337140893542956915,3163444984981771755479958560810327311662697940870695927771,2535523666421370264075032477661,1685195795247935729018501012404207178600492109982923568670829521059814,196317581409092283643710979478573184908685068394143517839616948220268957319165,28188894899585663483903]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 32671911900563613746373074728067032440288748641133087005667363579324697493034638549281011796041599601889042620554855001520592056339538547897873853109232641243243411503073114572715076253404043692050348557722020367258298595173360966613140532443944863036130295939400085645138378988820361088173778424392215564430811628472377461040371293414662481579252226370154023180076865850645568830056393086323205599032439460776312720984754108172869201181721183640369720256294102828740533492201911129520174299284687763877495697919090601193572126857619360728218482648363011302283135149016573925559632041154855990093367419509434107334674213179244173152292231386071786282300407046210967661633144695198336770795023219327252371031078015290381098118645797746890134420383663874755107754342697513866016498233771929158479337570436649792890700834985550343536792161308874598947098341685537011292628579592901643111250011469310598737791943179253732243418929366706040780551810651047214926390689191504305508798393870085619955895732648383861060083439692561671922222252874849800531028167820835953731651086520880753508807611149410625490128380904433966825048965110618344029033102748375489901229416690430285133653254251524482069133747443304432589616071771154180563217267700383377178443339096119208764861547292981234073278655662154798783318948236130772798451097337143279286131826621594313688967808733083052228427015545259641933535626714773319129089354154702942594883884493924867345014295145797895372686392688638659737935495159769678536213875178535181692788308478375311982733486379482850685859365193609514961230587556731548708858346182011304088250587350357468546747671040972855904344496379989313205510935884597525787271079379513311479797917242193398319908420635116559676528209237610400393970152128365488624987705106113629774924477024451350786729851000435543721511528134599274235770271636811095868929916505147707481621628709554438739364713877198531046312288175522186489027215315885413407332071132547673179647581627705813938154848899126166077245787558906479383849729712825305794876655948021889014736705194471996288814955515313569906621631972960624909493424956191862535932491749911775966676853958194027144821411906692081579994518744048211077471306062425038443617086097422406976392559328360423597967904187857977448208883338041658981272367917370028846439492593229477170717712432117497649492392546093953333823360392634582093021199094036953913285236148804875001916868223410543036359767757476656727325086892421089783590189255288062558316213029272438305461151060021149523573625028641967199644454769085943259659462111343757377555240634836799246453665311547939766060486823501347480797063973895417468523361419229104242353204628243310474482743789859344070806210778711411695305227778726156145191379105245028854570796422068930250821054855907616772291718235131002185371239000963126820596758543822401920976356396751959750)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [704301061907682333139933391864582870373728559620974601632026640386,37783219707650662973544,696981374021416008849682349984063517507707,5580914672477532039028780857891263433245868929318005285793666173419651,28558900489821163078034898870517892,1822441188097977417226865098885,37163507599840822038220883784782086850402021254357407291064517,41965098347139791544191103027815993813474101148917672951130440076135678155,3451175971345252223670222957544318410271337226247758414842792818163925,1137488924705483752611241654656858932316970925922631963,5709671415983845592686254173430301149606232386,36962640377237543071750188267966017018474730334421389771456842,233957190397697824917944151030761275764,5321198706520943268048511175037962642197882624905207791999,2139311518371659726433461125507,18824235340775347997534425465766282,265995558306801545015476634,25111374188183780803632747664447967392681544786886712011178442,25111374188183780803768863270321440783484618995236701345333710,19797771170528532677318195191366096,19797771156016109621097509833818578,19797929651026764449570996613693910,3367337155829698741366790701532,696981374021534855929305049270319038743007,25111374188183780803741640680967765706407549026642159888417271,205712377349601532343537896612134956756075686509499867486010917375]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 55109256656618843592092548811398036260225112949416847240102162383131431343301022383437195916185270710653002053620445944693548931908990289706309529917327451038393336433623842903069483795178706695994302828800831659848707414612777879723367702572846893613551387116379055452749633045995463713763760998376725469762880153926620816831511616876357774313875495282776864875103464552414341074914919625845638606355504627705561015309017977284084974165585302548393939625413266216244351710066780109911322022120814703819785401496535978418101130729090596116766025076610671205339442714996747153645927229035263513557369147790158965444970686157519145870568418702154789238537806275088017309501482556656594093999358630237017927192512806074253177496580393208468185666685938278728866819923593301501411701000317042007253057943911361650000681899863831991060544279203778015227632256689339267228486387919680841799549245259519775506174890073236404510509565455347401841756550415445305052492453541303044546957998542746558192911971139764788643641801042815612393852670960299500363437012473289348373086078239095790843687057664822621777323511919926076007535540556714566927678731136211678801104190868633308457768917255731516013779758301605411218676745652704100953676744425421896095898980437261238186893074219590434495922850364644072585961724138114455165471141333042214595139507853524644251575382323628166276532834549683177595498458783423758194729902699970605209154640676682873555434377037328162827135861402695491188280480275521750551611226581328921308713640112265680331045534784515595625525288809131846112263600468869938727874418910588636990530358374436033298633211030541512338011933634713391242666107512634378880627190744666828958586145622629068555350558883183498713718674849020309067297598208028364700425995562495773183317306688904411772297994350538840875936415441955351409724618514070162680633521251598040735689826680499620028698477144079300018192625370805372911884943346317572914215024081358238799457932779260886007229591693145137567119414193664352823511889002026672003831147054002118717792237079835701815344097702697305180238248791742142324874518134440217678728894094300335218559445072683446873357574848649355778323009489273011010716033833714473432286689405244173550445423844866826269475289570190312893445633846408025474717868172451519316530489104693879038941476983128361709728099912289532970161679798473145593276159456014361639371857931387352995366345456476871232885147744980895709432115869804675455440067020581204650097434877881132416519376591711295499093653212270069433138609895515002611583812974223355239370593461026749831910042942861408065751767718416646194302587062327911759876466249778211962335562969791521919098549396638036024089419227879343334159318759307834802002193843910324244139017850700612359843113819378912699809259505972203454586993326206081165474725671631359727957825418541971403932829262)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2139398573428091102713608946177,2139382853850444941256790131237,17525824338735171113240961443447344,3065353294456027930130950642632808519614446385116396044891,696981374021416008845697781199944704377439,11151712112845340789462122867077162191831745143,78926664261021521867937206479405096701953097777800,19797771156017880778713777266508502,85080409327713050205361769213288432475,4536569970525570968063442481139768780827759177008486990685,3065353294456027804907039615727453965092590850225694229358,261155132445660990427251569,295005647204031174551421819,295005056259517751550952316,261158970233154638063092617,128617541475307978001068691523771457834775810196367,3065353294456027864796736193812623534646521758216899445718,3065353294456027777681791156954371470298256878402187740123,36962640371251232365242809915003723943668835085910690075427815,36962640371251232365346258413652757527791557359919176985527290,3486291835015143842081210909691,70710963217420000939257273948858710080958451681289473213875199]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 740596750763955723097798215850470816850047757904284638388618490602084161494175912946824656075013736817734572525983231793015586366252043766131244998208840158484181333132504614958613757843336258726045257496849196786085247655678382488992091611491613799681471116822103783374509322954736032482604702552368143022199085661320385362164441273283131959591177193212988005214522392637918636016141642814763239705706633433804411872743959377713419137903400913830426513981256340597942737577900081819940650188498354244384001888286673140101235715999044800427343324784286418301734249548429208826898754678005153776854109234702696276580075981066497115426084302895973451928079002602707060225876999296819323813225000368476338110227296262977778288422706306007630901696129134679417425105074979921842108524667728375969400841851022770067299787730651469875110366149217754363318631698438111473318261845705733981956854228619873407017682925754392060267879309106101454968049506552919169572890781432676913593904301281957232434161417655018058553868186565943719979325879585629106891559749976757405256170034642625324938706307843934384518437848470310215867198703458386515931246946405001368769575005136805018328963964185191137777906005807923871542337659514742054706487711310715440269363856442324093468115411937742930576446659081661900757753665572713661602631772256718299847154956082863683506987888045232011019750237650706936585513404608438155685507928094351836719138040967257750262087769586804911522792612697492616354743842702395941680776535211613403011364423893501881473608635065345796206174158261840195929563097368918132555054761781320388306628482201685682903121853694493355051736477062281483527428137339724506684675240962852101257889056165358588766002329074979150623282887141278635112458298289330887658256911575324005034634522311006750488008164070639866957746716669254338357902858730623487576079613338412859060692283382501954196144978367757194264855293636333195481529540861328851106124967506147652938391847932010535223401680915614439589810611383268578484156205918127004450516291530190775473417021949069073157890695964227422014653419710146163428752851031421745885078561240042054439270641929698753260066800430959037244282124462943629813195547628616307619126849762261604397222589925956383885292010470842263266793310661856519421958648024623991316485021182845858289405496689697254821170878494804396731340933324933553805209648327353232643480213535511172115790910318536610518524931109510332636505155818956903920817087845203272517932996557050063404793956432679776714855599547044893303602146374686504460911271066735018901733450273089536698567943018015558341848030454075206780505636871219166991644450980129554231888623223303797463373055637359400394771513902619293461021493843859515361509765450820366117732009648239712089833321809499474506370476491825952554837113858762)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [374188634577151828330296772089156673620392683741037620,1137492579976027754698009832174031612296468997478990904,374185345663211837408900713293517925484005423709602879,20771326816993160454655685795005564,374185345663228170962512918339764167465162148583752929,2139382853850444818098602657047,84416119897896688413538558281400730911,2535598632220019807642335724861,295012141034357510748783935,2139382852079053137811956057467,261145687928841642823140732,374185345663162836748064098154779199540535249087153536,3763491271455481050865130685839,252563461552855428174528744739916137873,649560388578128563469480457215060571334904525690947028,374185345663102947051486012985209645609627257881937400,4512044055560608841855383344052821628911095643398046402043,3773381488715303467118207026687]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 377880046387387942909878537235438353279609312935165590642280547458139550339526592127147926809816026164805328476692646530600024361947031245303705102381590540569818502821455523126717495316486461572863945766674711117294995944547901342993820737205826595875547190520858219018881944227647654820617951042149905659410980177508848721918375457847896012755749849888531749861263102821536895041579218840352485439573505187302254517236025488407839784824431256056134143734499189768093648334780680662594162815103343851555792057821508732368366734338019568057938222609308658269045784527581620991679340350906709126644622490510795964227931765219068765124510586496717923674461064586403297915999985807335766431853128880035190702921158166081726519991161507048483658007611000803041216253775077685619785985608426443397486157874060460010558472579489475336384298018069051732474777352116393153640685307740039909614821326681969458989822887195926983824845135933193368168629090983751114036020004035581404367827278691079385978134512396769045009411605618278106889758813715786937319097198716611318841236004564828072776302396547031378076020054763685974650734146526811610264449649150006154705414908150172082783476587586342906738886336283168791074365741106867787597002393915328415649213189768938471570926318814349878978925835900945360032155520688497312093761043753690196295805900639341820336528385013129656100008741522218649344374116787807939267269766103616441897126723907077471890473000434000193589143352673727587269685987210240624436438695502601501693797100882445282015979177813552776339790543349799976814228871987022220656404471200991828533230652622823876982916943734591168881032790939387700647816657771759180319869340020651396256405560761608798378696673997607475038951515104583418228101123522279679309826277753734485679291988136454462048779031014781050648983522222373822390692330197283782757388132244472328018106514409430714140044664907209667269642276520865680565769674256335835625692549241424205758900656528179721814729884030301649625072409335093311001461273375126882860797043877761867197524360162926957491701334641465148103536828345605818947810662672519256635910484212238357335174454448282006258075508562051411954709201819398256326413932321113572076598075681569251064963041781016215985719690418629177853001731417145921623161190921739672788289493963662196622170785433356391921650295356067785844620765204778482971343230373233884794709373108295751520304983906799870029707330950520287873566045282340915536642540427789623282495809786062933957820273095509708213078763637698142058742421921284588323993939489225455270859058009327594967661696851240939402258468182946795085993312961418974885604255850144208972558118723692309574433876946321435780955942418808186825309692382467632339145232405550989113944212935139491835885144864631996896836014221340034309535251952212167330521291236902238827985636595933)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [84416119897896687970060042993045980676,45676922078012173071658598620936871493608671725082,2178926812096728680776285046302,2535567191292615268062612571683,43591308852659629934134063679651017549445450432714403824322101,3549230175824266806,345591312190401812983254852932299560832410556997187010198491324802314491315784,49017397430244399458362390012383888445695937871324066058225238,2178926812096728680776285046426,70711110351969757193464474875387720846989822945612117498939138,1686784164753140757981933073674463176950482138671838188437705108192054995243299247405591349004,18596551996449538066193,2535528505667036179848013301541,357111451480966304981178876673524247440525603190143276303182645058,2992917774730179700717581961846743981770522039967939059973837480707960,2535603466890064579184571402108,8519570752193504854072879817168342402715797389,1546368697395332417187813665117891214329743,357111451603592891033847804383842074482970605541834510762491955148,86598967923277454781361773936992796043974782928845,357111451480966304980688233053908114988043510461783068579220342749,3451235209911001258293718538525666755310092153240369278857436707047402,6277760270490902940029358321697227509316402946561429391340,15543211435443301973685514962556976417008965616784026203336134339149136101206164686847]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 37902931699450951475151614749925180307280851961211089929277510116283670057377840843389969526131987407050728860959059733535083596199958123512126300200142754034186934251155078249431895454448815025368335371738908284825487198945409398398649724199858451094485153622572047382651612154114354960567591574253241338590565404641652779300669101233735178074685766373427791000437953761250482795356101222566205214832664824946389661175638669189254458139927330440898984981795684310786349003301597382950063369897844646428918756862898194347584557937810108501629377005277621565076234840237550113458810470796685472403370149239703920983157259677719292230877707185775138012705468371426726401422042445035504715537973563409967829459938956261471564033775791599612018755664136795996780746346436792758401226191754001962838751112215931472281100698111837502121873286652374413785604095202100584056790351329034046773693965436890363634628872755359076723500344049501162075515805447302876627901381207236691786755532473366048817936500290237739163263469294998976576733956141070714478366707326428305789512691707079795205508980311506265271515753845349723661851936788021408916148870797146248599449242692791706058750954015534344369818601817727211847621828029534388482604137326193605922128360872513222170798525410588747231751629547339981538874594732014783227664167263350133582216203096664436429802284071692466327299918977922408269244158779039361448570272619061177245237078356416154187968935705545409192311693413874736346883736184472942846014918365602578241028243152099299691966028034908456032224303446915966781414613860620758577484836314468408974138505893038566223259638601765896572390902813753802718644301661099277296977550368962072084220491640372791832031687188023715923441887450237704836403539372972835318269053682733673256016877472806895293575011580222660291537352983238895976082432354333585773929403652680378912517447750348668747697353322291236032984040836198115442932203350679364829225504221738070126378927838493578555426235686188830958847788484616880699230701395001025328879700895486526435265896726176846149812292276247641083189889847759606850906724499843893191926869915109385615646925995134743130789134015458330838007462916754512441325856164952268910819216167323600464149741031914843826408756497252799494726969087432540600054802550748469554598653144372230303969768030142758172892431421471454943435020710296415560732924551630072386770967422172324935937936170791564304134359758986516016624764025727864598099941247216873410889508167360248230802871812399778871952744812598424179324461237442832066660884339037691792776820231928829844996789425202167134593470437989840211776680300900027456148131989772638594112120711840001530310836810259075525342740187481772391124670494416812403445581160156020635878727798003797864456545213431674835552877997466183175668514219132887962563669680028365873229128997038422454235490982248388157)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93546631873488192781522524812170694339798318925881,17038967250566775238913589023623702496122783862,766339124857012430684505214255170513142162781765421349,194646502501632747462117688,2979431218976640441250374834923208489934476111574556797962458333890920,2535596196657632726184479246697,85080896363045947382709650666073934210,170156112542091316681658199807118723494,1862084285050087471287615637947,15497504150216197642629692290255292,5321375302686785235709923562683669416107713690546240670145,34536232504480978454979,3451263204983699850995014887080543077734403873389006201460559975336398,170160332353003264922148853514408217040,357098796623152488221616633662434238757885928959319121735144884696,80392269251816466144042962968350480918438258461154,10883950697375274071157171193791246886573722091,5983569058787383071969189089108863947138479131488743377396,15543159560587434528911021289432558143346650759536346367816681269519523496476940225023]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1240736965270277532319504074993564541915954404032295196303544317310509524870085593198925132754552217663799747054373626690561416827227374457996842390456863792480963876983154933099451377002755401558106719741361947499532649167500348250194245513271249684960477567694050627846410723802684433352588253664124981921889683006383632698211925854532124806938732094270262918647059634131388888445204486559880768273137196073468979123017942288607458318884806581035824931064798766779453612130282600402219362790877572215075429781586777004531126914136269934605569882098733425590880440825754775227533873295531537505968205271764932641664934602168987101380497249206086782889287399655552799098809215083316720322149643394199900231841390959719648255968178202573319605524638244467597430313116116348449081356348587868994925794131552532425439095637392161201340639967878301564938401599698429773770771008106979536687280574992527480784737445138779205792295586936808234569825193166383067036450177856526255312117106080366782607372872417764070004203862230734574422078466716154902772964457289929706002909645263767388220826982826007551100966147908403284898534607717208616610564362416603139071656678792547055472983268672472903940247641908737698144768104482545955201451138409796712321171841411099641260507015544657248788195567521343274155263470635942001344308084224617065451200441609824835741170068363467733314087966191545791359780679203999755598443351177292619192629595874964738671805622070805719468744101260590320512401281491243056387376956342368401618000889231195809083212944887431745337288848355312644205034106712278334467125359859897615557429866704084478671793854468069228478819869150927799281270037656451207072251368299476734680261116541385987101105479494781259710703309107410147041617302833549315242456118998185410147077074065851267541831867330335069410510297661604239373634533596320109284487742202192564365901092903069475661816010496805580610662760373611797747821163794003967850255021695008417765647259095640060611837244648151986920769297558993928530789512397018522008075175098801812880179446295698498247524599966603794179081418636724494955066048407075203101768146389203285792319580368109459676289849728084667157881114907664449433592570796872184549742508371047705236013424922037007903828571545315902723741665360684045931280643130193509477910372193553265470477800253235636972059274012081299381203018207114128286255345641479668285697574179321903705483490600333516940643872954978261855994498498086253977741799499503573905682047249919590791101602632661694770175371445093148831542034103175451684665485637352612156456111792762212468516031449553543797979107288829976316696631133931401576306784545398850525079669016990261813127918110391839606823337119849822167669201767081326109944832315311910577633118414567943134783661203255065086168864586357681091054970485411600171586585088674988531108248364980012484011337942327029180349)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [691534195747578101651962115835123359926826,166836206648173924227845689636334357167,9813003087995609515713410331308085792603654852,86598967923277454781361773936992796043974782929643,1393921536620168840063261458843944339655404,19481311094466365246189,1465890276201089980684429839086,5321186730610616177185277980949340776453012894309125901068,1125519956778724709700121685324317683093903344702081821,144231542205185259356485363483082869600,58588696765509108255586,43591161697162168437147426961636381924829640671836949566638951,43591284323748221106075137279463424369831992363071408875949007,37045277922313553988560,20771604178434959040322799882226644,357112455817243966850636281059348236849466542011223988197434772458,15543159543395900947372868545843243479340704918159868844569961601873252309639392316407,766316466541142654618593828213192578216462661590862847]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 849080026905366343313928919955588813998578678664869275167917935358903014997526454466499099956292748217465080228164335932674716182875370521091905118836704729687147651889257814501489390564367046425600462498527343393378494928764265949414867768642978326373566187492579847907351961623486513549034119477298266062042562445100977119125320334643014190041247325116805416810930645545523129322258595222626233902503591580856870313074975538736471277409418781388475120600854678283026544047197350989206602506679440686026908937860413200458802082634677004663133636602179647867108183767192269753359410552046214182735856520685481808746447388730880678135132123710874801523160021404790884559956387933421132956977107601611231048580593369111343170699196870785872771310358911945858374105440258262271091269571921120256485670592734824033665058565263397709002608258233491734587740022530635793392907401258863743489371051704874025008667562937034364682208879079751713480737590794582599986063000080012312993331846340430918267055456765107906082418708561900501230131293027687383154502253613893680151274939922004960507280593491717003580331163671661392647257103392270965532570741253672324309945420164485732582096890686155091397342536920027524834126414292749406918661572048308306582616044531181455225369813983889065385858111316955422869465235870269917951257441095967134338097774776656888500356707127243620807565124745160383810022539637500327437047528056460082792043664070616287733651830473721758776251882014609140447468731187510917327055208380814110934598128797598117613631903498788659907974114987383200863188981848534137308831302607916160452867764326938977781839313014258515619534735682842638995993589526694280793750209817982507387347650270132527626353027317817143248781191723286535635539675219665398327054536705820590604870209936996868798662580697491067771640733213051705855191299774037299492690818206598429310361146028797430598468609352982374745075827250290302748757324563153319007538276329453310466440224147832943962542803048529843631246070648443681457869793969265249693926502485940148118924906664388007288123658478187923952754065417050632195536075160112996579200667383012092243467898713521959727111894728355170128375185265777113549985584863647961273608494653597023298459325310984004181653679292912741274023539254752591658681711398967806561491593985050277906768124254102583634674579460132125702321748946634835470469576925987391499723371896993414489144893408339818235748906518971923771573436265323934039878250614552998945141802153823919061849376324109060960334490423402374128440462319116910025222821142213326625096508512954691066236453438458673982757153105835999374778309922306357394822366748692884583300753196889340300297652778753135901952410518772111800885407795150872866488372993536128943188191458192247854485955283079074187684256782431364126704467583346942507160664846112)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [84415795379338193840325076679113231374,649558927076491232566562253530227855051884869758405824,261155132878006552507337928,36454045292853947485385,265995558522983128591256852,19797969265108021131307258585828632,1862084279737208899713297304857,20771534832029731627527569276620061,170161468306633891232992272972762729858,377181789930405517506777918626559621244648033589054918,2139382853850444941243904970185,2030448966096610019133438315979,311024669018158715752898812556296615241451436683160332613687102947,2534434115263180906495754769073348559607988175445096050580465109093877,2535603467922793871796862078454,309521021829408666232442359,2416697142818636353835506486776,15542951981546078427380581998365336321900225819637804998077175667401558660056778984959]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1395038159423231212677224563248740374633408596860511992198748403132316721939894167466465067999318314760179996754383104309257026417200011570451355604096209167442771063245351077512152235610021552320505297832722721496385803582850908752698709257662448346611066672907434720769994928404290993685216567541449109600706453123854778770072752459841161245956230210754550862125390791721788695417126203664813730540823117090892100051155288741887775629156274903298775581861565156104295959701915595383314993369060942018972476521072213859559936866946200767164784087064607492807669040346829100978677391337813989733047248718706172511233787954597434130451115415327318744822918460577744546086101654691364822730653625090821987364279352081645768409612783416082845838129383261473198364508205677385908908998699310367715554215090955256288705605832397283482386154882524283309048231612804999789000907604840742353426151415285445717519125728892635602044444250060362735302149832908070162002621418720880084303983920661266944698823616362041720482896701651766113239182557215015671164207522512828095682642438112091565526198651750359244756054634867166638665239621907506415597756553861787444590491805434113993079359043824054082962190398972248900107839672672006746005841787017813616142965103805180845578781184383453596940051542341401353316232532511901043249137805542758338609929019025422997501703356220975567352147416506726033200904726643427543868542543321519897080559251344549340424220778564423310905489390563878703801711752675274860656082109114623658234622031306929857095590107319587771556153106667972844799013188229997631355864994432815954095013508662167596984880350733528464784514082722476186688405233420217954557633039731861856663311993833551456826501015203054542364849826185465863946940041338745446389234254554363051438512083716760720789209015171418425714922176343833344598711378176921847478757844031611267101845497637761050104997925484936370530022465098296553610770881780769757752880432655206651321966541636912897416788711117766399104138691369015932500817650273315346207926013597605490474950780255904428794527256459588976199178970251808150440753868635844035704238744635614108262001926221242093975854613290368895882441804671152219570358726540827729910064653478090978200858903546778982672276903702117141648651913906221701938135287263242276538537193526353439525242875072954970657965095127089695479633458301353404251711036182220295092178242859944187730237301448390888581682181663141770877762240252458130547260365679508741464867558896517852372749779664174422468248405149315789491796221252429275180885111119766070468638529514921659017500813120928421647741922580405781597584056864916724609388521880769545338077056872619083151059932187608735659946459312735585201856124860433435207517786007127770969367052383211789808479366225271561783829696050609047798514668159496)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [20771534851374907582130056791608936,11419310148911515955226479741719239709822766711,170160413363811540364402269794306051715,251482546378110280455736994,1128483881385618805554069287878209042692444519894797997,309521022099644417903316784,17525824338742845138919611322617650,78926619610530462915093337353391209156130862714814,44215420440681270153454913788220588473952739184617,309521022099644417903710187,170160981271278016495393566037111689201,17850659747015215159496151759507442,2746531359846784394500584218474553224355592961245361655798,2060182498991701489093278453751,170160981439606433900046857082840829946,28272707728724048244528016722134445871340632839468110246943208132672540671]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 10468689289916141993977945873224970355255928398203176522178985595383553565869489935812512137153083275579028742110366818649877364680862926360683026376966606711648382867928439180966549548144464042216709257294199027969815334851928728664364913607085433313489845590786587931309150519158076933358589671537254427821580692869257858808388023403272769093905638014678284225560803015706570422649363883087688085308282275449234900375955688642784312209498449683120356234494672346901850025530135755596824815495186458523279250315508067296090079118178127605497980567147552537517837753402372207780159386885807979842085037647759659120624136811824260845075753588947001146821866294080534624243992451557640689848424211524414625480881784794863802040024052750143218989181265452489758336409781860205601501679098831920198622896318911720497101904540673621573894568025802553107234447611161425803268680298210720826907101645052550539346413967527437934762092876857400743439525640135306521151514587696883665003295183087190433701746293111850972132140011901673305677315654799243426940136264610520312233164222865936060679872675072148289965679740193616978589392091866942220993824490696746921755898589388907777176989975310091882780231902619121071426393890531457511360638603365358843185375975949416018214103285411843007854860224277789820338660411814918273625037415289234547319479725972138416511316348312049596795712414194648296373359819195100773455918008156085810437562289009321498048909747911667290558293633489852583627161596849167717806288266975841332348566577115515582154291778791566214198010785649976621445344040695759972565144170992402330610973150164713750844247649411799341399973375609332011805978220308843524431896051409442503122068142614996265517866834582118263676606701925541433147319983944720699045090041699832277227858645495183317206554696481716557422640125619488507429253844119694013844049718516938761855340122215734946768211234277372863252182362500762493799922847370257914987335356556840667155778168286056428024958296297210295599361395258516336333891517238574290137926645748856669802515201581528614499592272855391703998113491260837695992092604109068497886025282734769183661201037788038913305798575948375737940031028739776180166656774029132423083121815383111705734010033595951355926656338621310330657930234828600692099051143804551337772276393874590048081809656042689602885408862967931541814197113325177917692190437164878655823742201258871143827808324810330070188410578525066121231799485259236745012941245418878765405848866051153329478815739779033533827620283668582939274042122215960259157164600303021653749780528245469761116584376904839580502313858894371816592769262697558430168546808533858986897667390277370904016675878081326516711573304256861702985328095898424459281109436800083687930570629822713534940185050304903524651759117438755509367106749249173273)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [33503214829785167581231,34536322565478410047753,4995911421456877793447598553027129360779759945,1181543464516763031997564790421944282173780,5709649634588562486488870773011447163252232534,2416721324433108794108999127469,454574999820965605759799726,357098796623152488221616590103632573467565759474779997626404622847]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 19432116554276991136091529013512202012659328471045368664742008935224122867868034938643998072003143578218022495740736558989550426052955711681195287091865455813871328614396710364530615571690857605390693557192759534487989360812609156820612620137174347745714162732714885968684720561332579333699461637369672456952242482902911697353813590271674706163419854547578742222023199416387472437642479113863581212729172767683106996250979986980596173341601056267343029629424320156139891421677248521086511318145823364152062005213069154564808117594423431182482775376460546505133816814315628902008208355199770990026682092576501328579492124700958533057519852426051505251235889341002924638077641799556488628597907882094444768592362504693876300957936959525031074016812294086479937373420664191742883728614603002204035354228724114096636058351870638543884676924782559945382014792779374514536172243910095823955632374060426124632338870731636910650232748819526853648015929761983832816410309938800417066868669157050671059476281654541356722317544728662109640348187458204419570871143936862485131669368964768165712597490941267835292524094825263498323074902943973304271557788268261475833986120619335227202559794656922772404140655422672269358977165846566870772983012121819541756928802686210411787941717436338461795560920766873792318552209573009894044617785804710343477291743922303228367392903138680012698437783819900972411875079586612056509222488089599123105401662033950338526036204376512754290732638313497301651433825622329748375575316382276865259533371623167027851157010294727869642662358282298635633400634576896906203880420017324383343106054190980492800208483616118515254781514990634153320109963834231809375213403216768404735737760605071306805448394783141457005754487520888686165117522534622408945928114337816880739417762058859997200250009171067374595941614303360271867566369301788296570696951960629797537497605346608868190562591694049272991756513627433643836626079317947594442397829923799701130503829256162419835239897990772569490356603113951395772863220419272199342465825518252902370519949127801045263393686267777317257072279403529030374826034876555230597314046196470059883861968491905520833777937181238886569728877143136279569983333134128143224932198710470547134379370655590013299764043540543532346151766033770824235650368036833030222225108756361000806547156748146473588620771287051480475011641541344856833662732514088284951337472570131555050487364005165767322349475134874824535803157908415123295721562135253242990855577258012685558613683166072897058527223360713159126998972333207222016347677388905464639474070734144749416559333270092192785355836056410019539792244655586134160312816252507897509267943959477032705177353437168422150551118640288255774214745575118965846631853623822992687631843047556120540068408773780072022982195855738056228)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [213351479155282400882130539420792574474,6302358065398380747788847981462787703270875671105916293681,309521022117447692461953709,421293562653592014404426274382962227595982166839506079544090055349,957874756465781101858724820616612526772784206997017284,14005837207231804223877458999441037937976758984,85080896155065975563353879781588357871,357106630666833528009638534373455400507031245743247206190024151888,280501931785632422989288276,93547256446837478030520227552928802510721870943070,3783299521305050712449117705068,38167917482194754195760593172831039399492420928338731956065141,357098796623152483837111678110923818856511261325930938658606994419,13174672103673277864737203524339848340333687488824163053618858312861503684958258484223]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 669899173215620886305805325778286688707513939844180444676802806025574752737105251441988854103981033222417723865346945323815494085797888948684179820836446723876354391486088796165830245602351110189026094858061706036766480154691277253939740645980514372728619659669016174409624675769657303813313623071404212158370390665344983701395755567853662739926268754197746051948599322351950073949528483820556817576818497897017388593757727231644819452723254041373231029629764518057688323850122509753775167742322959092154076564555260175502687877840310241145641129924522727732872873376418392158231066920158476909591213431970454018134724683372134427558352799492261518801387868519508258183396641617967477878858650056000490542369174811724735367536102866460351625947327869836278978618742456106657141936058655232494711135219691972133265648369389311534934981328481393484602283168720243033854812141721645553698326648147799384008118976447716458216542035009742426722375087220434137491828895003378525634385076862937169068745806755677172871295750479943717239893667181707705377521446926107269307452371483527932433891482456501895938430832229835639440980204204737826693703133289220517562561819954883677297518012109290967831496936089211302099797640633687144389806685919913953301313836916815139366819620319020783862054447618159463122417132512143824921351103617673921378810677045712858493252647437578249521398360653828745678581247723938405573752960103902788971192962242396673922672367861973006010864981690647831015705168427194213066459813392607602460118948172143718384970692199817374899245179693622313148366861753552386960699637328571913381805460380297990283569088361007969303605793146958156829028114706665644489248561254928831529242597036891427873823586296476635307863165231262381600148743325500288002991927428964707155294230812148855118507881708818848941908216998141457446251006074125988765762177251125527974587868995423737097947319734324478374472704154832070605311993258540426593994147085851943436905113357310595187286002210851648595082247991159131781290922359771262247850058216698884186334454836304828806799375412605110900026732183697283773791698786656318062462044591441261180452960885714653170704024710591744747932982535306623617312901981437136325667750474024317652249872995765775037654616473744844615518391278273247740021625788309401470435278871590673872854848994133345947322755375112390400906106287614844545614976041657714272043838022500001219365153685161456040784572754540941842220445696825975559799255455189002092589346378088013778376684325152147742560436517358923310341485560825654358551324006434239165271536963160448069453740454546247181188241590166302731672930307815828767668169475121749965203929202665270870789402418502302024044575442352515792498753481044957371036309730682786478773840886012369686124453325867819573810506955606)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3451274723917335329127915110710387134739357446772326140463666577200145,421293561427583607262889794046339829600401280715092932006366958639,696978713618273499355357021874203723977776,210649694490587276677341710516165929145679686058253772270208472166,2367151726802740031521340150900,309520136673969663410492554,85080896363042316620249683705732289715,116930033214322419607451976279376686899348718507194,28041825482103433352395,2535603468218554270909085996325,2535603468216824822681478059302,649555638162415120721812801023449687583386297495377302,261146425582477985358730647,16815458861066192632015828911533701126926521757,261146278386880553826669982,2967246637057748289584654137381407935777885269251062158820,22499584899864857759705227116321668320765959781169811375445486,560002904435430773485656986686958027561800172137923913914875086370741195560413262313250487297871604372991]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 288608501282639865168566509609064254260726946765191914953637553916092427757506348592806761648230568374141403126242136897058528262853902261268309659264954190174287887850146286885964133215062838978647025795530287800233544852004554092104328927795626273575517329092164362701941764163092126296684847865901183350775063912705969586149673566948141031354119522707861169173635339327414260694747623699792911274900558284179033517521187093079447159035205345511731777215404524725851732816835844825698950737666505812627987281332004148473314548642437582127783665664152200123069585845231692204040842212089518414319922174414865136390892310657820286128763162636105829174717716931142751218616279879922623128957908298352914303203626398578601608465758849042510170793776770308630147456725091630354332994361308117434866985727243076708662294896520222663859744699391699718937736059117483669496896597066651700455802312021382072522195740100673823861601714038243883896605197438968163804941999822204780199874376330031541380229662714638599208561297427389476843108932443058414613234111622555748919177054136075722682460828584826099471025788857944832968362484552643707674092499941132108202106014031538362120671852514714948076772295368737946985901771864229543655815560104952276766226382947183223724690266252874883132153741204784840178824682213203570645291514526525073086600030383003097492731070700061331463572299297213291626873031130576658540299723115853534306652415668811705932718374382694394193118041962785524618142537708131541701122695277337042184364596087375063044870882110456549022068881061572301618779261459345326508671949289847691308081995318216616774032013580090420783139865363365620299948064703803332723248516561143810854187106474581695437838833717352235436648909623597997687198413863445313639396709570582474220577609966415680783151977504629848225132026359349871237622405909819340104038314472453981309261699702038395629466742176593882330618806357750638582846042635098488199657152617337185701759608028503550980810896437770592700675680479064211900758724267618727806525888202603555503903484344456827219084731291083443725588765476825218547807676227986333786517370049362952283657079939272871451004159664457635294013257932450188496539116513162732356537474734879583237364010595225075778043257643899678978726922900370369211048240922456415020843166072820764945157864628483346724657881492313304185443803751113835356784020778862155157679786719717498741801788683194528633432024548774863879992621497906901405492796416533723071932819599778391847666300250388254397712445793081468381339978945563875170660773858900681569941412453911186852060841752319113117887379634208701855191806360732249806274123549686412377755062457664768571393553055562347653244612246825753011544343916946044625787157515133341188129235030570074902212704436012215401305519146483682516348271333152)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [265995560090341356329391642,261146278008532001342772765,2297877862733449157974850950777,14005837207231804223877463574611881584445314740,261146278368855160199468823,40926506364569425404002407010053119975380476155723,93546720629981966760006938847089824081539987691364,3387157494051966750932156602216,288960574339203587943061354,170161468306616960515737064056525117291,11419342834629717435670828586998769538481215344,40926506364572749041929049972588888034909046101873,40926506364572749285387293485534037310329416243058,45676922078012172828269683377116826406241656297331,40926506364572749041968667680771143096364821829492,4995911421456228687012012574469353004614473589,609852467465895669358650372676974136448886,4305953665045813111,386162717491803915939220691562015639418069761474877304,2972677039846905721,386162717893282684995112049768541470420427266175981434,31879288692395890235260,37783165745836175873917,265994672646913230212192126,28927161102461859157887,32469494366986883979136,261147016094469927641077635,34241048387993196058500,4634640700924110983394121367392593104614338313518756321157,4634601785518586476746757475958145017639325110278717626246,265983899748374183834048391,4634640700924110983394121367352975396432083252062980593544,36012007788691680155529,37783183533699854129034,37782895303323702417291,295006827147074182463674252,295010368921936332549576590,261158970233192013135501199,454574852319145377717311376,411052636684676875802007441,76332696027356539128768414875633441156348762792751484065208210,302267466641313578116732819,297431761831604795537119124,265991426614281858456246165,261150114426746624975329174,253896560373899528607061911,227304325025471571130570648,261149819783396355015104409,413471373767621662277949338,309521315283707463119886235,222464193916022786269403036,222465965307826231103477661,3367348036899945031578893309854,2535603467923406563660082730911,625317445856122728936715021585118760873155038216326884116604049312,4995911421456228687012012574469353004614473633,2436527156283483226676721899426,3109852877228238113106425730979,3763488853161210035821708498852,2812711000025158366473415710629,17850105135370505888174375017666475,1267801729533547841065360971692,2139310312397661472357356459949,2139414281789306021509197715374,17930848520775196220440383373334447,9817835173803248191738478056167344,28558890586300848794992708804335537,27748544975167638985794910595897266,20771386279225018552927245278468021,26043852017422370636793523790075830,85080409565396324542186070927821395895,84415389731118311823644582324145379256,148219307371725046228104183661603018681,85080733846231645060448787113307690938,249922448552422044208484159472370603963,166828499292906827820281540474875926460,85080734083962077540762162490191435709,1176138825676867330785133067982715604195270,40980083576583485679035969725174660944311181687499029049956295,3089846280327019496262619508695600316010202712619430107081,2416686253778369719493290153934,34536322565486464948176,111947929553,31878153758902320125906,265982719535091023790266324,32765308862096431929302,37780733498543997507544,303472260372298475667937242,261155133040171328833476572,222456519457936985014425566,222464193483615634893592544,286547592640418585009412066,363697689491931661174291715360102552608595804221771909322076772324,2535582907033158461037272192998,1267796893830773849479407359976,249919852403992775761147759165726054377,10142353727461674522191672728606699,362052183487934664920113073238600773354546473239817739242331101165,19229903342308632714966078421948398,10385792160306032874743317551568880,14136461715668630893013797580857002564318162091669794541159749243776718833,1203382021391119100291639982768276772771831,1393932835057796240167780424645532648495097,2535598632218290407786259175418,34805872744225563285568462200428539,309520136601859292814432252,10304424831359697510227923646306301,295005056259649692946290687]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 248452503144032686674135144254214574193776588085312261423936850453562021944368768739204472945327238356452478242484106916166274432500223144139615908343651581854249445378423037756657668827232061910533167335172554979533774008130930805004427141851801338275218376591690995870702817201530377901598948396588139189499607149909526797200329973914411664330277185109568257339608035250551938539758541057253244012037744177542566950361063910099639858077359964823056448585917264205469263608544733921664922171609108810933347898189362840740587115521848653975864323636157157246500985321513362339903755132504467712746168253697342600606174489457726593749302847715247852800552136522938306558483447044671873923380204333731557062824882187508277369714135216172915830923880552604330903375711335289104693904029183347128908051066530883572131962577687351198220489944643554980567822088715214469509510086846899669190990383362433942167267006692349225170719605861700534389615527558173050270471686490616438766683083131240538326939378998639326935839600565937114948406415383166090382775674249634869630666030705000130696046480191908067484988623997728153414780346400640229069346386926193729580310080329179658571273312262147945089731319945637793702309132473569857981262134175469254605079883996410625567859067949303903969668118806472241689216104578694285396624945689646774272625152374986431507954608786134140076710632283327251282349766704129264194297405206589401357106359720307933242282119350933007849670732170876448333458511752384110761285240428912545874337950781883245637987767677894128521703223546815025209158305199772728802167479384095193496199701929005911267964325740729497644496384565632746913131523993710250085271935880308334249128249058832418081984969570890321392843060857726657810553202995861675978145947866058360897886494323638159780795495140070557965903754926994315586098924696263182659274840298933243218387227722177029936693195294899685117430894412947902706552316856768324100845729696881954682111507834264677573368224617802588768427585455603665371504210310205656567339166656508294230547489157112346650875656223107889349038878775379018311550352517908975909255011937004497207995149339023033221076061444452862559005384440727917154577612340709153049197979020770674328150359865582532859787647132056224145989885337042685788820983989085394506648136624630564367271457420331100725495724419083241768846622358675788646828657839529771744521544803326061184911664110375048314027400254035019722756135832714980158473865320195439120445971617611389721943658345670478456946791267912428006301933937333154872625821772596912467067689738548573833844638668123621830543622556915907865239403090789528523530571474113283418724061339566330661425521081213636840261945876641893210726045553992933122957330673362284734554001835331509447588134428591334708587620248673934276110152688563655705288431129473872692851117399303775946589927376161600673809721340866729291709808762321793603773663510132465822844591509315526264561838190392781499784978528304542217799857123995388679889962287266664186388270178791474747945703846066754048841415323069160449270281785251560781895609201814385076533874794932792472915629590931332019120470136400591297665009395807239385785829760752042068)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [27666464563740175296339029747750912,1339513579948089040129841248959328083924998,2416681417779997295628741400590,155538499742175933069696183466681718804,223678138060719571755390997,9946829341247988720058309941968798556655376409,35130401237668093864627041675008026,2139311517338515957516159866907,84416120086069619604328332739973503006,33832327020620519832999479015528481,295010370146974807775402018,84416120086069619604310258960319698979,696982702843496172789981111226475985131560,85080896402647935396644543494500571178,525619979147308,20771663611648759716404789316114477,34536322565475725695023,10304702164987346168193954175965232,3763491271455138766296455206961,28640030157249989430477396732696629,302259497341694917129951286,23123214749892438353622262155466811,295010369642523277441128509,2535569610030743232707168852030,15255103678543313638742456420062008920461072447,85080733895791564791943529023392471105,377178501016481870773142549710152377382597370099193922,2535528496811518125377856493637,28558900518836120690606541483464774,93547256457698592356981539955834224057236826642506,10142403245063246333712832389961803,2198811229291168968606778939468,10304702164988674459927425531795536,36012007784290412419154,36962542264593834085841833039851793402761161573160258487376001,1685195795247935755957264656299717969627482379053192688010526116468892,2297877871588480788506247714985,261158969836807070031829163,302797949921290095536961237529984838665767987698710333233375402220,2436534405707068896059181259010,295012731402225464567683350,93547256446830831565884090349000608301585867430215,19797771156017879625717491373463892,2416724952244666249195367848285,2198845085706867772596064836011,302797146231552685908213021600660298566676784601544570134132611535,253896265442083553451727320,357111451480966304981357342524808421404391872511697616821039847898,302797146231552687735268561346138815559924911531128659646460910046,5345955096275116910142360772721727248643017370496037575140,44394753354860471217683311658100324820899112896486989123049957,1808375730573800700717096841064208246875077494507001231592330354363590837981862399]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 7583749081111417783352344921364897843482668302733999330053685881189965561683167033452517882010747288113484788075271066955756343846926337629435460225227482514754835288994968455945470905236543148907853981436410916908460996475796066013285962462504306656825381311067432786276761489231878028195561450376602150124037923187356377488406959709772780216136906669787021639821630132189627659938628167075430093522140313817905962584472518953918699280905887666130480244003382264816096520234241537005549660819389581130547295912110425115862881377249223276710962504204949458811722545995305181736369421006924126056184374822204845446414393875383237761139522552488654482271288873550493556720876475362635270237071289195656512554556624946725380810879997931896797691641537706602899718185117568316265580787886591666633642412127396407007433781097132707592144581654250818922616822754477733218574269660034980157141226793114199146966186800708604071141543322029491637544892995686390783608315651625328092542958504322979155476313546130110524270325293330145039524303426610428471245208866436153671729262530954060065564881677437166940632018258316263824708400993587054387220863850517856324185735368340310070178815406061373425067226632574703932622307985083264035928486253605160605834774850585346162651296382655117068705856306596869098675665553816052173347764432156728894741450161872439075133510948058609785293534359612765038040256268765570836376868330339255568484551405193633910974158964394194413680572594496169370581274655324008951180558093515027312251759359621038575497628626849811432403462987920286839130594999777843777341462727147233456741797402882656654265858749644608266939989482411781659477079187424531749216687842034223042297988593372572512820812735152827122668733479352134323978513507360980008602014344799141164568384234814250152062733030313262952537511153205765967390325614263986081467743928255617559570255099240153643363731299378634369404721573080367197023046361076773278281448234975856629542410805313808291199186303692436620085532923935365315238547929589072342499979119828239125928228184560385570715134267733049199230765919416713349000211719728854730339824955490072208770060426753977859334643605575693281168555138005405559620141686750860994193507792141239543560209773673377501223631503339344329367230031188902363809232971526908920008097526686350034752073059961109449705395010517498400865386875868565598633422054376612741089372388888644938449521978854802121550982800537121575776058371182513272709209027113080935466247603197641205224761489681521811299154075521891256211124705013031821848373134269333266096337633653555147386194864228393464113386658828605700355935505724389642520034495092288067199538124087930003946012874750723744737726494549752209944647751942350354459997273558258929274890050439179283330474994934396450399180210481925261200766861374723934501086987578032434737798939572634062978815088865470380255789804405970397102230010846317666550785515510640673668260142185818567811391617687808132344866826676456803668689502869941769337924118994630)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [148219307381624932238080345750983694882,4512029085033426947087015138336079818004053735192824044074,2198847497065253061516075751979,362036314925668831390243960851426522510441406154906154761573554750,107926853187125214475944245577912254411110577186663507638864243949738415238275091818535544,23964561991825418981046333796547218928724611013223300761783686387080813205,25475914766627096899830317935680195,4512029085033427012421229587156264802971978362092320643837,22728766788543378643745,1822429098544362923278727666475,36962640371251232365242804597767192536159048771880036350745560,19797771156013747356886596829600732,302797146231552680426868192426548227131947687790262522308890909689,302802569647452059269106939172505512514594009013199770033479670779,26946898296523323875477541897270728774391096385911372379955566632199707647]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 73712332395383720406834891824640241441783895769977455082034702147897708969535328873509389777508937880031847981484437674525187087251087011532343139136232739857343794519244988804248944856549427737533969257154341956496329685914513251297109700457403861627628708238892696211440992585586769659172920408799749911009057237927095871179087037993255607997487826003796137922032982845877587571359867850449141236916720982042629249150085807333802008967381845823632988094805669355724458453925748258639570485167491880530752957529800741601877508048738382838085167108766763996959659347366288302515592677168206178372857866177712040674705596781077835071999559451932825407438889628947196953942007684909703826736440340934330107104653837206412067661389857433671503537744942988525556659005051114267007371409946907043002623211118147766071674885075670481995337524651605053116606112051747902398643018631452908170651484298478179895637731981733022116823879869243619781810983725523399445241034901738670525146376236142050096869994878167188181133279768232516551173144615974513329270308458875353012549603816068988325421594490535819217256996034021473291353355218073651946527790398545823948124118244315500522471462529298934212979909553341432687548991635254667292714395888446140147739852777813227116267472794941991283330742035185375225057998243332309288384771303719616841331438445045613850736302431694628942958833542165980695254544111370542549166130583672368246275458981452414485666809240373229285983937236259550397546790863489299651275808340534462499199528522880791740890110540995019019327342369697572309203474525997599050476844206204153623334338503858901873156964226179248703392407496700786085487883147758290744047599410792550441285639760461924443016824501167947005694584287983618039506332654401178053397139186167591417410282246784442659973778930750951435572895881921219270427232798288937782436030795736073844446560927043325623993371193189371116852339351876009876563955499581355431775510590954360417851608693787104806699259773648422035852863042699331856979866830354326198971017434493248882615608665532544896796612227353416518027839749805725117184183838436394931728039363255623238841731440002220577994943385909576741234744142015420234157997283317242065699655003077779617944532290198854527873160631775526983378382131062807412953672302565490777186006578627404650306171593869808077904345011899560600148765561533332357345315134867608795108710828855297941330631734422602047115139565122071997860064319447744013114379142768458753616663453889451161623321994996721013618943076258931679046613921006096958435240176080328876334773842788065869021017699864394753659040134343841755283177998035607754418336137906620183382677162467894926572894131945596991107680704807500038956424506734369558163518504063485775042337335308663764473939817773086074255256037208740373087591951603365335771849500116981448828094912048133169003670552)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [550784800419119489742035311360344604893703959378058269,12008543421196725100011542805437560,295010368525626168585641179,178940502578043981342203121,2198811232538048215144958811380,49014356881259415965345094680033923246311852576316317734722896,1802643815333760995982570380626,2416686261009979848927722757459,1725635715248661643806227988349475071616393110678145248821647885393347,25111153472905473178291770017889030363830083272980568178351559,18823541949264540235793133170351565,14136461714022322572419336806533901923304543482759263794720822649315319274,294996200885657632695410155,1176122210326840780293875381742172105367028,10385792183276656951541935063719417,47819882243535158261888689643631953789751079042728914696007851542353731071]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 12354400328251375684500336937629554282111346302975291178169401040406818130686273015791312042210122863110739995699942898881291775085579319815063586360068114119793441868793404012504962961926617276598102631806361928997497872645406957262904238936208452976115039335178185191443087712133427866346611192859024200709806359554318682784739953437393881791751153215259291070500564544962448005828066520342742774037881966730551626511433070478438925896216355610735837736946527965153876095902149765133131108664866661355710233561984562763361254884029231758255966184562783298338817860281540829432317270998064108051057297788768041502986174430252812436616915907064805942662714765064358220787101991085746710452441018751269012716044580304732096303704770346371471355479337105004062100865547566304127612737067461774246930257495398172341889042074740675167555546608408670147571151502108613413684851016832336350667323044110889648133713350195850320879832095649027442254008434850228215746056762382692178410074823719683971805003282695099256503341618643169988961275935557689260413833065372376850837101591185591465314466501438730697884170426880536837521289498474201247493207574289307811122669067645979376707532685711589125970193353100497156443845909365740311565355537268999947088566408539120936609850689295068079005105709046096331124396238125810386004826392355551035734352058421354941542425240608095936058613340763246692961503540626983918212669910552900381034577309323482163671179269193828294476042570672023148921599624450968521161896547638391221898875728505904575923617962259144758745107234982799684497602552409486011848795035965529531600121916103693568822700141457606465543286345554314323483857865924216859317984021437930408571667948038577092438336620908092748136002283791016517661240428661423056112027872153244713863592058530337583273425923376642814479002334353806144132328319797751576039786043967513474246198908352030123263430312071670499832965558202032599207678292541321290342937382700239792446329804162477551202808911051742897655095866807983032692862535672936414095239821360961440933280534386178707062227037358484075289502077990245476582712121870865218986789222330593791670612848307541616622961229189873610018274409577802054787525134154654293889644038073063476078722837295561376108417935506414405311270362282791971582389990033510585488317319940972466862048091944178066303515551610631256381527287954300653360478703735541743782552913625631924550179693499956356444707738079435725419380208657515686006762494545178819995287981140349138894282682248127126760277219902242091833466973602794926618023635253029029565984853397087157649400074583287020878018145485671731769964356748474427340044169640448454357976158275690665436958833437440279807376330183040024543815258512614497781152198037268821814567574844298118503203396098074899469389706567370053630602312)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [17039175239502735727575826860629532,49014356881259415965268871429843633030496056664251601655357016,1214254436833060366877486708486755272646399,14136488680551811715617210374336997131620887243762424678632969937432796966,4758636299129437525291437789788753369107182232596470558651378250997601,230931693194456982004686734,362212724250060959779866152059781142436631433934462926,3089873223109882151864683545960777880573788456705937825748,24517914961350997069035536730201235326571962067495913360534639527437197276,1712162325942503199303284279505303344218779576459064990468620635529215]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 239641431794975172477995185748862124647343202921867419771364933678033019212217696947412316347148375804948544285629428300925008084083568843244754298794081307877874099515911995007692076697430366098408715775782388166708371093693886167449078241097054352319522252347277450033056043239075122398935760031586701767732874530261640810156614522550108743569029262525175169688857060947357413092187180217624517558112526372683130878263878980779939343940106563636821561314492214930922321264910223470918039639661916413692427620944370500269297812572252642006870565752873409395471784265387385582769992425227724121322473271788375563487747045589165339257773701730508995948936329373676992805280093922919005873402335515936392765049529845066471514644204688687405822407019614657862624235202337970183518991789653993933828118745708607788808031948957917015296702322836823255187176728638398066694090689656220056082769755683302819086604608866434876831882008929156323387630997394773329632716591983250533013629423290023763138526060284917417456724951059150018712375101248798309522412363149885230517285595874612093224284496288827104395188301885193107394707498442025383432081477999292308182722722455098947750588090403334525478568865878901905145932000016871377192812991050429327936229856048085972228312318387612529701300543602148732569577200124272886833452988054367514744863794144230555144353855959165102955594706198232145745041999907837031586147364796831604486761155691096970798138369661197029932562131185506526625232442030040259459036856548058549471448751012504950911445298019968345098118700814913931896826259978940563562074212239430341310489938666526605322283631650442346454330838434077622731808276797111896406534033996913143653630944203570866283403944165608757753070267959072069221900119155050073400543745918603449635474954571024054349485483607930072650371194140063150823256597169244246376407848954949691068327573831326260658870629486854539908210323344182999839447977594754568933541999525144761885272531497646784044916341888203553311158020613220634488154136860012202732868901287564734228926486550202066647376467192228342741067462646555633848006768146330256325472634977153012262572227657806366918578597003663396899694808982542515808554666650657998622058989353198586424541540224193724728929849821086513192512928052462004365099978475641243712218843954858116554875428230482761839524977300428713089139516934339619984392451793664850815475742575725350281607520254892228404836509738082429442616117129493820856604257566648740534534730118525760998492123713491932543776298740009610066022919196370798635996604988334053020045880813571457423985166849492520363447399447472305586499591777987426186347197942577995142156396027468461563525550685210613565022947318974255099409895322246619659730647091255709152437655483940725242373358909917752875572)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2198842661361938574202359799981,2535588959042431353140838293678,44215420440681269504348478202242030719587343327451,3387273555357868333020803195142,335269941387487033459582405376601452906307484616417681,421298181031110005841994339544956057028039411113629924688730186219,421298181031110005841994426665217924700176225828442788266340966901,209004189933266070635186741333608578640696950192656229999971852795,625610395336538061786280121046025789344857170421146108,421293362570950248594824595033879475682595868718475390486074286591]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 835536364409505653173624302726689792391239504615728109657132635106581996920731161427856972194990944325688254268465923923046736805248453392215616571118587658331623593599758915303863504787301934010343235157901586276955794944279764502685709686605592358086705145799507929491088649287018719028718530255458589233146686720507063290814573719196715031592972094443667032675209763038013730461666025837516242980402958604246136566242874191890936039095355112322573973201668619353273811495512227055921430045264737203038123690924171103662234413487967635837011049292778333688784887019573478508410602901621732562873835613542513869489615406864041090931095722145216503559988446475987729964738469112030413865506459625046902744394601509422175208487336760056780010935625924221521559170493153634855238978134217004422096750368470547865489297194744690469523492130230354879329345755286622538894871004023650778305841460929312747294455471885366530560384769708976505330439622951651510737784260432484309314741932660607166806059699888272207649145310999305983019385227631672747104578289898563971431746485145459375449872497106768521483568062199287956996079183543178699923123562238285988515358311761695915076437786484416469817296187859010934871153732996741423037808112784255114820412407995150921975213250969024900704835477203018952654138442972063047203656878110599414767003165372640668894534605676063690180999818372148432128601775907145475728346245717225702513152146460254801154883317756578266438398145601138018419292621606274901119475994841546207786586390035413749889351836541319276036087877357346625896281144256567578683192989494673096735869293392656894400263979294762641871976198840380851525952076702959973360094226071012880860787901315033344082674692975693070266435388780605568488812123502416502567323917243438450553252855854532090638296269839827272184663042943302375823625222025015877834924281863727771219476476897859912963935475611429850916324521583379873845534334431677738560639890023814397141687810442253528138898196217668125549711332170748744418258256884335893681231000647824729079399828156950939967980205286700248408654559309620566522921740065677600213765048769325121212946385715720290520940350894539907467563627338945299815480833829913194261589920519790643723398224258309618373738040337077295488626208287342133236698398984190994824557083154770571138218002406852812331784176664262297642898460708362587974480037552633214257710098952684489412444851550719394536696592786741151676155480664563758883862850386310334362361951371906238239313452378336417527356844184389087012644854875361794387804732787108506480959388918372170793554000559513809118156440541447390433774812040065495547742763011365157092631680329295692207343650116436946471927650975895347633070022646928530426634146585645726141228946457978966202696110823394243653113584423697800207559409117242654343788)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [40926506517023901720494728809735875489052186042940,559494049074085974313623093318361460549056190732104885118179926697,261155133310233358740513534,335269940986046389320741601861713363116681391103206288,421286128995778060126415313594106038198347651830785824933986886562,609852469737555255528580309301057022256035,212686865177167964631685059965526795172,261146573516760339553346470,85080896363042316620231662709347738535,114741616453826454426903715431179524102084602815401,2535598631334360073257547162540,2371542316934447490291078592575919888887514183672068056148353832236370451489022904,295005055755220153918579643,1712162323933315680568791801778685712449950280254214648035768508277705,1725642297266890985507656943335550968511732773472854869172643569263563,21156272682503847086277366151813655673812414088132256172319255496063753423958291842430574931971151778853466084713886877410303]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 83600437734046726113495890645904768621942858793632846712644573976016383878182222350057236259577131949336763475399918915986216482762520327089980389559739620913987493064722252037202417382516318965241488898569578790375887721665107448670281604571946151462979046032773561367518154207472876173674422188056201238051235697881416860939806195026533613115313524765332814517406730578722173669630295076542067300399609988404049254180537883617220778007559949976940121284596745486989783040144667956661888216328435771241336299330262911591385339342611794773592023096516493868855051023162701927838629718250879848136555102059677551234714164713584783602745696090272512255475875778299424805162589560586637495869394943237759513540271686609374765881786755492570234425333166914052161910062781689107538552646641121973251572978183802989883741569409570506662576773072250813112674865124007936963129831783781169292870263834897764578419960948194439769989264793383853553165213115250031771452435177505467358812638547266723580569092922259865069315624754148189638195979779496245323868683557472913255830587762482038964139084236994125072987566644040153512625442400147116841383795597967213384350726573099459511080701709744194704633854920949623052975825256039658234036502487268811469857868757144258797487965421737056273348498835031974903101134703381547806429089634931983070611759661744824901072526780236919097041198932607172826936752930562823300299551746801212647500955770434940912367534968471013221239179230504870313187789792886900769904464198564344546836899821472568995044498458451374819303824556763316192398153381268295113320042741437053994453901927766734434844731948549580429267909689736627847413846499871843450046092430168320145491986376323644576112342674863069541580754794751169586030110919765124846040761780218095067644090710841460735694330217064392112660677765714652641357673107446376405219817155402803006744926953547196978576277530677132253609339538592810773691513746273430999274857029094182759497248217518375219263891270577019016559525426012927310640008448081571435602404375276441253174046816198505613405926122584536771614335960149348684370264127098711012075482195215890600878215183131777004652896077781028132403806907760777687433482513739515576331649947408638586771523688353185238731043199513576983077587572856497579009637218665739099293996427563937242078853513899185471820090099030632155300790891425610507804796182943373876844398190352194265447103867806512625712676945775138402145668102110921455432603743454374954302800563225891852666070856215397082922767810935566522229391894545293829129247019350471234154518240853034152497994291422742740944777474338400862328900540281821481061945976015131633392098837522471293250720390290890065912911278037876744561765770055596147664435238507014508704374989218773233792832916383125542701094526697102900884685674276722217424418021811646642959568414787242753210812400)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [19797810741079603956452205192438954,85077488393303639970873769544018355404,170161468306621801532326334147916162406,22499584902852166972605119495860868767439684098002770681324937,294995610878112840958043534,2535552680640932999160428193168,1685194149743378347941312239831021872718464279953156703158228631348687,492787592566104127713624295336532064603225198142268884856059696736052951883409963441437057607691525350882,14026033770828168994415365224386724961187965782825455586808997409437705727]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1916224073055173133686286875537949893951602490416518449561598589535208888076915748787291050291458287006720746227309648062135370364418630270834820410981934159757118414616942791889292778124381142009546712093921936474779535965946668448148112530953941060768688059407299932423300676357269768638843337417759365544801618158256644746566537477042806758137998334527461014453740968336476351481501559048276968610866024125319105263554948951094370407238486302499280618419239693051275780526233987265591021567995761694999544108428052466674139735917456737465367350851805007270386248687926081075220390810897645361834815495464805467118564402461480284364941274815544745146480201320588683459775673625547878492365117633753139134447745374910976275317589270825898760555047783353645015275057548796916396353188307375665022051854831679743077867189561931923921214567478872672492090907037940107159860533001478231158053778127952857757333342380503206087924120186341828796356534864468213254009317313558850753943122243794162375793627918446178506562719907985962336333754073452010128067588054549318279506481333788375927302005180234964559751867895391580586689896520137287752097519814486169357595154707426554710397328503329593674502583104023147840240911807342391605585544766051567609570378788516228218942981262593648616754942634030904040717289800736963959792168701253764120464346774690722525293016323375131146801631818854238971344746326855869784805840657567824391664090126385846873923834966431552794624256889213615962802673132333728849468787955943701614199704139912004087201295012711914108727099586970179063562926510250206908460464226119646795760276662363817242842372768360431432372281038576589755276444123137603255944956397516083041255001907438410211754349396344236211623792473843296707314866902465203102438084059837491675567951268666545066530415090807688091266198143872787993111367923287473147758606576320336600124913551264078663819751470834991064597900092732748491107347304043142072201682234377029590018151225592458506019632831461544493188719861521264094471251331865749072676370920024347204548300673107938828543034582336646158116362486860131862076990648761727412411823199670215252260023079150154320778555731479793466479606598714913600514040115037684894589777843279849558210549437247316742367530242062384524572295706211602158902957514877734683201415303459497185342621819025087479985285599257437073509513471850650177484714446908881609889526533327382541719479453504014540893618099921622168830017707594486720878097141795453558815847312462373894874315502353848867650084803840190410627322631571303648677254033757404444716799605185074315744829389589556276552404487663403749210987034753336639793542298449674640121784971580417454583666935734459767627062099977031370980533777827136624388604279354216557332298175104291672918593266855525322990690715856633516064539663544155154216)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [44394753342884560890744878308719667209153921442850192063129140,16815458861066192325006699168759392951943882317,1709663027287422631483229213035055180015185,3050424501787622185336264353477,17850105166806708746323925549344478,3050435389646270299072333768441,335269940138552732909587718226355306466325841440073466,44195406298979097309642632356827357925740213962618977741367038,1881862310573575060661037983612,3065326351673209778009985408365310794966047890789403912096,197483046463444590647106836691144038829692148767765336173897508785,205712176482345998508073345232856480158036369781303332219015063538,1685194149743378410798670873605809762445282336070694105913611782645756,28272464987164681295506470284915165414097463427496828299186572140655372287]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 117629128189829260489187976831168576168682986594429001463604798245506147116261395750241534276778493757652046807535565066311835546993329883383853158865511271109966921535572347952637056108573937235119507933827311837854358372008914030714814805890697481497579571337567127573147511993822961545295340099234192792869755412607570789478372737287305772033791930070232694397937322885163142354652970044479573388218875713482682663744550811723492734614918051793720918718863640444915918008254646852942152673857539211468442569266680338813648154768996966716884366043128341543722834951192340956348371888836935514385973654441808769212254358166779749073462760999616926232458881114417955536117060943575991189828058758665082003414036511127873711828033803179339189075769810876225619939628936505792303103662328772238409223210186415682367979412715207722172773998366751701793272407277606793617070665618344056861231780864532529988365450671979538071933789552048692049543179343949796305918652777329746907861323497808979882849906160490740413390809633111446776402214267958520747244394655588265409395537584975586893305066144936256598337348769871759095797050257709747604458024925971443068376739638921668574488936525489581628373634866600656586005159470383127397007688304224866394528171624147738278299419251079329904413418589820367359995595364351161031333053332493574469532748761236704940165493544333982424960592927778508766227327678827383336656796024575824984168497368985195817045082590768267591407598488918134697248270653661962095761455802940301520403732316385824203605864669680413140278704628870194767810916845511240921904874146831973063277994712366306790143959963793392634414481147972343904405617661763716032484178974958084275035043453374890556972775455982995269599482123738894397000027963305915046955724619681353031222063134488949768923686376379183300762759079942960063782270700291514677988258386648859404335620285561741429546856803020875024376075427252296361717728442284936890282389907644727321820364435670475807996948127116123103384298221620373408837379129900683684628743244789841362470707145190863400929862297612147624309671542216948557958110102905931687742604919758119565384584977950224544868830971439040538889677005426228987837527305207983783082651136635287165461428309871087535801554196263419056614582342041503327679443110522538582254455549705190386374466218967818219308273128596457593144217380898258116745541208992927487608263614147635772072431386899123213771623304983645584320906818360547116862428926841513566674731804478019880027042044946666285734699262594088780796315030542092100029844740037292394143831563100786121859552473128837025207528112621294704750054714904615698546055778573646448196150866774440198312919676542685839551362797130732541201057637285631319406555219980949793310724742530573184219156507852776319285548021066032346613827002342)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2967246637057436079151874708657426435722086213185557686324,112540800457218051596696506820106659902753323018294,374185345663075716485547319582378506169915107057264810,461828406732355221535451558,359219568896807270603141586895363768048638357817190845,4233218467659291478828962951721811205090601558734925804421445671381441,3114366208980472206573481900771289974476394575469159573971,3114366208979624712919729446278049258404753600242015201769,199038415622693814254718791112567842800756197237173995460126912330184052369919]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 23542651435607341961338348781939930252224302467394355061473587139335634594381282502608663140390202840687657813653842951452445364627344432960392376880042487313384589199630118770606298047152208148283276677300287003621059710102524378285584166158741233619922569097096164407899147457010845355384975261451088229215979416988565944146866157036980196062326471445027600141432733058926487219160783989258053291497453625454221697988542950760023375423393610576106386713406367405188860890474723327467222383899709000440444860283921227325659857637926501576870528423022015386492114354150246035593391733252253886352272259704416845713345052914061490405464307486292593277903953786054117904442978477115652907465025327432531208151627215442177203918013458776197307943262917784039823697878013213818483266470893401646593185302516558502863008720582883815227074071660199731888899496221687268988619497158953315433126158250231969484841700915807338649714566802766459035980132541684476433875785582378858610243283641411292575586984486552853090685108085956944297176384582133696423586668192488895327035843460547444730760866998157486575901170134154511974236264422991383822476248936043398868460500928182428760871081310123938189600800532784977035255374157958145201504961291487052745901404944723961125211416176788021942720480694238831418365132871903262778274031517488914626144704206442012413435990123813272455340912033964222643127413172944122975343288187528077571965352018824038779709813719134070412300013518342631024313922641690380865373467089784715514789174285239518888654221081219516145137793351197909913498304518088065152986646960733590826095372174352644743225887219159052513243197600254309272391211278199703275017735283503116929697927141085297191931339995354012884517639291675342500494858044805216105799683646647360752192839653095674462677444236755316435606692017160816886368882303028693965459630496333008054712442483164101187143257157155173834938310808093186060797506906814651095376170671447502248676284440761178439257460880112694536510988808115778567226401332581962249555616856141405412060569206539376108294387655580622912715797846710697590096186232712176825185245148223509016382469593413740154886813046050951185884951954768604642886348456187200636202520005165545837109398045309882507354377505806342888087041695444675181257007315676748701775298683971222487836216327553638032928937744293317722768468032494828430544876377235966361270302390548466560504769857953703723533058593070858054848771285336125680506842200539266412520603957230824038009759026513192282993425143496087764138902136047602647647284538260089635792047016392930597491809253377219587520612115528198425299167585217068754051391768873724423627173959116591259195000499414041608420522247803986472408038550780684596002184843530493505442228016592880656609969361400163245662207459537310879585534880)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [40926506364569425404002407010053137996376055409258,152342364163586595119458965,1725645590887574212929323394068919668038026081532126061838411506313916,295005056259504555800029885,335269940986046389320741601861713363080641598967966675,210649694686782628522294849981586606541343803260845241392133762028,1725642297266890997481739857987638577029974342488328167751386600500219,9277981223820746085194555180130007709232163839]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 109456049627162039033654264584375663585445420383014187973447616453210441658102059787264042806978527068755379068127458405314346593249639512222635681819681213619051848974006634540172437799804051091577075009332842367392003841300674029867847060142181395090820806355931492812786684516825567922238506580399731124693857144517302857138438493110618343419480605855182599540943969807613241510998330661999560229027897413135304106059972042073964777999727332056471520110356217114976872494742804032007654791938972352101656283063786439143388892085126970526880917265814355100891172098608485763115230852807953242593578583304942730824505944300726774212676422998470001049948106030289613575892844834667457061633995542792254438707585194174154694777298824882783490974269431543107580658738312978493046715637427029225364955025036413688036990310064395466858762696866162418010546085456719620325175280035587787462102402494381090113934311570976573413226486373481598004668476115745006307344837808120853498877784017042321114644255451034049486222028848786006264581250755440029727400788573005804922581666004777350639012496576967764542874152018056602926284942827059995779898933320581171116552176578035045428562571577035821023202133550903328758638331551682776754949992898928985334766436011131544728145006370605493713150148569606985669994999915720819231865671311231922091102389461106469328018882233084554108595799344766692561215474898472887901229621059975795504606347322595037091596170095594752832715228450273081659543869202322538726678880739596765164892153272152915299566613715352325380669764330612015510196175224475939616890040282410609641647431074948653632119760690877470297052048436300941636213562400139980438350499550494189306386359771456270478953719665726355336899945946496127031479913364135039144333325200209409674839357649714644965951370289456726911594292268341376825688127879597485507991887488051819169258603619796171471014915055034322342771296621791051584122674162140128232381845248711078746810696905549330893957691328002257277139299381776223178280632097426895345310173719618141699860233887542664548642083292146382484093905619576718733292359894338977693511438916250757128092593771227076896413472204712900302703523921355003356840878554879726856831016114351898350104755539139483837074701177930888439291470225921484105670072611395978937984274197514445008693760166965774710337528159929070614999972777331340364770407450528183745824765703011448712194662814916638955107143986748142113769659425251834868195069211614713750641290478520105885659535035113477460747824283066251781566588648029082784536024309027038071809367050159625064922014389207389404782622421652487277923148960999590142556414744240379998362394900704988108976952945084500769101866510050347360904102832434817450107003257625222614503470889974313330156375204886813750729163094271411609072627583288526022668)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [40926506364569425404002407010053101958782943423721,17606716251562299090001936396479772,36011359208764097850653,14136488680551811715617210374336997127632635319227004206467056671320894750,3138910087262237281753277591597880801948032943075736612292,210647082922014238618971218930502533012006164445164683840994078184,210650096225098344713289280007202674312833984502214683644372905460,18596552022834595917303,13174672103673277864737203323398994110978346609608489761488073825347390843413103832571,1301366727633401171251422991537095776562687]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 24191501476168687133416339925024028493979878825559464322209449317260073427564941864350364347395346084147986682491901294963042186306388800606372272797839477016764778602229950728031437016549972947654748165155232809288588221997135833848378439663349970234458845693122783399741629317766687385149361214799910073075158932662229178901320264166414740265020664902020534574226964805952900670521919172619576339129057553007323804786677592092913524786968931281607594926472983304135300569794537542224319887678556434162311074971822692137700291551056368962575573110504083429594239217604050168581493456437481925011600368329667369657626306249331674957839050530437997430472677512789408536462340120779815680004379478707691222250592724819680369579580892427386971129673291857477707997953264464449239715553383033511284407634845135740106594001168960215733447122791704404610831855628473858656827506517424830432910732457673467057034087409656842257887602836612319386835260567618112279616519580724852169530895080137198764366714767492016982797409509358175602796035834935466185857467660722381783018770213454623454089860615437618735258383239876429774515207949383435800275828633450617154477566182736938839921069563176809686024558626743393632379485204485756085545280069728782450362981053459339170563374073994908763724891525588109239418387127781032623728847340560320735528873295274420407810871432166140964802367373698669556051769816846682582180569616896639221888062327209574009323891062916242934514186518105142560294332119950713357038197733879344784661834501470819116722854626226893685024770792553974413564011760991549067956117531035901124476542328361364366650023411952455471177515760141548099070257427375324584051270034540126717665417881386393552732610199877972091562339810615196319635989060808783593191178654212291569503159381288164444878795494210194885201118987019717888165221327835960008022807153105383188276977185600803863260378867193580729244585852645525846293851876992950250361501816469744202978794239351404949588861929087686729923331709899517097141973096728780965501385959689391982591093694143576501279215029283838926844506207788806864710072196870709719628325904231560297918385784615866293065934677085229115113230184949615934653779039469193017981962740876543412695024105125610077647923157817497859091255184044275247700646991398574513320564045956999707244298718205233146441547228918372712633360609928365069164206787083490294206832558377514014574692008504963514243613547226109969937534000885628853151271823450068971078708352618053798711436721331987983959042659119983130976493745000150352442040505330529951894597321380395066213573690052126481648397519929027936660741440577275643568394083723107950054963342937069898230558606579021661605090040871045691028511573002366702586515054893958445684890749368879830169167438955290490600373924876469265524940353)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [4995911421456228687012012574469372796360650544,4995911421456228687012012574469366199290883889,5397390190512850281292538843047122887890104114,4995911440066394252990079200407211360725167923,4995911421456634404532354732982041993764335412,4995911421456228687012012574469383791476928311,5575796152101095266424824589228309779937947635,10927974999748444820393396974663916541373247477,3114366208980472299138261639218059912787456221609860722685,1393958758249117469731662231107915423182847]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 29277219291290758471101383631745780883621916500198450360872400076813530712898098940907569625799816996949580670555013056722820254876622935027938305001411872335707944724133007565816921846687729952796253519384522088674535925385466684500045751778884234400059337671147986017322505354923446432979542373617729542391231303744223697939055071951074035989949414545317067227412991273295575958992971024759357417674266530861812353393683464508037668908949828164305554306216704635290405854702716728852595377107920728765951396653311725606115151251156935597199827652190107724334543590817368412211331519425639076960821704653538597448177407758717012845192433729838428304515344247540882624978749747002412285387320412555522235811318347705983365757656282207555708293514901140063624631119414118972983743749368653543726725409285821691166913925622497668350548960468025718146615014196002002271838959871339190403748778444983519704894330351099822942333687324960028938407614954525283136187311796233150313454579607180526186109853732017200546890205629206043350395346628983214780169711849871573916804502061125763225542441697912139159109076827790137783625962507882797328635011148499708081752435740884092991270389779201986980625487850352385347365411071653963027493129616270622415804753402151648806840682787185958896249433118708734158852205757072431434602151708530395737837568985470291837408763578957875026725850403709062387361479913661994064449463160863750921930321618953629709797516200175127191393828163761037976325852006374350483100073569264278515328747686061159152731732094238446082236846965965542218183177113704158791115843877559885374253459251046538161626416452614911057310819841015074025307647465084972861613344297477096414558709819541704693817768928658207145516640802518207200483692503457264915639812298620207010427570120401304153051922203847368718994492681246106624224199292936808970282714295060093553265666847102481950687886161959435933242319943967869528911253212244566459690979770385699206904025659895119219119084442622651332985908939177422535737105749887888601705674129318616807261494619962410801559116705936257750900693601938774340225449048662829697558569878372251367554609146447052070636039393142725594749986266516838995077077542214474940771543738367801221114017627777398480778721825666762082105892619369188481234809282939484993885386017929341204006268338195618681451156823796246078683177251314874315954670258560834675795098880360467388558185633330756018321304725444962892502511264333991567894624466258027775331875360167225195333442984601424402980571675019816892715066415719616564072213527780326624254773186360105036227677823136908704965649323357602460940197571288652755934749915917898253223872662127728288437092341237807725523463636775275984616232650622685261327665500372078521074447080571641104828417578473070727419378130315049884918717691676764133)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [609852468439481040895021066219403442843833]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 186 s48 28672 (Replay.Compact.unpack 186 28672 336879964419557861940393884194344606701219987180913870272146663234763294048917593698313876161254259151950797529519375629227370088300898264558953367205692391837137726048809497191484221712037645015661406049288173643848635856696382364859622776669261688814068840446258965618733617209902105322431620613302300489630041234781319173404731049896393213505417687049696254506500001928228442485955696475320088121844371234604507308342976982676141005604539494145896114715284537065249090322791082233831117586764795205046094267854551692025843550979888901642011573133956726665815536287127128227664500254410248356312821721490664322474187415352500729807552300551135703323840193746520667032347909172439342644967492156939938494082988261051035225623831031017655930245980928076342723567583988849244793714550693631339052430036633935951554660514756762137745407810743147288913607782532853577699972479160248491082911271007047500957342310968514029972460204099516362714799076932587836730724451426066465212742152436335466298529786005545873555595504820)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5193564509135351078564369005027328 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28857
  rw [show get s49 28857 = 5193564509135351078564369005027328 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have bit6 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 34 = false := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (5193564509135351078564369005027328 : Nat).testBit i → i=13 ∨ i=19 ∨ i=40 ∨ i=45 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=68 ∨ i=100 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5193564509135351078564369005027328 : Nat) < 2^k := lt_of_lt_of_le (show (5193564509135351078564369005027328 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5193564509135351078564369005027328 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=40 ∨ i.val=45 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=68 ∨ i.val=100 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
