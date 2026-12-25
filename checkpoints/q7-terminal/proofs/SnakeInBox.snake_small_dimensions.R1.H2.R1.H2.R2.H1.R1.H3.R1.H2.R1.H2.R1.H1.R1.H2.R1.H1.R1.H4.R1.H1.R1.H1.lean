import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
def a0 : List Nat := [39464374273,28589718409219,46182978195460,81367350284293,81369497767942,327691245096967,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,46981746713,49129230362,62014132251,49129426972,62014328861,62014591006,406864673280032,371679226531873,406866820894755,406864672362532,512422084644901,512417788629030,107764757401639,138551619981352,244104736247849,138551082979370,103365636231211,244104199245868,138551082061869,244108494344238,389274098044975,420060960624688,389274097127473,525614076891186,420060423622707,525613539889204,420060422705205,525617834987574,525613538971703,138553229807672,406868431835193,420063108370490,406868430917691,543208410681404,402469310664765,420062570451006,55572860992,58794086465,63089053762,58794152003,63089119300,63089512517,239715280654407,178141553659976,239714204815433,459650896138314,486040249208907,521224621297740,459650894303309,486039175204942,521223547293775,450852653797456,521227842523217,486039173369938,521223545458771,244113327231060,244112788262997,459651433074774,490438295785559,525622667874392,459651431239769,490437758652506,525622130741339,455251237245020,525626425970781,490437756817502,525622128906335,208931637792864,490441517404257,486042933760098,552014168559715,486042931925092,490440978436197,525629111111782,543221297156199,512434433658984,525628573192297,244120844341354,244120305373291,525630184984684,521231601340525,521231599505518,525629647851631,525629646016624,31947657329,33021399154,31409672307,31408623732,33021464693,31946543222,31945494647,33020285048,33019236473,22281818234,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113223659660,266113222611085,274909316681870,274909315633295,257308539654288,556419732115601,547622564827282,547622564302995,547622563254420,556418657849493,556418657325206,556418656276631,538822176313496,538822175264921,538817880297626,279308438048923,266113760596124,279307900129437,560817778692254,547623101763743,547623101239456,547623100190881,560817241297058,560817240772771,560817239724196,543220759761061,543216463745190,279309511921831,274910928015528,274910927491241,274910926442666,279308974526635,279308974002348,279308972953773,560818852565166,556420268658863,556420268134576,556420267086001,560818315169970,560818314645683,560818313597108,552017925607605,295011697808224143180173502,398064284766404,398065358508234,305892473645230301950415053,468440545136851,30506893365331175986269552153202903,454574999821002989960433881,468433028944095,3723878398533656513547049144544,27585315141255268490995351576252641,36011917996005155180773,345287726633195,30830778016307463190435649757548785,111413072114,102286266611,36750057930947762262263,112484978936,468434102685951,111950074112,102285480193,3496097431895766654288593293570,32470161148251430588676,308312981921943310526550277,295005647095979992025796870,297431763849446150641553671,3723878398533872666546276143368,3723878398533872686337485443337,249909873983393047769216939650610630923,101210689804,2828570663971066125,112486027534,101211738383,28558900489821163078034899139006736,3486193907448872443835126157586,3477198968457203987,20284875877634163164006128634532121,110875087130,85080165988320244103218655056420966687,3763492480381300689674971222304,409051883999521,32470107067667943395619,3909597323735077156,111412285735,1911606726309908463647973577001,193451303023440110634832170,36749247256602929565998,309521907741522755330183471,10385811967347694962967165753135409,2466237714718169757560147808562,2972668251002507572,2468265072334999862,3855294611787321655,301055737060873274921718073,379621450422038109478523198,3369037809532735807,19797493850193754778274345730052419,295012731510465797989470532,2179001770368223919152820293958,25962752096817538851023880478265671,295005647204097169408266568,2505882022072919871009362153809,33207976830610420044116,30992789678531565498054730271527255,567352831906139,39195906399,319167042423459685991584096,24795162540335207420257,29517817253581004345698,29517817271173190390115,29517817271175069602148,324003336069786156507730277,30107896891158669955430,30108185121534821667175,30108185147923100733800,3134852824983638378,3711348761659150700,3711348765417247086,336089347386791491111817583,336094070185633119124132208,26861305980577678692721,31584104822205959606642,31584104822205691007347,340930363327552033328271732,340930363831959589640278389,32173968282603196322166,32174472690159777059191,32174472690159508328824,353021097515452191935172985,33649960036470056161658,4143711926126645628,4215778316257694078,120960507810175,129756600832384,402469848453505,411265941475714,398071264022915,402469310534020,411265403556229,31289353326164871090566,33650536567599693697415,3855534333513404809,4143764709665116555,4143782303461773709,48701314078768254816655,4215848693592887697,191337842971026,472847183614355,481643276636564,468448598135189,481643813507478,472846644646295,481642737668504,32174977212080062009753,508035851194778,516831944216987,516832481087900,4215875087778288030,20771713134087215073809799312282017,3109936306392582184694204404131,4486062474086584740,30992789678531565876379095108882853,38223563444901229498796,295012731618618168333963693,2535609505025602480425011155376,27747505070471363116819277444059570,101211410867,111411237300,102284431797,5709469946223156043013043959928746906203984313,104429883834,609134273761724,101557443197612856434627005,212794558696984766614901182,4060585995976298829747195679167,19798018802064361204413032713818562,4035508973682332099,10883961592393190390954299728041028269089624564,37635699906033354150390,92082573816,32027385062549857800698,2416692306082340262381890441723,170161873984538946456008813250896433663]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 158928343353471128345134593413534703763269804246537282773492554196713339533162055295342759789347778113349040728025496723154460959556626291058412637469269640185943105337932596447747483376401006540632120119738773905960147821602246267629178810146373625736228340002690620726724037774917518806154526973519415279570671502004661010003830094194780143516530192697235628178841149206979859024210622496958959036918584316462915261531839642426472206104258110780801208111837641450514194894852891682361202886740166221564094596820864244785034490417558758004726898180188524938680923828112183014651187387106259587629622620658386852154485172552701685507184022710484852249804597220314160369911409909303683919134160209499068525696449687304995974800354849568869184005704399061328713833466711925454488306863340464236510655505905326957218990861815465610914340453017000798546994473776514549609961192200862287211768091626775470645698952865908758130844862637148880121982725067606434520887316780889414470159619817063729511538538190941104435296105596138838578263799995404048056902387119046533521727549620713374426804265089415665536217733063146767272822988101423277772396241033931779476869424737787053712978235700732186850778710942708673977044280129174760781928009917316103208321893981445919910615765059488739163563130914576624863787917309780675358421657823744502627241857815256689832492078883919976050951941584016697652131006395932368305969835016526010096626279862620598241439276457399595799255928380176214108211056615903133166334168804181525049563418689699590372437458251827609995486670609551953868043085034129782851853075655287740706937628750545577011149750592184145791473427891066378532072375139704286895104109621263839092637804035445754838249633271209175707292105207875380541045944652599410093389095460814708059385025275188100132825470783774243827517588426963926585841165680240046997722235601095441893674926130956761992084074577836105746524793535355606254547111359637621584253347469577632892951247625561149575244099736314128581098444447086730877219609359994266716885732319982580613820149558439740381805687431712131196259321279487676401811605389719466077069348719570958749935570031605240819136216713363853186596180469402737643993235141137488554166112385705114842157736148611287147258233225499779034995631463459524822989339344166705397525702375821524017740578295956099536983828657524003882860835828587603363329752258617204197767095216157824158266513695429883596390624733954455857599432222293853113433577261414093441703073237427582464784195269723082355912886093994051264645525073736266481954402987900226836341576310859889924057909995624284347439437666410672585481806439332818109579286573144924856769018208224902983635014695037419261276968906392593207832702204417452350060014900848763947579045757578243377973967001428966053164638596773042186601330312420124312250506131500341904820759832340629539489074880297342501232166928610349793402313782375855496962998227698799841673238034662151940196486616016428595985608709279793513573907454412826837835327267213534461934587697561434107073352130228328877257932739073593165454747936991003935347661544426783349937085592313815759692565070362354905379405885262578898282679339652843168718571259942806832480391079902324720398292491641539346041328837328496089931274684313044290908753623033822745725836048564858895585278114007644267862466259234999510660949808081464373336490958141523785683911703994715599713518292964330348201170264264161022560545245802073619235308136291292283143298309036384199249170499159867188805364450672088212699091257970574090324003739183375349553446928147417581430542225347649775646367642209611318964998597026619693983990484932119043945668224269716473776887350755013925145752701663578775889539585552907538609575274465182440351097376020695314333441138895072686566767353510337498204527160889470238084297312826319319092165005748524202696528350079698648829888703332525137843291459373742131662187771650409633889806074065705209463642541976944787950052866011832513537612464827040321788973551490068989260270331233838280512476884774486751494828720130)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3050424501049752422387882791429,301058541002038669656855049,459410703171527897864081931,3763492480381300654490598871564,3169357424292756897252252848669,10385851615283155049269660640612909,393640733708847,547623098323529,3981650504696468062,275160580959274943604685319674409390688,3723982367187467326350918685281,295005647258146966304592518,295005647150023187554439815,2476113429001218344078231376521,251482546378110312668205706,272039746142385536235868832,113023685281,3496097431305398786334775841442,218036108144396020681719056144184383930064440574859489677354201175021692359332,2416716486811801317281138250408,2416686261453242209024809800378,2846466286233031356,94766928573,36750256177291491480254,102821302976,3793203032468739777818262508225,696982703330798930958641585321491863442115,379630158402146802114302660,25476885445823421776092824539730636,102823269074,696982703574227489305465317472948042207956,2109658994280714175353414521561,101553901350693110162789152,3723878398533872666537954480929,20284846161028591721209543445680934,4219006047621419924979259282215,4248716608564269051576838263592,3405101791461774121,309522645683396082896180010,3109856503267827194049862636333,4233764126655845166,4630230433353634607,297428516934245611226207026,295010370129103360006689588,309521907705489559727772470,110339330871,101210493752,110874170169,20690533973234595540424794495193914,4110115682525797128192438309691,2386957563523451315283724342077,2535609509748563508814213518142,696979375635865440794415236090391373353791,890609250472769,102284235586,2337513710559841927693408277317,114634298182,309522350427347328759075655,20284846161032871924516318848422728,115168023369,101209379658,114632463179,309517775202462680950510412,2535609512109710710468713059150,37783526058004213338960,85080409446555293239122726224929231700,112486945621,4149729772638447439435330884438,3733781919438559667069225145175,3486308759976618446889656783704,169494257635361510844028435956245074777,3387146614605051960193750602586,20771693319789193640304440762831709,25962752021863400147132920974054239,2535592584787088904005767172960,261155133526665655663465313,113021457250,102284039011,309522350427347328489657188,3783299521305122741461758972773,2416724951801295813707712205672,2900663432448316266,233964330687431858985564340726730330990,141575520350374014049023051566808634225,301054408931359562184463218,1785945435263309837466267668918462792864636,3477194569871135613,2466273990020326953752115188607,30992789678531565876407676505527168,298635670749404501880968065,20771653708129330552812377542398850,268413411711560619584590725,17525992690126003298043480203367305,233956541588431926896805751359568647055,302259202013680962824377232,308312096280054001072411539,2139414292858685480646556488602,1911588588438081488895001269148,2139403405146746744934171710366,31732021037371931005857,36750112053307322602412,295011697808224134318658477,1922085629826206821500234785965587107156912,2179001774795568617424694121393,68698918304462632763477116951501514838039696315320,308312834257920928134239162,30506001942105612290022095569294267,301051014243997454774670268,110876398525,82955899838,92084540352,113022505921,91545834434,309522645737434884141355971,3909566521305732036,3441099793833661381,3909566521306518470,2535607095586705494845100037063,94768894920,5174301066773746465569330091920469180530955210,309522350517476503427224523,3333000191993844685,4558164037853516750,2535607095586705378292838962127,86177911760,115169989585,91546620882,631622565933907760608991022519300987163604,111948764117,101211345878,309521021829358088429114327,2900667845796959192,2139403403818473021456029717470,111946929119,20528264756611389824956225522439141,279293744178296237845058535,2505885650621626557101383455721,111947715562,116243076075,4594091676042859500,3441099793833464813,543216461878254,268413411801764561581708271,268413411711560621195203568,305890702523649436389348337,413470488450011326327755764,3783299521305050677269577536501,538817878430710,2139417920077911419181570364409,2139414284149948771611616121850,309522645665377284733539323,538809288496124,1822466579672259847426824639487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1660208458212327049534236025610932271629627011361438118662664966111792854302194929493062641371300979067445187379005194222984045291232191639940972484718495306384020322444692001520640307533710601416225710621203401736748283998421591222461231980356423427264968318980074126780941592362422457492648696534526743062871245204129341928844565033431748951186139336866857564847835407001114057418865301336277256503266535992860622150210898741208029036572106682519101980025134283752291891702149809799745953030399894616170270615467237356568835305999638416259485823001865682967490200876553624419242566584305170664157418921810280593621714978112930258711808903317491257507332256757326655574432512363207366853836061179878417277268649088581932532250393113608584708812121873751270512527977506527977413424268375066938064706624793330133295168460817762410690523249600104789687358035890098906119128204846075694598549248527871328231153198923607676815429227665133054980238268901789574795677025021063473120674311150472928318165478664108969477218938644909404008489816621392938833697890368543536223909010970252020406463482979176603487397858460543026890584598297647862899633028221987303672961874000622580289609505145393136264262039394039868056780727987547023842841140519302094306137362533724450889360841070905339756819404903561335714386957932347182829718100201557408663898185926307959775022606117748624938915146560926041199915620080936828720848797113142202420948248005443176479991296058066240510013433639529634086087270684227765128881485591911133461741801287631972168143509075503728081000477697424778994523748302653738524129278775737060477385162637812144193512372426177921407111877545385749972868316417782162920431796939313472970094592342947737804100788496928605297156467191529472733947923507755287305236783154673525616108732948703493097669795316025134380580467827266564062290356200371910305341639675900589801013511783666365181840821146840043715648308538822294959271821171082760737434138291706103275519610404582141238697556058509760610334911422202544479741141571073042418015062714970107653637383225783495981063674822967275659590010777114723223539492558006061295848161814171732339831133111176483273667802186072552568883472604484363694427140339368545292102422761270569457116731730172307134054155674468066558215778908822921872243945750330989038723965530866021466689426500681871744060651028927087113808743267621866340346777489852914199161207196022539585966878869380175464785969027724827502567656984586833254137816983062172568093189792762808621983284815637973834284700415290256410888861510232984208586617616987550951526948443851827836631159965362260333626544110404773398589994673604651740071977977377528720476183846944893009219305214477446132835702365292615842631818089171379150510014425457583121584154996642134287012993415583328436439909489711711066700285234254356461565602227963984352658542021146189569606202498842508494221124173132418787262864592219416055122491517808724246556527196232275815531309646821330110088153238991049119594446068644897800794644196010808922359352181332944917828199301603995354584449120328204194997009508871835195974640794344839643126311133637886100843965115680885880117216357167272587123878491452129594715690988750907392748409021306173217349910301586419060282810087611129752263606677528928433594496854666667970556693638297961367981)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4558137662458434560,102283252740,3367343204000553657863777162246,4053725690921358343,18255753396360871402773919924130826,101210297355,3923658566281550892597317580972216658683540697970408821785,1225163413347464398971616966073839002457125,2139419128709628192471013135400,3733769825604958437173826884649,658851137543780129513743149844033109103664,1355828522015276652745439192563917984011326,3367337156567550485514051785792,2505891693922505007149987009602,409774025950262103836431446031943054247430333270775422936226075733,2466237717226872897385677886553,642530211840993306454961979872010243282012,4053699299420673117,924967223257282963825217566537584527335982922650489963,309521760167592162865583217,2828601454055199858,2079929089491877701312470160501,13738402495404286789200062148796603257789748344,26043881727981985266321210938627199,278081423725371495029707906,3060342529211794655077980968067,2864630251074163844,393664624465029,3367337155829644656380692010118,372358007887384040822150280,411048357058066173695497354,2047372673909416101696358834950747172672653,3477168178373072014,3477168178370843791,2535534550296134325560849863825,4630195248981480594,149553809368458242149785807251198350484,516220180421524912612185238,2525703573944166763373861180567,308313424607778891958719641,27585225974511820179247453560247450,9817835170175732827109433073603740,1911572871959650584556224255133,272039746142106232361489573,115170383014,3981650504697386151,17282197735385591222424451862402218,3723869932510838033847187838124,15744968640374217482894302666854972003862582455,84567299256,3060335275214119078536250463417,116241896634,4053699299419362491,110873253052,43391765781041312338456198232527255566855439065396048174912719,305885389230775280165590225,3733781915305984538622387295442,646599390632283280168765286973482695849559587313128674,18554916981897254793004451798469615983517799651,309521760131528172884661476,2466271568035752169513573979366,85078462236196931347891602451451221227,4110115687248740142191721059565,33588541916203553834712629387072754,9655298583894582734454872869573877,547622561387766,85078462236202976420017857306657690872,85080733895791564201593695254730118393,30505942512520507606339600282031354,20203716492392019095966614821049599,4053730104537191680,388074043542374220093330692,2525703575124884535462131930373,36601799413621196592391,295009779743183624014009608,102285088009,85080734143383198393100473984323556622,309521021829358072054551825,116241765652,308309292032646041167402262,393664624661783,2079920626715974224237244028186,20771713123204816301605542233117980,1393962083753946938481796895512651570550045,17526111601279579430322238547596577,4110115690790947402684741457187,268405146561409287078221092,327668424643878,85080409288095339661941498308821914921,111409927468,91545703725,309522350427347328490181934,1225160094902656701037130306925262658475316,305885979526554850129712437,2535602258555117275268959966518,30505982130228542017157719531492665,3783299521305176830838654833978,2535602259293131199588933604667,116242683196,2466237715898202841750119159102,113020540223,162181475298689872972451217160874792271,2505892906979944852955986400592,301058836167914263832040785,229719520333741153487623506,2178993308330280545306609063252,308313424553731295431005526,18256308063624137442074996703794529,25962752021863252519082159650936162,2505891698054791874441326794083,115168154980,3763492480381408725489834431847,2535602259293131225977212671336,2466273990020489103136084235625,696978715159736631650144885105955707688302,696978713618332922894503631139159767913849,295010370147111160102131066,2505891698350282099383929148800,35569466286038946715010,2188929472002876404135522211204,658849143133859179823835915022408790709640,3050362845242548135563302147465,28558900526089675608296515823441290,28558890615315806407566541582210443,2525631025554398333770639775120,2535573241236033216411201967505,2228558066273594718585722770834,4070614040667678711781740516757,37783417958417406104983,4159633288820155353187686028696,696978715159825771800767841024046118475161,1203380024952541197647945583918601238222238,5149654998974351459970428601230814707279317363766657160614,301054408534926234663261608,50021243560770665339327199755855700593182809529524606902867374,3356868831231688735238457480320697163241145911187006631604207821133242,229722176664692030702523835,2505862676308218940559023150532,5517630544680553598942186921351498706784890368539407029757,203564637007636637527233990789403942776668060948048952620084059095661638456831]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1319273020258950765990542609526025346596956570858353044392275167220697135672559686740685186970877498227312175422621507000778348994534312396236529912720901131831090671881729863102249451889219431784879952600882394398720239474499968642482426588900620411216977729966986097724833595556534136579636671478479515499453448704657655042949219902472454478664955595522053055977886077073149198400275648841332094846757241087765070413389998093897960127369736221445719056725412625960694877424268372578421976526014550996492618303797043909455611705276725214026092028509587750188227210991629356798482499022705561116456960206509682104704924863076376444561019141379077150924751728482735872586891391542905336307481629780782722423818286962847483394282672080579489338359070028026478278614368449099210282470018149212549803707805738696269605639511495134466638940514453012523146229691811712731965495320731774209578759963184359671937678196349978089665144397919994929907322449009429067573689204986129749959408272246462425495056937881670562713780697931815827071682025196612936271398661483897985688466136022736352915751201788516380285304876969789279794493252320186743502129986386869900476283979729728900571501550121350603139194643362451053086215422452778593726483164519259323104572560055356997247229437295547500926044028389604089631707030268837675609487137156862936039408302619700046768954345393551491124360119651038250842615848839368645184102507759995043302480040780945551324013535287301975322412345881791633972926336956340094627975835008328284615330549118437083097776841237667339997951994604267001766438884961935079856539326030383888876221324539202712170825401239236907426323727572964372399365910388803575861382341268987979113148266022589298375194930861418532406918057850779045850401293714263282579130692603215822218857190455701016287513015947134135353254111088240211798103523989031944238867576575837982766894524493061062814242310197748744787308096153193783448659339388134714826549134425849463479365005991768819953311025973476327689092226062703049827330930796841109644719996407745984232877637786335986196352099858378162783737316957122661074635293916405672387512947371466219895979662559282511380643016955520882727373629377122055846737615919495593779060693941058005812847808201719422437419545791521712997053646618566871333578912132331592070399303372987039094579288339317095589567802792702920746276674582931239288097340159458483264037966436171226506096971590414762675636448660693471871487518688662535781273039648878576073106946139266590479972287124302252841526322791593753395988756368930428978443189775899488736546025624845916140326611819092949660143002601012373125573924114178702912784248934199360980429257041769531673240498973781648568187661809115262170578063141781556024895238879467870262945847750997976587440385097387377297013054751895901319239655018165399881844159614668184712838569564422937891398697650722611015079583846501326372954039210506113893881577307962914799940705911601156714231513488245947116010579868104268470214571427138454599959462502893992311923865379723696181541607589158230594028458684390722936636318957431077329270365169391040371734012116424985661904061850357993548199641216844963617952725688747272964970295469704593655376649542586026038270)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752096817538851017276697515528,212697332108907669741083651975702025739,2466248598445738116050577987085,4630248034129548814,24849198874864436221863066964153153902225567393389534199048077834694825500,1176158104351267937225403544191090550904352,5296933217996781351791397896293832422521050139800162145828,5517510795444204282820854994068799569340493240488847611443,4125695326173926987,2416735828444918131139349452364,3367302095947641991225313728077,3242734684593886800,222468621638926662837900881,409775835202408298921850879136713105239094867901283613016517645914,4100212171067032228439365916251,2846554257901983324,45200429442978473074996440791047537422683023161349022235104880,128285431239443295781565647435125495414,18256377389476297719883186290267769,3723878398533872664338930374266,22717170371062338806881139238246011,4017683700299798140,2139420337929748923379275765375,3260977809439725189,78433863750121253229365445259921331846,80427868003075456252084547428352136839,455778612383807453159626376,2139420337929586730020476229257,309521760131561166825887371,115708171921,261158970269176840963724946,170161387157154585189711884206973064851,2476177510334736138526879454868,2476164204180790063686679860885,2060181287704392399250813884056,25962752021863252519130538699429529,25962752096817538833002884093712026,3763492480381354750471275681435,2535573240645719407059767662236,2535607091896852215377641346717,305894982168248144163706526,229723652836803212342007455,2228553230421985696149980944036,696981374102783336584288512231770889918118,2466248598445701970702373590695,538817876072104,517448143281023610044159658,4630261234711533227,3405119383649785516,14686049306118177408229581032953518,3050432971794649077610860648111,696978712888096815043700384670390925530802,85080409377229438570808282338099336884,3387150241382492785279350118069,4486062470865819318,551988664080056,309522350535479910310221498,305886717450398385488664252,20771713137713254212412011548120772,1677039787589046457981567451123103757375177,9220166701406193881372265095791792052451241024975831570138,3405132584231769819,2505862676308110854167966258909,1911601888983568734815933765344,272040189260608449105827619,45200429257380550463143150472059729233398238440263517418461049,43391079190109909602101360766059853165744688516060306796091315,4630248025539614644,165504545317877232624631491974562486198,301054408372735060392056759,3367340786149004507199608330178,2047364698541441415170712255066095569475523,205376111140952779020607747143664015305,309522350157060982103775180,2466237714718043650172706363342,409770812466492443585949662874470177501432250818953339897727555559,153190675029770657956111807471155834546402795902147222413952903088776189147648396318349296,153687998266180444598267189719302655386503252052944570129446186398523668651450215441242111]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 43310763717074858157035466229923520423262688193396176934548524590511172400502505637821110102431445927691633203082711948404867617525812880358956315703043086732905289834233620480541213026883548060736486704472388371002337370900067879587255557645312477684364763053825232864987263962523102386606722100296286981832610878712667106697623026601079360978490489634886979791348119685132193289638467525831270805063249051637699195907407350294676044482501627397402325746066209899778756355301257636651304177580246858414785893049502363978822164361181760734390342026848941849136510216523902862380381891516816963026383410113215086864200371836432617664186205610177756318979889306875068877172039369428152031566345809359064536337817862929026518222645397017100430720929539024591920058814030043118719406382092047280945894086617980852677340441327741370260875869297716459029072916298308357759150480713411896514361402858290660101436324161946131500277276510914866326986181970980772436312866179684882524747977158127098598613756463740045671080077668616298834456923532159696291637783133456670010372836705762177185116655750614372839083860392555725493422818841181158535405300236695901947337360323799850084501804699139973139638511626445907210996471463611074578509591506704685985875720134269388146743539302643445566352031090581907352018848345398459777529966693889172817283508101902451473952737306967218765429297830945842367032296287570218232816677503713370130588993404143762640074735427826669996562798487961146915617615358493933531042493009129523239794640505170948864405974801978591099871882393181464555286951408928527784153904028278021746374715806449742915664311095874291693744763855063330551923692440595526599843842936743456316647189894802508847941559526246842235831443287199930088003316438973990957892587750370867125624952543330111471193399092738290177115126574823709818025815087824523893496041096246043867610886201200522860568904936868441927805156594823674301247800320147538840435200290111177298195434613782872222033359870434867167816433594123875395509348058987942761499457856661242335998267549241176167888951662970446189931410801893329968854251636435235578329200904674414380671699270551196674059909680538009774474766446213576408145099935300194784580847810317712195839244856286302930246041035126325019372912846518605990419745915957631561583774547430555826151653785540908820966829383946648920743408447572585073932166279837503595620982276436260580097060575955185206403844126995531658179047795457434232392907292222261513108028077634710075195556848059940536112531836891670174495164277936902267891984405470264158783296024246588220126833271016298464435257645385678669946072580038740771573603088266974046551098720564354764517025582997934160984342002559809039972691938185155413000599145670618205875975699295343053561063093925986276129303232413367607956136275971934672393023221709873091160928392618397115280852841841750216986713003276501220440148955701568531415259695723602983515751589563196194481144000506431516090162749045986109388087770514866389096355828)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5296762596448963525466624964531037461279240122468925610109,35274390528624593082494,2911991853168077938910895670495294621889176958904308264193295472826564,85080409565408419409273415886410094789,243022574271912132051638475,3723878398533872664343494793420,137391190420599654524171460926016194129685206800594,149555675637343867218898176021951420631,3723869935315049426208776001753,2525669720331436369244125239514,28558900489821458297999871284517083,85080409565408419114035370538346453220,2911991853168077938910895670402729842475278451976145955078676198627648,10036511496777868567400359551052592476600801612,10036511496778679863754281144069416966545348954,673538885071745976042430540937029080466568558887311724,3763604910925408868345191471471,2535592584787124932802786138480,4129922732009773215860739905906,3773395996563116707419159271795,276875892503038181134440821,5296882326682580183650730177519344439858560200274665413065,4110433362961078624235764514656233968472384272442560743403259101061559915321278704781537265972583916594436592,12683816511577434208468746800389559385118627598666485225851330239430824240881861217348250508073471]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13208315875116578933312670132190224229428453076818512680412553602945959743887860803269618985871215262863601918283067276515484639173804185001359405092181206970514911827009628623763778380071283038163320997561676853592978148271322495419219644908612773606936635622831717121323690945027209502211627240503922127345078161987762029453287955506373495897129301695545717588203748422369401663992067441589092558250444979878071635059581513499821390130673453026950442022446041491933625071773780544214519049477545918576578719193669818197751372187820475147501285333426876169033714703151232241853003114155216674702320130184162133458072050876250056982046523865507950933268246127353471139669255372495408974198357884010344696825594970821698662723020240654477966571835990855463744533409746181150951551697556101541598553307982506337216266850958633948520479341842094555783193819678173894089621756802696775708417699197645773878425233062146169139905235982414848501813848586789549941231594911056803696172712347853376974879530443312777702878602625817443947474229697483774142875601291413279109916967376363227486020964139409313715763302478090039803124725741298828843275212924758807644695349872394163717395538206068187310376902775917518728001372796700579191739681723324211200643649242448955091504579971386232936922368422313939607681493114553886614476627041988422675399350987944141291255545356058742896015058924168603526985834708751006887095985395372298196965419355146117567671561903539705769752719970854355756844838382924152612212867811964640709557941169061582608552476834353633592113273584772624384070831779884226471182334511390637221511232986776232400349314555449433560708332551117969900207519128049927899302663480709996797326829138029134680856114025894224568206278327916918303842963035583000273130729561292052585140387546714559978339854071714706658897293762577253692917454582224145461242400205228554654977051238350141614351734796555061526560023046287011177398384337913886642631465074256558374487080533720594859173628774627261077625444738066634415505566591017778085631606870873968025809278191366781339915344384277557867097615119473654388574121312783147625442727669053762437698385658181096955514469808500538140635289332861663103956698204638659907174312925076891354622919741782568176644604702739307885804376272456023032019516863147066897783516052823574677109003289489690790699856572873182299386128269663504674592858567787407551404546373494933291466261912780943732763384339663703931959958610424545351384869575711276771397571805028672135176709055832743002700788350944292779380889147711166294397177117324749038641929160323752829687933888245335609025079127346035511882336933793309638632728793923769002741821443093478992473813092057820485215681066154838997675970492703807985501688006753303325232499980479112108851835537426596112240434002999645181)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [43392059999228685183985466814081815513233995006119903693544079,11062394778565036960462012813493161023825812119,19960169131705718057456368527973019,449027385105750686963470716446264914542448056587655845,478961130935345065479720733630614901754827761978579631,298640689741153570307316458,272040188053505202720512751,45200429257379087891070050039671614754851045070122509198859197,261158970233148043407825854,3060299007143878265346250644415,61149761787264295569414107318605978561,85080409377237906365162722457415195586,46004094627531450615340294730905979847930136891249398479231969,464033369693154,10385792148216774912810595511835621,195421238656842758374811501908145400204501445208557087515949924096274426141695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 304488732183633635759817933570109639505202277548063951482297887314183192849795367663062830479712640499871778907986428035931798870025968204179267480324776585492461487853950998306836485289631232761909395130625160520126758849276975464482392292823457492975022233168782698004599927845968627066667826583204341512591135607735771700186954642739035043608798493699889285947849664475791862377161070513549530507236677758946088791811595569748492320494457997044329800917593000778981006141659604130473297817082476113844859904466302498730457585039310273851663762265866943111068850903793552616849353445552755203248439988938585709455991625128242654312876099018714467605391530747757343702826018695748286562678505719925075654378364434806415799306418461181943755482200422093410939839744405565731864912560125046374995678850990121594441972688395002290405690018041093891636936075790376989145803643587364509521335755290946805904328812839136507458234836784612636841502695495001929905823808024250418954171179267296353649849620516113584469498065049792467330809252355372295579670053940387371982039758087816458784090081695636076327463375510092422661713227304515756980873058862456014792049767004200055644292366010728133958862501023698961190173567300924664372786007188796191527538169060259484050221043517575184508006037494371726344389370450920801970669948434955076938244094046033737938567809597015232303929367642684620936104596981569369025650315884712889380540746270766877139314240024919071685589215701037657487490562876378297849493385638208280121104261069183438695038653282268131479160068594218004776001513377758826379371588496434978785829164118424610723536414135410429808640396762606953190150059615240495624222097570444698423273513201867493728079468841834948775898971460043254378010621630743410625385265469656036762290924739395273102206886392843860832862559581001214681483587433273848134693943291315040600447344953332904892952167057316862908176083201694281631129025076910375157116408456497057862449670527191219280669400152384826545609567838862862222230750589542648878762563919548556585789229166815482479850755864476242921602487648330205483103272796539650567423118191369203343621745353595919348680519641759962745580260704029083456874492787064358807034972817242480869597097819181353810410500943790441164761586766071261962106797197750264242582060575099026282325351050124438262500835644476158897913552473382799904440735496709937569663924201378041864923334123239928233645338764972153947057162334398021024475393320999665918485571853887745992761928113751018451427018933803457157795919739325362067798909113221534673343014364535588945436631926715891316054113784307978248315617212071086614497564080045487009720974990402950066851501597786304163181896188491321124977921437620307686026802032191001855736)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3405119387944754377,32470161110855148248267,3367343204000643734258934488269,5296762594986391452366192576416558914085869981460706008374,3367308140872104142332653870424,3356868826208830309534879128607453939264462025679091855603818868153709,301058541290275644221693295,33945288105427861020017,3783299521305050677263940033906,5296906269367421339877998977768517635481487398917562867111,2466237714718043650173511966121,461828554846755164491029930,23192024779324015594056168806965617531289838739035368620093586449006501308,23192024767805081467895083474084245446697255744642301626748342092087598528,305894982708768070848748993,3060342538067312797524101569986,3751992124015292617001669197243363379592938030634383875539,61149356139072222536005628373580258772,253902021222753659859344853,253902021312825652406754774,3763492480380868238557358759384,17931789507548154728430298143432154,11107018053016729928604054625069119962089561572,2466253434147467120774536535531,464033369759212,261150115777978264850505198,225275653726138639285693607008341531248893632196095524148663467235808157244927]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19876391294001702548552698358811856947110636821776839776080377375613658949633953787975133537734656602161991893348120993517972729043920052199611913252308123701377286798548313569238168271897319449549744785504027964743323142316294547001045405039286489173088558515733960910478586846161369515219011709752527581660158597895745915047584358969754274701009095212317933161780407048775632733053754709248923840507933720974110590715991327087490130253868625706636913182981230657299412070872360448644183222579417997915882572276758667318868321070573914170449733339171283539185445836848003046688405711820976146647034098493793003849533413863280167813726297617605062950248849409325699498093407904383778110600367123519837140348570063925238822761559874452571797785928033032070212903214167339088001228854808575861718868724987994820641978578542287485266228867243635892135829361722157117539674118028202649212337495660321437893354434820779250142722002174612538850579078636040052223356105672013190442799204646017470123342609098191815827222103109581976087985711578197904558700141101909125941754424343431318900551788710694690541663518186735005838626434658463863922690290044688745568027473720619297938583409559565744661595255755352653096690662331436882103285892122792556666421153553403451377205954186150840079490291596747379835284564295670092942547244647402321488636674490429144256248027950010686869457646269631462639939766493896391080919804097638877195797354391883196175376154712814674735295366271191290879880862230883499401756702374812977476934720166382637332368312278656482472829917284043873079581202966795672498683273804381355501286834999190582739215989032540765404069694571053673814996888212401374392908063279172454606326306095191551497848894859630198365137708920441558097057983035977762974869337739640124260765904991713186480583604939202987728615180654155818126480997990452066451680479873842721265176997746856977115385170620594235828973313333940238114453984416259547089794527209921898295376618361461403129088905296480787896974201650062216468084451233203727643873482782256975374978071412775328663472167855959941831673145960184840084559505578723319566571052098666308406511112906163951587779238551557115274944985624971480333445998054798311623349882113074388400735773105537366012680486365073458009051929181323160847666549673491256103063686763685166689315370829962145140173348453984243816735492464341506258304087699203542872215713351686232079153024062816442716602591679088609051161470333816141243364502465597004806098242849271180375756176664317404532832123569721435606612840712170353870159698258709546970294559752872100649294599432364477298304787190406354942001128149907999212509147794496864112473691841077943138000552169276828627307213442631390551272072005452105753049002562924095247094483559529615273380590779685207137000615850624891371261)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5296762596814338934799350694081958669458310877382908747519,227301668694507496554766099,301058098532389076026007317,5296882324124595310364587128596218411900493356118778748740,5296858378881769280851175279423919188319499313319994630039,1845458154441104253301381985550323382805931333980206716764661413770775962740596652,16949922188047217948074878024024687517584203696,123846600437486023261527251156150308533143869733518554649856725252129539401239704589475838,120307872497093095640367599154836971519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 56237107413660041640807439869660043754341169542640085805341815032683940383661104366512697343403374333626748589166095840769632356414173335821517749441741109999000830438792390207809295625560928859939286539050978821244782022563633925723735454631502462346863029907865381814471890385323747012601372772376879548793336986042915687380237693899056363993087488593354017926519251235855507982326042318812923511979708625687587722325084345945810933574983894317743208448009675935049035542593497402870308220364058947800908986351181659936534794932547328379384395742848261569839666557750334195457777946223707053192115863682227136750338358414992524016875844836889582475058328365075016584299298963230996571201585772035081969374758331626764679052269071886021780223124872468928918633754191941160468943760000121076777323753875383367742709667634782911128684181034909155266761980258282786880883702937719140887924780778604857116612614928429592974832104891025713097428418105538877001134645004572063687960173478461503899581408801606482049597918665430838498029373350014060299218810094021904270386661005577105903539582471152464152330670220277227556820537489112203417903836866175849349584808877433218599875974965841561155215670011086799532440380349301804302059344524843586520348686796907420330298872888029648425055563296124707358802928834877211009916399325758066716764750887574293101721753346616503142637525410003795866594762070429380108379251097888400005964161946638696539207565285389728292177272067499968636604902376169614177528006359429027687147767512972151211223513804353052549092550926022708530802303516546929608571934319994100744122968463607191150775272891015155120270233352668865027591372152382605845849347387931274256571375427322760656570846359456848051587087844156368028807281099181588807325902144062181340463695160096022970637172832972317278842182699253224999189614918924737847340564432177571914560014763550109711713560341973118755252548128104401781592027095775205152689868536369643154610748543776071888421064335886233910073263138836348208493350475994892059470889762455524438998466776783773020378382504455946429014020203350721472963554983010249828371831950507026662518495019318579482379646962556756417245647181008349039278187816265403953884008998709437298421140476422310457216216663014275273929100455524489869036144052935776785118710670055457926311531170827254999628325104408256690402318387388362078069879792810316302905242939825630714015198919119726034647121573062158778555227363304354300436466252833170801361594365254579711949248220892415212034147849709113300842890504195258113080920236946182289900425679396030424564634483685305144899108925945150796565893539075767176531164232561643617846632082892467470695324396628943633648781336819126259599187481173660291242735700989)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [646577465208250729198869135110141109488822898753970295,646577465386656690787114120242426855670009790801813627,459410703171492704633397372,124600151675812013389686073755288864640169014370437,1911572871959650584529111261321,6081588898236428425927325544874649880363838230066708521217,3773395991840173693419876524290,25963326538481764924612279271989514,305890112173789270858408232,253902021276796855387791657,2178967920740494672309856379178,30937309344100809086975783205941933813491651447113667856998711,6081588883621278248147105179098952338891372143338347209214,1203380024952541197647945457749635508445695]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 20057770880810868793952389568937854168858742950029711054753880792097561660038872282606095865972730536279504556264932266982908606732529082297261290076399646778642328580066462136123926997387298508796912597552063356441925394968387122626255708719727988123897199513855450578446162293710609434443299817527385732235382110429344200158051821632594408600473934523197594002700062083099845905364440311076583846398997948454667947314180515923005752089198530300909558913208795271468899152041208606422133291107781520187641680846064425525228816513015561103962688385590267242683885560260334739700654238310301092842699585253270480228052869674661908124701067327053781242555322710570513765752916467090316821558316132290372816916915704280068063768318193370789785245875826061036430080504083044534744217299279804381898717676693509845460313637960380491951261521587269872661335671763854855548775332716849529421072823789167728957341143496556453057208958863234402652373527772333023285898733049902921405556517768106243764451913201144420503758924124280638048842673338933643763992370894105319913239629941926214387827766389796829638083565205928959180175606451638378895103768736406411864698852727896500971075006159616377425937706029588533094599473504206476643094852750744274844310342009407411982334612868299665370153483377907710994549042494856833442607930334205941978644979641536656173270258173584656981976669974845919085981373079279193933134501669022280599694230635057205528443146294379075521565012958774528113524247018512313256129891125483017121319135463120243530994777742260173748346956072294838400601987282117378851114019093756847015011663226247795387421797871061862471448248028768836048691937580511546465107227803191370910253459612616383844326489924549310380788912359194089657639592430919616943992728472147437988268365465357568817533516586838633298143437748105002713447153600155081432231951288861572286174766308468274432024072011277567821187295906398799839913298795068837485401938598465718710470037194298269512056517615553180960403135015890868636432636363168225967040171264611556785552959876334014683383832168761740844171232502799767692312709416514762575533355316219843038577191677466793806645716327012104639065612341990700651231393124707873275419518481524031938883703097857165813968473958220793344886412492273994345889723836726734093791520095579932735765878113161070927610358094923945622609305764503750513150443520629196961127218366777226285888273185507349746651082156706698728040500111116536641929890441522078765527727261624588109231832333997940778609277657917941627338292077245778104810831963624031671370524301184251655221734920370788455761493004508554368167944113833580979806989003525849293576153165224486602641296799921108181189666252067909182066055645217348016961073878323191163139958916743837130493)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [742381455519968667743717502607722207284927458923684401,2268178188763101799856175227448,25962742186043669650287302456287801,2228553227175755047148752347707,20528215254728656816774550814499392,261159413819881673613484610,212689218214041012613627259220384064068,213350911158652800849216742856032133709,4630248007016653390,646577465386656690787114120242426855670009790801814098,1742393945000874939382005333612955840815716,4485992089236021863,3060412656207626294195643916906,301058098586432271553438316,165506411458017094789034281427580101350,30992789678532008598214867998974696,370281917628922064291046414327807951916319891464600745116220695286,646577463736336190613102217917827915654924863335998298,29517763210385475904347,36749247195020614607710,301050276302176912354681696,646577463736336190612777630033481479131051660113257314,646595003584710623210377549592705197247432554040173517,228897800852581785657887872745306978915947403410714071800327597187450649846757,123846600363368229757491348296886770188763259705993122099933044720746535827581980995920890,352175139559101382659972452113348092539277019159798416462364419071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21035146205798932726451413599615432562647377520891776208952853265003574873288208347660748646919892776193290887736519853560760850619617146022573532038818478565234020799938189646447666001621045964075320621960715483537339840143978889001302280224940388362402831530160138204516341279707871258751718055682227470228005994716850740991920900171740926013912854141549156374290631566598117961968323785419267179138018727520204344418283138979106642360459133549099629585509073548588219304617413454638198069124166856503342269971232254380460781610925419338613799332701355480831423395364596576485538524572412176465568225296116823918495629790177026729344668676556182849528544130890450904205015801603343556053927693604251057688443648579676072725988368711973548601445465302792186907870929415321389936916065881165869850094786636279016851093717973914745597790384165973450473757824751429381351018345791987214572424787805751204800509989080780451008766496894592200747489736976891716731567640378792661834006863148793711552614301564219029959179161966088380020701491411473567299591322677601411586243353207526633290320540028820525661605609334798067143464600071678861053240613586436017420550167640827814842997210885792468901973827648339220534132812082887537605163171991862477173581940347470509599625422350429907755773377619329611071242575584599239839340244867391177905103533217633207526617038096980848341220235945818259022242241971891866719786208263816021646079183797691668604444119728957176720000502342259792490711073939079323632769141756974743441575967051438612258521089174638553277705748114646413308143570450846180235611778141273618319310305595849328158700362594371115926069854258623396966668493867309016377809869243676779469010730472385069194227935316004130147664438907078678394163679802042701547445423446197217440742304317158016752842028602368450791202947160159434629089144903385873828753763256533331022143398733586456928678668528159432536548938745306300976381124383909768845361743208852413276085107598529981904241335955485957882795209730478812674682001746031368738266452945387557839758694223544671575807334581603072969758098867943572247510248697582281629907821681757227853335563681709125089701019092616032326535891090592284765144394001852155844726209248534193152163754045127871308708932968129514906170409800057130208826036487322983818174408365184351058023663392173138126864617895025066780342704622977621695590940999704271084447311695153008474941769531366947143548577313642649150714010281419264604580850157678585036029253698340854772676506162130674760032158631057508345812405997852857947201494592588585339003608063688011718345551256605072971132523616251868323604138438626724558429258805161739207530501829381317788120235163219404332541880324483270249963880568398936305349664279767093682764915650381416356051716122965103087165990790510150958332190187021933565)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [80427705743796209186721612236208448558,3179184782133857213492353770543,4630230441943573575,252571250958863290673269543918372561995,2525669720921750189614031709260,3981527350535791695,146892432085930503468685570847589278810,268414002115584923433706587,696962762638974782829834699979537490388062,5709649634588562268607797672161985380414727267,9634755011444333055805826634667537791174485092,102823142501,168167706273830821572112055185643938923,80757600544266084901756893431337685036722810922099,628619994813569410913279514215174440094128969337676918,90988112005579744682413561112357473600455484515474,90989360890887612697430911022711485025384006821020,85080734143377154207030551772196119711,277818063068330149456789276096889234594,305894244658814945802495140,3377240671421092814961251067048,2846404714655753385,276875892503018377040209067,2069121502376488532259658396730630276261036,189425375231147869802389764286326645938,2900654636356609204,22717170368644487167638683527587000,3723878398533908695342758241465,308313424697861878548538554,309522645521213707139392700,2535607095586705494855033201872,169496123834922489874507117809979106599,309521317409670403855230248,2069142770024421090913625362110526580729129,275160580959274943605189786606227825963,3367456857047807555323187471666,27666474501114692461457323891500346,14273865431993353348070682093730044500532700480,3369037809536083265,2179001774795568617424693634370,20528274693987530789730627412206918,295011108088938316237153608,309518217924320462598317386,208701534226686264848368706165713478990,170161711527160271948743985524848076113,3909592909584803154,4125765703511385427,3733781910583041524623104550228,85080409446555291025315261403993482581,24989127030200700483504968248894807,32470161148255189771609,3783433712218764044866279122266,37783490024808610932060,4594166460012504413,33208156686498232378720,4053593749522490721,4053593714894316898,4486128434318419300,30830500685096632955806379701871974,295011108088938300935808364,25475914766627096899847910121710957,25477232093217512236695174521988467,33798488866542830003577,33798524890939925079418,85080734133506275479650433580506326400,30992789678531565876357098164430209,3783299521305122787643125900675,2387020436816935488611519833477,257530865419563517665387922,291385068013400438760285587,16770857370669050256147540917086097514274006420,10304702164991478401066422056658327,1388479008453439567994210603085241280013748,763324407358723901857303225934546763275841609453184472,763332083186034589522622617760997032370591855477695962,25558054640285237789668065663690206,931846464703280020648232602517814971068027987077338488534030672099566819482641108458151961646469495989759]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 20403741225638125316589096305903341074717928406617194864072281248234768697899734600038909334617094022215919865128052196305551653962253261267940767696433824587837167128533627664998434370901243767496890859423217044850030597075413316216011257990472650565449540195137846846730465150475022129121489757567273993240517902804685776707138977779560909225311308479920420710065566929636418671672108775743824869762146048447013712492582118774726706210002082063053590981338890768148840715604468783806320717730787214665898787905886260557882488283880189145982065815958808164831333211726250255616634460507993553544953599451563561978169969774753714319076934341361726358277579295770361729565608113454612803764229060840848426793385195137897287233570247398568245831819464915888314407607174279030507345796656184797199717384088618492228893106501658326697837742157868111774692338386693513961274143564333656455520198567585145065704188639998838766320853037190032922626757475940476889568513088807858545045066333965864723206388162371091436621809467361982647389140041389072865470382196995365664188022843620710651430755897363987796706720621098821798782559615491557069155634604342020407043047209085128472772136429258382000052265007873531517459093492626942584601633467060175013942257447979828800664179794542132580757613068874486711555953627616444214548961580142680994023217671400824986908516338184437472413766301378671211001188024041404754163988398284372586939410183089592133061256931055222843033706215546792083978909764548503002193714212041757058560530604958956289814963552804883886151199781444343564531311049433244754533733209134421640436013661124575060358939135689526518564635560382522721968105854326702560674394601669779665922125999557950938484271849202905210930557786479872396402267191668424046212062417560859215136560865776525004631456359642327294973382099960926900225827334567297071287775914664117183786734104299377185253115514191288316449032120535011658041580274496928735112141863371840441024777655762192934551935433569380497087797179342638711896034935906886513661800058261949440677204187192904788357208519307944677414462085086367221470413526500704447866960988192057585151671145298171525231248986853645156284604473865520955686560108034983957667095162894726595357533041643371527369778158385060936553372967101472206133473796433614734597069185730025612682148654369265320357352370667668011007455454511963935074681139133362699352135372394819716257411508673442271336493052976538865727426816146371785477737939543311066730713441096838162844480971397367569136649100537695930285885103522550758287382212209893415605413773416557692749196058683177117151619295646059444397206287758221090739940974439545501926728029312982340426498697615404665099645228546139907154556242115932968702111060485537826764388307655821389022855746912472721955278098904742214532664307288120858532596684520676036314251703174607445892964030218921078619693364044586724232777346800084918881203171889644111014000879267489669167310829016121478240)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69792279033161854610878747357520046958790264137245,2535609509748473419240485955103,3367337155829698741366789121568,2535609509748473419229479872034,37635573774458804381220,251480184870609704674928165,37635663831053085713958,227318677565578017557153854616320648748,302259497341747723753039405,2900667843649480238,4558172851126019631,301058541002001273374516784,35274444571820121531953,82955773490,23041728506161468258095874416715318,3367345621852282965716307158583,696975387951878086046353748768245974443576,102822356546,696982703330798934589699265315005591987780,128159419940173977735013957,3367308141019678125708655863366,2436534410725430145578361464391,3486192702064917774345849054793,4558164037853521482,864220971411020,3729330174547207764,10299118392886800373084010324998935107471047885726455309910,472846642587223,225993748123297664182642430146966595162,4558164054496519771,4486062439458416220,15165900697084577683212991300057834766845224545,20771653708129330787032541903136356,22717170354137377332263135310554725,22717170354137377278219939782108774,186110175490105579411574844420644284013,1393964741804221002479084519859043618006642,115706865271,12489468230074614684549103394635011351605028472,3387157494051966750919270114937,128285999087451177309632143056010094202,3152895787706754684,302259497341747719458072189,4558164021478565502,58441194949686898075263,512428528084610,696982702843813091484814840602585442428558,163513948826715592325604758328233830035,23041728512206245416510369722672790,2535609513438380744113234323096,35274372424054317786777,33207039987321870984861,233954513109726622583165178580992698015,30992789678531565876357098969736864,4594223630059447970,2535607095586705378276464010915,128622001972838703565266767997045593858055806625455,27747218134252147844785,265991427100954327112656563,308311653612226236653708980,16771385552043762138272065226210347490375116478,2228558057861086761056303720127,9634531778233668678184325019540241622105237184,5517621558271112202491519629294853066200572272037123925710,3723995678507222218809292891860,2079954478262363281442927650517,3723877190198438995841274095318,261155133526670056931206871,25475964356764217491943253638817499,3477168185889269468,538817877649117,2179007819424666690570567657182,2228558065830872860816693536479,5397411971243194900738650048891019547103504107,69794999740409628959107060961391291215618867898093,4110191854149645906175587264238,3050428136091370625695794996975,85080409278156758284847949072724272881,2525689064472805861821340198643,2864621454982063860,2535609509748563508813944891125,105019397459156566454308576113694746358,1388501613280131897312077593726989168682745,538817877649146,85080409327713050205361769213288130301,2535609513438380735317409572609,77102688326059419759988004473973384965,11374757678449827597987998877273241634593220473,3837508939080607645,265995560126508718927521695,1225144804480041928744989557814811765417902,80425352617808407616936885752469170095,295012731618618159744034736,19473341764272217500552294321596345,2505862679702257599573681907648,35274444560822589335490,560817236551619,2476109802223597047312802490309,631625224633337783838457141342288332072903,2416730996873926539914798475216,3723878398533872664346716022737,309520579431803472500271059,37635916076618324092895,309522645683349901532932064,37635916048028336596962,20690563658404404846986076974622694,3260969004756772839,37635663806857926158313,37635807867068273141738,1393966071762383533127007692584784856623091,36011359356102146697212,2228553225847157128276899801085,295005647204103766479611902,32470161141650332198911]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14258665996311140198558540975740543647550849626027824858388649379254483806719905248471846011645799493466278395698745844090465073330088230634677578756288667554843551950644981018374118227640984944954902311398723992061849991173303214062980238235837855289059974766805838254046502720561455770629469329105068864438261787613058419281573621017162359620347775961498146750645435087075298404492638001053221562809559414010682652218794864905506955989523765147106654702785672467329178812742569377435199085702777000227811928342271039787473887871310689368698384417330715249657630354191771223633358741993990293839220633502635765787978447643162810896668012379099976531414637326760604954873194853542358896794886785487121508098800812275180329204507319147449075338773599221478005603452769832786913482550390330283281274211949490031903156368867953455168026342126234050840398666191480735751378541141418253741920227935597135074963646902793689927294072639799718984069940701234555050037882597217124376478266677130051199532193636907203985697874236193892237429140621235335891232377172006659302995854915611498833791282280373376659761040003949978458726216057416475850469451268167808604452699066865443699852248471318222948115806504521790483845688299150389140441583039343818211529780029150607661401017827787883798391600021382833636230668043798846816817368462907256192551038499567252564558946578762010133648785581589736635909659106145038478749214108233032172588828258130895889216972617135360332394736902179396994454930329235272332362281602710929317110129037667924606080066939450527084136945105324160906462489412039240416828186510762210410161085763068950238026902549627792239230348825984244967260669050383536990510782815791417344578146600075334121098320492932420479136469164861585251387871952318365858180714903735371604969613898765267683519083701201163253072743195298994258835792779961761508837780717116460752048056018054322317148570008852687372721379093646288453828598731356331230564357022216753802377404731603488690936057230980374126501581584505985374607186152024256941328952286268159021986479566549941824292940210984582436606514307946088707956082509296095513740138564630915504568985357286929194742044183881688886444925353549806195282101352948109350071451192020428512811447687698296071667633565159889684834675184914352097957205635784266546152586253520472378893911761945524167969130571802485494100411930281980736812430000326122969094441747494233758987740938464128998396117803586659440549191362097353417086721760488656010010395163572264690848377263855742889968635427770541828621302397913899441291241441989205245109911429128350108232951260287906060235088851979101348796166466676409841216192414219605387471529687559446504297235995368620048504374575411209150158660600341647821761468407453391443204116986278290405362484803851089485897090103966054152149521629344270868769035543493354098732445767867120435390806702919258005770884632137502410004906589425133674988333557950279287448627942399409060508147612393778405388507649377744970337938217072568117737899933556562226238965847362604229612578609241049264621849223601425142700180581346240029925500320987802856144237275976306265713848375553668576709678118730518847135656477846633140037697339839205548233196)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [261158970827684766871889921,25475914770253874358691797645830147,2228553225847193157073919125509,51428270728506546939852306861408601226378705302813453405038648,261154690570570116933527610,152007589652457156501589629229416287683902421379141,252570844993723508733944868938359679048,1388501613280131897320932553352704697346127,3405119383647168593,2535592584787088904004961871954,11374605215990840502853080362509074617657337943,421300393342038008643005772925836958563026396579303976970849396833,83086567334034467470276515978724124772,20771713135295107641551540827727976,1529994602086104729265390968916284338382959,5608090207160797723924309727503687739593891820512463246679048278812811,89161636388681852389971976653016188381845709727887,146892432125550629354915812790234786065,1128513115656149547521669260328633063972963357056575770,231612340889211071657769647369776375435061383606864291642349119765853405522210,275160580959274943604685319674408872320,137392573279148135108542838493700581355850187942285,28272990799937133337413180364520353644080347518312804581557498133791517093,6277865072216803399581873743095860003256461486316508031412,169494825839859850747184156176257067450,1897368296564417099014221257195014279443832468290160078116101110531055904673573362,3405119353313438196,2816371209935896208764952660769211914669000611294371370776372475163013201498253823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 807458448608593986799671535727407612429451080376327254488102408883963176207070727595494252874660644788504900566433162881101895807164520392862426624700901548505751232744249017951731968714033021154136813561760900951183004520014417027432083887063427149986603896667530708471514048068729617249365298853112303704704328607786435075558772719109835438720810045987182327337141019422440346081362644187006452575045311500597712179692652315293568671146052535445272103329646399179679835951699082043617319012039821615975759191066538335018647245586449125765632743934502267208609534778148289151075417472133734428733214822807715205208670100572523749061654735294264713091015551268531738788532997558233614373227074598341194014627266123469771185994096284752275402690704109780364668264863538728105122883538512008869798719621986803249148739773074797350658290475278281895276666879273606141541577994849133113785391656767734424683421002039833163869456448781526865863738802320444020954970600012491720080912365362795618533239492068764208460457972348129630515784114972473865946968393245855547212078787723373160403940105054225406510439318071712940054139869966871817978749733755396282711658007196493843784789408133620471178045264646531346455586034054915462476926910949765691941044953331143740236379029796248117990205479145129768627686974934829379968219113965715955689041654517395913190298473472339949539625289247676817102904681956495265453029928574219356261654221433837252687486070912993213000306683994123235847899000861622886423567664207674150034840322827033512326296575806198322264152509968633481468499234382500204495886127690388213348172602324953031913036022456630687372291177396211159818854456566182372172881055566227500972940583180159031367577252140088542372440896220122059607973033284144209013946698243090556863252894338501968639950037069309461556920013503390373639384933496846379163397130110197592796683525967011016615666026898709044315389450056614480004944378976997016028226872138411266466168826657910431544623915280612858343909859656975087080881312581661338139886493121996949489474262292498157221769262474187390258173273377497793618720045425044217534680502611159644090348772636761623043188826901137530183974256420010272557908389348576296176790678772405008594340247669053668457913644975524375847128719068118883601267375560508577369974584121715642295379202678829724691972666477255225886787224029093186367090911230750778532234789497984220834863969726488969655823771804629783125148301415601905469746686164530032098870634431066061692860617479434258117736340667369690468348081783702894686017852764135533861034553352729320706715915008810550429622812313061919079378192366905549202275065218271489294520309628891219856045196305587137508684997423768059340455958730222052876271192268345960568153930043606584963895786709352433193812917666478891145553156185883410960036)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421300393807925632531270097762796594728729449556361083070695680608,11419370043255929390374747372162514315795671656,146889511369394916912506330647872023145,20771713103860527412232169717475950,20771713129248412454085742837115504,2525686645587860659281306331846,421300393342020049341318094455090980354623556434098956578639882968,1393966071437825365387176421834016080833368,308311358410295443220343643,170161873994446093104884662605880503136,696981374102783336584288458179772557339491,3451292826074526796670710773777184181801999415103099098877992364485482,35569538438201992588139,170161873835960750757325718839895239567,6277865081721872185909586697697990293014690535032237730808,5709671415985387214280922161650049456648629241,3333000207026236411,1851259042053498942984296468758116564904959]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1338784045098766177075484601027376787842271540599268220428495201434302782590265610532161265900792322445891366315711946152496340754199365618835193985150868238335917661578833314824346391238539144078190298357760992647781674586699223459928946627882146822374282958115090597634573777122773621327739549815617826035117546785911195591460906614574651520993942709203363177333653551875478837610695695416327782883476061050839895652149763500959134212783565722776073929486017996950014619490059798075334571836849116623872945636047520833457562118010893486885589673235696161757217417127005647388503531968572463969399967167224128128478109536969825724017107785949977297069348280563575280097787154001308092116559155816401374106416444381630543641369159451744305630740640889456712283069147626489604285024212232903739625001441974536079643112642974419698879460098179775982156755705111506437188389349926659151962006965908468046558473386262471287131762655041862411021763734694212551484849673351239109813987581462775571888361447789296304400533873421327009649970043483985013691437738073558636597483035443437877201936183465061181364082039704311405024160882831575683752627643714726434829716186834696700949660526699525677850148802415837795871824758357473237564648113041384369849521730141895638290196851053046232272017887292886486989602225922953654211522976571635793681717302577535062775118346298076266452275736175090726872528151674722319955445353946587985938374949254941479445980572453589695689154558781512878460960974073474545231964803483942040847942044459459903069164435445870921684712536172179044528354944877474070515120981647403928650788846079112131641008765706633186394657253838252143925187837086425520468320193036914304998698362598381930476220813868164165809375711429760960094737175088640052155316511168353020906939575571341804478075590227439159682248633249933300525652585268129707701498021988734672647235690098791380953268949334822942286142325167728680263291298424888983290937591466716973641737685637593766836880674377899856101487382144349514956964102443827076160445135199089951012447570989844718751886598883991816701048062342427372054210525221433466205927284358599346364051812152028733566029516478389283911781907361070955571899326470678719541818827370682086841084416403788445909861733774721872239665154135462885818840740968867347518139867213702509356904172451478078315463581723732245678655494550611533888835022154400059738204964092920229242228073092953186016627297879294861718129477605911055665181928751289475887572007193552219175898780960558802111361448730707829304902001676146786296222610622940807402018053005272306053466184099550619021736271365843043707872930594356240544450599392560580567390718599967188482998922370502699808192684816998511941143971453442649820106380744920787570434946428568306179980738434513412749850166464876412)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2535609513290770745133011086362,295011697790203145453448221,170161873934985070762307389257678892065,3763492480381300689676313406506,4100212171066924124448875195435,20771713134085296324112199046671417,4594197233455869007,20771713134087657903736380098129010,309522645683371894986714411,2594233920774253868,1524614555018073516660421154983380152692016,696981371668616879535610481117577068817720,421300393807925632531269705749533316888333825411165042476956855709,20771713129248412345909183505018272,11419370059213399892184681947863272733923814826,295011108016880720856886704,10250096518263110997791841188269404548740822137074471022012,33208102968782306291133,34677824939102871846100968916403017397604167947533443427453776337302367693,231612340889211071657769647393160401632355830298083631257184725221905061719514,2535609513290770716517788167645,7596918606659718390530910156272232941311286904795327611374763179460384073340376688885448801607578625250078207]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 944516087421165564700795721490218623884862736000898442961269982948986824101222310715196614162266703902954003078812786826359283246290321730063924330839894413333339179442095038256837634116689706816489676699486147156876718512420853824397069303656122469661123158306987871715552332920738069027462946192834917812130977102938514330731436261490733169305243983365990733429277391702584978062795849254433900312986264348943563964648319653317442513646871517826160499475528113931758235703596979333186442818497036219708534997371917143320542736579783284347005301149836919887416941020222142069892813996874536276271803025134320219953800008597451628163179961085434840212881040014823884121580116093414864710543904085381039028195941883392793841193496818039470647882296463356370320341599634000856589615569510903039502047549494807353523839736277443782629740868452818030398494349426154904346805436939152876813762026658041211843615564337637090534528884303543519292669046685901909678613721391017620426035932625408276972889982458855151161058215627022725956670385198403463428321151059444458877899593942442815483062153731778277557208419953648731639590564756241009018920867789034267269986389519196667797807042396238450518024111466672460838958983824704695691924793871194181994466522234581185603920756588306860640042435599298019951757882824049183370281426755353359341910196617668215883300344111947114994874345560236822202094417663242414083691361902878469925545262389016932502295351974983200471689347414090595607602399924118953061224332308668776563965111635991790686618031222126954254180296826168932791516912685529189783692708412362594877081715063207165092074496347784080562352901386251679411758531626509863511955454138979801037436125037276296045557213810158437341999229874437762783165716643556160172926521362329760812982005458705727739358802607407231131071013291827022884633867674277548278584931890547541835901947511979245988494037052924604733036335927656005850541248724115479751546714923898622299225919378003145669559657840973159620699324254710912083063669704334790498766531598846692608414376374829192182619247885133116767877981121100163867873217628223765838755111883019478197341910190657525155651241211352926114674670053254083778096041761260938040613229824965504483014642736105815401663661670487039141695649596896098589539538234405608964654037919821406587387759894273901357112171879627083256262519521587073257872068284351323957879538722058043847589791481538612588541133112804228466377540850731976604911469700758304528629652849474679876563860758146029317342516653754656863409532987181841008703976862188032728438525770844258506598143673441272701907342265091925732528482738044059717565451444066369848341377271229166479549203827317208100646932412800668857567611093328847305646288200829194807219575200852133701194484936441016697805434953010359433379993217514040305967487010376)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [295010370147117771401080373,2535609512847940792173610348088,250569863037253999955964889059222498909,3773381483992360453135567302321,421300393807925632531270075984725111788667787900386207437530148694,93547479530520688407931705631957871549893429997435,1361274370817997264504687130654354963312526,3451292826074526802657021480502351226178612392239891744424220475076576,28272990831202523567366327642854122260531662357080282261335290506807685103,8511567536688448938481207056075760672431359381298179587882518960061217317125182834471165280399359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 23824103318289163284938797917259857875967858454257867773326635979397634766582463391561488672296487467699909991775597098469844975152691852704387060302100589495068256796648807510324882051978136241730293601272634859554266891201489211771675791520436493065387386576551489729058955556105618783679010951571804392632153326843739747334547405667050973607769782911276927838181824366328564834677412081851948021546875183003305038841985174289799471698048773856580187905709899646988354161846494197895209132337777491644616947191194684631213495552164894247965766932447633825045313802043890623582085751024429663073189130320784688440211050519507734875639533963575433330365675933765668951440992674451649125986340057233784030414279367067581222298299054692816366541515150162820798500466301874121964900266911543325375612649678729600776764165361808488889787147659464828785938856626627552626142414846023866093103415086623199224903406589379676423019812769580071990579261106046261107121419055363075804700871637328119315974699697611707685147790531070838872527104961458443180582127148489304294269031094097779475971599429744174166452011559374541643623714283173256404130142973013419497094327783912637924430719137512791962693107315903407956614021640690693410998705526544844871902016920206016122023490583404885250473314921265070533595206535405656154277701548372643431888199246267335296947626097030393981361491889103945548825368155323652827898127462052694725094264014737206343679294163220151078906855676748503473538112818081927220357634405345391898150357322185486735014553966782618757439196425443026030727992669883246967029797729412741667863575294686033861453263207728561386469717567075695632569881582721103875457157315936852792431383292440649590929975787349151526282784791053039761445732862514233029216944296539428556621700061389315075631220219757765364658722391008140502912464692478361331397807455889848208589090004050449100034751856948477576587875670588282633487463538636404907047100155327696970882882558250599706567891210528111742473815861329535406684902308168003295148813135830710442470022882558155816337781069778782390158717931080822765113143372094233117324598793422460688396376373632741360794774075424700270830539232496037161079956956749539400213102716930166750757678649201930155104833999051375705381155942333210720928478545508904788378253442979161736394134074655052874449146901747633833656551534834493588226606135682275954808433902033245292238973831638686776862712092977559860824218130331362439745032570799777571438426060786203235759001585988111490309362738925716033615579839527212891722554427482811694815286200764132459324701299974454633745936546077728747464505687971942386137481761275374729227173218678175203759700113504417011434408258925052154823921840657473868268)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161873717110042143558576968635265075,170161873717110042143486514976281899069,3405132584229154878,3333061792829812901,37635699906023689302309,4090336455013078189851198173479,120899075936034172304503119,22717160465124173262914251029000590,275160580959274942571667651546674278800,4053699314453066129,309521760077484973330575766,6277865072220862521786722556253383035817937050330984952223,149556000185673378618320566381085602215,2525669720331399946787579736491,294999742732520198994538927,1225160094821091209797438253944898201399729,19797929666752393258261807511515574,295012141214655439283827127,2416677796463207175065404617145,308309292032646025866490302,21842746550680366232003,3621195402294604228,327668424520134,14273865442630990773737380889439085324204421580,261151591571659518334742989,538787542872529,20690543876752105810274801710051795,3050424501049752422387882275285,299847991454552811915325910,265987294813891301225673175,2047343430893508856515712272018072604029403,34831632655246777528797,3405101791461585374,332092512809439,2525669720921750205012561244645,10385792154261403776670171677897191,763336834181757950933133045716619715581605866950439401,295011698258590702987817450,308309292032646041974288876,1039010703107780733923274120618287078439007808587602736441308009463967443177774527655352807935]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 944204087827535297119946708829975881661878244340952106240259967253159761152971041380677455799607009762301786275897852719868663723479278895407171403116444233381197956974820429392421700128775805822373539308033687268602572635003164913186220134511947157183046838625999624857653039430270578902182685024599873868223215757850244710474306052851872462849409735194860514169780392681813806425036940770695961744099998238699267160108290635732074776293261430229083639303687290385140908558747461258651938127483145100310121670830113387148497179515070566378103213014054129725688149178505306269504483339056581827220607549961187513640083466016808634339674777452979690847542235193603464745594513742795736380901711100340991493745031769039283900952565297136889222303527640057750230354686572859594010775602280507018465832037309919232382870346820881102073302369970564668229203048422272862995657979473380667591012323886528501153977915703631694209686543977507628313730072403629455676768707101924454188993659575564341568318470101712058706812930578030278750106111973399302661666438129814797403279176699971090209218955807756264822748011969392496769613809048189726332103554724696485320871238277490956458324769380015482605931709979325294203496082485711351878029278562322284096897211912185691779040551619567733913389593386184802817250844980461916583293130830814541064058657009148164160646381750544983737324949235332627415504151041852532264137087973136858064866322273707973764325771299557749181346765730910431600661883520774035018751520211705573058091334932310643333341831313665637897037834029689873308671158646931967277303474515479985485732261403990812474082620937567338194868485002676700506451448346560058205375335744721029046490470956175666861352755985361139737746785693817245292992150227116632221438699812226631556365292011666442473870431207928054672189000568015297544220864951717367211946882827696728947577927219072804796727819956813673847638667040958114627279207419064147980377556166124141510952787657528220520737813548415610857427504410159590615442229419560290246517708611469247867842032451109795215714262805670030832830692856751065645975157910017551315199042957324097883436103088053622725961381245840089677451749584225872355361288110846476740033613176504901080436097317636280778019166106240403048047573328660752648600165124373322585249963064298966274474941473530228250674391558962453354362594529041020840666657455299341244224930207338112463817726528954738174809390908746676084938768647800945165459221257280496654753097493909695370504976571476420361806824194864708130262114845912346369404374421693977995691040814522241691690666504953693656360964245874422740075451875273296112265302187565903049955800622791796303479372436231991710632875443789792781415467255724477923244152932366563918973440204910840736010948983666714997617598965479277948521009642443861763646539117455300889998945371757488138841681109370658367674564815667133)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [25477232093217512236695173716685322,6253255345617897765342564196732019274559320963818214470181,33208084960996975358516,3437789811860597550020850246670929586253831965002828223161806810067539,35569466310229545759316,696981371668339547112164735785372838671047,419648862546344500389192130198278788400824859697933521220561974243,3437789811860573030092195143411454113675799093258637369074392186303487]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1871960780585693538546770194607741365460083460980210443220734394823856796226883847150531364778579827314666561054995615880704868393151762152045198952027414427667192710241016624526669781446470040651136672421789587275923391035715211178795890158626369876829315039041257837823640754928801392993871532282314947302473192407796243390588366607794040329017357886318945975910144665651333390743355745798247320019954415842461872361054860522972683817051414411287578414696171270894266080538742557251579130351294913017131654205101848237043334428863528633228365581841966621935533403183350656331154246471424718793765844301588265690049228936207415091434329567745466481573753401334476042913861278538780608558397130346631513029587366506730569426958712059723232697296710695843703872825336485717379481992117423278810411872039966545444284093277509313010180254357728884454527093747344874796931445540413878547765076803625730820854119731452290535415884726749438248859352711055584441827435724797060993442353665934988247911997891100572428761188643605678160708069841254722924461624775594817558654768405200489868931201671496198671259951796026594679038390842356966356127594947896350646520965522934158108716978121097417710497617082754151465575488442438019438040726477782704018645933199397073803813782130135424458309097372348112897815036586243403353598544317193001386324643629765965826743604199099084681987801314936593930918931829856636145626903475530580177916424548070957994368945750589435362730845026878777896205213708698458444400935457919032072999510629953203491032423841426824651766384985235311511966999034922163123068874948972878726692779495080116219071528989690735721990592470846156714698754126795739688001199912957648257432193315637098704171304142718002862623449314009452597930814014605828232043677508182887814627538698519817860489778166939146972129411733171756992314013096500435236179393843676960478898945938991764011018379338757543261318025562176717214793650227621246174807664536751864597360130851607119528261540188356324803935362871261364819895174842391572439475473661631770720817141589016242908913091494731452914108547493133862267611533272369806273030173007942791276321049561514637967231764147537072413053453677778734295267913899344298697126755283287630963171010524440586139286135685977156867448078799222359913555816198953107452981176499390628784670099470970180256993540034089589985919418743191465731328236754415905386813534247919644066457977516697773259667952779601692062408771205418531533298894708070295038090256555278648098371031814092350355155734866374088730646871212301401601453255359583243680505854811522646775363916502958367832181221288792763757278089635643942888913990659826934354588878983034668335345447008903441152678718972309684271555124882874829220)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51226667791301818895165054955844578657374067400679706960770141,3119749143249679667988829713502,169492229374514297495761654409570432100,3774812182263734004481471109811599037145735203411710827635067379430528,30506893262560675186564740404753538,464029343233155,464016995136644,3801475731665138821,36011575443127452578952,295006827147071980487455882,3909313615108519053,3909335605877945488,3909313611885720723,295010368921859365391840406,3909388382436471961,3909388382434505884,3909388385120892063,481642735678624,3909335605878338723,4017487970317317285,4017421996933461160,2720464469087761579,543190959207597,3909313615106946223,3909335605876372658,3549128999011890356,3693384937729832117,3549129003306857655,30108635455094245340345,3549129003307250875,3693384928871462077,327677014586559,88402749229652932729642625826260858050,538792912630980,538787543921862,464029343167687,538793987552456,4197618765568029899,4197618765567112398,3332927621004276943,3333035391398327505,3909388381899207890,3909388382436078804,3909388378676409558,32469800785501563270359,295010370038993982719669464,295010370147111172987040985,261158675986180504375538906,309521317409705596817257691,538793986897117,3549056431244457184,4269685152475919587,538792913155301,4269929250501571815,4269685155698980074,4197601170159842541,4197618762345886960,253900693057180352771142897,3404994012745970932,3404994012746495223,551988125054201,309521021829217316309447932,309521021829358071515526397,20284846005062992234076530401064192,393660598138113,2792522055609627907,2792522055609693446,3404848873453008136,3404862071351162123,3404848875600491790,3404994012746757392,26861179837974454252819,26861179837989486638359,26861179837989486834970,340889142703387,393665700836636,3296967015183103262,2720464469087958304,2720363298985620771,280499716879306876570187047,297428516934245598341313832,3188794843964257578,3404994014356583725,4629973125887440176,3404994014357370163,4629964329794417974,4629973128034923832,227298716170479831587108156,2900529283439932735,2900529283439539522,2900529283439998277,4630107279459366214,2900458905568949577,2900458905568556363,1584749446703605406305039693135,2900458905031947602,3332927624225502548,3332804475701966165,3404862067592541527,3188689285478364505,2436561009454662877050690352475,3333066162691519837,2416674169685748197033971168608,3333066177724298594,3333066162690602340,3332927624226420071,3441027209422124392,4629977526081434987,20284846014734398791044142944171374,3404862071350637937,3404994014357566836,2900529274313127287,2900384138241258874,2900458905568818556,2900529274312996223,4017487970315482498,2792522048093435269,3441091004450420102,2720464454055376265,3296967015181268363,2792359320372524430,1862040760768021310176846820754,3441027207811511699,3440890868369667478,4629977527156749721,4629977527157011867,4629977526083007902,4629977526082483617,4629977527155176868,4629977527156225447,4629977523933951401,4629977523934999979,4017487967631127981,543192569820590,543192570934703,551988661925297,543220756854194,3441027209423041973,222465965343991384744146358,261155133346521670568654263,261155133526670053709985208,295005647204031185825707449,295005647204097173703243194,27747218096864454391227,295005056800169633320154556,37783111678449780798909,309521317409705588227323326,229723652944902799149249983,20771604159083880686265386021041602,309517479982482315373721027,309521907705524752689804740,309521907705524744099870149,309517775202462693835421126,309517775202445088764474823,309517775130387494726546888,37783219778036588033481,309521317301597208548685258,309521907741557939702281675,20771663611648759644268030440977869,309521907741557948292216270,309513052187373504032683471,309513052259448690256655824,309513052259448694551623121,309513052259431098070611410,309512757039468324679857619,3404994008987874774,4269898481625085399,3404994011135358425,3404994011135882715,4630116075552388572,3405128180814591453,3404835679313475040,3404848875601016290,265987294922175630145369571,265991427100947726281356772,212794558642941571084334565,265991427100947728428840422,251482546378114711788467687,268409573888082164520531432,262354761052225871796811245,27303343170230489757167,34831632582670418064880,19797929663126354065530604550764018,267204780931709796950390261,267204780931648221076174328,552017923552761,552013628585466,552013628651003,4630252431102326268,552017923618301,552017921390078,285334240503034159461447167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 18218857066811117276122586877193745563472373689387432691175578537697272328947517260072531447252718024095158501606078363625774036004862360775471811325208712445423279393316005635306558989369743869737374575799682509231202909798730582814628058853711497878710165635322899171976449745950704418009948755562328760943140823445788553456018647810807884786460026335267747590570843716479845842514918326045103733600165146114196077447980186113007557399200806130317384677770382345825519862216893895755260772586197484028304619516220842769131102621915768882007933528352578346022390826602653980344333540717403486643325394390978840473553503875886250151086677938339130717920726280861209391858657237919024938122891112730304373837356940069635783712755618238137525722986054320866536640885766553063672351336951413184721642230047466130445621870512136980923023896158899434411469537367262396088384832239361446209840270758389174539445996719325753312913608907828460660471003289097029712905922235213053671340880788742423290091452166543978266076424902168096306925335146451962356950331309062090954358432471889794822027453495108076166418111454764076460187049827182374793072552409598603585531458546577470266091699275419280873243680788784151971277775102429624907675606866526769935536515572080238861740077204380682352736020599501690738295753932905728485296876121584137979201704976409633234940635280805304779241031419060304581975698957168874967755282040853464168232049637676070909166817795932804690742106611665704308078386386464885470220435961343603407448608847524630096018117516909625046843662191067551100605192347834271555080336243867867871420477082058106664130163601687459166398798085760085616141685204979807400232811610548105412407711687864637552068865973344560385476395502171496038232306859807543666312564343452182085731796158065475236484250693234569544602807243996878740566117316720585315236186301408457676629750227814468873188607647967021594967780171723977977273707592010482704757944241742296449096702990873138301193311858338752060176344946746493065992021364110412342239861870237344176752436895322087527670931075932756833323026056711050582266399153886838801429597541686684195801012033519894693600266620185792319362754917077577412345879553528756740699055534786388361837179586886233786764872714190765855822680323794793272187768678853600717663770435812296594734030644368315545283787322935249934071354058313209139045466779405442983028984327203381688314162236567288344424635509130917498338110339911889830480858069605916534087192785147198055477695602831836971229102736070362884116587031455061540323064160402092923392882896789588027884579572030208069420492493778047712225922644339540773945950026762586368347990474668476740394256180961556080754855771255048126335193479336057042114547936883656768129838189407278258918296828337944638584410501169394274873425325762521932935411133158040967246881679540650753134982301682328382734900380225807984059280818484139088985031366832345394490214376493898372816638926899614388980770989850100712199727160993460224440961700465830195138132912460740597390661529596755584996429206036253679189471411507444527750650712644720303236319916749463442858409464637501785050749857567294191529020895769282725999824338863117805503351092987516914548240126577202705361156018106160499053340873161368329535407142432739786520984143035217387605263927668238315380919530194942147181694367404879462630726776875083992029879343465796170435251345513048298340555680904340691156540673385486086801414703957027757811768118398860)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4269929250501965312,4269929247278511618,4269929250499737092,516831403193861,4305958048057800199,4233759698275677704,4269658764196853259,4630221644776748556,4269863279804298766,4269685155697145360,4269924872050849297,4269863276582680083,4269863279802070549,4269863276580845079,4269788524017235480,4269924866682533401,4269788517574784538,4269775323435251227,4269828108046448156,3188794838594631199,3693261792425293344,3188794843963340322,3765255598414247461,3765220414042158631,1584734938414475596268090963498,2900529273775863340,2900529274312734255,3765255604856698418,2139341748600321390945778546230,2900384138240996921,2900458905031685692,24794892297952102757950,24794892297939217593920,223678138114639618760291907,223678138114762767283828294,223678138114762767284745801,280502669871779273676961354,309520136601859309996357195,251482546053851139497539148,251482546378114710714725965,20284846138062690803795623184709198,280502669871783671723472463,2540322671742039632,3693261768534931026,30107626648762680129108,3981522957050459733,3981509762910926422,2540126954376935001,223678138114762764062602844,26861179736819384497759,27303361114260523234915,280502669871783687829599844,268413411711666180753929829,297427631382417280946878054,297428516934219210062247527,297428516826132819005355624,481642737186409,3981663682461054571,3981663689977640557,3981663682459219567,3981663689977247345,3981663679237994099,3981663689975412341,3945494130235160183,3945494157615642233,3945494157615576699,481642735613564,3945494137751352958,3945494157616559744,4017692487531312770,4017692479480084100,4017692487533475462,4017692479478249096,4017692487533147786,268409573888082166668015243,302259497161586142177212044,285334240503047360043431565,285332469507516692287600270,227304030166014491901703823,4143764709392561808,4143764709393020561,33945342142012089972371,230931693140413786476230294,3711348761387054743,4215751927169660568,3711403721937434266,269622632606972250363508381,269622632606972247679153824,309520136673969689182353057,309520136673916904034285218,302267762383909433500448419,3134819809297479333,3711348761386596006,3152834207538493096,3729294959841916585,4017542958513338026,3693261768534537900,25476885430105614927380589228996270,2416686261009979831313793169072,3188924607005865649,2416695927988831702742238639794,32173914026069122266805,267204780931709796948555448,262351219097215336421570237,538793986373310,3981454772028716736,3981632903649834690,4629973128036497093,3981454775249942214,3981454775251777225,538793985324746,262354761052225875019609807,262354760872077488655480532,538792911582934,538783247906519,4630239227298985688,327677015373530,327677014456028,327661982070494,30830738376838321070445464707151583,393665163966176,340888605832929,464033908143842,3981632903651669732,3981393199377561318,267204779508510738827097834,3981632892912416492,3981659301863241453,4630186457182516974,4630186459330000623,3981632903652062961,3981632896133641971,4017696910007613172,4017696907860129525,4630190858450253558,3981632896135476984,4630186444297615097,3981659315284621050,3909309213839210237,32025871844267962447614,3909584115639269119,3909335605341075202,3909388385120827141,3909388385120433928,3909388381897635595,464035518756620,233961733657485314798940380381366466318,2139414292856811978797349844751,3981659314748143376,4629946733313406739,4629973121592473365,4629977519638984472,4629964329795467035,4629964325499451166,4629973125888489249,4629973128035972898,3909335605339502372,3909335602118276902,3909388385118861097,3765255604858533676,4017688098882205485,3765460118317053743,3765460114019465009,32173914188804359436084,4197792511221315381,4197726519855429431,4197862859297273657,4197862859296880443,4197832090420262716,4630212836872173373,4197862857148479295,4630212839019919168,4269924875272468289,4197788097068676930,4305953663701497667,4450068853925099332,543207871756101,543207871952710,543207870641991,194651372802360576362461004,194651372802360576362198865,393666774579026,3981536154948089683,310712679785004508343482200,3909531332636325721,4630177654647830362,3909531339078776667,3332995813542213468,249909873458461736281574923807824295774,3333017807532865375,3441165780369028960,3333035391397410658,3333066177723905892,3333035376365025126,3333035391398721384,3333035376365942634,3405128181887940459,4630116081994839916,3909531336394422125,4630107283754334062,4630120480041351023,265991427100934532141823856,265991426992848141084931953,285334240503047353600980850,285334240394947768404555635,2476107382894164710101504374647,3333017803774769016,2900529273776125817,2900529283439802234,3333052994590619515,2900379739120744318,2900529272702121857,2900384137167255428,2900458903957944199,194651372802360575288457100,3441156977833555853,4017564951967119246,4017564950893377423,3441104198589953936,3296967002833041298,2468265085220173715,2468130931916421014,3333066177722988440,3693384924576102298,393660597942171,402469310052252,402469307430813,309520136673969680592418718,287759176700890805498820511,309519841453954130643531680,508035310172065,302267467199971058545211298,37783183744840985622435,3188911412866332580,2972668238117615525,3080825021809440678,3044796222642993063,3044796200899721128,2972668251002779562,2972595670350182316,2337513710559445538330243381166,3333066159469377456,3333035373143799729,252695900208841591641126836,3044734633616619446,3188920201175381944,3044734620731455418,3188920201174726588,3188920182920198078,3188920188289824704,3765464516362778562,3765464516363564996,3765464512065976262,3765323785583474631,4305900887143364552,4305953672291432393,4017688111767107530,4305962468384454603,4017666091199182797,4017666091201017807,4017666099254081489,4017666099254409171,4017666099252246485,4017630919443560406,4017630924275398615,144901349133823219849134191889670354907,3441156982128523228,3188924613448316893,3188933382429358047,3441152570391607265,3441152570391803875,3441152570390689765,3441152553747691495,3441152552137078761,3729418120178448363,4161763684406015981,4161781306925725678,35274102256442300446703,3441134978205759473,3441134978204645363,3441134961561647093,3441126189897168886,3441134961562564600,3441134959951034362,4233768524702365691,4305949251964778493,4305958076243982334,4305958076243523583]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 51234121734339039308979062267195013756778360221375392392220509488958143318811729822713841044389679816683684678194978910376006220983507354831402526014633448003387727475390696256154811825635734604193669693191262935962045769543513561452969159275921981686848390462055020317018606444108557186701846589935669372800107556158431075377151737504794364946036375244282813379135819747535173790289229841141504149742443355086315867824057302300723526339474737600872258840593506324445733200444970956320580537616364657423760138315510971723447912372907539847052403184116316394704702936800238825598591046411909101955787951370431127370571966456699617845176367864951917685588784354713714666824333249533751857724896731502778111522029131428594202868378024507851246030837298601638929931898615482272146124342830424142784461460598005633075803108438669792597430911351323718107140384486331466033004969558083245840463220053642548428797820351607530565503785418001327360383928144621971133613524194636309676236022135140846549716537590139866984604933313225515378032019491099010034375512065902898105268950618477488439933299043912072558651107670083572094183076351026916849201850125459901676372174374735892077263324626970192824770711148813734500595355480057889651023844708022652246952514793437641978231792377394378710395077879207819632940622516978994023677864840315647233653425064612771070230757334350499805316067072649738264349327294206937422159628265256526447778763003120135225991522368172500976591537134784256336803728700229338039401487279435226902407227719870949870135562366547895919851387871878961091330847920803708699241386643826562695078934648764728243002014442423643863004393356303353386787384242053234600114202829572861757642135843758384214100069277666998814918477520880473502069245452649478456768477876546049614326816390804063353450876731041988483753743220825673666405857807564489857164743547586409081301900260837007004295400370511744284858643513513413438497307271323010884416529153862615307243921959386366673721054705602126129519426235180023466879338918473122664114050541470892546544182313778424981389640676081742863151750396242271468416445733996727343988280388446828390823642666859425875874939957484086417019290832130684772719455043021600565580369194865124236800380086658357102476376180779887643063586131394412828835439305642700390613958636234168601033152685545925888298086066348104890019639454815175913122300873558645486165992119520803781083710299034772434226398675568013285659310334120570008274839366343284942964125121310060539521722145629636098464304631480255077989118669730890953949225077606017667113900091033649654321198639687588226662357478474037348889272637032267732913496955660684120914662487381698770495850521022639864826906806135051641757400407377091029470391413734634227575027385170331241302923429759664637899149657454649876555084884819262182932857427967407029638173673964035004940328293934334533499173440806707865993161342003755579304637771320808443112067682483586601526191063687946380463810190115718747662658758004568985087320708608505395774744912329245020332694557704440450780936868317104345111554034718584927396931826553807772472522263364500509312338455764792373883277256444959009305462788562436580207025124633743725600139035258333225322827812665369206999532152139761279027363927178949179477335575044535191822471872161357140794797375205835253812925279793816305159040818808389063349931273883308966630183019693485582194018555427329132726529208642959275569594398798633673303124660381528008157686436200193195678284587975043807745254032940853998147930358632520219576539535434652709367518431118053699595894679198449721737311863179421092429776655889751937264197695081627624119524160467215879563555188989406518227114414583985227731773890755832102611835826486497628809483083850212567477216966980200755534506903470073000090357176420244701352592546295801509925578493679319520502409904301657243977944273676223099105093657238438050710754303998)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4305958061211138048,4305826106662467585,3729365358919301122,4305896488559982595,4305896475406645253,4305949273708050438,2139414284150363155545570818056,2079920626715704056644019042314,2079920626715704008259601807371,2436561007091750084027724609551,278081128469113808173676562,297427630913880183925651476,288960574339203587943446552,309521021829217316309973019,2139411874859382312565744089117,2535586537648440792181857597472,2188929472002606168336065116194,227302258882196275537262629,279293744088092273029691431,34388009956585591945257,162177823979665749057713384890320959531,2476175084216973736292715477037,222468621639056402794035248,1881862307326966142293371598905,628617437096413976125208966921281306320816194844506171,253896560878381844193491006,253896560878381844193556545,295012731402221048802195524,261153657138559822728280136,309521022027578026697701450,297429992673582371053254733,19960169120815644304629995424495697,20770930606057578788956996522096725,261155132806010540784629849,27303343091059478247515,143569605772624238988365413941470869599,280502668286327467560155235,89161457982718273548535276255307956977545301997670,166828499292906827820227497280958904423,24352170440183073257577,212689055726960237283932125160844867691,170160981231656687144048347234068346990,2060181287704068120257170520176,261158970233207414619781235,252571250087309975635224767052653672565,2139414284445511014554293713017,2139414284445529079530338072698,19797810703602904683453160223717500,227305210361248067991779455,261149820359863701973776515,122301957632066269356291094123054119046,1203318877138182205433531314993798633633928,1393962747637560196879402538445858148464779,538787543922828,538787543922829,295009779653006064391698575,17525249891037974626162557064722578,4269685155698981011,267204928253599367701543062,11017771450274985278399935019940020696666257561,6277724370165843471061116714369663352196805929928472803493,2139310312545325496947902658728,1214212565989171554516800363926843030124714,571738715348881167390089037662226475724429810276415659,32470161141624292915373,295010370038774063212279984,261158969818808070590871729,1393942805972002060325963785051956774320313,28041321078955369511101,287757109908769475543447744,20771623968550035493797628031809730,2535603468218824695829374122179,295010368723722972020095174,32468071220708540954826,170161468177813165923924059079623653582,1393954106114065040293544507804626042173650,15165900695090572202071140444275536405828614357,35273904049691459270870,25476598186909184560250470242629848,295010370146974803480033498,2535588950776776772254004558047,3723985993964836054261940631777,9220546866848326504032018803593122535940049342799601613046,32910720952708175345911,4269685155697146105,2139382852079269301783479728381,15497038643651601819860536080152833,309517774391616823043766532,2079954477524385385892320917767,2535603467922793871796862073096,20771663609228546569633141534505226,2535603468218752640433017272587,34536322565486465267981,34536232504485276039439,297429992673586770173770002,286536229554155570980239638,4269685155698981144,2178967919116730649118830901532,261147459050506075830663454,1524572014448781902403053922931165847304479,4522067079435598112,34684058707055683254564,126955472542069346786373882226288507173,2179035627816958242905461045545,309520136169463166354864426,227316080436573298571631918611824425260,265991427100947724402309421,19960030464274294592935722260117811,186104982232517322365671068917446621493,208701371739604289151116393565360372023,23761694406671751461177,1465838286044301806773513763140,2535567196014765604528758208840,2178953410826303723212551108940,478950533442668299686213921838775737403053925735151952,4449939106989619537,265990098719082874792458582,16771358268306999891059846030299222730137811288,20771623995146403237001125813041499,12489457272583550074175723276909843560140519772,309521021757291681923479901,2535603467923100116571523135840,35124870803259837331812,2198842661361722366229431204200,163513948826649093879038051512514001259,152007588950047889452217253181082104753582970288493,9946829340583293572720397065254828850918603119,3451187500122290870337127442415467478928793120862067831267242826873230,2535523666421370264075031689618,295012729672812405223930265,284125609867331494414268828,309517479982480116350466461,35273453658931121895839,3765255604858534305,309516888839801699788667300,6277748302985281048061417668617947908304559508118544398759,1176090304960441965988949483417619422329258,2416657242362676021826424551851,14273816436651943170311017570728058301887461804,20365975776477002337445484609943983,281707020430324315832629682,646567598600284225628245410281492202204063654509885877,25476598186909184560250469437323703,32322586938345965369786,33945288105411483810236,126951497169917125697488933090860087742,2582563900705595026017242090998345234164294037998618631878881127553226157534640545410747167471770922127311592053759457791]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 12734588622977283560885059067801481216010214760241884804809924433286259125138560835472933492631329858652625123496062618463667910424371458100117761004532010630184113543745062252883390758952834377941070356884003786249599684139539277517398159373227241284202110036924890021395987368327131395866052253304173419641673261111206065465624405354813365069715829228223534601695484665514904210397248037721626449512425891977612777607331469509692085627341608064864103355824326266422913334749391516315034636911235168729579717861458346989402858975299464347869515998779347990763601604366472723518861393674426086173909035124273366718442140855247913194728819539868193147643053853977935921110544040609176618569877142734937401759745030301174773388749218626604559454637957057976759293795819351077448450360118301208614815841549552116721878876933712377835729067932238797044145628285709401475579482006491403604305240313079789644223459180566042898733983376324579348234843070638409142793626636498470969733086064763308719314939509376566597095932690552118292035582613205436039159873611228158429677002705908583716053449652879132994454444932695995855047497800024018097229211359468285859406388472841091038968873893089871625244696261294995384583973342235741737757180175423619724502289733527239698183989095370981899361735701765041276064811923340741528260551466163749772839528913403074402040525000902788235261685657958762269743982674491283771788534742314937835012128078175696572198965744055662450912553307866523217580365934899496912960924429936717791012316976932512530427306594673641671860999189114651494619024395872386324626314014462235136611414197434666179761623397719852127693989432995621248571968237171325618848139210239283652548902799812662890151586447048171525885213637165948132215607118601572044066729901763445138162004271395567206692926145652780718298527793936837214120902861856699774477813276225511284429495362091484573084135009451389089759939766610697065974306643270948576192667256574339441645815282757251584778159049179873688366081311911803827179268600434146320779925220635169478061820835536128142170468493069605476716888869716485565169353431818314490805826586757137417788975237692489535017443477585554703635419000035284439272837625155207721988673086984436914505495070251688764929520530042404985260306130961932342204350045737639739791358454126957053633398777001427119091312072012009325103229730901802319867198315371823353164591888231390452751413685221089087689262102621286319790933275003889036021375847821023242249551924163874076771303271629237215646110850514434448832103486117861786093491461359514762441943477228813776957500704327846188010671000679842836130113465953951018006345801193881765421191228082727896842878148188566686895764740131241554140733072947242288320361974156271393590535984696486749896663132079872919365079603391644853367827392412164229921779518250498426019621058190139247354029203881544457258422367442063823138774965040551464878880079929739595907403006127499480280663427303281057322976195551559139879858598290617025884922279009716698096450827400364223840861770017716750002728446254204801430859021717754224300811950108499748461585605869517513002460359922798685080196310310952684769330646804284332017497669561974936605015882425236137016176754871290247498452478700735068262753113081448430877293948835838)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [5296681767733528376357220468381178691258965001594122713724,140242641065264651772891101177194297981,332092513106558,340888605997695,2337443590205144230533671565952,287123064924724094276169424281807764099,2060145016977928338897092754057,13738544073474069125600190647202798552849463953,26064135381574223024946131000453096648099266574391943125176091345723112140,10385831768338971542009828029905623,2535598631332954807236491754288,28558890615315806407566541313325873,3723878399419406515654096599943,46807490056940041001691788594221591312510564382129352683895700,7847113564378030807636852212948810162004630075193984695193,18466302084807199612810847313458456046847310759,13418076344950629332318968653741643403454263713826932207887861878470470175750267419572,1143471583888190150798023434295987755960530735851125697,14328821028943623312267120726832420232610168757096393554640871327622909917572801051647]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 292041082469973564076864864422071259512013106523673215096819415899374223135583160859446147356144387834730837889065696787043297092381109053441121508734751271658966189236826160118244108071713592045206388930012423745542868794863650031335080736592974326586210087635358400079614337653345790319628224086848115491348289322231374736144448949735018411192665757032713463100562229008093559616140872528185001475527321293500030613588611587007514640557138744121611381109751439638980478235530132779186812059993628343388697589023030687449819234796199332486001228265024645101133137462913155494931544448846029138169295976189749052464903987614630830799232020647972192665485136016959934135304006417559061063287422989558075925392166614582031098934233932757680250049722592099552756401867842929516881071543121908655431145673178009570025614413895985585434837035773198466379361510635462578402521009556847308182604749696401565545386692074545071701088437827453563626849383055748497052765788766202743031678532886378398571207062546850645584981832244908146915123745914927203664622697914755542738395748372591578088370460891245474004923395635898612183487122468258531576986783600727007394731330293646999740152954219030452637969423935271908253478172067541997589442399839869258078028752680241936379668584742275956528367260167606211329172361697618101989127922680832459490788141571766922990860273685241167291627304209449509714141269672663245001835673675454058140942162469096308989082090898092602095969857302956289211954930386468980562467679484477728391966078959241134148446563986131062321109516595196262274914450726025044849325163082836229880840076328422966958625257174544772807627382686074292406483049224890798952458392222570434222929555892896973750110566389562677984454180389992566161601781810196003154200285950326940559583502426732379548922910320880289016706702258391680462856447527173529095333908153521295547407711232667529354113251084462274273117799987217019285172264103965912677681034950284700021253267490426355703825521735326479147600459579468739201890709035742279402730089749609228604219182415020664151078311237118347899385498705384225911548273205681654906534878413614424095482953187135109057002847182350436786480092641590474890721999990803422635847372487033138768282104236193678509548031719663731724012184695746916781365170841957149534166673258899533596447575313286539121631748391390422426719524651781900497136155327543948173295983673983183444987950698918071009558200484507121267315654895282098824402120657621742004667030620104999334392368464776411319974573055992738566202169109301397150744243765992716228246790216757738692652683849714877651651922362082574712140452016985430761929478854649680155090116120930391142296874263061076180538514620647495812673326582276936964841735178230513249448343904680577375662187772475603384047234667506206916869816848261)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [24407338781228873671429813041810475671877761001688521274742333207120264205,3367337155829680722555200912399,2535530923371389792445954538512,2060145021258005555851467176977,36454964027177931062291,261158232363391692902644756,30254461931863394761750,27747831922914379166236754385320985,28558900489821163078004112544545819,4090301387899555467252321827869,28558900489821163078004110933933087,1203363411144443282389293368076417704148005,227302996751809671010335783,309517479045548845933935675,3723878398829110705291095981116,2535530924107241687664913038444,1257898213499792208667982183623,74444881401313510439563170597430705352,1862040760769246302469631130826,3783299521305050677263134080203,137750454706969265175051622372359639618893795212495,19148912316904749350100104012774608,309521022117588448206273745,295012730825764712262679762,12488896484581893238355989401732150437700091093,20771663611646397596335467165924566,229723652836768020453735639,227304325025605711818472664,139582773647307166123072249124260756808947792231645,215211524946524076824804574,4364990335613596728830167833987964686400248217827969645799,2535528504486444589916928031976,2535528504485831964019036929257,12008493906012563448923536118922475,2179001769039679858728206482669,267203747914057069894876399,140244263905665686298733594293140700459,85080734083956028926662957468696231229,3237013751871297297848649905123048865056901859394785426822,3800984084627662095449629417604388241300383289355591564693,2265004514635143648297930482963120938237338,272148366224492292775266747691169562895109066591116991068836835683528134866886610844453599547027338830097273166675455]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 55676797038566763963428738828788723484472001402654103831366344045052541941285612296838982078846557681996794552022808538241141505544436637105007503773227899242527934727415541900076284145721974778725605416272049650580802262935391117161489450194715451775118330234640006377821356035600400066365563485475269985892612693925292539982806986216301128419883389678874245520973496679617044749411842095450918721582877604125878227129731697792762576868697698429811138750666345459759876876021308881321076100638625442117731837560379352544029223305789814930862231666810501971806522268896109364506864149611783870130444414379762795171846274725480783952093030145138770670724698320361112427748118046875855541622655998474863771715623755799112593835435753585377954806019648074813724116836018135807457575101791473079142013860990811019088445962677077082918620282820788411069142758301042744712606119093757459429114985849420141825018618212516165424180992027920234407816283886253492164524308455431977661814813498427794375140000467674276185305548652297374272018065426767116590901405739767073387622475328242046668414053889990739735972028024175170859157390933859948131861519389711115811179063350640696257128847231522109067719365445649153905269932690078144756270254336604113187139339177959574144220420090596172348227393359360775653688262843183298694014800884334633697530736653193579373774747777924180674079558413724939076247510567151760386225925285328211939637573603029308471667681860075170833232716497473685611506621050181522644391650235186828248658220126319756227613071504777460372911784064765404750425986863819577719760173509449324539503868457155569145014179563563477263225308358551583675962915177552758082403549576965272356484824903094593658651776652842164610617178503773321572178285369469595251995794944060776374875993665931884335856395220178519610019314127196757939604602179830312122056751801549490889313731984957400086820735842431689365977883583184937209351266942534754259319197408185599590310762145726435472809231459000126854643343705657375971745964597468526895018811497776294949032347848610207919868358550652713276168688854048713994935228759403382650895674673278153621811872892375738823340632375806665485052209188829153515073449708135458614108791558569308333268945165840876199076459315055519818621115426033345860525937141262141629158472150026554119561338946432758267867863201538112610073443921657616379175134015034088909045832821943711932900951290210739069036250910691522550872175555676960987885700200068512305569331791788402320821575348866518791538065707973103959859031176677827944657168156883497803744875455856598479106036923403569880271062850977078654715146648993818858810758178087596015590896499995857364197142900991045285595635834099394596460051705359021107619029794559194861476367618243210392779698112001727140586351581686657620535551531788179511013490721835607045564430339058469853782667504972900789641138164455850308)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [178940502614072778361290413,11419184925000570179506708031067646754269445937,285334240286808576361905970,18743006656268116523824427928141621,215211524946524076824608572,3763492480381300654491941322558,227304324917462142935252800,4305947072536493889,309521022045592425207643970,4169488446050004713983294324548,20771663611646398244932978344476523,2149291208982562845188321853293,223676071773181737152856026,1053684230976997821840160498669026543675163188931379165,2535586537500866839592181186526,19797493790952847463940204717817824,85080896402660028639841881043818790884,1366659066207492733503746379583384257019881,297427631382437072156180459,40926506364569425647421035233258147393942531260401,2079918205322091903617055211507,30505962323187913631267886192148468,1214212565989171578701367990889923564486646,1268693636611102872461199851006721411268599,166168753231790079603957298106367098879]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 47568389959701624021358973280275511518175854840104419701442469380438374492133981727208725818407503407270372331967113268895059262265987163514296285048159081085940480048899181542610659707663831857030961646559820887502526090826510405610240739663053503531084463719283305402517081817667589422236297193748120860975819879364827953229418444613123483738995853379378405058978408760084861664496168197368256176433451653975430696552656550156573436637429920623397855303249561916748721553290629380230700663473406011349468402669573032398218006007334780412134914181258787273396014778263140037563707019708046155252335651761245465210881485859978064742912176179375782726950657581431091838030372193751259713395407223564337730368272836319085518580618622600443244423519519497887517064108491643481817271029047645994567135388147885867410334969907294062637088493040893505157865379556285912964933651384343385000712006181249643729437755598559800575040213580834143622849587887625841004720877655707927144819595920040002099957781300635280667652747033145518044018826442632138012398681724567063769926047618369402330770336044061958433300394299447926175931183074597548833370187848604502571178810856050247333597394403825377082004458882542814420066843838460199016252888120718698924579908765191589327883245153246965484282864754326675328885689609019016251139642892184384545511163878930375521296880648875564385930479958257705676538723100961189138179059311543505684464463568325428602658531106645909412753932901778958492623228937482141540011728861301991357456330000460360344717769934035586787875065382505635146896822641961172705362270211033368606937466202098698801617080393861890749063721730876558962527216713343513606750230183320533522827809540560864259997096855557181628332133159342013657411755515051309374401277525907827275198394380160114029689349481206156890801992886640463237776692152604590112528833458116647741947371608036966695841897069784722360868442525420768110037809656364200270525431837831803273655586472253270847840862149008644223116926721062294495172646592866550588420526969107228594975453783326712565698731436802456848533980129914317838800811292406039225017934627679372037334278928342542346720557966836580818108182094068628803322196519438504562739483981772124522100263133162142601021282596515640671686575309510594033246634117697111563895362630033341609966447716223784951371864925710647447072013625046647137723704595884232448631557970449348410377449591490239458666682094928615311374978618061011806974063532708961258780013111960415112568149839638415832258759910654228626284015247510330526548875645247914072753426163304619562316174234510900558199764483016456609933943854590587811056157129032038111802963616979517057972989939328591620438716241814328588296434904944413763745078053713005446430387214395286832706356165990379550896163869993780641441359444048962748681256246647473132841758141773277792137719216626267380)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [143571390723706983691033610798794293252,2476107376105762890976389382231,2476175091301586310109243392088,3585247971820224602,303463109778391991545774181,278081128271184132114956401,2535598632218290407782499500250,3496253383621626832231899873621,696982703249649489134168797501668012835159,696982703249649489134168797521465664586072,250273620558495683493511516,309521906696472113339318641,213998909291661968471900530,302263924560206647998693748,2416724941175538743136236749226,371192190309822027309066182947286946973049733847105967,19482031767178800021941,227297536119247087384543671,12576401373706770079071150592115133,5709682305686148469074583464610962567828619713,297431911243254758980141508,1465890275757773586184419426757,2535530924109241540995827777990,15416493375809273989673173392966087,1862006906713001397262152909256,1897334819228996599729710191054682845206474550114853265404226990898284680192999898,3464616457591378422218426650249901216608737275274812955435120386818559]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 56896319940844550628814118870474678838566578377961923177452220993391807798700649822966465752337131805789846836839431788731863694286622358764850442292973067685434251225605832227585900578667648036311276700473506314682818008131028336421117997929162768010227933717836320547856120212781406922030682442921875887247932715322484764652106930835201785835277351953147614301930056405528184681825215425188961696695935117397504416413856829386128384596314410406851536361207452429798976824864075311063385427347788642498794191096991179474520412475192619921197992353749721601933041070342728317021588540842950633034494583413165825774542281852832220806299525057673577873581935004622857178324110107615841574775234783747562051744929543334984543741476351744033933502082374049645585513257813408862322446240034637474563884422466681711089318385983196533185414019647539508049544128097263228537022294326546836006981736687179533430056434112909809633077700868175888409689044114552159478492904844697247951005101251336176199109676070470951485054618953250405232717590544259966942144086877143851994632246790324475185132353632409646204891571860522216237820153501051741541040018868221887708984925446621570804575758095859116521316026284227400153246245060771596117245407823336478778070345098184506632307137867962022728383805697494019093790777370373533821456139947737886105506844676790464672066913896688402791650125380611107836959317306146108242157559659540132995473885396588059454847161874593406023183877528465932472047671849547318114788992230518365716869181982556975209026592262307627538323982686594168962663264519488749759434630182423456786493835351374618101686909082792414425078052031541041967510223634461400937315452525181808519573598104285323026548320852919763160286904958309753318913121849610989197883515308284164929214811124718786985402276231293942129116139244552649121867122616406762335809643034962626983398322328960448219574595127471341952020161953098091047511666749940180179958484952853705315395057437103891143198709973134371327591553830204564212382457434114133279150937152961136396156306020679015099517662375177541158362515209625731777626628428058468386034702535216006069300618104817172898796992130893858565085966399696779095835603702945167049609349082703902185745844738473507989458105437584025440395330072608528950743127443212696912509707329732641687496662268667458048292897923675935186897766163694232976669375838600685722520417286710868589047705476361256945150533949756889446105327968260110935911815154909738980423612275798498883821919955807472018130501141174286114686854997336651243746761030780693592195107848550732470404474661208504321950150491223642287680543974864235467370458762102178644964191147269543869489518998726254945173080762976334026259290306896316186860357468791180038591111404685270825973910514129193836489255787283489200677731059443369585347916240738135751535642259596588957290253643366363441774318073805854552)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [101555229588330609163977285,85080734133473633745173506402570388221,335269940138596293705094992324005801208555798325019506,2139414284444898456829077341057,7552587041078631741394681976002097376522845734162364187553,2967246637057792891075051198637593318602875976946291229657,609852470711388238043874373046138628031450,6735543811396081613467667966744103789863388127,681267011261146985545715447059299861321160126142071442262324593645,880103989370600243547326152315201530566822083112254982714350372885042018693453111527178257407]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 18682861081339250386002615792645003173769418629114739082220798585474240872695290780264861923371606017229249132296514318890707549825153132100367146698714578984820343749603661638537521377369867582152377368232189929317727620610878184591990431317295160122568778590223402789861715695971964663181445159647350567003918069093048600442551421329436173815487434448977518513979890035036469642915212465868393287423544416361755784758173767189157681318558133814051101860082535142173923977972265364067221191550969450145592186818310260490114573932651755542657052366081151827379128861335762064960761765406046344815924777245838325515564669667052477203720986481127346869730749145835566524415671622225239111052562408897811825704822930335949849691869617417721811924741135240300321668279497706307754295318778718498162237758701764950295280052385150292505677439962263919194211274217527651598010941613354026257515356187024043372897091108581480241277869823591661228040951997175265120927048627870964271565175429101786879850277359078445582078028734030547238092395450152770413792717729845777621624278532158798305810418589749015620579886623455571928277879547019184264693330502943942359181138205915137134298341634241850941973292145514220997622860964242661109327103891706726298376259818780811643757708484332150123485645016231670282050886632516759938713021491139559512657476863418432947268584896555440571886189658826107221610941865715884311743401496353191423269245018763298311971912428559508176998870558964707815062908408965888218341402117875440185812042293698508019114322993123954703342156350577544288158416898207632365212614950970086875331559969656028718436315174250738700238700772036476801828814344088263032331434551421018574042247476618353650015983786974099076240709009522361052500675105249018144882710708333813880892980476119378767537562227079484504762389467517040682401037033277818321103839517813681862558758865338855258769403935045527704837084394927833368044808577630457405254913103933273213147207903996290012836885476477669962785218084296788828190947715237097320770627978822331569358181622745360784982420137593720825372943891242985241893864964742748245446726075759536117962941179687655474134718534377585825710266903831145730269779447602026153933339436451557014138622951093593197177632048543364375317709324546170527729930178520637154954954045040101020049698831710191446841028163930603227436178232813710190901707777458642902000701660129162611495903283379493173634418221662355676369594313559209681703441559649793162105491180447169848345208176799485670659702374407749774460946763288406044711636660376769116323522681024173603192605203896834445308351494044098494539954137520876607485111020480693178893723902783544355773454896406496034447669728285752047985755357918401940985773910513603912)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [362212724250060959779622743335078104100283684303062224,3089870229954528898175507795050314478358959589703000081617,1862077030608663110708699841786,295009779274655323624326395,309516889110017677432472840,261155132914114527249057033,222460947289092198444582154,696982703574168036743981425088598362342827,1862074615857860480610784921004,3138886137633478945544492582186064721368423964580593976788,3163444984616396346147232912389044518237864819938227209688,170158709047117440191325819968521389531,85080896432364540968573722247206258149,3783299521305122719465619834342,51424763947647534888048097001766732462348756452473733529388528,12689242047242264506860736462870082531965795278288053890428162761461604802459895121407]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 370136078743510995301582934435877893090972557268283504687108726608236100040013969059795438132268112011519150746328380312514138328417291861451631644822722066995818351878332847100595192316228518030836177706835680695596857674720213464828900671072649947676591296868054286195856000542933125831721910154972713393913837583081846512010945736170907848364081031576161827799848253572100124121698324279463368947509802214824323476652745499517613043029770367417262164387579924423298232905668212483046455080492383737108852239887736298503324521451671619901559121464562646438346107964378811516145112103812878007117715690662442130818717232824732356314348579824574905261286214146246121742660425961034182512426850767752584443194608906999934673418615964964819716312284173274855451411284130424115933340054615508827051129753317728741172511279696883872442479829357040947186531764320562915579408574954724303906633043115397297221115140451051067946527372936527852707498133305898113999003888289109377653529601371423503834649650513798677131346734842468655250365182028369029377823995575171121974489965868247563423633653696657779754146087179884022987529305524001712240592322935894067501374687397186061815072439142362300392733134884746279898289294214766686582951819264190090842804104260631998296527411079946619728787191752318344626830378074102666407020489888644076336040557823980139267892544907833189970098950822444445898237276986744858336882834576857561423355519178014586196371488653459394661494626760976508891549444801134795357225239827928137432979776459802118120286755288118172141316820188289177687819255975626063678528910386525673296410373415680524147784144508795336946820613127625385009281520119147275722585400879738363385033864843832058984643789054057050672546296091331996276455537855848524225238562979356468051536418679993766241678232714163046914098973495767295938683607662622897900543499163421958565152948123873867956142987070799971020433465736807742996564193098900199460309903644663340256055744807888821664564429094632819352029355920971948082030401667627780567772741641171333380864456450978653046337634772637544940895778103408974185473261987412737120599362257451584391184457857286091766572291489404650072186412118144398932901774563097137312103392992998935372592851097194606843975710728505464939617981483415799881514876648115293707915325250534960379809348882487277070750762733487862908035430004595601519271657326644365199247801357463552205053395541199554134316644205468053445856685003668596757047086355402241210261114537192996210249732838354355056468960220705565532814905599248793958533549538510108200613064356551185043285268859154130714500224864840666227561169897842976286764687803033468727350990324841577644405277435112535467858770737505800180809920196913678516188369845901592878043373580057053160918597941816946904306292765036412)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28558900489821163060016111441397302,28558900489821163078034907997390393,27155877354625513440829,696981373615817339210677008224256149931617,40926506364569425404012309321441565386352693266140,1725642297266891000474895211241333735605039093894335631356823318480627,85080733846266708632088552369308714750,1862084287411306759111644628736,1725642297266891000474895211241330412535049631604653371839172617619204,28558900526089675608296515554821893,1862084287410189730055487112967,1109311555025278220383695128336,1833487023060734093317688434024175868199111847439570777379037331769185,14136461699212178954764887231264112991641184276539305129647772222190176213,6275020129540152686777761269547821132590549207852171554591855740166908533930441004497201980164074,115805894239946169997433956198514944583390554191775679888870431768492022089727]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1182014692039274903399160159273664833955814305541637165584403195199688649609606257559077728286701197610720958275421138497096286192475118120469436866619420235713532186322906111027456476015179495431755291304894848719915391609212747440565157382452804714347259527306903095698834472505258840711471390551027479183986428362704219117199425366262132081144687755228760388182792428590385722586505386492670163018847048197867269522288048594489893712884037625650527492741906939351279432918153282294995951231484462329302636016009577810817293127619819843141134484406892490964524204501841907785355796365544260136571899177805766484384640120793694458308491144941720772610798573858072574357498148490512234037873164278748593983223890605044798363560406754108742262486665272072207458143550380897669128984623905320347263546918944785578365944547496232234924807941571927691700072112901650074948041544768788447913248402630952533180730769033795843109625769531650171239754626583931361089801679413488921202296471079846614379410866145654578893461068243949273404439623833505541928900626380812858065325592279694599921419107373536056873532414348553609564023763110134386441508797903935195467822865898567366530258343678495971735841654332971873012965596415400806491467915027830458589100413665154057223751109046313427589101519519459828474137981832615840481011766092349398619554169560675060063337290794989825351382445920046836135550396507177631879530682573915069052634213906484783300112389830837251695729083058852697324928870597439868675144014359577658463125173770514946874075171219021756826374181945502923673882788433554430049932059205098349678327014156887803531542699209845491585369647604133725806380840711146628519443373799355096685935028542004889754551811561728532192363484071501985777164816777278465474577439933003217399826660444980280262608876116262664903005009139932612782939548858626453826791152710933614380472254511946437786344467008267675740157831037527571636058868482566537822880095219231590474518759091543719026703477576262430371751126636137776679145706430339308651446537196134417525574115581153312891270735584943782305284520363486458938119195810260567258312469147359659700853162072732792166807749924213775880856085334981200342338419085096089053141875852076804496476981003179509279027236445042568743412924195267415102981068902357766234988289383453325862257313816703708978387616798581586329110063435849845287743474805922311644893353454035628929264086905307609898761992204690598607097066264347740363488233626844245242896634468533524201760221605923309078421028756114493364398978208491941713549948228795453082929709097562613971204528646459538836413750561247950899079791643332466017319817809749395213562282242397063338257756708759620502869883050521641478457539479259019049219021321008622382831437217423844335690741274007591468145068733736869238624)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [210649694490587280331408106840982391786026706811848663991834822683,1881862310573683169057360005149,81488440516912331826547758967668107009205654571042,309521907597407550073161764,3387273556539072474077889087527,27747218061667197405224,20771505126306263556753721259870251,309521317247553995839916077,1393963412008169172878099115097922611333169,658863765047480833564429114803056401860659,2436547709794907636436384303156,27586226269962689858565979925825592,309521317193286483294439482,2535596206102581891103826200635,2535603468218554270910697523260,2198774960039219646396269217854,20771663597138697861373962836723781,34536322565486463109191,309521907597427358463641672,170159196122080137613480484889288034379,74901997646,103975590020780489202354256,20771663611641675229852597520713811,2535598632220308038011507198036,3387157494051966757516339890261,144231542195280534395630971005241444447,17606389428134830858890051387443297,36454765969963087644771,2476148492572930182280358283364,2179035620733156281831045220454,866419994675304,309521317301526822622414953,9679155044045136116434819746128889754409289843,20771544757308350255089959535921270,10142403245063541571758180453599353,2535598628086219735279078099069,28558900518836120690575755157489790,20771544740387521481586836091717760,3486193907448872413047189719169,2139382849275256179978232547460,261155132914114519732603013,19482031696802539784326,17525824290380499710075414828861576,17526081796417994928203347501467787,128621778704027924550415979180253996353027427846288,2925359925763194019254080942364497675037730988590322752706905654216862,1366659066207492733503746379576787187255455,80390975743246777753177999137328467432368438331553,696981373615817339214071695524770775615650,253901430926938898808391844,9367750238351931961673881515684724932446988650798666107049,1257898213499503969488221259947,2535569614457565370476894111916,5149659200424448403741230920019065435413631034468834390040587161651379,114737691882038942499511123993601401563862595946679,653416589369880486109206086402423449536696,17039163276476479889332722964336480395108305081,281710119789571284071139514,3367337155829680722554127009979,19960030355466986186761991059458240,2535528504486714880661361871041,34388009956585592342724,10660888785588778901054776067967741510870911177,170159196122078928687156436324649289934,3451230286053315031204413055474699049332314790229761836101130716203256,3451240164504418286475506887108549210007685504384418944251939338340624,37782931523471180515615,1039986664816476110624374850135957003094319,147559723748140028630487319772477278515,696981374021416008849682349984063517509941,28558900489821163078034898870520118,940938405446855746217008318775,684572081108208568359117673877405845119886013754942778170982320458,5709671416650406979207696902906889940396296529,18824235340775347997534425465768280,143565711104263889972254783546767984989,265995558306801545015478624,2416724952245134518003498764641,19797771170528532677318195191368035,19797771156016109621097509833820517,571738715348875716889069451547828700104481773216778601,17525824338735171113240961443449207,17526081856871222749514195301321080,696981374021416008845697781199944704379260,11151712112845340789462122867077162191831746943,19797771156017880778713777266510208,2139382852374705366970240092545,85080409327713050205361769213288434050,261155132445660990427253125,295005647204031174551423366,261158970233154638063094152,20771366353693719840076122569886100,309521021757291680311757205,309521021180690184077527446,20771326816993160454655685795006877,2139382853850444818098602658208,295012141034357510748785058,2139382852079053137811956058534,261145687928841642823141799,3763491271455481050865130686888,3549230175824267689,309519841453951931620280746,18596551996449538066863,2535596196657632726184479246769,34536232504480978454966,2179001765497544787788338055608,32468539656637070854587,309520136421534974927129020,19481311094466365245885,37045277922313553988030,1862084279737208899713297303999,20771534832029731627527569276619201,170161468306633891232992272972762728898,102314928117172765154336683786472114406683960822212,2535603467922793871796862077381,309521021829408666232441286,2416697142818636353835506485703,20771534851374907582130056791607754,11419310148911515955226479741719239709822765520,2535528504486444453575875578321,309521022099644417903315411,17525824338742845138919611322616277,3109858921119466429900986960342,1176098281302011950540724218778245938104792,20284588605422479766244762825148890,309521022099644417903708636,170160981271278016495393566037111687650,2060182498991701489093278452195,143572607906006375960495949711672101351,261145687928903215474297320,34536322565478410045929,170161143213603510025399855116448647660,696982701302300471814699727166006836906482,1181543464516763031997564790421944282171901,251482546377837600766740991]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 146531418137538240535837291455273545508785053987810690618116596324786169572689588601843329173009954870648703070854659535559284170044772541500796695978703534726484849791982086532932925226569785578684856125586969356758121534703886897267161045389207711538657795039964642066019575841505797858114107338317725687423598030251387502995992993554811972325931254238958160684036410349752636634379677564892844337671136657304515398153427595700919793004899002040189599328118571089719536484280850610380969726815614695156938374906070329580401614718817136889434545890153699307380685181171249853742716876769896389695982960791131231523858847783221465711714612508467740291352505701418476380421417329221796486476200335377837736967859299198366739958026003429748413089527374998387716747513695710294132987756809027065348244963943705401893960009957013045477283899694464163150771114177125561873027405215484247088900119855870023142222133084782206029731112289747591832181533709505740014572484040237764419467489457213779527002723312737574411393153638155323640708884733799235089799641398488576339628450221315810245982290865626341194048225460329993055727865132871959315429735991096256715051095516550064059101555054618223443238521295702523087337091114845471564932608712829488668982184330659586263389355766779117423240620656381648067721537986626415416126457166520645365439001642081693790732208253079466982731192756225369861540960412175833613968351348639695786107067824301595060096045393264445340094777313989899590074694843509562677427641810596184679983321007580426722170753918712688003737627603716713760851663611677023206322767909085396272180577095665553126498624328504127610533075252836684702605905536251175935301442298172067590689860798347246303083615758575395073354715632823128326500635138158117367321930904332755629465788899601740419984668778156928555133358856367984124889186397515127042060936614862001808387200042297697601866550616462844389690468724107002697924028826759511620851578858895901590673894447174612477353671681919399214091934702543311025882551271264697923278290406591156110707375748765943669715357948330344655671519220748830803877598677617664145361287878742627645932398271260626517063181026221283234166342344277046053532006741832873951771814191143552281051909443428415882922782199127580203575739768979144712820902176626988798651013848145359461459624328660546262766364058714102624748509550340757097850014092602669829136930583538195914839063056749423127570497464989339772976755716223039104300587981858534251515380069823313579609959922557672192574828236418338954683053134455113300779747520220123613382636941704951983462472910796462293654972480161992853529886294896723914918004086349690148483295959343652355657952005631770979981273081621179751562894802106413675283692101968750666394485424176152545966783948921614210612857958588664766730475569610185262177306691118265280860042466263655171629862025662721782761669640563719020708832031783732924475356280391692883965985356332793814421244982561235903130984299799202493198255393128798238613960359126361562888732891902056275896144926039025202332964075841758094191012073324193954192111311285736181175333652005771364301153553628477758458876631807636417418606972259978196961875747607499604077562361267872418139423983005173601514135824986293882396809163186205675465046082226522915368410060)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [268409573888073338362644995,2416721324433108794108999125514,454574999820965605759797771,9244779440161534910760419624682398889352559214151657867800,6302358065398380747788847981462787703270875671105916291625,957874756465781101858724820616612526772784206997015095,28272869511441917978290598187580450916849927391522347451731055475730205262,3783299521305050712449117702735,25111374188182318945286945406840015464836986287915986397350488,421293561427583607262889794046339829600401280715092932006366956122,613532320287323,85080896363042316620249683705732287069,388078766485388219376093792,28041825482103433349731,2535603468218554270909085993572,15701118573208193702105767635496302538034006632,265995560090341356329388651,261146278008532001342769774,1339494962966751908276563427338598570969743,2297877862733449157974850947729,14005837207231804223877463574611881584445311636,261146278368855160199465621,6866346351972768839476850896023021729844276401777173744285,2535569614163210270363828636335,93546720629981966760006938847089824081539987688119,253309110637185890367214930705849329253811825196454125892931290812465877011141,11419342834629717435670828586998769538481212106,16714448743360997212434284463803083,175077207980393006250886291346253088352203083596138336193564606656235455355048069830298335,3404862069740554978,3404994014357113573,4305962470803557094,386162717491803915939220691562015934638067720580057831,2972677039846902504,319167042423459687065504489,31879288692395890232043,265994672646913230212188908,28927161102461859154669,295012729708867590521506542,27156814112127991040751,32469494366986883975920,261147016094469927641074419,34241048387993196055284,120906750159906395529333496,265983899748374183834045177,14758908595999746706175,36012007788691680152320,37783183533699854125825,9812937739823211856391623902350846428531215106,37782895303323702414083,17710892081741086608132,295006827147074182463671045,295010368921936332549573383,261158970233192013135497992,3723874771755891354516119669513,454574852319145377717308170,411052636684676875802004235,1465880603761299249136173468428,1881881654272096603468232805136,411052636774753270959328017,265981981647278481251650327,302267466641313578116729624,297431761831604795537115929,309521317301383885305695002,253896560373899528607058715,227304325025471571130567452,1822460527368811834259684084509,2535513989996182022297066818334,2476039666224727578467227290400,268403669200385184256379681,261149819783396355015101218,413471373767621662277946147,309521315283707463119883044,222464193916022786269399845,1822397661159147686981005757222,3723985993964836027870440344359,3367348036899945031578893306664,2535603467923406563660082727721,1257898213499540007081870248746,2436527156283483226676721896235,3763488853161210035821708495660,2812711000025158366473415707437,2535598628087192530390775515950,1267801729533547841065360968495,69062241783883619232238259462271632573822317185844,3367459261470054914375728941877,2139310312397661472357356456758,2139414281789306021509197712183,28559781940611000341638938524404536,10385792160306327950535919768587065,9817835173803248191738478056164154,23123214749892437849155330336508731,26043812374326155910078478030621500,28558890586300848794992708804332349,15497494193489716553466154861611838,27748544975167638985794910595894079,22717893338930337202840706654817088,20771386279225018552927245278464835,20771604146999492466574563649801028,30831451421832417063107173733518149,15497008931874649060930056977271622,35049202246809978369700637818112839,26043852017422370636793523790072648,85080734133473633892225028234083617609,17525953113526168670173089348995914,85080409565396324542186070927821392715,146889511369403379688679748809947761484,2047223800130499284337253994523660445862733,84415389731118311823644582324145376079,80425758533430589018134332803845344080,148219307371725046228104183661603015505,85080733846231645060448787113307687762,249922448552422044208484159472370600787,126951497169946143606652629514202172244,85080896155065975120127592458498132821,166828499292906827820281540474875923286,85080734083962077540762162490191432535,12489457272583550074175723276909861153400474456,1176138825676867330785133067982715604192097,1181524187789909565274829165110598243502946,5002451608469663779179195523092609978553611045837015403363,374185345663075722468046955315515093796172949887568741,609852470711388242881348755143699003427686,36963498580726738676018247295263484553444362350481095908576127,263311665475276307769165094305428677901583462857931044132141583235,421281308524960206924202446239148061223232350450520475532609899426,2416686253778369719483894221735,855424878398377,18093157356311082485670206654696367,111947926448,873017064442801,881813157465011,31878153758902320122804,24942664259386165578677,265982719535091023790263223,186196418318654434160692152,211586223082941356891851706,21842746636452204694460,379621450313938518376631229,78930455431269390651095189229258593047624800619457,309517478252838351339834307,2476146051696853665834601434053,261155133040171328833473479,297410510623926146120338377,222456519457936985014422475,222464193483615634893589453,286547592640418585009408975,363697689491931661174291715360102552608595804516991907281181952977,2535582907033158461037272189907,1267796893830773849479407356885,2149217459489114976323237366743,186766919199930102154062224684907023320,20771366446786321243175550312139738,80426731950412056162511819416334289883,249919852403992775761147759165726051292,10142353727461674522191672728603614,10385792160306032874743317551565792,14136461715668630893013797580857002564318162091671003319405411283006573537,1203382021391119100291639982768276772768743,2535598632218290407786259172328,34805872744225563285568462200425449,10304424831359697510227923646303210,295005056259649692946287596,27666464563740175296339029747747821,10973219020360998240373470658198802275475704817,64284387733541290009522179305273311974866540075550400120507380,297428516934245581159386101,43591284323749683143104598789143293000571799513760214954068986,295010369642650810051087358,19797781064377440349285816248978431]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 5409280267500094635867718805167915925741623001211518239460087126889286465106962424420851271815827654460589898273148988592067011894037323669646524659019889433526221869255810654459191769055093185269897696038802599740924644432526657815675633358391393670124146686862502418464553899904075710276344255528193177319063661635707396465560571003641335599569227571809186432283046158860121416858400630763854184631708364152436103911381551021272671527075839069373330746671518660202094653672247477275965530582929012934399548055648018427672700038277257549451819036161751232081360135255089708768215007526370994080684791657757360274311544654759888365503911983703462851902508111258469523406707496395090853414931210370694429097288034475367603054128860161949942730721932034080118281152137607115805589701526887442806901909583540955342776744159673030244797131868897306695022815729558628903180181639751793526582573672285834272351584156488704503071781959574440834607513268377645409120339004482881023968256786001500557824760329738458447349931342324253879484893238757731613450538944704480206285385281835205172933735776589782007637891367266800233772472333302344228885831297877670184349565646569584495254889690449111277025847969479363162206742422254886646818258366284041647836009628615057117002787102790562341242880561249298100464783815678779212016749996407980334188990969955805847905324835866539714331601744206302894554517638151195396244208987808077825551047361078115277904651019759719186970794930500392054494521752794083731920484345727886795289044390689271281126910257621044666942871844586964888127104715269093724585934905381047823846779941214526768617626370226675298247580530999818306950178577356588736300854181422998932300159193100214214481027101147145232365244424315896737400537131878147325815094548684403746138064586802530801053759184226333416929149662118038680234037436227244689191309905285196126693908346690818516897901578127700378287207560886880277021508123890205630143639970797389119847942598486255701510450120670356010728763498230862825268576890648268015482476709307285107748434653556001408195193083434291776182416360959502705771733417875170173275619116549777508909141969389141569347645575453719796284993129374618301628961037966806340337294457793164819578104227499011206754594030585119067812179671826280812561766969811790543680927591742597581750209012040183441449075743594242896527054804069270870780099239196838390994570743800146863875650797588774800357524877488515031033161942941603161682173221840822863894354666496564007051658607983359267841774859447086491019344232499103308593694106387778651769116854732844755259889424171366281611988761073217991636915478054331990761085759823096975631571484507572562035062398271432372930278479275440322714168607262484157137180268575201045989459675335543407259715559422426668770611101480223259659840841347805942226646315715548270047229074468827052888580119447908924574972847265895394684755073109233460319149654520824994153717658864438461992760054852354165349105374338917270121355108286647156639400696223284614242721387398487987644574723288371959917146365273160299698751076925048505341190308327953719808188180864764951875677316056678869369141130823305928146848085418516421931483269017902128627301347614939822855829295083096897614517804517687659645580404246149259672145120145482053026322577353144303890061301560874947011094740095078459774000414376746045624399895812610785134753529900715179908779060526438809053515056288843314447906383011399067916656821575943724257)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521317301386068491062277,294996496538027540818054150,20771049508738785756103596741282873,162183341349698050092445177477407362108,155538499742175933069696183466681715774,295005647204031172940549203,2535530922338083682834225450095,2535528504485291532071268732137,149923331644471053466881324,2535528504485832034396907982125,170161143659307871615044882826491809120,20771604154251276929176833787710877,22499584899864857759748785917743549916232406001962768017051097,1897308580665919630804609296969873889398446574662095390384148349731765449161887231]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 39629697620228381554226036730143360137118224694212680924646023699501671819969223257180305838849440616786624933047813399339026919969305419994227903138591078061351050751459709441929745817701838243961013768558687897488315742791821081439521804799407715691492995224960797629731247770916026597071613012788945755999645023655331225798871666267426982436190748074940174058968567861984743752629618795912467517942121337451948480590571092185047770224792046027537590100545776542881949360115567616549729979573390435341379137740646251472742459729199243492521093269244717307705568079326642056923847109439856457259715721912582482204204268922141276779557278246362633694250070648885802196917311555890172672724929398320269424642527598043002454294532893265245057671791518394046589189417779709864524444353981743753542867000505843451958671421753498146428896511821736371575124311101995371517640847214049013771859055691491982765601389277776858953699509458126725786180793058639318196817736451527141732153275482231350030417913900717971863355389413154608722604178125767353111336243552413295019509411359758518653134937054137035326385034550550582787368164026604399846474552866689633011345106352635876107494860233036627350209204847058188160867694043163118307416931525287699008558216399873160781034874214068685262366761411635347308265849177408589352856685283337800970569240675649220333042100791594696281363547659870934776879577056258547869308044665253429151695917282350567242059841188372232854892070625474615033525305995170385240900997010395682594109599872766726744519003226597504870052027275405073559979009169819673239586841750183510702768556437640467544989946487070009329537847430472791936952388050975828439965558636098449554814520710662627788048462010029465139155591051034758881034346148875011998462372528164551030560084682351534908479411009260091005657310558579597865364398131790374863286517664528073310420322603456613758902537478849129202547067201477425036859557742703047605012918150645009186626179361310702342529671041690615928568849993169311309296223575310576269867482423308024509094088986213758224172580013031518517625789608925109819418026793694314134762527762649836642189125867525753211946140319148739561496881819496902477764839747538789115152109457534759410262843578845718661786178583189906171186461160087304569770928885357221359334131620448173075115583453724937083429720084959989330184905844634550752090690162610079139560981316941281422318266309387586683075444291299394316054815434352499529345690846555697718949013034381833858898431192877349018885804432570926205596037956741846872479977989911971108223091802074189885236185439569665663608065761730838209617888801535807474001880722274522598008149021986468898980890975585208799026774487450131930746147490163564781422957741637945190930815545052637922368339495114285588623296560672331597)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1344958095141238919487567035523473047604741,309517479477894426268159499,9946829341247988720058309941968798556655373957,24307684450777074701966671913398648498347719213583437754978142,20771604154241683505321800661094243,294999743326995349807452005,2139311517338515957516159864678,22499584899864857759705227116321678223077348244597381125295978,200851200603291962518702386531847078094716411397853018896005155408521399291783,2060145016977928484033164496787,60427073763671857031750746720203346303179014143612922953137509139308254345112465743726822808514645919,11419310147574498602906571063192827898444435365,162183340676215143111669282402397376434,1043071844109675375262674417155263252377623562735504220168424293182477351999472007583577329630,667554034796265885968389047785760112643261100486250495]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 42103382401740666942084883135301798260941074752476860351455377240404331677431575092228128178392292818331351682516786060779726172710538428340857201899757537662160542376780724041195920326157817402217913936341467610536008301865085673615115560092610013412675701172585602709567085939332436886899733521243172752956866266923769843629450922075747788868176217271397325891003881783977337851377496903100185145294845277214103868199750281461456503777559096651240644765061897561529370400714487174390266674088330862212809510315738318648239886134789031595717140189749394963688126693582151815201027618357650304373058171290637981015920391674834360924835099798605907758363870982514363218700955433117498940824198891364108819758866842357404155748579583026790667419350519404862321047757361458166443998294541311356474815592744824926314096007101014426211924244719967485237739744276997435339106528624726593500157632964876796628270485747917607365949425152693195138759098878234018615247291830294102404954972884768290289342775567019583083738971310711366700432185701721035816482952675534098418446103054979698964533618084572198934159028206965660449686792804390468001253931719531105528337242210472657604107882248466148544595751113254424543958856689962139855460048129658095852055051997292888196608157442695160027652108726661873503829700249479124014632303786980833444956321882284692019268531242382468671440458926770229769685003178220736950502392652436165623805819578228826806421160151457255853223823815731529023932463133566089794141256220300333447173986641457208428014831778883075437367333093432621253035510508858700941600225515921613666679308624650024084582916680968637906431167017411874664022778762123186099910145533437726664271780185668008045978678332639600082983418296781209999549961601890845611355463497686942835858154172912357264734135173304096243692518064422853718278117979552983959788575589802569936726906690659240491717938726850580987305506971556909807889204476040634776934189600383319770319306963788485305145785764099221667631809867375595297820307694058416583126246032496739815777997437504455596672896328330342183206681890871488799077412312166157984677389899537617815710701168148001583547303800344522002823064256544234324051194589038491252600794505510230842515956126839241030665854827683694947289687234051877879969157250803244393444534714337792765400195276899366255366365402893349277053344812159197222314695121676474725556077832416274086007422571898372968039832389495981759189776149897668550756770501659349117665818090197328374407257261352733999719867046357399053724700288715534304271072031588483012720712951800988061026088029782615248282195240325044997996035327779761045090416282981666844437226229313510251296636129482807761069730102031846486983672119424848836751807765756516263364629623267528034756344528368903378318029916064668375912)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2746531359846784394495266738564135199398932618696121045082,294999743092821363323719806,1238086333625235969100424728893,2535453542820622310416709996865,84416120086069619604328332739973501269,33832327020620519832999479015526744,11419321055227220538473621234196741818489295233,51425082742639361447301421778529376813888175205489335148663230,10680929328265796131373230795450403708007168483119996021590738094552071469450345342838655829856710,11463263676541349428742983893890175305259995595,6302352048027865312132732001866254360329626308546493600217,546538185502276104115675204468183507851253553624814372723512498677350051590776245685115362002729020346873,1248234942381754620837969409692023633423037368252715519]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 7506388979106620345607414083315424824836685020607987439865094304290035234855143383935951923104370700705320867891180081826005097205664149301849095637955793346187098068427568981028008004411468058572969591107601813143220942355499359065808350229421991703054458345537706171263602151152915596788718309301478329281791011546789520088693583565697134648871163469549527396869046531818586688782566580625179146935470049749661221776282603000158308296271106532938451004294988281165740013199489567562688854772926678824501176315779754841175561238587053874606794613017210418155012196650015480575326827630654984918371232877361862887701080994342540493492583108715925148728666925196634340390766582235140812481427666821345925219584470286246782597430640645514421932935462223009370541665459431345738157650538599589406414079081470102872848511630322097172871087304862458219461855774500737452253824117574445096449033137835344595915686957599307290706974096708340962319087425535973004650365225617181878040512023237785275733133000312556364945215796603668036938288376297411333244014762731549617734814588136811963794559072115535901504066808261395324111932999456007751534706514206019371717443973324701219975309804305688010818284759877157072159739370133441417346900471184554650465622926126490233362982837752431796333442380506731454039203940434723307214831074487118368133934112493400184946555546676021227506974014383078265328089737461071374180278195079282677769630844357587565737416956275781413251848883770306681966406880172986215545884706110736177948263074200119653965840451292607389797296027893936898677085178075763492630490077262421778376381025920459226120399498714327727451509293982855058695560911270896480784738330504530889933732687613173593381340751884066980387846929967247958325287243603373964322803353064735052850753962307914783276386775734783651918066412850448900731964260614948598156891835559657263159796123132326187485356777269822818454038534495864336393426225331398050552594641572515347934509568258017312734584483101929656858891159912042843344608401624895765875967354723300333997732591305115554233674203096784682823486351164870070696389612440067711688591996324401994895628212274230008740353671547637376160041290465758876170394935335850011343526284937106226512404899979538998855780147041557525519161512642633879240303483450776689518480951758042163812521155766006577211059767271564536244516844318581986999313921501097110176316990221749653088670716439851687332328548218829713212030529925749634435019846159692128385064879869270143674162304862431442907818141241427244164137846001956915431695931926659713368257472259083794049839152841186349931580909976100982563370166789269431690310004293084101059174163242623497575842696711692985430332993997462801996328551753303179998727145853116141046214575765985886867126499760146056)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2535596196657632726182868177461,2416744296533159259623604245082,33945450215193973838429,335269940852241918129557872914810441926195597214667528,2535378580268996095571789665039,990405230067991939520802378512,295010370146974807775400721,36453955102086224302867,84416120086069619604310258960319697684,227296355059295987581735708,25962752096817538833002878456484637,696982702843496172789981111226475985130272,85080896402647935396644543494500569890,525619979146020,285334240503034133690635045,1862014153184009048573556347687,1743213021155557601495448179498,10304702164987346168193954175963947,6277850110829404150121507167329903128104911536307232461641,209004190153981351133235833639869801413732787988373136093470970770,2178924392473913710892239180706,2178924392473913710892239180709,15542989097440544386296621375951252924502152408431003686282007168351579107792421049260,261155132878085723250512813,2060145016977928413664420320174,212782898895321977332224946,3763491271455138766296455205823,1228181606599535258847050879943,210647082921930422595839658719824633224277250542086198030244434924,6277850093652031636208301582387114881649997761065719059440,152342363298803099098305529,28640030157249989430477396732695549,4129908220029492986305797837822,4129916686052077215054167692287]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 452046602284832358920214889928584608429340835418170107155049576709299459689149621419273100797437331023378925130779406012019544307140909036252840867712617968446367769838171914624302123109891260570699228636504216597879116882179731411356278318532361599936093044080048009355482684492444384768388592062897769985914213106391736745155323355291567131665934709185685466001817040088062893381844800905304426973050099237772576925443104465212320763615786995436369912110033435302089683308709564985685254593442736702746561864591968353339563626926605918412572374367834363819792464099858080061358986174892724957321694906074682496736193276957815834504617151413143709047802730732864837319502164298650104005160237074818380375374313551718216446725887761274104978594023117593400786729656423490397651831712871982587529576691825237532929934167668036676528389227161082712719149337955857612187097335254763186745800333089981984612000860939893698378351679463925125806628989726941094211175334188346319009495753128779954355224342000481792388977497034431990681602682396142467882657628395611261541561842062787188180085709840118016299370326182395848245551424566314354553585974547770292024670567956519283564971614074049673965048879873871033095185476444694262093600011808792496415354706497893958366343234577315769451205519656834133827295084790399471799765001960925676110482495909229511710196828930016075750631567825809001228983000155349708842097397086538214652127346409765308864312152107866691830034710738621545171374261376962210161299896135978005745285078107060316478094877154410570779708299073037366455747374013505270599190972908651444415963055897239107083998981803814143586755463651365153615604001935060249935790485744317048354164443165848380827311796480119835344548229793794557437405634010177601511267993450310247678451329898456711564241375738355915435544599886863506459433024747860095153401055199011675544964690989950696761428785237161950250386175396060408437034817721686216557529494278842954426450215263735903351098375067957454041562400084114652727361441494008512902575425364878416129026318678684936229838480898247597026018545162979556787525153667144124522003344555138687143632323272825229501850898919138031023968155337127535597632517011092261630148291596654054580610503118700602508621149890954097147644508645106115236875543983488541658758042815248130185356865650888690544423872410469192088027301681097464260496866087593938811490479278983735241700964412133232339849110542061582947386050783619474352205722353957766713007500961672656500102890573939708842403619030529799191374135715792879974116011997448045299995141316865918233926327299617779660526297023150776419780957929407526961556728061117774075181217046530466821226557095684882971006436358795240031928540919585727729676183245933612284846239915027998879640796199300332148221017206422326915325654554798134415682810509517177101711173483643189883607230977405)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [10437859518309386492311753777702895610431427590,14026020290854835419179277337253362785280883410684187608544993113775985718,23123214749892438353622262155465817,295010369642523277441127627,309521022099574049157305604,3138886137633478934652798384724464058794646929240983262531,93547077441907800083267032380534490709768914228550,3138925053039003457634380258933317897945793043913245119841,25713755239503691371471850332442150907840393014330273533711807,25713755239500767476145602513897877815084573567480868263876073,1254935516063322020573046893458613656658903578841578640384372977588202484342386681722922522104,388130365936899992942175393950098642826739931871361057554364658653651347625471]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 14397837149890304451215282325250377942119161142398713493541828635674263388581996962865320893090597612764770189962544970868504381534434779868113523003282069522980611837948179027473208648401181015869585721715850667936788506093748834368127309494250651537734246740991372988349933200118176286851793316098403697604464245325809804496413392794519173835272369922050386529902676788246440717949294074995821838820427846283570344641280161692841893183775707243648461341746448075466604299245130944670359032029630194534951844942434531503721952859715022476488094248268031590717940465726954114198663806251517664167403311393150827169020947065254656249915790691233399269360456677693113003732121726991155929668208588887388737050804940125665371823023579431642487330840259670658990573533064699143896249605391810019281215712885481104736352230365517433235162119122081281441569419462655073240326673361416459886548826150733432033149907780939669052580327427213820593061040672247675453763427566502469523729271020814209223194828269518818102352873772080607614220611788695366967559943154079017672310223932468331965245667128244413965448856146164783082077137935097772833980646028196917433841521652653145543694926407892488428095321236708126855252240926405680950975158823505664264615741382025271726432796085748054379079555432080295324510384470778090422723702024152119248774765056474206214631145523795068780579796163900436955945148137751369604329536614146102680024243314590976837876859890889523096961120548616745982040465707897206029923189004787099918819530013082463263311241438597665506355743712798599635959544040910462210416999464005762797317478944519092619449831680692292758215511523062319556113477682034109166865136095574806840035879287676945487611405110458267716700162077965541753109728350791439832103445499858036463445515663868452086000952807847301502549528285152427317013743543500010748508090533151835257307467113491409452380137885733543826077852260877713965630707877132914142989783396839023097355126431088463851906661571510322726487654127318604436259447516866407611062080488569604852199288014358721273740945935138570725720465342663198892624810612817626060673318885440731184391455693632049576319317623773872911317007542560658340002393075822987251354251084428096994330142782402580593472550949894477245862432876243994718900743179303722851319511879017696783189211573802036304914609021110055662050685163298107378210252586564417067265356214013905577492181496490495120691310804928664086028432887577818121228089402435945133525074215274084543526684427663507706929295048948996368343171355009477054500771639878296398764050754023626593905210330206969646863742295847497931173543691952947227533027778749595874475078962916878257162532880575041683531426188911917395785396669758438197087070000431648444306569329904610708097507533909649750158869939019368911046440978257913447312394768730811827911582282)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [383164811722836784014990769096898737488087730771908155,2535569610030743232707168851516,412262447948007033103242829,19796909477209232944519537159984826,335269940138552734903673120630850743469207008966006522,309517479477894423046936426,335269941387459802894292828311667680469756273358198737,15542210879605452587305873197747828583798394115528863757322567713110518341553361442815]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 50960333840380162584941585001364800366923538107386703984835885525732263020758380208942989385460377433645888654708126704913441898241654136867271222359036852459791178409729824225612921802983891220940817030941731529690685907683754371287771987672690300230908937776054008005636182775241288102035906542431452815962148946349644332354934235263580060993475001518872587991124850573690377667929867169001160865853355727596697111369610766188797098279875706390488564474401215775226426836704376205276892501419825869028710653581922566581216899284087223327441694359683524808288167521705414213639530060422817933104889344453361278468770871402917579897654148281664977136244276093170097055130936930889480953784987181272973901198077069729989062671154386751137490175513886681491894726310969758364529686921032098262092475884484774423002595073466530808966674666158092403924070472799186469157048682833823893663110133610739553647873482955706858863998981796492485650407748765340275005927944192667547220322389422063698811687795670705302452805338592404455079850812171814553472035310653423444486506796518487508210686262041066788717869319159679019664608105159031080090764362902765071108788711195237492565282217124206887846963306598815363932855737895194815299309783473767003874934922916283103686528395300083686959137425856632041473134052767093831255798539136424239783140117959565828030748412281742060357601982840779172245420942903121874841044581507144429885306473629096636315959931985105247219695449310366605576374299021364079959469000550689712893015919823428963514219516643938409401243011521884263580557731635019509660545397884819157699064819021461832693496628579501472003125160952141658306252144133269473112611157757686053947094202934314113717531684284981468859862712805301244175085620946893750078528346880381533504158182556089539460303260111416218237924940581612729660386395699328811479523664705781648527389743142840325774238681080938352250853579745356935778667104362114911098345559740420675564201510712099146177323832820343830936383112963425722596740626356743120385780016338082703979368635915870286215367989446383013573412801931105414518702090909525644819005130150888940885927213222978593599336416837403114141974719731094245785527077126276250448303495202581638640773933655859397215639333010965237672535514673021011917763817314989083031498579689614411946218491861282332080208372840468069506857276332529858404327819164174491534146809387213904059589096818306273804762927619109691035423977268598503040996258434846593157437093398967028584794742436950162042043816438119575932648623588826834709034741302218454455269487889774903447340631387631182835949488169950003834085713285529378102301873425095340468575695401177088896870951993997441598259518792826902014394391177551185512420343625604254049099295043000712975015261787536)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [40926506364569425404012309321441583402950226008102,15255103678543313638742456420062008920461072423,426769706041897716916344872,85080733895791564791943529023392471081,2535596206102617946292346837034,3089846280327019485373583767225570693960460936842077198386,227305209928726561501763693,335269941387459808211772738730901415375760861828667563,696982703330798934589404045295049543506092,28558900518836120690606541483464922,10142403245063246333712832389962026,295005056475738919154768276,10304702164988674459927425531795862,227305210361142496621648322,17710027346626797656562,374185345663075721803027239903923629521326269698333172,377178501016329410979508386441326577145581619546348024,36012007784290412419578,3040806423019177150319981090866095107405318289105059502591]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1683191399405752049203523981112230574447230228176327767962697803137602809364477869823217752750132007477199444984101116770185609687424856729307134067681733509309613134989943568633612460196823432839358478448086753731280683752156541389457406912649229981656918669087044452401777002345919904673638634882845290791127287427080249898722770042492428171545134064042882040068678824657764680203960399341258839953374815923952615552402946238687798719559679944571698330510986015515341806826444743008317537503339044967048147727776342858300211395437080593141254486980581588614530838733188580365079102980315981743107459991185091855496919551035300444395721427252865419673802752016732552107592416966692446502944177859121452256396956611874976763609623163516623425494354349627797956089037143623149706116600587007279324228646795612446241203583854264689623740488808753905732445620289248603525166329728190433382406642343811586472080840395583604368178662825137243264910594271084433400309883641211277417066682836458773256736162962898628727643709138741316621768312434111963663421170525486116409390794689679844054440423390447188521631347585956426302167485585885350434551664643927382577265593991216322709108710657738313840538749414234551594891382743409805825207265772144921198967885645247997046130633414809521051931823127212392291559596224188660823819411479319185399350334279417792480511861802174464971860019840000947746983256293678776482451725874541378924266283505014482411189961904814669205701267157455387711859875395663204411161038896509985004202979608193249819627471364486368456669611108893836480428890846279295701414128405496605527175058539341421650853561472130194421029216046302817608325808100720556475854581676613641578569257889955012508507676189897429108657158860081082658202336642467775759915039688053197167119309929628701070562192523997682079099331415744576777021428847603099970820190379687761600082580098360407467160024153313017943936685725693622332622928641003398835820915082445869222272435113597506052508526155193613141967578964361304107694881568378284761170652000107457197970993043203074691998481938644369864649383578667609806024828607808307086461681217560131297372397295796778261523614792158609156428809853413354203894601169126258939074043691819751502868755023825900453524677913517970183650889542008446837272024004733882018599346010876039564304011688591919692206611937092462105354374953100270521038547342070468840019073968527878541127300216773927730099747526018744394662714547459077745492574877306002982171544722870814710009170701477601406450476946005444032840675682656618537178539599633617283747920135890804729042620354755825928484138503342408408399847649662687595339255234279535227129056891281785008310243736746548085643066705943297539221645076004068635595229916857675102282039429115935283004610635678303746956265632796093510469124326625010004663865288203623448165514200768534008716333242920865237256669633964)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [302267465182120897683020356,40926506364574742883922728555176489407538696477340,295010368435477202705603246,1685195795247935755957264656299717969627482380261970933672565346327289,101557443125555262396717830,2297877871588480788506247715592,261158969836807070031829770,2436534405707068896059181259598,295012731402225464567683920,12667324224241945682103595378206967505166457682,19797771156017879625717491373464407,2198845085706867772596064836443,295010368525626168585640799,357098796623152488587705688619584512319037565164016857678719933289,253896265442083553451727722,295010368489570968790260587,147562158191966977749711609868688579445,6277754317795894018606107528745059254390559808418248416118,44394753354860471217683311658100324820899112896486989123050360,148219307381624932238080345750983695285,4512029085033426947087015138336081026782299397232053902269,2198847497065253061516075752382,23965343836862592678436114063465358630102925133860984338348792076881550283,896403756440361004078211757552438549193874651970680964751217559706216419138110859265366744033,27156273680172707109859,65286421910163812320959460,196317691837033832292731566462046326573450423535976063467900359904320752638975]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 3078926832630340612071343693916780654238373964474738133599011088197095865746632729472994353793440112150144843956921367786050795105560471847051653559377517059818327646686792648010628794911609648987691691717919402922056313422794161624563138407467604160614668569079321650570718539206044223391461462595711803046928306170346435715149009989983702273013795115398940793907917131778211073768677487302466615808425915156802765309560684021572528763411306911520020817598511421359441980866127186059953800211844904460648711735508624471880227100761122797262034138498239361600317084823263880253734170665820967789019312450815787088989774905608411677079415218870400016139255877331978176171333308686415388909780677944134688335537908580905509111341169027972125951040836358594971908166060817721619926963660719784679896339454495045825823017772135676714451185813619161138312256995967041570598091766046795422259483404037390387455165941396976241344931881094180044518086774710013400262646372039986027485571013241470686070987094904170087208651518648085714462641368055360430750482280062039804407696403647456571533047475090058646759397208687253594647825025893581799037730654377998923681854668849899410442663870074114290553610085858419847023069197348975179903452662555925399735699590943002280111273077896939635668383670340686435686135537636135686160415814346444430880398082254797097770963800696612461003720632565169719297378671121947591725775304408138464999570846999228352419270544891181164606676816760799718172123497393758444854837720199164822715026810865809406838087551810056050808331448259544882859917050276445317389993965556529856336738291605160273875995289128833491001394699779465400481368276807599962738621193834838017037718279748688899291442121999194365417066189245675895067853228940778736704275074096267378507891530360432462274592991907819026950203387875116995125727399370621978785737162504810842290005062610639633392060085643867267825758288376178467982334423310998796322325770962819724678153204698819158743242094415576173559766575592550973619613834627998136390565632841658913983328958421967578271497790197982614390859671599992852250834147260189840034477252720903081431631927288663144359638919462661692373284708688288726980329951631270809048992323427404499719586349833324355971942975197682807730164227857923755771186318622809058793602876831792222448092752071619178406231141513371177593707329695492039084671755036318776955790895951557940277457431096539042343647717564805688065390822361082745552742602999176712601340326611556765132197619852162513036774362572417776511969938736610571035254467504894228729697398105626965965075336497759082463780069035336472476054987717865609846302354374350889374906369846615354257595403156134482671163626316965604965541958548799732528499686652095233578642831215844025553774154226316052333402502131000953432957833628890197492379460252862259439691061621501560650278432940687193046383689783453084379088)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [23964561991825418981046333796547218928724611013224509540029348426310671361,25475914766627096899830317935680526,22728766788543378644132,4512002142249315378967125374126513907949377384570836933912,19797771156013747356886596829601097,550784800419119489742035311361553383139365998607916370,12008543421196725100011542805437873,14136407779317036750033947419153970511895253821644268459889218186199358927,2786636160840267084651196972314523196366464943564489682531422953839568900219231707,22888438980676834801794592182922333745623971219441690884880921840546915688010631011839]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 47754787286689542351933768755813175642921788199539672786969264281255733568648140568716982277823478165437534683274312153821233868864024488098974324200376918622736574256401310193764210945367642392748726867365928011315761552390612098395544141095104864497198796322732229586353238607865645784272250018174297286966455265014905292345774841750606963139114097120649293595972453856900218563170450788946167922930322841447069414199640507140842088512236108646857237272573054911530506373367557930621740586024826345847776585523309922820892510060802761067716995415653048176939835522601029503432812016005873925574443724555825860668401716558939716712759204638115065736930709760188413522489565192091188669742484683891975759914245413537567811999721855262154440005181059752154966760732852764892761483400072032006154831235327314081320444050327721867060734100966206890977036927626848031598228886245437695399622799159252472202744888621669527824347677473960499950596277768734741437281160327206504048191453996306775233640969097376829043773805291546453119693518040429180638429626584613626687646647692309845104107921612234038276493160120077104323495618024169886999036186770560110165116258081579396616663523559309067248611637182499442215427270606645545985658396267920461329949648024905288621818922736457378036827329930651330256251615772831754911361388098967998729195432167847315922605842128378458289935022157741691834674934799202463628283845716052781100049780651238806150558145098968528741397572916409274323046547033221414322189728791693179592310574129765530291181824637320107267807527165608036216039294939584630736011689823335939270465433295635108481986846843596918843638668232637001652258549487727711954171548051080629956582636181649238214356868736298734491920224773172610139326432158013911279356547889961713506509496220441378973010073469870948095036986112366947719836507906433095751993413287599997948782164137652735593782285238578847617783583710369879337429810180013516486732547455651059751546775264443683315892988068136695258073432444129614728226261920398419024668161180774469609426430498767086604298692223446333614887212774440485144811901577919512434633833848358459121022354124217617575615687634988352683680718953838462241373528006277605198667473464547577956788445464920999371793867605861180478553884054850243787484644376332879663789147144623852949235665565161771968946020003853847885808636093255314259306370386647507563174950445515965377063331368523507518728751708717076311109986576651356506216111321388029192784875776750355086826731171910224624674981266050674964479502150331465011313890305299789730854175005105121759937194584526187013680607010857648825607349655687895552417917993902051067228791680705723493431712780936836311225572601925921393940371059804216040622866636569194811940701403698087044267831540691381800223214452425675465)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [295010368525626168585641491,178940502578043981342203412,49014356881259415965345094680033923247520630821978356964580926,25111153472905473178291770017889030365038861518642607408209589,18823541949264540235793133170351803,294996200885657632695410405,17039175239502735727575826860629782,49014356881259415965268871429843633031704834909913640885215058,16770857368008890353983563540348237605952577367,210648891021565140238956059616531461137946178315529329177107292075,696982703249362258026849917403711425929159,1725635715248661712650628347064693666002838601274935114730368603185131,1921997894937032172685853770316251405410288,304452091942277612922373197403012765134445337846697417721632284671]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 30438801293424318975893941507234018994316258049641230290145109078840716305434072210880982288293193363454042032302526548507613941788510429987748450395726336338461083250449557598519426341349242983438564472478703276081289887089407549409935610248995102777418397608001580925501942117552458646109148403530499123345985234158023986384181801327681286540452791633831455450397708634509653376930471550993466452176210213369856448254507645444437696722520924264379419500465606534661618825098352519845527867477386056055653787904086169077370808697242244596946163487527630352810069736229677445776392837669178368914855297447235631386283474002493683557943981891330263225418818135103741403410638445634299025794050239342252941129371574652088793523863905755931296462350233908573570385886575084433851906091247659166941782078208393261320578878547498851034721823036728299714599055966808898532965482282265081864121055486260221521083835130062698131558992907435245945375381254319409385177828966514258135212122773567785341090036779005557869218814250365519126653926375391735394950546016652772687200774352381837554469839102878252092492495386416066623931666748556851876025076219213647927039098456118822426161265958830139489242764320673171275944687590748358981751330088124399681598677177363117854649527733991776480707537595550596704458318226282889762012559551594013123214952242583930603009374561740643103756611519358552957923054536664080755710049663077687888614324276873876366370817222164488770510150404500747683487242596986567553335033474041475291641342500095193176986355990079885920641345171573745512039634509763144429811549359640674504767073841509963298496297457478719935022916697204057580861624138641862058024677460062411697435312198794467580418335594146947013134162207117174663136922022631114551926905071406562363389111875587033289306705041451930404393985320189182368512850541873448450360185645346532372484423945385637253511928410055274423892468709128141100863327008060610674467796307403881939764427403972528264561324601216566961818333507416334613608260488062173708122641879230796294553045596941707491642275364236707697156281087453771026673012893965299283388533296478301153457190227795398043652320850532888364149213142277864328515967064722078357273666505062992407494728187770969172482016757404937951590489437287978415944314534025963714593126454554000223657620265637949482006686255111277502105473425185473950693243512615578881475481406060256073880772705188039868291669640244572135888550258329579335826415448189885495497386826945504873499355286963979749073684483395895443368168342804558605256504419071955707246073923935964724153831154552847336287068946130931012385283306361116327778330439551288271113229886929332060466092740633248764901403404294326116803698199500183830174332695154034952597798061847573744263784638646684929736279931620525345821914441)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [14136488680551811715617210374336997131620887243763633456878631976662655024,362212724250060959779866152060989920682293473164320982,2476175084216883637907594043608,24517914961350997069035536730201235326571962067497122138780301566667055334,374188634577151828329647665654779473308300357575041405,377181789930405517506128812192182420932555707423056323,2198842661361938574202359800291,2535588959042431353140838293988,2967246637057748289584654137391310247166366720015414518251,528232677023217417895131533401616181704431263916359982408379687423]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 11121338014756794744660480025156862843376089977490697540376026689894869661692308365757022464431333823110490009862257015088006514829433122662646301553146777401816142900623386587560697427640392485966186073719316597407528453497238179511985205478091032528243295382616361652064408555102336901823313755233702000895835177310422062869554972148446137668885404925478939572220368151286600582493664500119104880908592432582801970062749355490610072499921940873082109616713048239784061580126656639673087264895758084048245769306797085081034297715574685448303992635427669631197841486842770339654757974204587311693055479391477519868996060114472953701461007595757755392044494275431833404144984503109487921175586568103471843478114169851422647721628083482240763371205133301194659038062215335001665371100718493356459218672060063676158196039624498336291312490509902622283548265167669224812077434524533622083417894988085855882432648169107676347421550883335403277560655550912302713027629605587953164416993792401819582770858903520363552341811392097177389132678256648822869924751869306267956860098772019563907117232191400786920008237957418512632764726100569681780473426920710879567882558127346143262005041211243904830714326031146421501654842405185256919859350050829863635330905114020896012360800957515353253388027069368586511153504113968051976095932528004710658773094305866422557448953315059229325738364339122388505581361929833082814586227535416576418818412605503598110003289839390546810341402863184515866459886367943358799075208950908779188859895019105066178372147854942240727820252338063315394518150191725701567732760395142792559976827692356303592229911582547382557244158047543391001610004144015006232864585967098236820409717809442877761151460835113965632950880486904663288245231481816632930208548634430659194794000501543924864937212151461828592458655208036653469256701694298068995189762735486916173969296500715310197604358739925365112488311728566290939635259505897084641397471438216270276728520000220985583872599159484060586481248203295681265944992892649070733818243904628752869497061173588145477504425001174596196744412512418017567492738366960687717800832828400705323741074285069167928169238463308973568941616709464871541222063246894010884116406141933950846101497406045483248680364783499753801466927806262417853180834813754903929521887826108991254536634367729369698565774803417181062854496157419088728660346976064579965143792216554824066205003664923629445661595786114750886548105108639187344824250598696117611233894228774044640500278051129547157139920828132370703112219684568850793063668901117400011242293708449538091123442550956204277061642607823355964984526955458935922499112410587287260374420216650084037928390454371490676700340056434978689431745532597813327768837807456409761740227077228313701947481934623965641496580906692)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [15254858587497750125999069780969236939250688527,44215420440681269504348479411020276381626573185674,93508907183219291728489705792252257864556449743257681444851058167058116880326628580021938290210300704,335269941387487033459582405377810231151969523846275963,421298181031110005841994339544956057037941722502093352258480038869,421298181031110005841994426665217924700177434606688450305570825183,209004189933266070635186741333608578650599261581119657569721705445,6277652516898185959668163674665278576979339579927485146090,625610395336538061786280121047234567590519209651004395,421298183679298219784392485256589442999639261158532564524925903863,6277796231474882473273913243127303255322826058567842030589,20771544723448981690103520051880959]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 820342893358101010437472115262231290893983847003303735976045100959635360984321122661797624072219522520440717587994913780598838632242388274540273898162207967256620901859846172447146174954755765817147983189975333772229788320975764372958451578855557849272135457862905302654095835097751634531928552096455272884009141054156274718799155362404022946824318260840371243383249187818552387200465557135532460560244388973564101151326809556151942411753801530945447111479464304617210566575551913238898167009599474321122658006000744989926767796241745187873036802119039171255064449598555524963760361343623909417256607602908284137402319810450070325962448891055037489691583895853884957806222934023412903899975105267569047903250628968088217598116897618983250845404588314817597019812635492485798782459722425740894158526919260848338957900219531208950041542964656268589012755474915686152044068414994293084494861205650205009055650186257443044324433617279732979038959252558040550603109587339698900237465390102900668263778674446250624999783045556722078901177048129035157069165503616518530721486513464308171799456950572605228852711234728535905147409187866321192270457492461726266391813011133895384857588017258613534015186627858641729871640490310757825551288156404927239629049873242829369166295583191834070033886678913749801755973423405425408015837309100781852466257213717313648729460729876067799739397579406137978814305194163584550862224659513675545425604072104270817555534471657434116007765542955825547234353035652992502605305598343737977810019596418498524233655141826748101462320886097263138942613060999644794756521704133545717629398328938386976650996391788196889537571027125369314875179230597862126912276263837743922002380991067292272782352739137243932676699673770164081601155709307215507142195893683621571891636358219656943635185917421724944300396583866006816184233910710344845691184143730096137012410985396845021174762811822837833923527049888690194859620785353570687845692392378916256217094143304392214739853746530090679528036445100167129307186383992306428269529161931989697682821505817123620376196393442846559290874301587828976440037017470044642045075146647963265347398123400060312548809019439652048893973713886422008987379814675455755956235366692726759450889733500768307893821029719075673135525587438777078567616343913321269179353526515840882402767835289351005052437465513977222864545683787214983694048677588914751394663199559423822851200841715141321583886898504883822494114699288954132606889866326021599068030595682962090877092818899695788878007825112841250868970795293186481547491863085885536236061623881603697480800164101225301697146680926151358665838083349052434387769216512549773366554032000372431085212641587670662481144604360168518328974680196252585576157711661329939224051852972720054004887091400195815956833620756709)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [40926506517023901720494730018514121151091415901241,40926506364572749041929051181367133696948275963057,559494049074085974313623093318361460549057399510350547157409785012,261155133310233358740514065,335269940986046389320741611764024751580108960853058964,421286128995778060126415313594106038198348860609031486973216744870,2416681411728744586536419091879,170161468306592777276221595897541125550,6032531066284298138594186239915189082115830966594172675515,609852470711408064429087156603647485896124,3451274713469589817304633111385352853038565054764684971162706253374972,5419365232507454171481909762346087896765430352371159721471]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1356222033258892193929533099411233581123035670456875305656818881463320076639243079878617826334736700247296758162511747857278312204526162424528184065313939029099419367072089380965489654769679654777663683000461872099131184900176140446628827959259762032373487038407137874264572604446944781909527232036031139067559035888311140434492932332596450896465204787573919232127911720225432556754749820461565433674278079286549828927570592574255906327151017063940775080292986344115020063956185864488878318830563537396505141676357644489952904072429957438048030170947259150377000402439625412229205177263362153968591947332833144589166450786965078021640374296749041086149084880167807028709478012902649522786457880386041701069449863222111318062463822133536195209387727683221622768252836146229101260310090283297837024742162003540132727672981514913628742675503433418814086796039441945933297367740344477027016754501116116148468436792995136700997360266244389339910307059286717321725126716006348640768406657526611668064944340639797799506413126775963470122726985399885000246021215572935064943846346398137588246247762940071773721354058841001046798851610687175915165796163618446329148302510545262676254084235959786601882000283406423297797001902347019963216619738336884028867214794348056677049265585337376944796562174952582257638814391768167506748625538643861521822408315104550223832686799706379521371366541823712159676649397155042239448618101911852912893147163133425097525807962044396529424739826000958417855263695557169080698743619934741685324125517416881153257542961405265124868325564951199674309220362908812820181243324595174025919729373366227722865614789730000632924422227272707599541391875933002575977408110143468107573912833841794245250625522372355351213360791151960613116236483542310207512611149925338292006484935864539846449013518854037330037331916762186856790521760616063427149461630367064137730158727534747828712281836866455643222356190544946520223759831673302475931853250904075025706463995169191772890809321241185824776685431167835456513441783675547557677097715703701536878616958612285308290005694678186737688534065014367933952528501200638860042711615098368458180373442632679379903345845980485216906007256673030443052979959350054500947203357746371148653618828923189667962700701870141729780975936625068818146297332713204767630399163443197158956532262333726394484910243502789712976869838003513451883231016203711321214112482128553779442362930075148430854325482385563832126679780829346694418694892851239766001463795199597761799355000741711441076141924201373378693375143795045719806138405557984613708032393148522513283536870419549755511851714944832939146362781221802137882029858781155658260752666665841865682104747609742520923021429475389668757222623153017282013638756418980591938213752770650737858772651881076475958752954650174346158640612346408)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [212686865177167964631685059965526795949,49014356881255396434331011825848514300044799553465733345634030,2476109800747425235229465274243,49014356881254665148294461609654457060771202868395229235832754,261146573516760339553347520,3289468944876344299395628694266987531579891406592584077281935950800847,18554916981897254793003240806308420325017872339,649561485373487827235755832063880149168137998030137303,26946129900194294341786944658538988092787405592382099299285864379740252156,85080896363042316620231662709347739645,17850045772281191764137516571977727]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 25347861557273968776830360636582718299523541612067231738984998761904620439870191580632514851156544882852014704500161743902923405035180245164420447109463255934340646490773263436826822833538779193736032615508438183458930500995063319550234091571063050417026645951383069791987879077478912632107537815646323545753536094245669734399451401236280853515526080741070946711534985609924369011996710337405375259090973566046170827804327959916534013884689373300572190954976710073617653446532988499918415678337991692513528809452596202948692273544923456792499865454531475614431230054870278146725951517720431595349498880883451577018387345117466204992722125777830636825945683656295800457895731572485694396441034170893646181494229816863604874067173283036066531860286268952117304476276173529814942946666200085359840919352475345534416930841021873836083969825097833727038508862628056219177240990371768847004905421157458924228863085145082853145445473274057520203947129584989904428732061949488261116909087140840435487488470211096965513133974860213279269624780826833012653306509235386879176593817547122271089075337427628192687506038061445044618503201972636702497704810854968181233817954404114755670354536173190182649653162827192372585593346713115846618867518764956487247256674062145932035521518528014457254842272373533606793380345279445059840542060129021403284999798453155991677798087416875962660852163217368537672228364775403209269488427380495066727631016326741710413343320761019517358295981926793161498505599618337035550731396678237037546100074863192361043464566298302976008819264018390956082478897716403568140451032006066337903813881928858038852958009191942526221686222695736247919385639971769592739941466397243763224415700212622295065279865995830284613819260048851550875682834682228790360753783180141682884863393113792979243479635188481225891127810924474137028215627761787268490270464125464117449012659865157454794458284122600087962591407363195122755915331211991405505691018162767459738862416588107684082515574857097806163040409769798655168085214200269976626654421861019885660533817034259394154832222148990540936510351856998376063937479488549637669261956895084829289969835027770254007812192583900693553876307591747761217719958893521871237644560873070042109127454605279403538122824429472102647663677846033808406512502309509486551780133061411143153205535217132681167303478081948905135589001432073913178274990912569766701930348405270872201637604440117226986520640131032521920319848247848189745265512251631288540147619693663289270457851326681907508099581347255027664288300412431014970892686785361177076009625650439988028940057162904990585094014465169747593625205020423812055712223960658847834041644662293266534084619563841520987103268807739989879960567689376546527389948132040271184759575022591638198342566805775166802566392841)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [696981374102783342632902305183213308930188,335269940852241918129557872914810441944216592793921722,295005055755220153918580925,3367308141019678125708656044236,85077488393303639970873769544018356440,2179001769923538232430102604029,1128456109642968070948133144180795224760052674223073635,152332475609761617923697013,3050424501787622185336264354217,2746531349615425439522535238364538595232254374769326483932,170161143639377502841823888327006022114,421293563683656521060031772621154977247960746569470062550160566783]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 41988135741574679603794437047829460529308381889987579952477764627167687110294591632156468396416867681917173683292775847407347306797127298643710643472922482137702049573245405141634863773388415175101947755533917191266086307193180942073043600670034832244632836465248418663075917273823230049860528001770783921079088558362243414406623341577063407825639555070109573052086297121787683090304163213879440167518691016788098939517751173923013380480463332560435157854935956967610982143530859342878218068929166101481012366146048828699000481259826460718522192025133284755353549017815278989157237919295150164422167267710163593718633434598024064627073241610296737238415801259002557675001184325831230957730808337894567144976814454644788283245364162899211476824462287947745526737555719187781899497157692580864069058199224285255044338554744323092558850856573863930099709782553349079151970452082328177819645787503393539474834626904065243379398146667106529051705302452701653694967409784988274328212100534479819954915468685736174713960794615416280700979628364223641331477467291704645895475175260652986480804453223170644998045813166399966326341903371548964556244383928707670059368871392891108325092383026044838001535562330881729558009679969631058568601270504381602801995780285995153090159988669845819536564529980448968577482962126967572983716873705232496416697834755669874350193262116141881644220891163586006030878928558389401561427557635355714869142310472743420447256644601664722649785442383117876944966364963432536410700065075483047884647643762214635863756893759224285229515949015901088510063567071074195550059795107839600322287205429663972820633239789310812931971510969055783678515994407327848850908464854656227297763915120055866755871322419044281469520848477662139178951134276929937512342761131911100202146625181775236984774684699902728640073018428839036940007514229546593185603153504469964224718178272516472822721866353011878324329419143476225085859692565807979058308504545240842032461277440375950164073059035826151048558626007028193823039149189449254300546155295660657822642762798147560056084971202751394449410607575723249983851265722063379700169121701211308558207906662124585202752727081200039525753366861859999845071988061841002293372087059547264012492163036242712375770703631541218240477015859998959900900353334824633768547058861281516370791659485936852490228857870240385263870677113641376740363435991211875940693966093522435104288955177971351646019733631792867715363521875148961984330454532933447020644770336973914896934967918977960954413953428184660694709419225768895155655773931525419844234136135717457553568343692824849725779644642604310553715116552244887992213321409471153364224011429528837734138029690533188712697775980466762265152241256152123478271900718470531050719740144891684970685613480105782603256865378540429138485773272791036139733410072440452727935204808572873662)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [25714074034495517618541968242605374104589121000659999900756518,3050435389646270299072333769347,126291913704898454970292506001824082695,40926506364569425404012309321441601423945805261646,1725645590887574212929323394068919668038035983843514525265981256166226,213351479155282403686107757792408136536,696982703249649478249851419846925911845733,3783299521305104727055732304746,17606716251562299090001936396479414,36011359208764097850295,14136488680551811715617210374336997127632635329129315594930484241070746552,209001578364666094178636917542701849041007571870667650114488036296,461828554846790351815928778,1099418914305411901283685788644,25713951434852247812122856012463757743561345709037517695020005,146230577040490960002082851671205899243,127326345219225502208455972543687055914366826659035923200952512531750580941887241594629119]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1045209465633897871597889440104701462684753474621035322315208554520057718414592547490991617629990112691958892244080593238706973339200342896325129526317635442863334921193095991026980614278481774242798758892212214990239810354734345415951967007205965948573611968305351939526806086746955920982790948442293471081022598029668420747866909527154416110249027743851414570389414182773935395265289341254990480924459023138292239059150151461707933410587263116939974220683125222368566258345579143508124402214471748987714032672543955822526034894494749061164904321628015511679487811218923116909880353102178016732643003672287991918276545295332331158383353281567610033108052388349258298290096023134383682627950955678032601738442250085346618041483050112719582263972157026711028923353278763425320067859658086112668601361495182332630393907084559515417387955550748198663730846047822535107452848287861978727690540958101997365868052602974654034748697121159746595695589336134410860571939147629536973296433088119086226794755829702793074674665835646765111343280696379440485490608547280034191467638704962052062680004355707395931492200220100450134146610650817335500605245574048008980664502185287140876504253952308750867220507748180099093295275908617379065923040481439499043818219061123912573375721491093137658352874174423291211331233753795441724943579990801665672810773686325228683630246793439277089837050318937476194719000736926126961967482494012611302456042727350120474941581811241012345603484634555148309462181446079025705895221870914441015623388815609117693101259431524360048103060563297558656475046440719309536266803616400804055335874568789901342417386981475972938579650938033602975326410970129522236854048732683377002082770623347472037821458904960360780556183770416429671053914145807780118545775563386193222416360388367283372874986477624905566255036609404360980014464302384563721202000557955189494706529346206571514169443347718485828929104370472828234313890753376499734993651023180853061033042353077623998395352921880353036056568697144698276465449477409995370805233238176356101211385049807598136613583910295469065547731326870423646492893369696777402613163867706296683415241006664816478574806128124675682248052566378828945512314376071906149401317163914863298171867889261860462617324824246638357458769938320674282415274115607282007084257117126981588231034931353950118591836107080657996290450898976858929960742456251942069196312681834366483985458768842398552258490508373584240322338046626788593079534613080332389439815597824628686553213411005558453928832412665113630899197298605641673226292217499710268438030682738141514165587574776499804860614734835382892799345162367838300978348993569025196846907602453105043321430780477927464087367296317419432501417687178718434276875868397756803695966679329600607191359100389902214648467635198045612211364851364446241609272)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2535528504338870500986199632903,2535528497107098428905513708673,383164811722929348794729166348026256094925681733332376,25714074058445145083195386756748407368089313230719904144354767,978327375771208489804840253993532797290994594323628136308356759945568516420595199]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 5900728887391655561292944830205318864451910540568481519360028382917602795168839667869661874782945549083603410533568435701947100823733779936355685553412613203727426510355162945939265677278490555169110374537945213213773985079527622785177872833745724750984333547617909861558054868295595231992945754415294164966754349719522962993112697056231035193041385286400279360792194720632336318486592423932803842060106501304724993907050334083983131728793978068635376288470814033719394261250588573289846916007657508721105874680383080090539370707933783590437797301941828946844712759790982867284481366827926430204229710902943857644761346262067798123162875402241420885223841602199915009155432824255745172022618561329221060983481993062094095612171191691283730732031784222570001088029351563452166332466517889331686457867490634972045258934188886815811833903847259322962618959827152845945039251655988705346659815414078750371566712069146396818356262490479337512118350360747882417984175041370294423737549615365973478996654692089407784142313664472356421839340770545720096050033765934250774801541230763707337828438221294622064892728596161207894755883810580937781468638169690649634567670268534153223485565782798538705017497126215949082716623267362049607161299571567732708643575964665857158103289526001636484829176005204058209987105459765146834582936772281064749128104301374511128918059011162528277760921221692499161348339797479371315629985245924087066500787239927427938582703279922335401910661204164972578761956391916421842747702451262366717134776584478708914680722589352977398282327331630706044951066975670544165140977348180691642109198201017244003007380866531131219670364084929544928437499543229546802893523145881108584521293651475299331340985548405566587683681526678510349270715420571429930912529940825090679624324305269841167759356962827424545167125237965527637013065007475421001100269318457345471469830988841788217495014062127166507319365945729102419867283196713098270464510319389939582616465940743925740355874713945272254781337570201063132759158903155622697396012758168823171615540894008453754452916329560843642136500115350257418663123643504208897470382385395566223266155721794119702720131682617696448222580678665917781459569339382094611816386017169108291346167747696471697420877456864314920211712695677122510391440732124800578357737406751428037915589675243456635784374325569769993982482503524488123765411210156762104614711902550259639296247948192167499094547245542188848464702076851469443770864042958891789450215609145614547495854293518387379493898737727083937291046697753396954115667031878334236062858001570334749357630309859028063430448089153827573753736475495978682730866638449573093794340097672872864000810461856905749925074361075698051086519604371332285910432455456528935464530353)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [20770930606056988493135633035193920,46773048306010349611204927868273771663825431883613,1563861223294016124640725446977290912199368978334967620714467772788608,362036113960333584401042723736010265116022727608221134891581370327,25111349668255126994105063790215266103908605378861677899345893,25111349668255126458794620227835821767615519586368970381783029,93545829024892947787603506453420067813595066822651,355466149090480799595126640251331843555131949007054241048199360511]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 26268489773508932957464311584163790504216836669266005182695185770968506648693326299216194961267453169049089276564400491072174289860945345903760241733664529717414001344568729143538727213042837294649777145304653401839698736526757326179119062503357017324252784587894958251859769022654668911569984278514225543176397110045703360291514298900718032651166327352219971369403421293140829107106253385298497782373155069842682150792586238219252753061674168183134208547273350635757864648301679800441120192683698282956162529443766781667251751671125117469535000148656165519069461481737576710534963066459395749887466092011194939754066102677914633195106899445341416325732692462324952341366304039505253589888784296075978874284183492760080551812582196586097685382227941848901018260642300863077875259976024232595044065319197947501065422654850385497615811446241270495922936877973463499414013538212322494808689080199842647712371182650526572351906302355914063126549540068563027714713545426180528262688584923776674842784556136432228677860805512017684962228559383149275984479586695671323777819280707508641947767391447108416827142070993642133349887767223788606985014451219710284684815792356251737356634403330618346706352926562853051152610851987782151487922152524712257867541337621615847994614259776485531303010092582541866568118240291395888900873205468173602521898203113807760520276140593793967858550675862440008859221230455767095484769819443566860328989566948351882755960938079450928864004108129050629212254101700081765646761390936402278677191913291556276083446002140130711778995683577194621611626792082992215562951053170612955176148740525909684316916243877660870129601904386362032587514377191286427903368531223925512445347648745641293138738916824310766507850557883862262556508567193296715820478677038497483182837898661721023136286535885806852653602622616302120881910906303634160128072451219662271174251410557344191168519835885090424142747241068979229822998460780460693634434166475759745562571103717445174167859115206260697744892412263234881060444721385344608051056493732132502674031338015857128368320402856154774597437690187187413429340304198490668768661059975896450550172787135791124730632450596267758186064518131735617271828385219643097497826148038193576946355170972378177973955707851144191709897290284981676070287467477138854246180371012688335473775845222725869781677606896014737377886436226842326132754152290410084458435138158647570193873392472903739039639515253504517952910193262089758415501124979260519789036271565989750783237126998575403826023551200228897526742392199579711008679812581640388803604213431826929232564192092492764252490299767040040844700818148936078136707789041978516540631103915120939168592345180236433815324316185500491376601942505279518756124569680088541337081840999464297214836452486383897188734973757)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [4995911421456228687013221352715034835590508765,4995911421456228687013221352715028238520742110,5397390190512850281292538990603061078788600032,4995911440066394252990079347963149551623663841,4995911421456228687013221352715045830706786533,5575796152101095266424824736784247970836443560,10927974999748444820393397122219854732271743402,380171656369686548653989529457953688023447954935706103,622643913547891545466201912911222407264316549115605503]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1633017240707657245945359406683971224169212541663263375737446644174595364073718884041716346714826850125459660099648012051806377471687276604228521726965039152949912370413823139614882768123912582043782676383369654083397446376724075812946783280072925465265865824696409361660868945279458985139890444535759257938843710959894685332101336039804605833867680003947977232142522226780318285431431137687582112188224614304853853558317260019197279727549866776747269983085503686249770549041442332761205208377017581753617695946850439149637524831317098491249111203107776715873601123123739061753098780380755691935970363823588498382121167115409847030082896452103411789941239357152667017100640769226274797388421269061772573037400209816849080872435971308194135312582711344240383941134912645468841526143572424026706177607811037985210519668788366973729333322462298978101725277699777835628856105821806189736296653661464588700958527086896701223641004123276727331177221651808727557792512278967485210902278450526599407316529708279670823189726004566311380486880132000435205303122049497758799959917588775649150577418169067039710228868537722014494968699417451570869446763218673618432698597138489796647518371665017775285675843174300568006400754731076922843550160871842830319119488015639279022552291923966477735909698331919445743213471405748177236674650589187522334152442212540176644466608757610329075827264759282915359898316970863612113184091536237692971452661686917601737576605553122351824828971886527362309922633131590721560607146349046667092068969032611754399275819463361978931454734342308349543661301839428224441453245848512112482455760388344563196115445186746724777388850705773156877526667007732080922170382228411101902568811610493893668170394984129730346897649210948627756890292947098168432983335616906852345312451837278090090307011416755352576564098422402062188989317143536950934748689134155091988331950929467714576430582954392928619413913013510202833820725362929260354072497414551705361495592485329349992521087360861213311650002650602651441639736474701835764060270217932049238460947182173185021065353923257233182761660878897056577809473426409165410066359168900427670234632063285829730860558960505289041617286624450686992146545972536675876648352857586610485284823333160514468198165966363022692365743600546362457348461257936010803483631239618944722864984398198346179944096362935752017295120347339873004786568541492827290103886700423665142231478203815015011412617403580374916438734028110762740331755838862193481633088810339379572867509219633381954088934454324496336193009897924168714812016220941407976924732935408952423280698523709466607740360508041857975654848530229233423277323205629761181795376387387940440051742920753588193333609287445178786016108083728913791472795781483758036354994765883661283114395932904900649364989)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [609852468439481040895168622157594341339702]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 55 s49 29184 (Replay.Compact.unpack 55 29184 320710288057415406923113267808955819026839476882608501991080242079284503561750032472893012781040098126441001876773915051826613809508150204100202293555739060889274216674274396197782435526194608259814960261699498111139211233564109693216414607379742064991247574407416724059894316975113993746963753312425813809397)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5193564509135351078617145562898432 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29238
  rw [show get s50 29238 = 5193564509135351078617145562898432 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have bit9 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (5193564509135351078617145562898432 : Nat).testBit i → i=13 ∨ i=18 ∨ i=40 ∨ i=44 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=68 ∨ i=100 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5193564509135351078617145562898432 : Nat) < 2^k := lt_of_lt_of_le (show (5193564509135351078617145562898432 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5193564509135351078617145562898432 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=40 ∨ i.val=44 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=68 ∨ i.val=100 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
