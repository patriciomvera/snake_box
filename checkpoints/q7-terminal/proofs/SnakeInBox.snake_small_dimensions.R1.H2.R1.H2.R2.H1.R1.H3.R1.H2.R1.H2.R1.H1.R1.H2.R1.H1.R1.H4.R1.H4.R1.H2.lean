import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,151735020720131,46182978195460,151736094461957,81369497767942,310099059052551,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,393665164447762,340889143185427,393665701318676,464034445496341,393666775060502,464035519238167,46981746712,49129230361,62014132250,49129426971,62014328860,62014591005,278079800105610851337310238,389272487235615,406864673280032,512417789546529,406866820894754,406864672362531,512422084644900,512417788629029,138551619981350,107764756484135,244104736247848,103365636231209,244108494344234,244104198328363,389274098044972,420060960624685,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,138553229807669,406868431835190,420063108370487,406868430917688,543208410681401,420062571368506,420062570451003,3268289863133344099724308058172,55572860989,58794086462,63089053759,58794152000,63089119297,63089512514,282920816622902522117689411,239715280654404,239718501879877,239714204815430,459650896138311,486040249208904,521224621297737,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,244117085327440,459651433074769,490438295785554,525622667874387,459651431239764,490437758652501,525622130741334,525626425970775,490437756817496,525622128906329,208932176760922,204533591281755,490441517404252,552014168559709,486042931925086,512434434576479,525629111111776,543221297156193,512434433658978,508035313406051,525628573192292,244120844341349,525630184984678,521231601340519,521231599505512,525629647851625,525629646016618,516831405510763,31947657324,33021399149,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,22281818233,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113222611085,274909317206158,274909315633295,257312834621584,556419732115601,547622564302994,547622563254419,556418657849492,556418657325205,556418656276630,538822176313495,538817880297624,279308438048921,266113760596122,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,543220759761059,279309511921828,274910928015525,274910927491238,274910926442663,279308972953768,270508584964265,270504289996970,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,552017925607602,552013630640307,3723878398533908750322635641013,398064284766395,398065358508225,468440545136839,30506893365331175986269552153202891,454574999821002989960433869,468433028944083,36011917996005155180759,345287726633181,111413072094,102286266591,3773396000105323967916475683040,25475914766627096899847914417197281,36750057930947762262245,86176993511,468434102685933,111950074094,102285480175,3496097431895766654288593293552,32470161148251430588658,308312981921943310526550259,295005647095979992025796852,696981373615926283982748220930853237166326,1938453072505124126963317885607733932200184,250568889313218673551303019961871634684,236971304111765484544889085,3723878398533872666546276143358,3723878398533872686337485443327,249909873983393047769216939650610630913,101210689794,33207976841616005435653,3723878398533818651938318455046,10151837178515426547203820084023100074241556497272212721938,2828570663971066132,5296942202943338334030453641775992195337940365553537028392,112486027561,101211738410,3733781915305948501027127824683,11151728447728343269381988608708802159084147000,28558900489821163078034899139006777,3486193907448872443835126157627,3477198968457204028,20284875877634163164006128634532162,2069153403848387370242970064074012760346948,110875087173,94768959814,85080165988320244103218655056420966730,3723986006510153318634271969616,27747505070471363116819264557584722,27747901236672704834013159349850451,3763492480381300689674971222356,2816385695874967195155961347039663060057399672686077533884645681580906556735394149,3763562598521722343127789736295,138852468925220766119874323716672135773411310473586,9635081741675012652509463250785587821897585131,3068247042122819818170221443249447452066196139522154977632546909520552793119429119]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 48277665112651421397867717947244851505914298895551087562656986622338922710896189281406007751848214706609947270035751412036792253561348042165331102423018173700780520576205292977302447785242396864083466147663867552587849383773654046821576469180416347329273504246834854177601383500026216607153980681587187829067066137071095562718742520113617207155880601527332189116038106357448993165442068115225453444438963193797544250758755071659204093569353096894683750297602873926064934819962580349036524128819133142603035486086087691312819850554135333046422149177052283050441572945930047075339411071051888666378834887296738408878702444459116180196327732864035306518809576147942065531714595864072017401092223606194774672584769964119910465285747343850459571904118634641756881143846548732823207680406426165083678195536989761122478334336316219525223868330001412272627152830021458332800825216174506718860895342675566108641697076422509879379584633081147559370424008776167907081030857485792147116457523886787771461849345737180331983679037299070098110345102327325771006524661258278456555270131635447566183437582752891672175596574091932203412553141946407395597341046777957620706929030110574541246816500556662526919082367061310835258850366754368102912192458067694722088868403341818787167136392912753392081472327908075620773156149398815726548289568705815978774917180609190520214149694901792903803759333363332168189072759855810592268168269607245154017202827987493053163760878098951360921305731865784854693630769082289431147225189830789462638785542942526602275179084246215644523891974888744604090466831955283640634728938030267753581974994300644924729653121992492825366347303085108756259850252811758022971937262303337423977720968212401577024523086514220349887877313745032036536888350259987685082302042474688071270733540123493451195673692057888269794367929125654431645953740788948672033330494362825981926711706183292122008695195304302489533885848164178360457361512521880977055781826722989167314707159307563849763726440102740691924226459415696844502211845985320679988138530936218485574065670367268412513736764858959549626547462115417767786202505457096844802943544456160201838609652004706685246543867531772610698479506977233938303859301212158893294079522970250123896809384647008229248680833796761852729339400694040823531262092986458480390292960711291757290261077631529832193907172447361716672425769769331853259207257109415933649094761288083966078285171902680218872150289911653290993529488212253967139478656687765738796153429998165207173033365462348869250171737870084599032790112803609130735951364211320135811275749509132893604752225312464801115155449068449744137967264036158326582655889605503753701651741999665652435209699839222145916753704191623685251826683390858869766083415701571926761061765154299659728953293155260734728362443733281740742916974613927406056308094980228949241647048030716160368433104414982073799068935263048344721372826734587744659476990347271774788060224397193358482728349170999933948186469986926667594102856894059187448621161975918919200912114946423762507045265396564017761614941656243165488661111261566148729804942871747612208742003455323214476384944135071624750769022813745136108996593094699033866789088326112748407862377111122342972396424469861013400653320560433141845720418131250043745421258976154646925320956067643037314623215508710152022265004290444742472807819987136677867567143008267850211381044890352422881109363147350416278364234478595078917085337925527352329538707514350752977829223441531077281944478926187966893046234355223272557046016055446771954412926687254058630051772847037535783429347658591494439916922430608216689330820953404615789734206497619970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9501211932943145582610661280937243119761986103,32470107067667943395897,30506972598331164416485742591906368,3909597323735077441,3723985993964926163634930586179,3909592900726428229,3773395996563080669823899800135,696981372966780231897218115868670189933130,696982703574168056091517481936670884893262,1911606726309908463647973577300,128623295813567179870875692030694344934688121721432,228513693621092714221638425,2738401896146441023,36749247256602929566530,162183665868291610893845926274540933967,637613710915756868315705765772801702412588428198056878,2416716486811801264502432109493,4110115687248704104596461589430,637615174067818147227969140173877003408161178687935465,2179001770811017834515887461354,2228558062140731386156382589931,10036495151924844485931752929312022622586770431]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11452975483843092566232840798104647243680013793904664965424439386793367391430224907720577527130664302625233446215323849763632818688125563495702659525285073438287739927212355623899502830224545614940595907741644236332266574040339392011212858757742015289392284929083738621361515031353490692750891259700613673651613678820550077382105113399018849657161945901593973773024392165142319616218103987632654844960591038955558175074637078925567891907085404547296588125457690982877949455383984064970101018971757858054672882393427829924699487602994622041637801112038931995600407619531663878379551804036459980050847409643873988003167679852715030251358356490753433466419507834526061168769471949234055118378341537676924632843885599547912206478792219229137772859534245981557356572227287182984570785294508982959334801984985433209487768800083511109294627315184375237895728131607647848764607617702106385892039694169152760298562581699208498771431650791093544148054900568497607709588121762034308911381074522260001697840053638499699568895827073723712757362207005903098046343385437069577839528065355938529215630029700573311062653042289740797936384220458829135146902217280064257166990205848159899123724162351143534271625790656707127990288733356890521572859197753529143152018548698861179759540204184511897847392077740964448703332398531370907358917642026361917319812331628399559826397001626663352415265623651468484610046067797709893373755963589900644502870179311094124593730623367529893144912703214208042203353173704625456423512207829238359208898791919279102303403589657661951856727815797707877265094415777892941941588082747046140763811964868365096730267544067561577508000933372897209953584577054934003312170737456727666232942193248652838799301458905123939254224535006049282666465161233360431543620023292154155950175371375504784344582895977503354843405986350800608053423900433219636440161938617795665492542880175476546451361028732774954323430738891210849033791754861774166272277802060151248786703662543867650761436139246374979939226493629459374878253016818072176588995059025826149975997960697430494734552234793559169798171396667795605780807066382745711906116908642192410515835763477522016807830327296615142648301621700519908823279699080204819419500386083869056917184401368480510960315147709962324137666463118466249711559438998855931763999936509174906879739097043757652071847707424160533303577942415823847501210643835045510826865861861288220049663411699988127393342717383518343254649737401972134983259709566774958929036870769823326388296478524511420397463941984396082976167201842329121260513510472710909099650585956635757540117950046276650704046312892886939964695857249167629418175090209072831473326247485730852611446199313828402348154156992646280259596050060722371487851441784660665027600383166752824381122060242144108975889763416250539373371277611473161190925642176853967980)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309521907741522755330184192,10385811967347694962967165753136250,2466237714718169757560147809403,257530126738967899341624524,2535602259293131206185735328973,637615174067818131941847188647344465014379985463973133,2468265072335000847,637613710826493983867786713741814183174329702004725053,3855294611787322686,28558900489820572764194748492453184,301055737060873274921719106,114097165640,2828570663970149705,379621450422038109478524244,3369037809532736853,2179001770663443881926211048878,2179001770368223919152820295088,77833704934876083767173285623480508156992568071667,301053965867111659818980852,15701080466898469750490552977838876906268628479]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 366605263048513956180358918180718134273768734369710650046382880625081616282615644347757636031758960644131465641950784407465772652613451198995152631593464390904405294911468276501411519035166693123112158966669256021227809696488528467043310922668137882942222357514915301011876852093550112409115891865653648963013390546931443061898277308696454515537123449383733563467362154866321166072218382187450374282129032217020195156646142952554378236162399302699189030620192255312059820932771935143142135092642810822210885655614264117947337918182650758490396570787204439219848433496539199756610583660092653069024043356394269925056865849400952263544616753474236980891095970080239072525133041713098949753306074020660036324412846922542104540813771988758953346733722392306073729242784502767209292275482417078588231277616368880500819054644533622085846529712703528720403999169187125559675437667081844380928171556270006777299418282481937900610340424464302420825186422306359943426923873747493759443236594638414698004535500879871629032925566906434850138121001653749351427149187244943536573315274870283738652860263186666229766556509843709664946459393462350291151470359600877315661875934774939323551228541828276118703968790347078932872187246983261185904365745379146523719779155171995534394144841451463869045512902439473290583631575360485773978154283191079165129795770679391629539361520145417342076404420146140288022108387965858640942171371076981964959365224896881334820546894436131903249938281090554558511269573157892875406904436342188035954896709284789868392497606385711741168858925886044933655540007650795420767471847382415338969026532822869257661989298461651585528073998553001095055195770552616461981004422502565562433281029193967560052757101119918160072430637914730022259902160467464158925913963136257981369693545397845217907987853199118798581274431470919203006008436335765401611972250209796644992730899815880547670536631153727193856252787365372760926245576912525702487619762319338946680402042796376836460662900088285846471150442180489365328397474913751721776682583897990018612456786452114354565492485586551195240008062849958408841429059023380903768930245175787288178722562490102019940023859669537921655848709839316459083440465512516474184515442212598836483640159702845931499343781144149743403855541376613570474522010891021553246570672386506071002500325057869818489886972154424265633331999099406497002614784392861775484648476041271254636541630019026821161514888476028938090435201263508488816405693208225407627724808789463858854134712815491482386761413392013019083614179652493172821127390516960950827972635192657850343284812759296562459174776005865192241044924231766809910039446235153598569382141537081255160990601999236618261833919003378550096753527549820813738673147683681523307044252876494081717263615308100785216315337379786836557822)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9501184684432953236859973521065846636536043050,25962752096817538851023880478266924,295005647204097169408267826,168166895819336577707059427723957769901,33207976830610420045488,249912470448734965240088564069044623037,30992789678531565498054730271528640,567352831907524,39195907784,29517817253581004347081,29517817271173190391498,29517817271175069603531,324003336069786156507731660,30108185121534821668557,30108185147923100735182,3134852824983639760,3711348761659152082,3711348765417248468,336089347386791491111818965,336094070185633119124133590,26861305980577678694103,31584104822205959608024,31584104822205691008729,340930363327552033328273114,340930363831955191593768667,32173968282603196323548,32174472690159777060573,32174472690159508330206,33649960036470056163039,33650104151658132018912,4143711926126647010,4215751927441757924,4215778315720824550,4215778316257695464,120960507811561,129756600833770,402469848454891,411265941477100,398071264024301,411266478348014,402469310535407,411265403557616,27452034198080779261681,33650536567599693698802,3855534333513406196,4143764709665117942,48701314078768254818040,4215848693592889082,200134472865531,472847183615740,481643276637949,468448598136574,472846644647679,235322603575040,508035851196161,516832481089282,4215875087778289412,20771713134087215073809799312283399,2047375332365407694500056957029581749098249,30992789678531565876379095108884234,409780054101425289357420254657293197710269591913970611604080695063,93547479530522019664624067250888598668719336363803,109264082716,38223563444901229500190,2069153403604909313644324564816465576990496,2535609513438380711120368277281,2476177509891185314930331719463,2535609505025602480425011156777,2386981745581888718978416482094,10883961595050997543516239848597647362413991727,27747505066844585657975389919942448,27747505070471363116819277444060977,5983584019814269177001925587512686784422722085001184581482,101211412331,401547308104056527483254398257075869583623388062014794423483144064,49017005383795962827627386633147289698786553610229929981253509,111411238790,102284433287,5709469946223156043013043959928746906203985819,609134273763230,101557443197612856434628511,12488896484581893238355989401732141638922409888,1386501389867807833770565565330482890155916598115437568615097501714981215993124707674387848594973575263472434474812062426660448901119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 66688107361220076395661217664104956142503328281662505339204360299411289183314353645854877057196825319873303093840250708773794380270796905916720686851362013706681469483791089683998742180599864145060190185987832295065106082325471060756543887431090669598169120445288632674267058030879640011984030565800314259918356760974785443834179508314296993083795671676981655505780862511126380268024165277225603247318184350971888587427781280880444124872084865811099712986155079344079102230852542721942746801920937168274807313114711181439387497959107113500293601150390756549571120466330091397226418181821426740698686635707490563495847197743070996709322314057761674831179749638884660454757429897172058004321500235099495495625189050591391494029573685180658989397096461600009482627532413017154831486289771393991259441443418098615293535639774321643522325919974635494250781065814600536047932945778502889292314289989132800571026924384622144304533382170130505933135543583692518486313082384810908493097939877706396385858205913816683020149826287755358550395429084845456973112741187808761526305335183022371769880053889248095927021407503407619838178663575625458020193545131573741861057049058892324547646098588832652738997244177433670615899306600598971071106866643651020080752065226260566925594720344014064952133060864471882405124486261531920515446522830828341704628948515703401247965769327042980277272141108475341046306303676526280627534346609343869144277329016371430791775301945611228599559776869578180084324831653821785645353051591830200443272704463109276453976851329237418136082638486282323466245120818380245307230026051540898950675350761724638591945196957920941568978653442523387155000250493777580170298849228555781383946063814601312151602289625774158704118412400061944536010704018535218037433652071321112983043288389527415549863081053742863279110088879377367806022615168562517024867463210711359384652569745186392812222714167593114588456278414228680140591792996317255908367294448673806271979464203357263863578927334677045187247530276650382526311604463591851246035323856139331061768805179916424492439589305860378605798799609238260070586755106457054196740966958750470890792957001603912140028259348694966300364375232187173432199969274177526336841597866332711255376078547302620636012349714161751825706926130724388405975319495097185812776059577451816231840753723936581582429454752608297573061914032012316953739217819392590580323577632937254322761443404867670290660078602224231470204030703124455140616464517853080715657736942975516273038764811731220236391408650031201696888481970547319999358249523440754215981079386593330113017437598158634373834308110730341029234681694480282750724534228439158338312852555697143951058129140445531544018930795494462375401122825342570379055972202185685191542726792331332139977848396871318059865706846084010106916610156122126089549936999053730215038555315021332016427565291662230225066236167431323508418864243541320121229187397008585817610281279262478663881885742894091666638506616888958276811949407801155518937545846069660860)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4060585995976298829747195680803,4035508973682333732,5983521163551850893088021960002279249761483698025141803097,37635699906033354152027,92082575453,401545901518178664797102093801241101455323151924620448239278528777,30830530399283615123786941785872651,32027385062549857802509,2416692306082340262381890443534,401547308005922915609028469653418803095437999680149415916705585536,301058098604396090381244801,1393966071681323238699775541481266995042696,2466271564641497293737410828682,20771713129250330392972684065053070,3773381483992414502928971340178,3050424501049752422387882793363,2466271564641623431916009691540,419653684047074223209553838654693453721373265296306092198428023201,301058098604371898172447138,2535609513438380746304740891043,1742411225127921295512067485150292010080677,233964330687431858985564340729952639404,233964330370480523301738883669832735152,1053684231557187482710744384303324632987428853398772150,15701586729957516055235879794950007807728589241,123848300502514511403105030021431283746047832717035227068171723844874577966250028305619430,51428246223550611850893645683633413682746715433408376897149437,957903260253080336708524346424441867605241225591659007]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8056059567976184133801102538479631754342380676899027274578176828198212752939345314138348409391299935071622059170982242119833347802964298428403308680930703306109074708113897434417840934694816186783141299319202922219586410358483123415997870802605214424371111156954874444888131781307818553045022433294896253164869821105813226614149242604283206682897539939602490725644888804979526290000369761244823219083787421343233555768230851983633426850836670797693063575698890138262036100550760573359234675415429046302133574863190524275661426609530380618179195562950883792244679167240671426783188725174324979232205814153548120067537986709415029273106652933519332131696543443297336278245767474405015846120599978700569447493454332124128327585029810266034922060722114383925891337986828605763597945648698924741634365148214602161345590908367632433534905089437833931400130202268355326657181932935353452075249307346229336403310010041175476671409253953862064158436696769352075938437634339095745649320332520178840035207805875996405025915464984544309338105456149779945033995374773386168355426046858373848495332929183127536196944280706362087941919998739044889742021414696648360279956073984980396496781002612303077955751611132394584680163909161010382722801920836262104313388689164356746999085042606621613879156581349912178534783729315660928048969372722580254039998891001138863820366228969428344953342292224636940561377310460298434712534742723766972113245260915501225239026342288343641326399584242374861143085048214496572909426313414307886870649009956394331276662302551313439897439025825351749310077244230470916690975309320116507116462998883992981234365750985776289141651207904651146343881917489056908010973497148723356694702816750770159133896825913339632599394110313719677136983570215289243792841384477891864123266011215286889015915917578973694773675488430490782001412108726804253484138452577893917049221680462041499088667177598454732909546765279466524318754120150581649811275583417497895793761923529291892031437102134945521753182239971530353390714740934875108538118072369793190369801689094905024004100277085520001537504029394333679361092776682360268347474316613723817171597503565683925680415633410635753992253559424121360148375595216082031075944245604795158072284931572862804349398986788968331937729943637413723826534639574909562330941105944314106057833812094662889421177266086895340694357304390980178936438187388538856253587321588326258747963832111392660940595571333806832617437296893941188357768838408444843220228689953464342515012152043680343314726276206869307401861889592788037531977050796944702568471499618113424376148307310797925471723700158614928336525230303952373962214695592201681963054134338104193463320336574227620899989235630944043065802410534172982713949480019301512103873011353563555755966369894645944019537267008056333821)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [301058541002038669656857197,526612685599139341585849915931882575755962153122597039499470707324,1938453072505124126963317885607733932497533,8631760271732880990658942885372081379583682327806309341840,3763492480381030438512956447383,459410703171527897864084121,3763492480381300654490598873754,2069121502376488532259658396730630276782747,3723985993964926137246651521853,3169357424292756897252252851006,8631972789051608322764595488724853165201670619470664571713,2525699947904613748608421698371,11374692338253528000999674354067571808320527180,10385851615283155049269660640615249,393640733711187,3224852227480263509,49016833681418294042614995702303367458015074537277638150888412,341071498133640073156497521960715088869601622432002396093884493337729055857648,3723985993964926137246651522033,6130727549039616444115040605605115297111818186767572179962,90989227178974555112199540593337189197978303699967]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1333488541374850253562866180230254765251798831396636689767205825932382830020996320222722093056976901252987111903981295365695183521229684429880443871013859803138494014049066016565638166691313853270780193402102043973919254549750939908911150393035388291459095119007892306749494623289464143604048289206636256070006705016285472926404091392472492889863531420526055937170392022597522813594943065056183685287249112432631400465750044453965528599100701982389020513730427636646994761679705834530909974368648927282154354612789334472291787454019057073864591879991337317725005671848043449850777401683256253911849010526714260521186375601750730670122557515797482918673975853255197419441289745350159573610110360189940364788289750782683138053302142171750297914485143750909274349801246258013145749353368044198849016220369572588741286700092288824085875541399120808239526072694113645548523805732264358993346369527123096023786915048161731999629562131031983839198132683423531693269214941771928232665563017438350096815469586265706200424911894556810049071013138167210624223335830768766693330778806611863794736142248001276190893441744667689270869792473926853308371906877795653137416942257545883185354132210661801862506377277927801381134803472076368444585131994526758458399331287192393504134886934713879049798935978012062519243960614052040991018327356536777378755615500857741913587810144457217531147695127032165307237376372225518933132789494912490813440400686122577358643985166149547455062490789933485831272486354781356646844639884142448074565337749842613401212735954712430004015830881468806753655224130598471618345284208206467801525005465521734242427677808329497863646110735982958609311314261137412319859493642699292093796452720248004278661365029361637786334289591574723575475230065545772817589486913871824499560714626927655707399559304442738222094909815033864112733681101552787507066892597783971171556883144136982462784826559979565824008738275143040752800986244898542118209056077536694796156057793645741102683607021951267499933270550509605156734622311442890157199585026631848955997835106792776320659027882327045539618934670377772940394477739248125836679631678888281460135731489123775042163119976302888626792673843747090940747725050929491336899924013543268862843631443046791164612621549541421423515577687372961399256478502210521917847012552181000511745067282258480209557404163845975259796753701383903021862663124218682840764852077730892105214697153751167892751986119479574454998047558723972306446907872227966503790672049516950420915497224942918330971494915473649627675203701564946987247221483702115747411828725424233906414620176426038392682315779002264787457889423258204804564512285585154600337174659012647211940758414426776575384465138330988823921349070077697469922579832396957004008297905658149282660513967527890640943188504)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [19554352559233979247999911381572628,36011990053599193242647,547623098326040,3773395996563116707417011788830,3981650504696470707,275160580959274943604685319674409393333,3289510102780224317890552686802597449372259199078720085374726721576162,2476113429001218344078231379181,251482546378110312668208366,272039746142385536235871492,113023687941,3496097431305398786334775844102,218036108144396020681719056144184383930064440574859489677354201175021692361992,468448596139273,3289510102780224317890552686802610742382463035430197996745890328026456,2416686261453242209024809803097,36749967902938632199533,2846466286233034097,8311318755054074335766744725749437791873712434007538982695887687429373563750097505746297876454911]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 16340910052477223496090210317427403774082406620629335161809213619534986439450497953385897517382586902255817282063742183657203451186523045843656850180631423858866035192020634934206291449549624245065265605726940778658959114874336313814022839821086651901267144550637392484025234663973813249332862150150011491491214413549760211215280468557440875703352061437646745732572438593261797574047430722513222375035651701381240052877987456643694251445754617688686395567459934106683209729797652688893427636692012535851028473910687783935816644429393306621377109373854782175020945906184192024654011023610863316186250009229251905955800023589585140114432215405912724849612583213859086232388768552829068737829130985351817817034013687269141549437526344327807462035961006862382628907956580331191400749156076603951945982160725675862739576709320454479170777704796598983428630472943994000264813889083132598283997994003843477142706930963177524472040663786970819200108914440951011776702839786455268589796790418356106063817906889426275846725802507990281799550526095119872110660209727821706122058760704834685155222732831456462624033337192888476670450709733615810258570264510186888857215082434096174146786638889451797323564533617232399972140720385295814124025133412211563419071832769394949693966542665511290356646492064979144296013176420951946583175472503523305408418834856948122334381064962277069140830860468289705558439087812533632293316875787845996805849257437791375294127302665215556512516813048723418341795515664625399938712254077050587160638948310928442935536939958069642821049297690299343799421758858427494893826073753694714397075908951303839403219424132523496758803950806548938081681130538619529762906972149991296557910602061791305133781902531285061679741214986503568227916351864540380125687280794007423128510130711180425408459707703941464360006000138570894081415177952850938272892507287269821116959811844542883428366860185059131357771897759405222152166094466912051042540093194802398250148738894973487501470702970451721634510996413398117437470901442445122156967946597334638691914277255747078375964822490731372436436153186202876974634852853170571356624285668127613666120426684484198410636855369923815890763363490227661032547511059180925402728161159289257609368629750022961690595868852270464931426011906840206372257051769660473913536999846463097557711635399307884053607796714365443918292192189953309980162046148571601895468561320566272815979283636230682775760301419905546127927938421915493328740509460739365039412018261673658694702680757952922307866385006711590639668201945020762623022657707150829092251767797281561479768794491424644760110346426627084962289269793520511770900408451625706495903606583236894335912688997400276888763831446415467307402179975999643138989496641491265599747645452714986248631874429619384764329712085555986333935077409)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [94766931468,36750256177291491483187,110337498676,102821306001,3793203032468739777818262511250,696982703330798930958641585321491863445140,25476885445823421776092824539733661,138859159774919820159443671214320273509940840898217,696982703574227489305465317472948042210993,2109658994280714175353414524598,1388496958548881500465190639003944322735802,49016833681418294042762008984143642698375171389562152301273069,1355847135182857142898348645723139230048249,1845483487052998221843032258166731392236849836016345270726417205435101639311007741,766338759793944221771848442215714551283677169766244351]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 788989273531563853144012054797752803756618135823306188260494336987050363493453655323235408257431811905048848457870262217761544765757220113652232176122712280916637049752510764079254371008794357677210348826452703908133133605572279890736040151730006829224946457015524228505517187799684314722157842355310571526198442733183247623943299221831350262789882209290935573290027899199153819735404701625476323752725490082901284011747618332293980547234943927836780959552036901505957818037366704298571301770111507760009982093498970921814016253576191189797274935727650587823432701143324285673634172186991802314924364246445091465855358311098341928892422683590629700092320289313616964687247433154848905043741912210302182023358967050661394360341553702187198429594182739346122812880651824183056812440364862625569838179083867193084927302587445807700027139711791877780368783876155658253939251053196690441685993103670528200659690926232929207346164200629957655290238915749245064970186454196710575593142697007931507146409251708242527671234729607119457471082208922280812133056976477600115207847014598080773003859760680958376946379793531018311863464553840285197077580970752583414027922694403756225493215434468571273734479863423077276553878027321631820978085139782535754736536378777400444726225180270461127627756045768011071265390574929673675571826753586500448431518070391773433088039136256194898807675889120603293808755787414738141880208784706707284729701344024482337129028676807485534238723122260204736331368323559831975905319070410853340760698217408532730615301038202955283258630617266976365312628975579321689985967471156493145208355524153925969416663225630510610900853083689804698897712770141766480747645033646203385442708765158222337207116577904946527413551413364565617902766921576388635091683905055376154436989443495100281003166858991576187073491072173442623066119533458686364449453244079156664887601636960600796099857870684761171072843169053078363534434527369737308329387138196678744224962703232135332821503141465071277978142166334969643637843584457781500824197364496186925876637318055980521153014120778847955800721566635614934543025781834273006249337645478307045414919134986367121365322870083089743110248141968137390602205926343605086212094120813064678354917765155429141884559981715750603600660404391511284737310932696644134061951178015771976345367386035330057712313068006474512648094772837919190601660117879008308314137641037915870423659681338449096031083493860565888428011005608015537709795683276642743134783627192915754256815125357142196659799930297155626649933049852330690753442456257661566518440326552138894489210012584069042408633531038826495952751511571695951189563650223961260882647254259149257254599225005401707127632380672336264073959407159251935316074641767422464885900450813)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5983500205251256596998900842566329035402230778469026275367,77833704934866114232696258289941956509505722949691,1181545458683631847794867300417477474164811,162848036724792751976406700563669360720,101553901350693110162792529,3723878398533872666537954484307,1334067067586125121252918882163395673890925,4248716608564269051576838267047,257530126901150262483525803,3405101791461777580,309522645683396082896183474,297427631472515647007334619,733411126521987719570601106359382673556769990349758876,4233764126655848861,4630230433353638302,226183040297103293705875584030911226942186035586147580377463176935758015046118,10750255127840348704413340459715547415325811181,44196019548652650344577975760580072926729326440854958840226301,5709649635920062211217244496248058459546231295]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 20755009864082836169996665541343140975265068828296823216554937105876214449969436845268435784830584640643641806122329351798667163546588633376934763655954121411327186210140899465462722950720140011723796176461012497488232471738675913597081490633493573852707266171223641744262218161503729507260407417351431021503021076165000142329392855454523285915101605119190018616830143908072501789198625694575810213487352070101964019934954692326870459625886351848489327028895023232314895727816555972816346509062698944679268621459955359607789409829065011497336476922164418064362895532261752264184585067766858303421522603500479757489542307379890762795093624256754368749225065886839275576843054812874990066140479138416033559357061564288383419618555370495272673524796045753522674714910222196751948886219553648518996455926437806328209833411849765814171775527774508870140322768822686942609290039923259686688537291322650122311487872263915083935269537079595046920388337846479608233881032681497887310569608002161642768218495116133437788260067645102006140924575938004096890903226084688953740454874175125839861153737895795338483256351535739174688916943102288567329373125740244555297589878178047097273725109195392216903731973805363599104161908701651698652043785352626470798416230261255876006767819975989435008256797093844335144188532351822117366431961637259388386866736524205556310979496751952115230677003321580845188379094464583805669742891969734624470173929280390108015350746306590709853025472506044199899386528870296403485438157928444826288624795886891328297183392343185586550353185377881090141262920986147003742047474596816188733162378334316214187107718019313673681307796605983814022111195951263085202987550941134432562836286844541079730410490278554641363738910428266152648612237714333644647156978033389749625940416210760468102448288073945538520298997756422461228426801693867447220733104101308368878096646420520205122691829599964092509792082039577755912288742810051341294294425206951562647715618817088307143743789858598679802288180376709385454523051249984262198703150553726251095811990711134037440682884597744606099594588178260837044229745586126877529468967401404722097819768432903707576778834252518467806063139598575411771760210609669742631404904331841233183454112268531768540553140908585867809649070882455525246738898237712862898340952435826201169166378532965729067437870527989751370400294997833417649977096544830541427070072752741279589477220479669477942508755341251288694022774201666282453631554233125799925422422887172884461452939645988007323781474947223767467092668489019642238359252168056745296646338971294770252935208975769862141355049991865468159215155011729588616355812013952161605738688312537979227362820642503468955530532525805028360981237060111040326541587975092820792608035450350510673993713907141349)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [297428516934245611226210906,295010370129103360006693468,3733781915305984529824146793053,309521907705489559727776351,110339334752,101210497633,110874174050,4110115682525797128192438313572,2386957563523451315283724345958,2535609509748563508814213522023,696979375635865440794415236090391373357672,102284239465,2337513710559841927693408281196,20284846161032871924516318848426607,115168027248,114632467058,309517775202462680950514291,2535609512109710710468713063029,37783526058004213342839,28558900489821458225909292165800568,114095858297,112486949498,3733781919438559667069225149052,169494257635361510844028435956245078653,3387146614605051960193750606462,20771415992205140432098727211344517,25962752021863400147132920974058119,261155133526665655663469192,95841591946,2535592583753909079911220322955,113021461132,102284042893,3783299521305122741461758976654,3783298311640982981925326922383,2416724951801295813707712209554,167502200840368185860295686196086317717,2900663432448320151,37339615071783410508443,233964330687431858985564340726730334879,77831965416829660966724715693754909689484329525920,2466273990020326953752115192482,30992789678531565876407676505531043,302259202013680962824381092,308312096280054001072415399,1911588588438081488895001273003,26947491522321658899104927133483089437223186584214952698495985333756666545,3289488712828334049208834997239712986317613109454533638913504401859258,1911605516498392870322781070021,301051014243997462827770566,30993433484732839216586597277999820,36750112053307322606286,2179001774795568617424694125263,37767629745695075166735886450064453771175550341390998394282709,308312834257920928134243031,30506001942105612290022095569298136,3763488853161065929439659827931,301051014243997454774674140,28272909954656745228777516976565249635787918005241073296736966388128064228,110876402405,82955903718,309522645737434884141359847,110338548456,3441099793833665257,3333000191993848556,4558164037853520621,86177915631,309521021829358088429118192,2900667845796963057,111946932978,111947719417,115708044026,116243079931,4594091676042863356,3441099793833468669,543216461882110,268413411711560621195207424,305890702523649436389352193,538817878434562,2139414284149948771611616125702,309522645665377284733543175,538809288499976,4053725690921362188,101210301197,3733769825604958437173826888463,20203419379522542775383481527214868,2828601454055203605,2079929089491877701312470164248,3060342529211794655077980971801,393664624468762,372358007887384040822154012,2047372673909416101696358834950747172676383,3477168178373075744,3477168178370847521,4630195248981484322,272039746142106232361493290,115170386731,3981650504697389868,3723869932510838033847187841838,84567302962,3060335275214119078536250467123,110873256756,2822616937747872391401367610166,305885389230775280165593912,3733781915305984538622387299129,646599390632283280168765286973482695849559587313132361,18554916981897254793004451798469615983517803338,309521760131528172884665163,4120019207563023184390914057036,30505942512520507894589773817062221,547622561391438,305894982708713084797330255,30505942512520507606339600282035024,4053730104537195345,2525703575124884535462131934035,36601799413621196596053,295009779743183624014013270,309521021829358072054555481,116241769306,30993433484724132335303426693505883,308309292032646041167405917,393664624665438,2139417920078073660926666220385,17526111601279579430322238547600227,85075865770817532453668989702746284901,696978714916476474264982386933970236351337,4110115690790947402684741460843,327668424647533,111409931118,309522350427347328490185583,305885979526554850129716080,3050351964467305630943624700785,3763492480381246631094869959538,3763488851832684163550658044787,30505982130228542017157719531496310,3783299521305176830838654837623,2228519375481486008107172143998,309522350427347330101257087,658851136975565636971691910924628455465868,116242686861,113020543886,19797543371422103634332423969350559,212792345033652725940265888,20528274693979708235415436524561314,301058836167914263832044451,3350812277410800548,301051013685478532941751207,229719520333741153487627176,27747495166951048833777065364595625,2505891698054791874441326797738,115168158635,2535602259293131225977212674988,15659604969511309119721916924142509,696978715159736631650144885105955707691951,696978713618332922894503631139159767917498,295010370147111160102134715,2505891698350282099383929152444,35569466286038946718654,2188929472002876404135522214848,3050362845242548135563302151105,28558900526089675608296515823444930,28558890615315806407566541582214083,18256347678913287934654244387070918,37783417958417406108616,4159633288820155353187686032329,696978715159825771800767841024046118478794,1203380024952541197647945583918601238225871,301054408534926234663265233,86177194962,20771544739177414800245473228104661,25962752096817538851017276697519063,4630248034129552344,3242734684593890265,222468621638926662837904346,2846554257901986781,18256377389476297719883186290271200,3723878398533872664338930377697,3723982367187467326339911820258,22717170371062338806881139238249443,4017683700299801572,2139420337929748923379275768807,3260977809439728618,115708175346,261158970269176840963728371,2476164204180790063686679864308,85075865770817532453831128086229951477,25962752021863252519130538699432950,25962752096817538833002884093715447,2535607091896852215377641350136,305894982168248144163709945,229723652836803212342010874,696981374102783336584288512231770889921532,2466248598445701970702373594109,2505848169197843091267099698175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1573426912907734968052556722239032145050993087430671555037533715969500637488277141962959768295674020912180053297936070808188028748767629525183459989232979034909650357172370418285854110235792150606706360116745434013854905001416901260086196852024600092219183060334081880379789672938130173170259730650444063116760180623399358747845175123051416379406429484417873129839195739964651965862506836666681506313029428874646564577684844836388989661186467269996719658644888506969326767657861783112336937298635266806496775235544593814874823417846926778713740332500558672649421562145250433121810774273632402658861668834169068121548427752744379719299984784018201501159601049102039715864709254237529455381857415204143817422201354754965960043689970804109440663077572875456868939851771273698400639367790757780145850401440397504248714613796889439625197922576105220760444476058276181735344156367627040772872431490413221650988342717216960043018835360259954442976204955496612195276952000095605737075567585060827512005784412847151902042267512720863646497175307896693244988672918296061836397013243344067303435928418366144344419872825557473272738886993377343406081435593053821316794567630013697281790881887706615472194865563956107794872490504788870363757972197443102624530367480986267780943509908138826473131017561883378185869416828006383823639606875777377568818194947591717953626765148305765315153286450992944650162000061228762269965926551782912542348703138203356598956752409903205644547221515549621889559441824803533719106865406577493955506239061548201017041072501113444799510199025040579336465434133231976459924154231099117340238764401035385751049282997412723917045855515605868150253788436220139518235230056043139498603536909741079347168742491417017160975030145323048163142278655533825248438749897007246142342862565004577561578051933154652456006462507288317383523745190630997011877748330841104914557149478549124974351274186995743807404906132119854688542937294538671028110923553012989289154068907839103213081592698087124241414226140807825481460748336665264082195521009260783037591406719854060059290348391969125144566388373584151187610724958310419440095884263406686652796750444815741861497835367616589702147662774726555944512541862051380786709527249990589424141389335057144738297143486819028726120045186047569156607592628191072519485698659306140087254340961503408936812612920256509725638280578372974067832345341134526587021718000280214500882679130021505586460983527602977377656816603649990134646475233362571431688296067439478964591258570077052598561566436561792993349764016286062640047977306799677133773165345051627381266763991943060227078272854179570911943698086175180280419184759232798892106881276025474336934062105654326986041660712595468001372835083678858668826197508401079705421526242346803181042019446127583393499533231719303215405914081576218368981689319518365252172155422179508037540422239360804816660489200307289212139732014394524964922783468114070001511238039050848439273335438994411228834058647933652503404138111138100663088622105877928545065516983973040262751880826646535735204843792187734819498949081388781508507703178339115318593681019266460576384195334616803773669834983554884581506603245060287434463353169327293441013693885186407273338685435247327197525283788106104374149969129486940568546629576053854541853330473469884260022193200774449118730684795499740258608378176091392755137300583696281948770619527404155933582634743299651442180119309973800258345380387405056021838632285921030591280)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [538817876075520,4630261234711536641,3405119383649788930,3050435380791725033106872869891,15659604969511309263837104999998470,696978712888096815043700384670390925534215,551988664083467,305886717450398385488667661,3405132584231773198,19960119603223666601579153784284175,4630248025539617808,35274390528624593085457,85080409565408419409273415886410097682,3723878398533872664343494796307,3723869935315049426208776004635,28558900489821458297999871284519964,3763604910925408868345191474226,3773395996563116707419159274547,19960169131705718057456368527975480,464033369695290,3405119387944756283,32470161110855148250172,511845829367529386793741775046173029704765,305894982708768070848750654,61149356139072222536005628373580260415,253902021312825652406756417,3763492480380868238557358761027,464033369760836,261150115777978264850506822,227301668694507496554767431,459410703171492704633398344,3773395991840173693419876525129,168831915574386437210405419417130968140,305890112173789270858409041,253902021276796855387792466,2178967920740494672309856379987,25962742186043669650287302456288340,2228553227175755047148752348246,2505885651211994240328923128924,261159413819881673613485150,212689218214041012613627259220384064608,4630248007016653921,4485992089236022370,165507141783267514213567019254441714794,30992789678532008598214867998975084,36749247195020614607983,301050276302176912354681969,80427705743796209186721612236208448626,3179184782133857213492353770611,4630230441943573620,252571250958863290673269543918372562039,2525669720921750189614031709304,1377625204962054981138424988636404317824129,8609116764865172951459555762766826943852717193,3981527350535791754,124972127893364705967815209285264568880633238725772,268414002115584923433706637,33650464503393553622158,696962762638974782829834699979537490388113,5709649634588562268607797672161985380414727318,3783299521305050677263940297879,168167706273830821572112055185643938974,628619994813569410913279514215174440094128969337676961,305894244658814945802495139,3733767402735228284338795324581,241813648884704646470444199,2846404714655753384,2069121502376488532259658396730630276261035,189425375231147869802389764286326645937,2900654636356609203,23762162853617411597493,308313424697861878548538550,309522645521213707139392696,2535607095586705494855033201850,309521317409670403855230139,472846642586812,85080734133502650473727616095751120063,14273865431993353348070682093730044500532700357,3369037809536083142,295011108088938316237153480,309518217924320462598317258,208701534226686264848368706165713478862,170161711527160271948743985524848075985,3909592909584803026,3733781910583041524623104550099,85080409446555291025315261403993482452,24989127030200700483504968248894678,32470161148255189771480,37783490024808610931930,4594166460012504283,33208156686498232378590,4053593749522490591,2535607091159018465829089354979,4486128434318419173,3763492480381300687475947513063,30830530399284500837685474016797928,30830500685096632955806379701871850,295011108088938300935808240,25475914766627096899847910121710833,25477232093217512236695174521988343,137392037848919196018428872005521452389342106133754,85080734133506275479650433580506326272,9318321265368873911149021615724841558600435135439221466379,30992789678531565876357098164430092,3783299521305122787643125900558,2387020436816935488611519833360,1778759193629206527541072421452385124218783852519679802015856292327907785670305057,257530865419563517665387822,291385068013400438760285487,16770857370669050256147540917086097514274006320,10304702164991478401066422056658227,114741616453826454426903715431179524102080307307836,1388479008453439567994210603085241280013648,11374420037250576941008571932254627284203775350,8519565311665265277163749900521663170186487224,37635573774458804381114,1393966072005891313583303992896390014182847,37635663831053085713856,20771713134087215055784415351219651,227318677565578017557153854616320648646,302259497341747723753039303,2476109802223597352983478248904,4558137662458439113,2900667843649480138,305893801954709855540520396,419654487344447876681896977885519591855377007291777568190409516509,92450549974717963156683803176059533250516344251874,28272990836141447621882388623205791914381419422077615163751927945563350527]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1074672221079633928202091884433700394216847108761268621855125527309908627255431857548452177349318692208163527095659546921467110642957445185544630079275120340530575428127543483242767494857183291276346173608162440303939954773323866422012032414584528387432991863886304934227640789978434992433256945986258728620691726816341066662388242111829470745176316997814866588816910577202695640973785731628518239423479728084243692070213433425710608462783574971858829427613285253421072768619240729320584673739548310167447920628470873794941200097793062588656912186528684906241392693600564737608032189503753259872008870486256455544159796996993132586222660316043491363063822595956894826779469898085209113945402114296720245841478485610663213981649498531801489137629321089097437796977991603869465761050641850851102147046010012195590460326728869281833931723717880949207689320329836937258946862441625448334676743113433662524717641146300468259884156934257035195178656235282827484079241226490159935675881689481630000027575131572239904750013638181723383655102627248371293266052857194328769795261473658930168573079214729637508801887337210732078465562999177031166125627207673000416465119366952992657827001585490454113452417083859184418536294467045746918571495945106254684672620048589292633847551730972854379772899302560502646111507214079287548966100742948792363975533395321125571325139454626295008625912189628264577907157095786265471341254286049305427945432643887811768884170773003551403940904867798985934760974898618644417972977946576993245797153686757420367062220793240295975161899516591850190996482240906054942316841649238513781334290935903498402073014081527372243314121407344220778334327007319810254798954045733509121879516855476790622467327261945485223668132384760541870473797347416615938726145692185173693492833469284226577306623308275772993800244050922405853246229181249552969822400510773101762213237848852559340011959739699543073860249012979231359395014173044825527583819596655257569776327989576742145369748797495782039196581011401082733360819425502433538685365106499914517984422987782105556286202386932233040947543460775413892664445444715698450641751094001524124731882545823254608374008718550953098062681695879226453012276901469499254913010163589285129228185961941552912280683138655095024650019448982477039617461368819326669787523760440645383307945631756214923289335159519179189231957313380145963101179953894804706664313692624032896401995198430528539594793331555029522904895360745245677076060213019532193725699077731932895862178232828908512669388648861732004691496463941622521169662213588500310253825624036535388607228361137950401062419998452022720407194830056608435659887930624368108085416874678721743404864928342185542816100347831182677681356175025309691347038807102361925838253858120614092391166958063659102571832071047129050266438516627684344946829770544856146613274901914533809946972523209009086384547104785660355063672789864203441568166627449672584848804695001957794366763229931627960771040909946802671854922455935443875383785533088009098950834642238193699113925858536447849747298505563977088420619833160614684576227582974099691625385964540898837307719080426127633849546163316039556572336631608846988532127719442721745788761559221873815853566)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3050424500902124420003460687402,301058541002001273374516779,35274444571820121531960,4558128829587924538,305890847719349529428534843,58490900147502390790198005455852807742,23041728506161468258095874416715327,275170723114776029114775087257636972101,2535602259293131206185731106542,3723869934872273547238477407985,93182014847413144921232807948682578942014774618033,1050918904524400044521392013726347172652986,2738401902590207931,102822356924,696982703330798934589699265315005591988158,1306768704853120661116066561832734226917312,2810459481594177473,305890850043303696322570178,128159419940173977735014339,11285451234535223470886094457855848111468357579,760353910812108837592752026713588376027383445079238622,1030858083050348072150901479354504030048796980542904807374599186806004471549548276683425359868,170161387176995470870638028673719609343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 57639843741425458210817166554820784280407498739357453609360270340937572407404113535607706281893971150092517797210883697577453206249131496568788803299151316517413602016919376925763407987323042658660058212838283383074267361033933007420771414719402752006227587657168673219639273718410249605354265007937705990656370864999937280372403792807031113504242774627890641703575361679306036678192480535575421989541220512964670808977712085442797678244483218595643543350953642318512208163396245703238207778649598505226438747171322542162839494559002649182509373456595446748377047044360258765268394028426712461160159544423772413977037093868371643282596054754395508004870680606647213772381758848205427479442538899237767886085073917501311643935164721015755825859289789788809223448460950539518331423412083098602858442141291474285341564962665229287033512266147521615647127360587913741989314224555812541133077866882247299303080859084037138735805359556826829366130381979699659820804113883294453903545088799589770407444943314607729461588328030334276034771032489827177399996279133982388538489964063724752521503569864402838821905655325091647388788347649807564939535624375135245991738363956782445577823458583439439605593522725801399844532302264729416911470060377448276655314809227546854210751425093866728738774602865831622977630141604267269964979117586905742101911284404837889675003620036380877254902944271954238164715316826305094337309642773544275438854682819350078934061623900282835976117685619914508730969898412117267852090501866414724096103696653101072662929904770364296495344926201693708087778861041451115216307024331030350828104087445996977587380205781218646604611979294564071300573625430279272377478278577127204883105735153099822468225953812377024528556312033767840770597058137175303744013388409788127301981930049973116612748149754991886151237185179277712876651239362590361052584816687360790075539952663756441115243202860994405001926110806084196278077074705133039797951682650867085120825545262046180529264531770318022540084249021792281268232727709561242634033052311680166867706388422673121897914519336442806591217790409365811338708264737710784638682951913957988456493127735783683366430631965667921830262650756698192027887658031545351373162885560359108939009350594515738973524754469253459899603019363742152039113068829661410693773398622555679276289384150548405200386938251336930241478618759517454043405228961513794309647882833621912172378768084091612408771705986757276965245508695610324752942467173288585460554951834995896528815160528484575304161346110723845082590240943622440214826681329267544628906514446732518604933461188721156772935227997672174079690719726787470921145604134609923634540365065270801879890007995994370993251185808160279095772218468598346421720605520486186081887893950825006268723701690181212864768195483771786515489485007408632696829)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30993433484724132335303425351329973,3486192702064917774345849055415,50825227534338657466789805771520911813471634071259220099377448,864220971411770,50825227534324406443179627159169791111138117407619161386297732,3729330174547208589,10299118392886800373084010324998935107471047885726455310784,416360263961305275123295342569475790722497029259379850176878782954,45941434507520363263220482419971856749882339406490869702374572595689728510,472846642588159]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 332548760962746287887878729249461556990765846949044762623034971303836822151403568636116979956196794778530510547947399745362669732281704172835228985626875649827821437347072068343953481698880539757522089909470822182088781968833301898710912460869294814374053829539271145684645905231192835027307093378906351386275401314221343699517925053362763843949071342299527080368846170327324039885861272044228273787981055664433552308793293054050652956478993809747028047153479811759265583030399800720316770602805272522491932044967838158128765353574427977047257923733302088758638226676150442667474314290011265255130342313055971743210196944286961265680969088406060322280733217741110957676251910391990903135644596478397801662135320288250045704882604933549961525781302706097043924731036303824524730828683398019793903775824997580705816117254091091210270285559972845954043190714828901073603151163195920532994592110161292510797432518974340236853248803477896272539224890305601493596985800362976615624702945582819588007909651942346524701623918052142443287241847282069544381082914214870978277157709171003329944691927164792296503248831587153594519656655457466594475147440575570912114347406595637963782718250183174674860477812124187924070515298792890726661751504006762426663296484500122434267856813719955393818433197355896634073977878024849043800182601756097250864310856225548015259450925635680930249669700522108250902724757452742145178960264101653331776724423466001218144252404625793734541631452744897114378673063676762756481251967169071164118716246060444692190105545191393243643365825799349453907011250602988819994285505615881748323926641504376147947013789288400840268819283764139733995347444965922809605338781785464373024259180568831158310311297564863013505557876319137289885337570562141416358837683431351014340597389537045804674264489098091949843853191793928841139710913719185332021703833071260280201166874563514034306817115508628264634967605834550741881661651682515464113571942980778058772809391202096091622086362951377334719443228216571956953522545291439354222117200872506984243536639061035557143619645990425415068331988372418287430552261086187608582005146211583600290247913229898296717054001826613827612785677606041596004674363840211714671691795835496088931506435082921043405839424248119051363021445234717131363822922066359479063159978822110125169968180671976296446166586984013980639524137179526929016457368901733604676694622945806856245929075044724651181289431035041737789093551260824373316774267122377594208572803301614026049682889428704031071021498306325824810185652018722817859265416271792037391271009823231075778705805524959771451001371999477879533833185146100234111767415286139969497259403027768236586961505622008094082076730394003855508444754917504720048990809084240506239406453599825444720021819814821985525676)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1916598574063458259509621684160089956559367,4558164054496520712,20771653705711036570010122649643532,170161387157184811581522937942889998861,850147472785503137542518769440851415044671402792331812,22717170354137377278219939782109973,186110175490105579411574844420644285212,3050424506805154581182138690335,12489468230074614684549103394635011351605029664,3387157494051966750919270116129,128285999087451177309632143056010095394,3152895787706755876,13738620298054461313885115237059477290586090281,302259497341747719458073386,6204251407998584661994292781028968238921946348384711781165,58441194949686898076462,512428528085809,23041728512206245416510369722673972,2535609513438380744113234324278,35274372424054317787959,35274372443847674571576,33207039987321870986043,28558900526089675608296530587429692,233954513109726622583165178580992699197,30992789678531565876357098969738046,85080409446566175637804836508893457215,4594223630059449153,3451289536271081566087060105127399039600240772477451653915996674501442,27747218134252147845956,265991427100954327112657734,308311653612226236653710151,19797890041791246993900453969013578,3723878398533908723930865871691,2228558057861086761056303721292,3033344530493310107039693144517416664727595754973117579089372401544098,1312278362846898468201512376664808138582961,370281314757508089167990002193598766926617382534229389599236860851,30506972598331164416485731853937591,2079954478262363281442927651768,3723877190198438995841274096569,162847712008242432181737394985172347842,261155133526670056931208131,3733781919438559667073520118724,3302963748643901163727958340652759982255890826617077142070613678402558,245917078204851667070225935757047147519]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 44857634303318269683953852991708986156847065093038576880145197361042466129065753970463905720923554725656996118806533071993316635346495282740392399772500458580782966294096909602734620148435590524661097807114799597935692577687237875478495578768250101256589317859650844741474394062994609250266985955711428589996570927980535321366717513218642343246546983499236100914794453559384647101272877338802686557081881318222254952518085934308400546828828778912552183274949005886146569300257971051699448928845774435835059579475632055787660286248903585790517113876471089936056732888893012046498987061830562742184801727231200649678593300820419916608722935822528267044507026485692065202555878253396782531220688628747955432411814322865162343656439779424354110849487498963922043089470200764363263593645671828861877065247789926522550925492635622583451733120263869523815387874057543376399052738958288548097948390415087648537431313646428955135234203721095990909960397084751815704785012684110570258743512456616017629363117626660768872471657948276593662977770312171662994654870592795580905279964300350927359981810540538291087357482956493305252739849224480734124022002306391381749575380856788536908469064255635146131105234485900974653117781169284526574783839156546151660218532114518056077370359079570853655489202381821634555432963041674362441510248515411127372809432457172370949423818519651691475631704637764818710348516080388672807281935911678596588975731550444883636681102649057441988464442024414782321579998969107477961225288790493322747545334044315624339106119868332244170450345857150936347021557862252827058041964478522937774134588380413924725583159533244183950100445265227950147298424596810067702894039615361720065205983767048717832816905318894521188198657010195933920202875791754958206869782000041518868402120580145619048417093754240528087283430766160890394704413335478634527576137033291733874267586746979817387242573907599905828117297694491893358510227799162316151831203606073658862332454898278863598119751373749567978949869529782060385448944024600448491402872213375943185442070570795909002818375625595906330750549363111246629014257653764776633684710273700455002733142813242997999218498952417045991502285622403385135322365798535458141153889168279233028505327448390698453221933537929485697403767845439016455124283011549067399676814755422170884946092379990045771525060352759089332365383370791920180842862422776409562029321907309327323642036004602485519234195617039948747337420478727557175174255421943919043212035907693614909765872824073750107582069798632585980332459691991116761386205835828327643596534049182151317921071652488323902470726450693003955257696209043319126193901084980533758207472882027389107910760495613315555778369753995530826858744256199040779138878936687056294814444222915637626305715479831229175020545005652700288406943316852755122995055594835057189161523089064044821537989796293898299891181423074572913818236645704698715026)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2535609513438380717723344645164,25475964356764217491943253638818879,3477168185889270848,3773392363734387113647961419004,696981374102783347463882910898697907350783,49217995226991307794940412745816116851589039385748622599957836,45200355817312032058183488997566884587019935228330204335615317,2179007819424666690570567658838,403193817071212180892096125690552105876843739222837336194058464692,403193817071212180892229930161743289615692953532473226363094347257,19047106843924954477415742738988078491750936063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1488330298642949789803464214105868226311553562190234623150430847959812088762578150426419642117750738218787375903500739424773853510885286436142709307336938450407028258498926287419791095701769530630002182717300316087861399559778536880203641859220894376521199540910949796000179146722434263369698929428356553728532474279492585737833154477522262414197956392785846589412740064673307354745382354577323769658239047405803573125767371480043492319755952834474683967880869919372846480331154692284072867649544627822250230503310069418938605642108932873990359845484506805049642057789796019102236178897387265012283879798056974124322791356222700912193471377087977131332202756925193549545479148386355054169945432914124954155985461236049841721321337244549627905291052780066501589738612568609024314096626124687876948218524269963820571893382633755132603093120070950334443234639937894848949075486985546077930906309816927777018468391800997334810974196840991560208572544536022328238437634328936813468704237897195888222546000467085050868220938495233887042292139549921558405292587222475096784056592663270387163848009720564741676675522933503122401044123421903929084242406807626272423767955999667559685063434894373579003782491808823244929751613044792660901336688287113070481370960207987141275520508045658429201861996784231485022181550814048919404941942768297457092655374551496552113294342459074086189641714747763745254559619339257034222232648180475569818951409301174795923337397871605931329553245582726830997512166988543133995019426925275785698039876537524688770314428561329917448856498330939509709952994639673411233729803276042925128770470702078466833614971628224795274339673201993176722731654786728485286408367530019321825931718223993633665562352767749175554097832446518007387983726933472018214275928847759642835339890346186854811557524161758657208977779119028275203360685661502958057759538619139509576758993535628493747478871645891806858886024800859668408387631430178595710339888370286186358989117435064730724473111478907657323239116923679664368749249626338297254086171690273822349136583400212326930170092954879121020363150189766487077176491121338690218497570263487485751941378050120286774135479227588767172418659287799427602357035422934325356239685487250185049525780950169116299646240864337628510565536815165252843487495734544207417507443692114758326030448171896582704016727296271039669027713350512196398318008386450070774672111145920033343712503408017195007195543606605436638194947373031398680492430098346447397754800646192586579451916951749832558509058910436710514984731670676548608240506958832082519639806222817643910804642582389029760747641505153081642693209373847537801817057931167636983590383727433698668558880642088232061237936139722350291481967007840864138963325777763308)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5397411971243194900738650048891019547103505925,5397411969249352907061276239535308956682989062,82218076064157726863610773826065773114395363945993,8519897429249222106781463963494227166381387275,733405280515422025182956575010438975942714343255617106,502932032605588156948688630,85080409278156758284847949072724274936,2864621454982065923,696981374102832885625458337764288428257028,2535609509748563508813944893189,105019397459156566454308576113694748422,1388501613280131897312077593726989168684809,30830530399284500837738250574933972,89527011781606581816347476045907833190752125890519,11419370061872261640899817294064238734451945443,2535609513438380735317409574887,77102688326059419759988004473973387243,28272990846016885912371324295501889517248798522096848656156884038836465663]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 24377773090460041515506230913301511185495589932209157873154260998478818506573991666682309329099189494441449375922351250455943069347956793769229622518033430326344262446227297973185243504768467248134618054906223706963915139074585998832344464807576667186276999019967651553728348386539164197785516124004974405318428392873585138181275760366749853015705399902768482218257616241366675627610926168372846785484696273748085658841238170476757569566735442750380462826386947929097189537937581587025839286549515289874166802704391324935298854922774139380896170702912280072711023919586278505313982592396303963736363371271985524648086609573792280461239640704606964970488740780707411130257279616955457095748174276063200785000263046717456234173631548136120059998499415217723714943919471850368528708509318771740567263702206192372808267746788139326581941101504924746694825648934228619523489746455225315913032260587558133000734214549081668780761538040501801562626883495141375980652954519080024833473607756109700005575451904602171843403531920606908246060643082291915404531305798766494289163200441128680214077039113564769491284348491756734449085335945580208698191721817319627548291179856436649687042960910805961354206689117532655103056893703430302936127738898262299416218025168940003221635719252862351618171494230236996947603011125407194522836453441410289641660082255751837542855949211068226371788278498157578365986696258603222871024756077398476937006626967483247201784406149443195063124266194665455190815286167919918353795942412181094730431715748312087676786783465683020623347824270349236759842044128704292611797761574640784122719969512782152073825008796631016815033155343626534325625569361884373244646205729180921805785969451187603744008400819305300123522440900276638009767579785547763323049316071514655812135863106834767394945895424107808159508011001676113694075689835822596541586290429438157768023200404364611941781636173136393294049416087298886048034602248420051174763162360689496375064016271478528164798112524589394167474132028574868183283468237002169457628425308138052924349490522510365239659183060413991275384126035063119577929142683827447573931037562148691616965421118046035126310168875325128201264940590353603598235419141608955372764756087913704503902269192897237912609287350880445782218762334940502935867139261936442158538461854480721848734078017676814288580666366080555940759427583587764483424341669225293052162551226895928519415097170235036781270765373279279423862759505958154433293738276441186296400527389094938653237728016224319187349203657480004293399290621868876630948692390205522309370863980573308035046563351893694232859109455057152157829596265156079348064219462383323817898344056239196739816484159948658469752109769878950191932838806920412289932226206177922525713784780258637566083112079714737500188420914252745501)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3837508939080609837,265995560126508718927523887,20771713134087215073818610707607673,1225144804480041928744989557814811765420247,19473341764272217500552294321598747,2535609513881156660471224086815,2416730996873926539914798477608,309520579431803472500273450,763347065094763341943957326929709226565501000108912964,3260969004756775237,295005056854177621121872205,37635663806857926160719,37635807867068273144144,20771713134083672740419935598293333,36011359356102146699614,2228553225847157128276899803487,2594172349196972384,2416720112409317190752677802343,31879757181105272926569,25475914770253874358691797645832555,2228553225847193157073919127917,1897368296564417099015828293477636812477464648340106068023742814329603839152796129,31879234688781707260386,152007589652457156501589629229416287683902421381613,252570844993723508733944871143557968368,1388501613280131897320932553352704697348599,464016995135992,370276493747144035545526204817215002093219661447903758651381690876,308309292032646025059119613,37635880050019254448639]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 479854442266133728716325380749347246874431527354199004654018715152792361813284462914278658573988587897085284605981018479101855503714455361430849064349034934678388180869212021584756124973920958278179533488883866662576323442479130851941287067522105262247708257809926676972298089067617852029322518924857412598923155818592956816533895999236517699039158840370667603361152403933165439135203050429702950710010091218019848554258547176530135432099682141792380605441110129010986714084401997571139576767150390097235541147651931852889983813196408096908672629072490800038958980784114059792572584610071746417396960241491486624385955342260381173076423361798483339972704836340942950688916880669029933645261196672977086957987385037151129955884792650091465695729902179381519982797394157329635942150954205323727056512226560340433564563437258377318083058837783545160066264971264012970501029220656339298413506085980358942694621141327238890550683826691272401105758384824420687234878305447797487180517982790503641037074659859220608059993559623934170189113362996412963972620156042747703963079618974477424975293818094164066286031442264489182933451587952808443283482103510901468410701252674906646477549434136057757921838323428902483882709326718451371960760079454564719352726559581565072876079683556361809469325427176612328615896029413185330772506471038762917867995478372605330422945172641503269766806649388128075654317637014636568770088141312057337650551842428100900921015555926433237502312736284819179831598787941242655184653102823563375563509983274647757756020278119965564456414063690379311774318010219874418602016988229686488112317712748248039950773317479918821341095303819609999347741399959237022815605461748706674575072492183024814416697228895828699670138302714089292938619512151496187704685612182578915613323969872831865853504286889932899313828973765746005852181390993199373399284004780757160879478145483703096712712574542865235324148691319847837922206097811303607269801698378167104409296956404442834454809395498330893356153926646305438591011043827797328570668930277168281712331316500749056006187332425042967188444219507948847475560467107100371688836691789478466263472925951696512781118788477486027513676695926642316061667670122506783021011195715665995507920724185482815193469616292729609477254315385394483921879987766239686119484433697720864047485894231832602686042439027937006620527342990073344888061438555542323110238557916798557862691430539675901206236225502930957566305584204734154625647845816378283887895325374224627989369166595157914334144894385671866198239072304217976573315848359854444832041453381373844038811782493782495259820269569169326866239156342628536378527688313519127734565528550810068387973542169299158002596128209341207796318098162932531457191834677794770046122926560064716721657774084133913758667412279541694196251404618455453857019633667595432399257073005918253253272420266639155927038)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1529994602086104729265390968916284338385416,49017127980445708872144514682339047315549488507497910528029195,1128513115656149547521669260328633063972963357056578150,1897368296564417099020448951253204047720923573419642630928381508726365520080056937,275160580959274943604685319674408874633,3723878399124258546694747861642,127330230831246335321236772385305890271955635094968214998252824083219129545633931102433953,421300393807925632531270097755484542727231097188606916306225509172,20771713103860527412232169717478201,20771713129248412454085742837117755,2525686645587860659281306334014,2525686645587860679074663117631,308311358410295443220345682,170161873994446093104884662605880505175,696981374102783336584288458179772557341530,35569538438201992590172,3333000207026238302,20771713126829232270789476226216803,3763492480381300689676313408356,20771713134085296324112199046673256,4594197233455870825,20771713134087657903736380098130795,309522645683371894986716013,2594233920774255470,20771713129248412345909183505019762,11419370059213399892184681947863272733923816316,1254941491653052552934021579067967332192088415824842641773150085717607563925001928796442899366,295011108016880720856888235,378161814406441903203494652898272486979776739387155754281365009695393387557838,32470161148238543107023,1137515965741808398540953747967522177425134961648382933,34677824939102871846100968916403017397604167947533443427453776337302369246,1897368296564417099020448951444765990329159680714435969704461531755798895727653867,23071090463477539102168128268377408946037647312342873908947070065307014675957448881151]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 47578738373990597172919823808022112446169307690292975112706140225517387300541584427497481636280589154302005434005833563331536103385174821510435125185591617643037469121507660592986600392804479585809414496086924116722346472261969500348416934502974437402630526657168897467870563267386099435781683661493476810757772993618404584318080927542726591256891125710632011321110351823216486432217855547041809086629418230289808334437666908659930988827877136019578197799559984278006113491904659530972444971656712062281005741772641243650495436110642160741239416893754190099987158364988409892136703197845058104316379784907734016233657336895528351637947073521604126214564467469506619629229677846198960579596277624957639660961641657646308276308660927808057982001824075398735125290217658116760626280306586950405874006135439226392849426743037522051245795407083641934054599218680444080757422232884147435805634740169585713642908067355816882385497281128590631222005586037352229999066325765306120873131957118048360683223312967343776178705359409326734104882197834643491320873172049858850814979449708903410591518223084675589359789109014869785063859143455704633771901263779873663283184049860179888945919525872503365581355240911180370292470760852867885715965999927825314577812021474777709884375446780331382034714137795331052349210631146975252041567915658447196236680336507721284513376882960249401370438682534986652933289866650484640778436493885534108642033144510290420023386024432013664000783187324699897135500423253503425959169817925626274817591707061692583675109274909679959282324030217116052183272609881383035262100705256549418847023954249644671617878838405513492801536472940324917153671920463402422312140101298598814887681733815940917385112519894699646845442373590067383453260372413319081017051359028848251638953287200242518566266260266588255506061900581031416956691103967174861975839240677997407139280713936159228681542797079637463763853779453387180419679046498367812230506026731426952039698650236816627097388741419795235640286321448112076113756170823788664232973141957544499528183477094936584735276863214215146150702642606342185402180616088977753938968388932475784947379879647246592256826225186175254440784442598257728602083741340124250810479685632519182115551322858870887054389442770137043023456260010031815235085700679441102601320822440159844374437197612367699489687518379177616064208662695512599055953850210318297870697643387392519800905385016800459199421018105745779741460261411374208820429657156560252479522187104675811017400853732933010214850786069933885913119614995600249610835538884329693891236337949335864130942692161174754637629412043394479264624702776376228948714696834573219566051268527095696244344238937087641261734534326533617746679137648344594582309405514302388228252860933292952995882389555775553468273916228441721178828168483469585502542779337020540211452423490148196788413336569344862152460733717)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [295010370147117771401081897,2535609512847940792173610349612,250569863037253999955964889059222500415,3773381483992360453135567303853,421300393807925632531270075977413059787169435532632040673059976517,11419370059878013721671350785151107366928823653,1361274370817997264504687130654354963314053,3451292826074526802657021480502343914126610893887523990257456004904410,573444380758737687961811118272932943162571611098558591745112041430461256245627289820974807614650661123583]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13381311887020075199511056238422853187772020458078254714041492927268628705823294349476900733964214602749618109376386913297054923399883741506218635181267544567500902246262160387553950095504701766614643977909185492793263269263700151266960465376813661302548790074859284771303812985295112820469008276335479948458620028125217080147765613778176303723606345935951680436414352697971606782641295427983381828770605284977138146460397302571754278027218524291546192904951552878230707250033416699196793578298669755969252132105177635695662148839877382514840294288731519301122666547847489053646299571951478457362950330002346190165906785452835544829583923903699065262711212795548306483506515867270069840846022211005084745825568782368012959663234489109819133135529042880604889555728759452276842981616662452980556649637265965029159512911733224671358655861406069961077655909602647002297373255395934434401268874795046998629590027609499489497727577850203843824896524315472968531219054660412539012593514581332514578309814858723894554648369280276239333685616833717751388718575337580167740822922729621856102716927557060115785095519505674069908765360317819218239106991970848764649473189320862743759070557180571279715016307829224615515200370064918113721297566567261329447903512317209089627171894246573000976123020091672073129275954693313212210960321958523372715498978520685267166655611610493627350017619248811867955462793250019774294555489156924018717682466019886214499667199405693333400225727831723929664288691857985927293926042879909143137459857107740651915221903330072117946942023544609431347145705218905282824383340630343559539910881114478740366683732212355139216324785880688729342411273775384064992918409665578139070903355270356373906755431049033117988276519387199685886897584373619687695955770538056677160732560294296142659873026531970888401293063733811854387527942573162750998894447272340442749735205415839770394829516236494989188389349801724353376921299592758700097116068899303862144282734295147979128329334228136237821725609941596313690179383528274681141212323576636139032442395911845620187676970592354405891541762312734935131536664967007143238896130127868842322479289061632858317995378336362011546032550589014399414252504721032615058604920297708584532266775793885093529770102448443902207797982054450779611359348541660721294104886841701129516246963606196357645750236201266297419220090037349653819617690384806074308193256518476127999939384133286236008684163712111711875065201581667340507024155709623081331289459710879648384611896559819748107849835459283661240977410413526919294323973937752242701135277730350590131672444880887579813929695528560585010385126917234520458214456755656411476727950960826190940836416514399383760816908553963255147142510906082646612460490412)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3405132584229156409,295009779797257605867550375,3333061792829814440,37635699906023689303849,4090336455013078189851198175019,309521760077484973330577197,6277865072220862521779410504251884683450182883566514779951,3033356054449632739554532889991458351268757625637887813981497956153143,2525669720331399946787579737952,673538885071468244478421225416551508046932421957302131,763336834181757943621081044218267347827439102480267213,327668424521679,14273865442630990773737380889439085324204423125,261151591571659518334744534,36602664210315654477786,281711595204945775912859613,3050424501049752422387882276831,265987294813891301225674720,3405101791461586914,332092512810979,51226667803275540627497804133571445227399074552174365651679209,4100324601611032283322517436396,3723878398533872701730648799214,308309292032646041974290416,5068889622286866371479582645119842815853280974786609112055511362484211,25477232093217512236695173716686840,32470161148238543108089,45722695051000164729735056141558217686910074707652655137071185179278194687]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 31321374442571683754965980839110217098283099692973173748123256909441845576172701550710596051061364806516878032226819267093540890295823963658565669871049695154258706326268349717470291272412388307187888356440960174670370709161487705248006873121976254981638947216562615809687768978084233923282804415960269871150395014302601626007518817478533853075033686448497037980626848100698065559144025407577338111561970429674714509210383457265415187047086840513075801750440463282262265885484371858140737224149066337702508688119791818486659241970257724777844106774129583474890807354648246770647181768578207205663735450905025313396419796240368602533991641192661624764194299761882692734197057698227235917673275799470113796143078842817527060177252165366221819563714612694405912327831150271784203919714375918232382749635877534371548446176736812189351913150362489469675963404183520555352880592337512129201659872597395707228047078901808323107515306583497821784803031175231718918365255004072112504084791948713847867104925868547170564471224327421947074023906940396484503344925654771793918024383316877837142315524663984783634855705062330338380850859912374689867244585866242770078444862168734006463816279415625060986082032324897713492785632418718231597795455938347362574290802201492659887830011624673687310090706173301995606845786299300235604114655160573443773322183995059229785108914178058203307438649002408166798463113196679677720464158045180029892317959185931602857309651001916354640976153517248486424410327623362862846534091497582428948173004907895017396116397015276366865555067881358988526778514005912461619157313221023000750587006624855533476911616513610652250492377750365400176988684940466447500276190313241049676753023653195356739794849198356279860270786819038932310739572985013972952378978120264868586975526462535782246998081542097324241675322621874841791865743973329976234262402826834221166220764889098700528844042368185838207811971656731315448481015582930978849417489172620493554069385968377737272684593926960695859925259999886013976728388916606289348782796298916561125013687372120055256649083046785781148287681357610810556107431799912943627679838759043752188734880356719948129060874540748965882374960708966326864563350713304485575111496737200985890226018208924734370355525909345974673899146368002627801450420041500767429188811205737504263059964720960806053099934692525810753123835761344891070155501323379507391635431138752608363666889169452175171537566369488715822034906212854855492667998622341930464716752336810020762862410252362803230602226707791620302131611246260186674636808255149906304602496698474877039052068194644635509328224383938323115820239202795839753494276670678582103305281707222741840136281278250933801325626771784986159099428656029845733846607378607205092584834051478917817137262935391284012418705739044870386531468886216693272741490972918354018225897316)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6253255345617897705442234200407996659231984192545127577684,3437789811860597550017562046572558420615112816771256806111682155165793,33208084960996975360099,3437789811860597550020850246670922274201830466650460468995042339895426,35569466310229545760899,51226667791301819207424489062022158268729679979933759462357343,51226667791301818895105154625848304154778015598448096039057906,231612340889237404150256842904330650015275865161214192358868010843666024905215]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 319501710696197749934765361521977101729520469669464620899728983944552375326983470209409257242777758726820196311501531652948597950730266274658615854049546952734395861085550444811037081731828422171541013320880050466553238871897909856452734629905336777826265130346476955781709038021169982862259084621324851198241327772082169063306648822638639191247474065423151959202088421965909045083661128691922381540162783242675186541187878918492313181129851020378810706555713972043623676937050818306210761808662838501529045308817358920257363405110380183056216265146125012975237239801797424034619091737011979480002182786746731946817138357724492639264495266848399717880907927103416472855466932280752303171250592935421089654424878912381489077852960565065041542361568312011739805554895497247535837758175668470970355929798715327608540946363964380717064098218746284648573867377900497896645060020683840134960744855078751443414414572665473434738451142634098791826523016390025192929375383222494215988249595821673642090227708648206638405829628854390395087665803862557434543877413962141284515611398924339286335388689844827956646289530958634529179101568917988594575783699066051189790822580124823420975618741660334298391053879908511819394049886871296005940943330143574573728018741790728838691898376339297093564037665057903359216560590354764509310546808105635355287021397845103188215806782768031868339951315783387149037070282761803310129453197493439683755645165575161611764437515111622091855112793646482053450965561348838118975636190662335513839708221269391983919046387289549168504990101135562608187740609905514328511661932041479860536620923398960289306630616959868242954082789393767322583922697607382860827515788145350956618634506937329659634311033170972278177223713750597677108233002503579469509350476910642442310832054421355679082849020489884557758891786231781148325313892667978761805252790121616596518408742914524983377250090991374304609217988006341027483476205770914298141813236525079232925583861872087222183895813424906667200236919679999504101751980606304871454188228068726105849120281699673939271954431082065896248396200781907673212891066214014959634846214727267354132053108802282027982414397855607203389431584042205588256229510537704397512209876001682882895378776954712108570750440883204519413710447906876021471792816079273240956896825844317703797524872612325991823658969112435395073247574797263517740547019014586236645532615678422008264864825124475845590504320489445843277679137283969165222964131278750449194104358235613002879856785858881532411295522530089443380512127853315722670654599481714452112497421241337846520606732061688793740345735815040745001016859643129000055158637603001457574801290094815579253453430752194402876715411603221924677531161072108)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6253255345617897814343890945538123065768728670232564382330,169492229374514297495761654409570433665,460792502717740967343929578827111658587580651954964440124576152219,236971303337042981392005788,2476177490852416044204969441950,464029343234719,464016995138208,36011575443127452580515,295006827147071980487457445,295010368921859365391841960,3909388382436473515,3909388382434507438,3909388385120893617,3909335605878340276,4017487970317318838,4017421996933462713,2720464469087763132,543190959209150,3909313615106947776,3909335605876374211,3693384937729833668,327677014588102,5932548174947588962186799587012509206843931337,538792912632523,464029343169228,309521022117658833593449165,538793987553998,3332927621004278479,3333035391398329041,32469800785501563271890,295010370038993982719670995,295010370147111172987042516,309521317409705596817259221,253900693057180352771144406,3404994012745972441,3404994012746496732,551988125055710,309521021829358071515527903,393660598139616,2792522055609629410,2792522055609694949,3404848873453009639,3404862071351163626,3404848875600493293,3404994012746758895,26861179837974454254322,26861179837989486639862,26861179837989486836473,340889142704890,393665700838139,464034445015804,3296967015183104766,2720464469087959808,2720363298985622275,297428516934245598341315332,3188794843964259078,3404994014356585225,4629973125887441676,3404994014357371663,4629964329794419474,4629973128034925332,227298716170479831587109656,2900529283439934235,2900529283439541022,2900529283439999777,4630107279459367714,2900458905568951077,2900458905568557863,1584749446703605406305039694635,2900458905031949102,3332927624225504048,3332804475701967665,3404862067592543027,3188689285478366005,2436561009454662877050690353975,3404862069740026682,3333066162691521340,2416674169685748197033971170111,3333066177724300097,3333066162690603843,3332927624226421574,401540879395264000328808476326780143273325267668245453354857577292,3441027209422125901,4629977526081436496,20284846014734398791044142944172883,3404862071350639446,3404994014357568345,3404862071351425884,2900529274313128799,2900384138241260386,2900458905568820068,2900529274312997735,4017487970315484010,2792522048093436781,3441091004450421614,2720464454055377777,3296967015181269875,2792359320372525942,1862040760768021310176846822266,3441027207811513211,3440890868369668990,4629977527156751233,4629977527157013379,4629977526083009414,4629977527155178377,4629977523933952907,4629977523935001485,4017487967631129487,543192569822096,543192570936209,551988661926803,543220756855700,3441027209423043479,222465965343991384744147864,261155133346521670568655769,295005647204097173703244698,27747218096864454392731,295005056800169633320156060,37783111678449780800413,309521317409705588227324830,229723652944902799149251487,309517479982482315373722528,309521907705524752689806241,309521907705524744099871650,309517775202462693835422627,309517775202445088764476324,309517775130387494726548389,37783219778036588034982,309521317301597208548686759,309521907741557939702283176,20771663611648759644268030440979370,309521907741557948292217771,309513052187373504032684972,309513052259448690256657325,309513052259448694551624622,309513052259431098070612911,309512757039468324679859120,3404994008987876275,4269898481625086900,4630186451814726581,3404994011135359927,3404994011135884217,4630116075552390074,3405128185109560251,228505427822304283288058816,3405128180814592961,3404835679313476548,3404848875601017798,265987294922175630145371079,265991427100947726281358280,212794558642941571084336073,265991427100947728428841930,251482546378114711788469195,268409573888073368427510732,262354761052225871796812753,27303343170230489758675,30108635455098540309461,552017923554262,552013628586967,552013628652504,552013626424281,4522135253719858138,552017923619803,552017921391580,285334240503034159461448669,4269929250501966814,4269929247278513120,4269929250499738594,4305958048057801700,4233759698275679205,295012584026615990945004518,4630221644776750055,4269863279804300265,4269685155697146859,4269863279802072045,4269863276580846575,4269924866682534896,286549955228785302863789043,4630252435397295092,286549955228785299640728567,4269775323435252728,286549955228758911361661947,4269828108046449660,4269828109657062397,4269801711714319358,3188929006128348159]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 235763688825088676467879265334709338926451017554911113020794199549220691956755206642712346114255239567858268747493146916000814773214627102874764823584551914372563275414676278899290212799639598484283926544643627804355097664178329317748418334473650959574387542161494349386439409084267158643965912099064701330110415369532545833238217215006933692452745228362291618881034294843500974353481232045122600604544970154267776519184007042100043183379226558065159722202598018298750981275779912785287251638504302563452587413649334205609305624555999505412637384605532613375847033888849680220083281425193280642549008659788204206675754594213225854521817547467850449014475333408558681171483451762058816791555950234905283885892824012477478280972197090072685403647621823161307963493617160985787006502001216405476478554940643404229558760252413679822499222507372046303007536126380283495902294005885954804889391916404757045353636763981405264479327328163337227579540896884327840535432362448851467452482632928490671975738831345538436032978575118797244329986872193958820840588098589252438189285672396009902532000645526896882501599835898801676090740965116161674902143926042403041447429047500241095347794647968662325876620142338534367946211728951752019115942102837861460134689424818038660380331565769523243641393354021613112438974397283038674291102944233220789359718464058409879284238281867084059839795735309160072311780375550640970734058253617147186912854205862315226392145139870137699144660434308608363792796605394056295533957044364484747619106095452724050450248869558348311839163888443506929252730878611218294815505275132209124040204849073512788806557665896906762645813991467524457588342568058760813430591968492891311892687277859237144264156985019859199627419645750547738918570028586990663193491810906039486665283436561274150186928316745717914481189128525366963647941161110885750987380661580850555473766324945986590781814084416855734488642504128025800155631104540157019533773775203605478779298701307128453447079596916913572048320224477619662193202961674708004896454399834818809577038975977014816085883102247471147844471210409876779627205174442905551323775514808214857369665376245385950517214933199821949794109616967456000291119601968563301628171422490693703275624578281064745256360256392787901671506006149534191104368592599085843464633394381937469568700106961432771838278603769637425999867855050151602942758984859195226385577843160918410145030254924701629127278977147888530793292275888651634285937902007964543261807383554442183518419766053578612758070640915225917191934781481126926742642971888326930447455790127946577008126631349208958691748018931538994281967261624439262946574115086023516921575812156451094492660489682580209878202794893283342201158632314737760659105802812908470525918986097942281846593240542451836923105997868498555610485497034352318865968507675014975004601355338163507370237385512837809860184130166412694397747934636861042887178021992269598867925152868244805184462530814984607861422872681200852443626576176953281076763584756573764576473713378912633345924494856232661899011425115100511315414369925264779996189276310765407710545436547964854279008978697726139940273784860423557174265341804358855757593661865498520053996375787021000176974297212394905815162528590318974664977695315622810398051185314444423320405703071478342339262891377268476683330001247491356064103539560861116857812351765467327496026191985155098754812859258858392058904941077211368148008957584792939318012843192)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3188794838594632705,2540322667446680578,3693261792425294851,3188794843963341829,2179001769039697793960267758600,1584734938414475596268090965003,2900529273775864845,2900529274312735760,3765255604856699923,3693261764239571989,2900384138240998424,2900458905031687195,24794892297952102759453,24794892297952102497311,24795396701117885365281,24795396701117885103139,223678138114639618760293414,223678138114762767283829801,223678138114762767284747308,281713661005989281802796079,309520136601859309996358704,251482546053851139497540657,251482546378114710714727474,20284846138062690803795623184710707,2540322671742041140,3693261768534932534,30107626648766975491128,3981522957050461241,3981536151189994554,2540126954376936509,30107626648766975097919,135596509685301224903184765609305324611,223678138114762764062604358,26861179736819384499273,27303361114260523236429,268413411711666180753931342,297427631382417280946879567,297428516826132819005357136,3981663682461056082,3981663682459221076,3981663689977248854,3981663679237995608,3981663689975413850,3945494157615578204,481642735615069,4017692487531314271,4017692487533476961,4017692479478250595,4017692487533149285,2535564777426914143719394917478,268409573888082166668016743,302259497161586142177213544,285334240503047360043433065,285332469507516692287601770,227304030166014491901705323,281713661005971689616751726,4143764709392563311,4215875087505734768,34386910944130993798260,288967807336567047101922422,214005550966207418919861369,33945342142012089973883,3711348761387056252,288967807336567059718847613,4215751927169662078,269622632606906276981488769,269622632606972250363509892,269622632606972247679155335,309520136673969689182354568,309520136673916904034286729,302267762383909433500449930,3134819809297480844,3711348761386597517,3729294959841918094,3441082206209916047,3693261768534539409,2416686261009979831313793170579,3188924607005867156,233959137509047581510133877564958719126,32173914026069122268313,267204780931709796948556956,228505427714204695943625889,249912469606891004285685060992982858915,538793986374820,3981454772028718246,3981632903649836200,4629973128036498603,3981454775249943724,3981454775251778735,538793985326256,538792911584434,538783247908019,4414040056906136756,4413934498418932917,327677015375031,327677014457529,327661982071995,340888605834428,3981659298641624253,3981632903651671231,3981393199377562817,3981632892912417987,3981659301863242948,4630186459330002117,3981632896133643463,4017696910007614664,4017696894975229129,3981632896135478475,3981659315284622540,32025871844267962449101,30506893262559937262784987995094223,3909584115639270608,3909388385120828627,3909388381897637078,464035518758103,233961733657485314798940380381366467801,3981659314748144858,4629946733313408221,4629973121592474847,4629977519638985954,4629964329795468517,4629964325499452648,4629973125888490731,4629973128035974380,3909335605339503854,3909388385118862577,4017688098882206962,3765460118317055220,32173914188804359437559,26861684241140236860666,4197726519855430908,4197862859297275134,4197832090420264191,4630212839019920640,4269924875272469761,4305962474826906882,4305953663701499139,4450068853925100804,543207871757573,543207871954182,4450033669553011975,543220755545352,543220756659465,310712384565024142766685454,194651372189866627919559955,194651372802360576362200344,393666774580505,3981536154948091162,310712679712929322119511327,310712679785004508343483684,4630177654647831845,3909531339078778150,3332995813542214951,3333017807532866856,3441165780369030441,3333035391397412139,3333066177723907373,3333035376365026607,3333035391398722865,3333035376365944115,3909531336394423604,4630120480041352501,265991427100934532141825334,265991426992848141084933431,285334240503047353600982328,2476107382894164710101504376124,2900529273776127293,2900529283439803710,2900379739120745793,2900384137167256900,2900458903957945671,194651372802360575288458572,3441156977833557325,4017564951967120718,3296966987800657232,3333066177722989906,393660597943635,402469310053716,402469307432277,309520136673969680592420182,309519841453954130643533143,3765460118314433881,302267467199971058545212762,37783183744840985623899,3188911412866334044,2972668238117616989,3080825021809442142,3044796200899722591,3044796222643256672,2337513710559445538330243382626,4215751927169203555,288967807336567059718389092,3333066159469378918,3333035373143801191,3188920201175383401,3044734620731456875,3188920182920199533,3188920188289826159,3765464516363566449,4305900887143366002,3765464516360945012,4305953672291433845,4017688111767108982,4017666091199184248,4017688109082426745,4017666099254082939,4017666099254410621,4017666099252247935,4017630919443561856,4017630924275400065,4522139652303306114,144901349133823219849134191889670356358,3188933395314916744,3441156982128524681,3188933382428441995,3188924613448318348,3188933382429359502,3441165778221546895,3441152570391608721,3441152570391805331,3441152553747692949,4161781306925727126,35274102256442300448151,3441134978205760921,3441134961561648539,4305931677227498908,3441134961562566046,4305949251964779936,4305949273708510625,4305958076243983778,4305958061211139491,4305826106662469028,3729365358919302565,4305896475406646695,17526081815759774970297492456750505,1277705250585790722603261377965,2079920626715704056644019043759,33945288105411482238385,297427630913880183925652915,288960574339203587943447991,261158970269240612908383674,1862017788374426322114429468093,309521021829217316309974464,309521021829217317921045955,227302258882196275537264070,19797097653767791632988659221413320,20284826289905448847676945359846858,12982267460147251430062648569314764,222468621639056402794036687,227299897410698060177751507,227304324917506126621851094,1881862307326966142293371600351,628617437096413976125208966921281306320816194844507617,253896560878381844193492452,253896560878381844193557991,295012731402221048802196970,297429992673582371053256173,19960169120815644304629995424497137,178940503226575527728791029,222468621639056406016048632,2139341748600753815682359770620,214000090081355298722168319]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 97217260679159490861035524916859008523642242326658573949358627335823071122618256998097541946854318764267730720650454948763483656253718632795980894310755408340772546602670290134852222279173449833455725911772799205571528538300641153255772666518336210667730201732949661957134718835587054433850043532501247031793382392758093954785586219952403829962925671702439365654068814486864911910804553565343820959298227456013714194733651545209497505111114804287587627298897754406504033065910295352747983376547000711811257317217813323557781334590867022409884958863991776984503684931740658224930702674578394108127448606467963515227792001377392131854424309018053771792273347232651188485697369777706537276048028105465228057986637953375802956110227182722829043742546606924606620063662263419113915288658252399806671076205289384189840000261279447467656981255864132024348357719693936320620298420550841163027304293152031330212791012330404557841023109831756620463127580767270071917990092755569999459160327211662946504736214879385709754466381022770281466703357223982621972460057405057524817033536149615444596107118564985025047464326763677272480099366826905669847807334815414540215328832574785229903315366226738198316896165524672206186321971754433678478735816413800105880792642774860744989209207310889078202006327652304697191845480499642768659810642459365523029522223193917577676651366820823810207117050735203425304469934016455861882562165214214220129374317904433963090223804609262656776445981888462075334773438292218811961904576524247724063550063830707553292726444500789485498199446463117036972366329787735659113062658251428368863001691582598619440046007235892617026189237401984398744195972544294063617349066427284985804817187369443736634930762241583430185801601099565430371452549699137483659191219007902693456308190075567823174543003700151690423586051364217798495593562227583235204372952701535405491043427702391106524659556743026520972850878041919575308115639372357278016754063600044863866966457951409423028235065309967624131458253612454632303328221267037890524054999378840338388992661121290450676175736430143307266738187090393478678865846849421461322804685010382392069122617542526611601011747868131906170322909995252998199643494224912605361691504233375816520384904724966664378978505589125009329542081316559766118053745470042926204901183109131279861405766818708215690592983243711381163864330855858901319502836619311406038958011368355061269173810597489255546592439100092117073586664391424168146460365702592655800864627693669775364166030886246381767099725303253330155046995743586618084200162167600582686193985594655230674542116582785230566239431667786757900801725003745100633350662483268373975708525483919143198472674217337549775230201688357598936823912440581433634263886500476524974998631263106271363682302077282234559352037921482084534954252177745035192824833170610268751244202244905161242651003757109482308157642677923700634131174755065355201347337386772201484622420085690370091870286048570587021433390339691987178342924489539484882978476297589647343101743132142745299236554673574330469011372303383268076621936744777812622625186283094356675217137044965111162438514541730354011013415803880687827623647566387562492307706869686594865170467887831307323525906229311265349993419344451551530886947233496348612425069816947998880826350422445359823345809126979320630789193903943637831795845121100465790789988003719081041636271002153099779679471128407093316892643745934455459196418719825546791401443289704055955504821640180624852337335069090067730427775002721148534464740032353139982472997554203703460772927059441851978692827105272042670606808821203293396983811094082467219941153903532528937101785625229748221299306739294533372985689785206874631948359322469596974804679019287397978957531703081350493469620127382737295816263275779837)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1584749446704686358186202906115,27303343091059478248965,166828499292906827820227497280958905862,261150115507762287208283655,12982267469818657986979681966964233,143567333845580147722294597092966448656,212689055726960237283932125160844869138,261158970233207414619782677,1328608592659095868902732495505557891366424,252571250087309975635224767052653674010,227305210361248067991780893,261156904197888751336832544,1203318877138182205433531314993798633635362,2535596211121753634608466640421,89521480559777456015381757112859540029194465885736,10927915107394708986252654716848135907161062954,295009779653006064391700012,646567599135507554912149254152278144621507151760113199,2188940354106518711008780500531,5811884623607575581378971472614714654900826464538381958709,1214212565989171554516800363926843030126135,32470161141624292916793,295010370038774063212281404,19797810808792143845019493331156543,31879756987588809473600,1393942805972002060325963785051956774321736,287757109908769475543449163,2535598631334360073257549315661,2535603468218824695829374123598,562780439992218704839440880279215165392973480061222485,295010368723722972020096600,170161468177813165923924059079623655004,288967954964510066754928221,2367204931050850553443844570718,35273904049691459272287,295005056259511152869817952,876647803271389440741655637952982110092898,25476598186909184560250470242631268,30506893262559936956513822101487206,32910720952708175347303,309517774391616823043767914,2079954477524385385892320919149,3451284598551642012118139328125892291013088048185415811744995136159343,20771663609228546569633141534506609,2535603468218752640433017273970,34536322565486465269364,34536232504485276040822,297429992673586770173771385,286533720436622982919667323,2178967919116730649118830902911,31878351864505069878913,3050435380791725033103919595141,4522067079435599494,34684058707055683255946,126955472542069346786373882226288508555,227316080436573298571631918611824426637,265991427100947724402310798,12982049528298380028404998834241174,19960030464274294592935722260119196,186104982232517322365671068917446622878,208701371739604289151116393565360373408,1916577303738237712725997696316850756927137,23761694406671751462563,2178953410826303723212551110311,263305840055137677560052405956590493857415578864607592761046515371,4449939106989620908,20771663582629964478425108410547886,12489457272583550074175723276909843560140521135,309521021757291681923481264,2535603467923100116571523137203,20771604179638571621174652308569782,275168126005705291215505728687751970487,309517479477901026290974396,2535523666421370264075031690944,295012729672812405223931591,284125609867331494414270154,309521907543375366842171083,309517479982480116350467788,30993413601521029019040276230553293,295009779743078053717393102,35273453658931121897168,309516888839801699788668627,6277748302984790409881003549681880001265134409090853158614,78925593689128409858405032403226877480949361589977,14273816436651943170311017570728058301887463130,646567598109646045214126474213585162778964626818645725,25476598186909184560250469437325023,33945288105411483811553,126951497169917125697488933090860089059,78926708753618902003677548120447240887289095045025,9411464425918366172266371637545653601776877474,332092513107875,57052431259811711285051022803407956670926461072764279571529639,6394103268247195698682049415555744737010422008655337836049467297941451637917900756466205941940686075089975059316803068624953560304884571306430218229,31364986615292834296522109926305473880232009669331910949357546280677982207]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 296637404559961922183712511091321638903523245414617476879135433693069059554140635527562215451421529173907788547540656998951010552675901375908931392569492897649565268188298895191865739660289726320570265978925175492310128517636807759683228181264864533527714146511350630647051201929816963796193026602151581214448837037971087205724877566996580102057859210980401171085033661266171447830955444693267705799479084186721026427404677221097436545317244398014321002471662227430253186889876079395518729349277590299487277837091248207639056339042717316175049158993072357243348799218968629362355072659181183719295990716811906323202431784317482574918328242182740701987435410131043317522459943877849674140338673124178605482224260448800767974078420744869529725834236465396292325662751107300530429325164740397615688906152938584263176583186249160105246158821319739756776873217163143469478502910943497038873797503572112971640957785131625376332076239991566737376547488811527456522180950253056032441841510134652576749970345974944966910183267269394146078907305432536746122248357421937342144112238979775107961154016773842308475495144467707119547972740132384863994538231138620018502199999122418810853909370477730527492725813196795300686337421897762241742650972592718294918977540524417520070924633522247358281844945549272308992717433235318767013391871607787824933508128909854201989980374635651447537495356788594543701923489661628907754904998893657565683056926184814646555989740529443494731513220119526621766702227195622384560324951349393095962687596338719359128729102387266362049656284612781275405378353884120832819618520748461567788738324331655719449604729153954569011344555993282186628995419534932264725707295740705711686378399992114074888711631585121879782169830770664417708871520149331066510695093975015287131543312858083377140119366180344950844112439940668845184313458200093322724296068525504330765164993007507030225372418675021321871843317985110825791103228213174973591933669479288577621055026652449390169667119848765043556458660338806411960163740016417087281852548257272056848654234872760339889882611395274099484449276508053487155956977541063195657471579209891562942657014430491554178179370849461995837045352071781076060995485019340172072466204780634241849415814724786855499674386203676488145191834252196358977287028211488525831709215319717510642777008047837338793702054378810509847541242601041682147347585821615309140843714274701710592587275745516140101198537270623605890471468841843325578385698237782256321059718992844659611156832924799898349577367216213196173667042803815998218010456325542114580304531000213163954774932181650110654754793629807372050332451697666001074909719927306907217486889713127022640865943221798293818798973604940068907241052997243057637732901838814687376189000954030089401060888191855296215994096633697668496580362270943579239404707852098783013880431335266590299411708797181282820445183467081481513239510087880053470939236091397618895643540326186468858481492685959897556905997509930027274685118245274818526269153112437263368275592836509305249550156023050639585406187021337483588303109160997623294)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [297428516934113639766048879,233958488471912458624851263858265604238,281706577618392367849554071,10385831768338971542009828029907105,383446958546452815885368428660533795267203187502956954112133349564,19148654818123022965204587353260224,2535598631332954807236491755715,3723878399419406515654096601284,1862244444553102835293899584075640397414600,28558900509164714133691718383452361,2535588955499953958034035720395,2535530923371389792445954539724,2060145021258005555851467178189,646596464863280609774253687721438768298266708714897614,74906464186468426833344899113257099168099454075088,3783433712218764044866278080721,128623563030447116226574949408160742638356799701216,28558900489821163078004112544547042,4090301387899555467252321829092,28558900489821163078004110933934310,227302996751809671010337000,4215789310565007593,8631781203356565153937626084782490309680453157890682306801,3723878398829110705291095982322,30992789678531565876372490521919732,1257898213499792208667982184693,4021570643002557205569818498981126448025010736874545135865,421274679292481525910275757113148304786405937301594928241724277024,421292556478223907177091161441425600220358996809900761812017004986,421286128726046871215988993593056235569948907997925630640675799503,421284722655258144599497894376225437052671701070306070696944910818,1386608913275673965686237839843,15543174389212966802598034092636678601646101316375034306480982502139836859149701759476,127329077416055738672845868388908200947726842873284125045593765245899575244263119634874879]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 49906697703097823570343870956033305048760513825611545505777188913476563108584469386361291262384389000595523331585959649347902607600416213057662610886127095541616919042315102503831911049168178417824382218291906579840881396898893347528618482110954256490891809046976931295932355144228380324464479479158615751861963848719757047332011376767148656843973409485023929850732587325427300639857598308363892880912613509564233544593547037144958549817956722620166534558437228062185777741987289683523672174424317851334939011029139105389625904984822292905184898975473000635103152719266402839366745866172745193823237369008424217970328082215393956848026691866635646906549980011012042154330766752855527311008985892959132871220062666293166597661140246322300063084732967739009684151691705372950149243935249402156806963711317543763657076853669548480190348724768315634108261725988594588204404884768911944197679875244228898247529306018600880231759500185138171483997050371878650790886779036219528842129114483716943691542303500623619821986035912723886571984034500103254314302136657197122266650746544005059041336046488925060196572625962322944246431797300173671480965944339711964794893362447538138113809362274487273370976662186767582410037751347684305023644048934261983975259814757419074783251950391414588082781069828603463800283337635409893782766753200497134109424874012985409655700560948243892814428221229932563252852614625535755723379207586668652763666373240162024497363479043821975013842394725143758052513224872415607281189720822241196309172374464634377976529266128272160202806203654565012374304481026196484904458435600039199706127137657655979242771730639713794496989899430242658984367540805410677093374280514228745495244301829948510982680567453034721471288848144217254237280285470358659560659130839182443881108223728247846777809786375303372330886163059002433402756695072043998907360928635751733929658350955193006641073059449938724278881521495116733527696702801205193994036746602171665323239457258133562134066807400157205793285720002020593000456411123126545381042391423160216052731903754248020738709470217188444594492318948172249799497772791580785022454075286548809418847488885641746358494993638066344872485295840333811906413736431612442169416713854453851162396379343653400203271619956729156578228566469337688689390371885912056009255403894885753761669345013059935932127464023641184996980404335250539953367910156443286715219355478963173666107500307339576537176943817857841339682055509466199086781284865482926282583458462117286200536197198524854654995026709108397241796411243654448531736497899877848624760647652045827741464482748605427152203095212062021474153707575213534602715896510326226083819978923419167333225813748521682728710287293564432183110692719271836158084375153448202225623115884778384372911377140628847114114406822420709691729323650435160566733969878609846410402916148474717542425362076)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1862040760769246302469631132195,3783299521305050677263134081572,83086648750906405624236197271744299619,295012730825764712262681189,20771663611646397596335467165926068,253228318989209752806616308317693297338,1862077027363117149589393523393,229723652836768020453737154,227304325025605711818474179,1307410975825811763841018512074,139582773647307166123072249124260756808947792233167,215211524946524076824806096,4364990335613596728830167833987964686400248217827969647321,2535528504486444589916928033498,2535528504485831964019036930779,1465880603761299216141966263020,2179001769039679858728206484206,302339385469291069044269412297889737111036688758915831,2265004514635143648297930482963120938238802,210649694711269631371092478877034520079364512914018527001664996250,210649694760309488678800922344501624948174406789818178911540265916,1328609252161371889694249463030917960188862,119424728487663435748778545175298278503606816526762750641770283481763548677090,178940502614072778361291748,227304325025605710206944230,186182250858887068709831658,13918960993930592727815700705556528327445792793539958381484226906715620472073023879426829502530559]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4960268947403693920052376546616489103179315678344837594182472528532455407270027801604187278955565778912352404191121128472925272687864007328095973834562846967034016544692032578728940992577251811435245379486691892358958143442657961627267990849315526203725168540329567559482577889898489280246865981186493593794874782990888680015549286487574060478104369095184361962014165181755368857635872546906818147469846944815941866501546554731907173982530072134680629803757815686123418103336228626183285813373771193157201285675609171579374134098234003119348695579886853949363597347875003646062221712356304225329819018634927454246450196708321552724525911406726541649666889817523930881917646625201921403149352328737253595997301349661254303899523416814997699563425874299130155635456536029417205962820441304733528972483440150241006288360550129241799535142508112236445907795507758448776277982454322033157580759571672175667621909010873926729873822516367686863966401752024712229725334076240894241296743272827188989945664567723641045679784242503813088022656091263263819204589738381016048915511994785138224094103034122960301343524604888570975108733153822944056562728484693783490839364701767542563691042114667048037509283091603900223007503338973190746347152764625086199288251743077203721958151844440008341352974394761836290851916770672975840191880931962349916299934911125010771422327408119322409633226731692356213952832197389957491147712202077796381727718649036369616686382506650905019943253139787538545042324158570013177547139227387897035646450049888013898726382818775490472315748946461607259460053586004939694351715431204207697308527636256723540684167811183748754388216183939652418934586788030493766384720395336029276140826885456049677619835103879082412384936402479407081917944668156373519002616852581889258447299370432149955598218319296255763098310078633398889466813581026772133743213397149771586088961719714903754391317642136975273743345360001632237351826425326644451911692573968946426420974551767206778395708578947684089877066316132274605630291275516063957451532783424288951947203541119303736691118248589030281436046655437809764119765194782149129814414102036093932230946435877463941875161492674187249066605150271166959918608214507756503058976635249804046113952717593749556432906923143477567211344191630569585420396944764649520564482605204187551424895544910004215456053638363689059603380526885136134252289035674910344971153837724368981826939887507175462649248526945280590515873299932322759015824513157438661919822490225535872795350070284261334893391780349010349480358895441584944516603589838151900412991746472154113006752060788576570491734639388547396897837615001297300640748015304461101279003668101889380632513941174519950100964992242078033546943560221132847114189818204106830900818497982572556489381767417355844410498310778190780634172718898081500160395217)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [215211524946524076824609888,3763492480381300654491941323874,4169488446050004713983294325860,5002508480612602084859212482433795727764888354759561888872,20771663611646398244932978344477810,20771524945431133092949891904717939,223676071773181737152857209,2416686253778423729694073832624,696978714916476474264982386881187235284145,85080896402660028639841881043818792122,1366659066207492733503746379583384257021131,113022584024,297427631382437072156181734,30505962323187913631267886192149875,1214212565989171578701367990889923564488053,36906663265294319302616318468211496737128820688248,85080409446566175342656931329540638073,696978713942881193163225410263440180168059,143571390723706983691033610798794294654,2476107376105762890976389383551,166173459780890634394043350048433980802,303463109778391991545775492,3733781915305984538622388880774,288967364398536516628858247,278081128271184132114957704,2535528505667036210634339337609,20365975771641299059039754670261644,20771049441046023515519247469790607,3496253383621626832231899874708,696982703249649489134168797501668012836246,696982703249649489134168797521465664587159,250273620558495683493512601,2179001770810855476200010040733,149919198636931063114122657,149919198636926663993607647,6301992852211001708321725940399314817519661218131744310757,2582538038328699621729194622044833441035614654468516820448053908150242090676404587610474229723809798906617001680640067071]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 900181286046717049661784428193836980624440367957339009078640655260396009631818075714089726031347852568696556532793054584312970060513524769683981192676723016996890649893568210687952346543364868841842601832881258874737019527685393001039959081651425314623182606268066356949134365356063473828011003816061440625135312574521326374386103069487393049692023403613847370838045428575240954483571196076586721335429463987904209614855224596007264592397409602719782002503908975092236306472570166447069416606146573117517241354875784977764815697780873276941188389263108331952137606907658717705869929071318741636873537656116696448626197894791214648263646996688058245108818421882533475760412506980607270790503603682860208398894404428597241269307876687834810973037061158302489491127986150003640323694093928204323308611429938599034115529834697588317032763111390204834601686572628026874363802205184649876545891240835327250214743296344489834294058635961811106268795288277935614025686027059908679852309350860571254081327272636322412714000459856886526654064180360569792628509548756643598296865424278405794995391032793019933194952278155866032410866123129617120837586870092951699186698853394908221849295013936606055884818488388756301191072359465951122576938453051009066705947634393632012258439815467550311720344254983985709689808051238182532678885402215665981299960927266422192077521703622391991508485271804120653241245989024273005002172803250659070489341383740690336832779519899780130579500422454865025982736105393879350582170250240900016405385789163650649045426318957433278300214886019141079805190220356313139184894175145961380904722826882295369820804647288200284785144872763331340013651269848158365563387772772725853440889025598974413175738786965196511392453744134912869204644511802862551057554464829206860407848898939405802906490550043578247062508009140250658195781407849010339489374252051671025110956306208680486879527983338260262841008347410682190468347887769529888359754535115685474227743556160666621260857176128099743376107503332915918223717943821281101609767922112280190010588801581612113953575830444678384878848976310780784079578378241559881524946761980307729731112740949110271713225093562439154260496625761007008423897083641002418297871037523624479442211704254638823605460387272102110178255371716869601061405127537202911461263518499577392675184874259270961888991320659754351819192716512153149852717466787185241750630104820708333710674963567821057353183004866907453996703915880529579064942750048682309767688665793282792146727037598763876190413066899129143316531882528906501936703333626955164822414569033273611050451606508846328297787604464950803694091047914037443134347438892590624161341380035450762073243876949089694330035024289881399164830142629772167259202681331296658098468056886555955784182934872903401165915303799861069925751083672683603138398145516253490256506082870906845878787283403105341134125517903877398800619108723926618473724)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [371188170466722752202964757243454479405947712772163101,227297536119247087384544848,233956298011326825301200895395265824385,12576401373706770079071150592116527,2771054277270996346980935694470343914482292916799509284835,1862006906713001397262152910820,84416120135610191504257982858781509606,101555229588330609163978727,5394947075521007707562881617169843612963783508512555812851,51628304025062774036107358123022419315230164673395069871900671]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 30958257619107955245575652221967687783024945887962966900543176275118973526407842826713932781855237215346019065869722465086474434526475360376032716343326452016825473445224016014562091140078260784648140183384162375258854921256721213087210640434397823762072258809246051519088347749510545230253575860240603191111027922104430608428939309279379611776278333406634276636102560163211316039038841852440379885136097589788692647024084586236856085340887064162207575053938774660405941540215709098243039788423170993446445486377825371256187202249636225929808002056338278504242641635262063631947145196590471824019790607105867756036429916950062520822833828256443168797203082839112187807842432337514393115907942189590469013474569041610889264622324680806929994411774324636732722841221959289814268986269973896104298027422274558735710141393136320050914197318944303154688668551656980486724962773004472566315476876887591058304452973924074659197480701734239459393101059266551038546940308470223775362945141577086088852936898345742350738358415954620235843181856288207676164142795872731181612781257926519206511728294238822858254686083973035491987504628781823336609027186970186720632405293064323272091342239636294645189453435965213284459499830297456641101972067701480154644998102834306612372552030484336460411398452596079538682071188511291313394249569231957625459804441819505801640956562369751411014943879561891142030223066290954952067856382762823789300645967528459466062950054054850438572639485376096420663140288138886932782617868093833873444141671932625692680601500586617371781033484840015252391634973152999876340293567203767264389071076213931443690586621856130408292821048178765198711277671404643278554631916834246944926233916604045202581438341672277366209197662378677024612332607254922793465666471506000119711588841892603866085146226982022260121459726913744475927183442034534724484680252653902086700753773170702453053234174837015978354412986874658585488232952866806875887002258674123071446591495469363026725504799486265121039522827254981571230245269612214109987056824998049443551306274370506636329234822045164194784385213893545086718041339764897205338725518742195696880126024967365258189420302417061651554154545977253601861703947648061938377684981791323219049957270081390772129005170785038842887278044483630699066691294151160783007223745389285126405939172152266252044996592117258235232588505758366375852675408549484270693615265586281055042603890509274275241379628627506054124927920858392542332275101000513539791801060696215574819684753730260532140588196617962935167816525716870371355498610376649700450549823974215632169589205769470337707227582720036772697173941241408703343352933783814895907579381148057106257888536956809108759402130805753904675639910246700731257363388138748630528456982665397446279357156499866709693)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [302339385469291069044269382584910499612583891556550804,9367031742828528622005308426086297375674747039,2139414284444898456829077342371,1685195793038322352389020452920991988572961606968089716770827445651644,506845536587875380283955932196373248155085361022954061644945606851,36907198543071440126373368197893484794798324238561,1862077030608663110708699842788,295009779274655323624327397,1862074615857860480610784921830,3163444984615905642643902701516840179525439949645013240042,3783299521305122719465619835115,28558900489821163078034907997391084,696981373615817339210677008224256149932271,36906663265294319302586605488973998284331618322677,1862084287411306759111644629239,233957190397734095791747765663678089464,28558900526089675608296515554822393,1862084287410189730055487113467,146231631844632595875175642670782007551,282921554708838226303338752,309521907597407550073161985,170156112898653109205799771462936971534,2367161405736433252528250472720,309521317247553995839916306,309521907597321788165474580,2436547709794907636436384303381,421298182894696421090136549272609119488939513304554460906263070999,421299389471537190295680558822349852426724186640276976971307993368,85080896432399607344208680686349732122,341072159919317604138189873556739100372999412485991728886529358770751192746287,20771663597138697861373962836724019,34536322565486463109429,170161468227340440968850270882579368247,3773510849090826670666253617466,30830530401702795198805484865243453,11195671072365865904995880461569725013209106750,74901997888,103975590020780489202354498,178940502614059584221759812,28558900526089675536221329330587974,3050424500902124420003460172103,309512756895317926462081352,17039163253214016248940709105919130666702752073,3109858921119466423308212685143,29074789135630457391448,29074608980639240210777,866419994675546,309521317301526822622415195,170161224363048968507995225404590803293,10142403245063541571758180453599600,696981374102783342632902557384794052544882,421298585316004947517265709951167548651493960154017631234022623607,1307417024586530142936145742205,28558900518836120690575755157490046,32470161005284851632511,3486193907448872413047189719424,2139382849275256179978232547726,261155132914114519732603279,19482031696802539784592,550777491661944102792482655925635757606248872073939345,43390417008342508540862495965087507876324303396729015520119275,355449274034081807336002266254569360821106133620376013040781806065,22286044954958504708595,35758074437024493163550675916509126937238093564575388340374004,5296933205938143844172031998629887584169823341637954062842,2534478541676296380495168882536241434653100477279036570701506246265343]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 124176086009654691351972745992517015884858342986661271821744593535081241315788968496725228887621397437846626908962569425243401171430155144185850807113570318303565989678942257341781467010590690817279801253470579066795853655018264500026972525072943204871425646531008562856400633299179299874360905853397015976991204290547208487373336012085144587018742996327934223488669659020722518707625565728477410202033896585771952299252031709538519963439086614388897750163308360379656117126001482052189398198144606121058613461570738752905666899246182972593250981220669036099273879049747849354502121366384010840207361911958911481514513292994987059243331080270208988567228567137371217022648162693559441169008918138356092498516047528685394107110889852147255174995167993315908218804110696067010630698419678295622553569797765866229044012106809617607560260307358523533241938549518131736611170278880252193243953578482324114048231185768170389896829966487376581467695156568365751559131130585519721304101976001063240817758612148744355223268994068017008654726238567756913750101374625095062153884649404535051819151999923270229045007324806872027201337418063210470687835740186241202750358870078647172671529401312726829596102796691046063024613684037639560696766431562043537995512529612605388355671964047243465668215719487026848521036241599311798846875594635399781534853295752909908552262012988881750445065976221213922467672952349224905781631232840012643820639203954128141343861584677184161589044964039770333528484730259634332747008122814980815466473433873126061087902736537292856389723073819739452726376395409769886386019831578307997886917332655351663904059736600315441993892849673161318237474847240314879875305536752276258559442499486514173201665955445575409415328403091368274928365679491462913888180516984189014511689698814091914796201593616855906183131950386013729024642136354120112970337585266941983858593304883028862891258652207156678438267796750431138957910703730563256357340700837430551953864491008079744953901428942534321741702022789834677082495098911611088808359651728212364844767619536730289281067846609461448882152967041575543569595499976881364532961281255239124544354088986952159467640479135183203605498896646606040153714832308658291553993025314809380028553132786096897656890884930736922727601839911248847786428120529049645834478166669034425283529151760658074242989446566744276652068133857330721964696122288450455711426617574692775358872954063013583273246126052463526852278127163979244902590111158367607619398171070812380688716994936775369641391764405447511029327157449573987081475073335360367489363629134015729204263320434434885128232887679808904747610284065038801083065095870737095228682582153781079077445127280285121362766781656754841416358646962243286092812733081657818189951950657333942060023997852345542290647101713890552188607777424680177723228788222939594684427220526477768831706189473219607740041047586690725353507396440167317389311473884793704715359081310927862015515317907590198068908878093963792142)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [196317581409074182490880575950014672873827702723244567157794728500012849220173,1366659066207492733503746379576787187255905,5394947053961003740280879942811159946813151986516207520397,696981373615817339214071695524770775616142,253901430926938898808392336,127329563090654203885973509044951698737552119165448393993600674036874352422389811584977575,275162771528850082796306746579377605379,23964885522705764887605926236269998566676193680966034885517590493967862575,302339385469291069044269382584910647186523286824995662,309519841021538180491889494,9367750238351931961673881515684724932446988650798666107737,1257898213499503969488221260635,455783925712684010339978160,343775435119572537077578388727619083897893377980091991824107266575176265288628,25111374155253224885464008496944650864398959068889971966790609,2831055084975169947252222828545106545732476289239662283818401042536288778692512727,302339385469291069044269412297889737129051087268400091,1938453072505124126963317885601132298521564,1938453072505124126963317885601134714440669,114737691882038942499511123993601401563862595947489,43849554393186739821516596418036085009206980561890,443030841835873843333503759822146726945413556569820134,1690833366111890442697094905932181136730983302112172038202124733877903534415544518820479028223]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 6140953288791974043619780746446672059626302103386928712593254804851343947587431756048657594470552739100890954031547628194324078042082727028371967225386791094436331562935369201335357528695455475682243887612515351573699578405081196318170854102330164046952634645931104346927531702437860991653614565304454099878701966650157957306601848650862195501088944431419081383346881463076340684246764509590187105392890773311603655053634214535898259788969409632961704513508353143220676154231343063210753911120459381055102551188114017677726833169437134740597845175430606850028904743879359681673144570502179576751972289625316169583155787107620107435041900409688590815811721921727923838596310754935468838542963580967097806478522639583508675817099681499521247025390027464925500704921193596282494226738980480741325566674077861765223821649997550099189513051904141568393826543618478974177642561838424312738521664545023183372205473177710511023405783262497661150961922043172491715719991033904700391049153218029753353129185132043619040459672789755031613261731295141932608285873479566794352844471769386054818501094183458714017147352861244843625762678172000716814390088819509924636978591626028028030825679208643833423481781380388370668771510967109806744865916482331472803194786636048223493749189566881786033114286987235339646739943442833923721890281271925269823807682045944344348917230886142044120647224953954343100381180160176630466553266034401038155779713194329349046672768334318740483644794461912090360094533863191489021432183104315831913437125336443552850851719358079357679906792775042314800922677348310212176424967462289318606837885053269104815997015019456909364832387133252918220382994236686161711143189699874563819205209172670649046995063723831165849729602222602158221258567914572348231781368894216224554379984177925995936826444267053104249104770357979557276004239196442289611623318274305536631178757822034236875918929899725836682919287791297557639375961873470656695016778709604421068671427861258148441176598898971302147844164746828614559657874512095004745637858421549102016574069777742740960144436247456003919692224203658055370983919819354940034146699881237326310199996301937451727749809909114701167286951517481934434416367177461455780302803571280873815750049338530624750471649636008275951035894611502010676713995597192015843878609875471467576469673864015719024359793152548740983628744757855514775280491885910660363720217653103217680853963961062208831521530334314213928557593516524384445428731758043276358568469984427501770142233927319015609372943812294467887717481635366109991209271883201308894616890476527820171745183840028724923259168071557445404604824931464141660133055328603169483607042495609335212522955400620313335372291119387185600586298166732056572694575348867370177053654035013766369573347938413924205882740723512849396535783596556719765268992531537197384849295279207279384)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [421298585315837330817483503357284604445399395087059331642533792777,17039163276476479889332722964336480395108305967,34388009956585592343614,30830520495764186554687263879351362,3783299521305050683860203850906,374181325819976441380095010215234775132405367145155740,10660888785588778901054776067967741510870912159,170159196122078928687156436324649290916,28272478503348756735626551750448712828077070451559227867429459477091863752,37782931523471180516564,19960169128078940508553665413696809,3163444984981281051976628431057857867390227708539291749676,28188894899585663487283,85974250721146416283045188840406698351599197975993950067412279,1584732519972108175907804958106,253228318989209752806562236530836000155,696981374021416008849682349984063517511162,28558900489821163078034898870521339,23964548511852888899241554751815535165268364427391231472508218831878409727]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 64644420540505168290435085742327488212140445573447552363456921217974262890914977617288502458025960539495528909401357710895568109361073933684792689538132971429294321143027991666401000919383533216262020659723937961130775486263846437205412108899378783742336232018205228618291940214656484787502950650984442543282070960356016361099766923674291469873825589759370953039643507793457082277862415142397842677716647320014678692695014539912006386887579971667565584856309330369076097835987837386610235733174144464869286918307035928667560464112922733254215235474123375944530425480359756080404147769964030809088968173345116528145761872558730537815101455224491186043092712531598928615913161730325204964155050501107476258733046310234391649624248723066486913447751518662262474840052977634654586849116329824120461172310142413998513111899269551083896744572695698782537242198045109282111951303607238695279839314929629916578111880722311668196153877288915211790109564871198275737178127263701956985862674277787217472022798091367663926175025423316435637616722627548305102678212943032915900328993750926818404195433891106280339987232493689345537931242338026770265221150435826057916223836329459116983323260373571256907852507268483880311092441804710119867222924088448208902170024557755842545545139225642571518824016920079839253500070364726969333046216731618433905017848369537885739388636160302813523993631310359831994690531015916106726405480330376760552670918624706103292110018941640268328709263034514179589318144486229495926883895054719415548873233161598870490673719422173164442872853415276127511093831558560805827379019123979146533932926191748253046580380432096968470019273482748193506360168190356082524453885783240825748800711582639523529682413269679158761655515393780436705562062806311134677927767182656083066253278815694931370513345707560249136597647093949009772738489889352722478226693111249979353560166859941262406762482647359890657223628484536238083701102650062662310336108422212858865590237132640533309788675843050580084114722302104134354524965058441617385780826833486717309417945772710702321393952435021149414900293536630884059183126602184742923049371168589709386044370610515736294713431627276387389359747802400283196593085089935801256273085453548110703093796125992525514803875292408525126330366594259464779999850518976092450243163195885030509346582486123222772019209470251027195757804426409374718154372008133568341496717782665393410247121185128821949891578571096952999254592751562550985834918441309338902477181246238043809151503061023419021963318020468758169983038812544833603833682592869206567091769230278818120839577251300436510172597584241828860181625815478934878398028985126588375073100191593751569093173223009077085787824759318460253086939351550133216282375184547301200654706310412808012448237840599788775983890764021971949065754745561245646903800372699315660675268378960750809774034813)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [940938405446855746217008320051,83565927869654366254693435583032465133173774312646450940268107,31877649283167964253786,18824235340775347997534425465769569,265995558306801545015479914,19797771170528532677318195191369350,2139398573428091102713608949389,696981374021416008845697781199944704380566,19797771156017880778713777266511610,374188634086448325000167019619712401150160352336858939,2139382852374705366970240094012,295005056259517751550955326,213996400102016809448689471,20771366353693719840076122569887594,374181326221449747309086030930977327372688288578457471,309521021757291680311758745,309521021180690184077528986,2535523660517745647532722933710,277818063226809448945831058095985020880,680641837828663489052670360903226650939352,83086648552810605845092713786143035357,374181326355254218500269769780191637008578457614340072,83085918346450797260202215567088701420,23204007588820613480526145521405934,6459132719936411379694606089282998640064250367944684566242347869130909447482222690967970090541920620034576383]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 82906980900703558033939625210605062437764221572810705516251734704218151548739916860921990716354566173266665809114308309551576761709256175032453563377707674855761278746819273522543354367021102592862543240520146932714607930826319419262077461516635537899640626094561378341663933421525818694760946125208068114263965018145143928732391595642318941673201787515312005331505026834785714806733252449022097777273200170636129604194535757715415207909313239294414544571728826626419360373617546541537697964049025636614613578067123829383249192692889895165555568096463121953057996408222655393148725508400744865432359285599675149227201350338165996293481835932226053731396527974823398078785862536828449102025172022839386011124008945232671089566340129347306390762072634821940892930877747557515472570018488214421452107690741871982383274361313040819326030920749519552440569577572953136306265590894574698995039808754550964622491492683312212389582463222622264196312359787422934165777325013564756189991096511065117072913573299190461195950824230610313678815826453262025841649780588974937050438666328671577243196985666031692810586244221763590360242474259567286250738584863152982238441330518547249932083259669314270778481819185582689951182466968237049807928888854050647025368084367122240454997926206896881831072737888965042185396467202177258643931818154363814097393783255179681306453580558413888435720117725208092118687645622330040779035458743034019070494479659925877844731862262406789111392811013690982888147233423361043183050506680533687224636814224190468684900425527935498365861979743095386249312502729091553731397339782277536067593091316928328459753295836541778926365877071994813025086277125588536697818574017714308444001399646941994001618951658343460355649740276971843222677017633346495129171768488785374618209595432159098782415711080325527720203285968827411894557201992102254942696502702057047379306530809337397449100273602831618949572460077768583489498489913506291898197740384978839038700470274602681986359902566483898403363347439749283230331491450252121447815336412134573829102662706306475284364161639222296735930276343892629616748676165936974203576604215117689005769396728456513406673723151825726129863156171270758912930205579666123374493514744744022929578246066151173171883269330751206976582644872082537024926059719736604232860959256310392718677571970134643586016238151491360008889822995798221180395240064527522597137817236286606171094715285023233408425155525009113999296265726043951867518107063897000640884135146389443774769007778926007160332267580864559070241232079583775414987799871885555369818935329064208822685447279939860441802070589371801079340508970346996948484613649404255135232873455726591730881890166843655545420876763091669189173385542107975695608167908146732596383188239648961983191140998954169418141777648413960046636276260598320263530211970979777351241714307880281852272909162160827329770657008166388268)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [22286134879614078046288,2139382853850444818098602659922,45676431374508842941906129176664401261277267546376,3763491271455481050865130688777,9813509431482848688682044031628797821691154723,2535567191292615268062612574504,9679214950358362351881071649998468476482408752,3549230175824269617,24988483292916758186630120108118329,42186439476367408811399551358995450891112875267313582849797513795372241217,12982128803609296297551719360385348,49017397430244399458362390012383888445695937871324066058228050,43592706479606124807836413402572390169274314409711334865686987,2178996933336257329013024510413,2638491041924764999822064581518808377377927754222786668927885763364489856331731411,10151909010954544653615274533096909786777707737219008745950,1630519081726165867588247386557929498668766639747369608572087960934756062830449145,124963653544842421891722730371380712215051489137147,24296142389051553888581171793016158429723620444679850774322293868370514431]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 95752647727999672798871279489091184887600382616358277369109225266521457533722516827087008493436285404489941893497531994458006677777118705853181649171099641213499487595211417513096669420516001442727768943685967522571066775849052364389583521554875824746324654309395443777647195453706389989440290077942679666175590202317788672871659041912013261636211665379710301596870319068106804128953126215373937072036491488669855267430405763893930910956823500585427289471865540061983127097073443688276740099280253979029081230184807168753373132889967159243509725072945001793770812327205814318985726584459132528103890101110458551220727698412177010850188530570991896370048265885672416798247675394997630447749258275123088535745555103730533076655618440283216781389439668146749678617655174150841326752358020248841938586866080382963842956296984897786098486829567020268526674357169358971197346402843550078629218117982751556839294506895140658141279304716845669582615140518327322700394397506014453524210455488235274732475585233685787167914374078240573048671580551749529313767282860362046792083790213897967902099483559345412370077343333664648072913815217965257838666350770661568616879467850094138556240788151014420289398682838486491450250789217187676726516685536930818170214075761170737070476247724227404398794288199088401889307864641744272363805974766833561698232449721817840925167295727709838640592664186660489750260862963917317407389771385878955647756475371618528384912510369046665639175879397244475119883117565796546116272240467326004434751886330873629751534212536346794386752252474798655994369693949169479921977312234246502205396076118808792171626522559717547583472341109492135172330545498472020289184326454220417727563913773922347127842856638092346577852055281620435249910331551943408338182906991693421786507745569500641682075762757822152931133759801179875916777619021880679732339988507570342335456778494675440287012389441798332723812340667492068415914321835755655016774480345717621230103546143352249246121079319397538918884183445183568791547456171925671479393016826712398019477494758524922532853242622926598700210449291078876357541297802279553557086645327819981729197942641151194514512164656917656289269697997020271359182613406548299087739433960384587514431965390216540403620704307826859089529988202330572489881358589222148793991618029771542563538408831158811370393350481675322951127385468542366261927156850912424525040860153376523849713596599892180280236048357221127831787676371996340928344258932164599708122772418313639392625331187783526278556199735216916212544665311211802121969007113095069223842407101192593375367680465947861242374708621974337093025986539775100736744744003381429084568874682627617555933720243353770277008063895751890081288107126312207907186337837643846303982267234259229104533612850456)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [70711110351969757193464474875387720846989822945612117498942184,18596551996449538069246,144231623334843022827551643220410389301,5321375302686294532206593432931199971835243458214836491100,2535603466890064579184571405152,2480522449652558011390814505690616169662236046524454974429734495507313,1897304055328955828906593675209241296974974095320644181430545913853411362074973052,421298181325352138458468926630503068312364365299172235969038832509,85080896363045947382709650666073936767,1862084285050087471287615640448,278081128415299336834929546,43591161664235998049746741030498337307144451524616451279737743,170159033932141247012686231631111541654,1197938162860519661410747489449204033311643,5983515178703002960204276567558182223790393474749468529577,85080409535697858171204295729114796977,357106630666800597454969272707595996808600596125370480037099656177,32468539656637070857204,20771663601974991489778396503757813,309520136421534974927131638,44196117403848823350481862394430661512096163869458239481893882,9244495047288632880298079136369211588201273098528300520447]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 43785676927082016524548168743856084775409195617359689849325295482610461378471314925370586682876433482629016855929780136494561238323880647804294837423071819706409616763009487890417798724726028864200426458453489613879943846040954118263651165165560169733029151786195902819467689661631417809445881006099033782338257404915979371743015196126014465738828168343982400428518316850069459517543466806850973433964374898533079003112785910611609288451879750837622459792331978387866480843280321599011473330150560014609373724008149738643633979930571595692087946996933432636847982450758394176984485755325175430309883537162306789730996038798254675402430585038492005508371749344769946060129825271880893269743779269517167052406269306693721784636270189674633506947523274981453900418177723019729990362523534993924737455683741069098624511108430533104334677372681506518772813245032768460104849149121094042063612721671331796282116347865242282571889698474434590435733486062506906714434461590667048270522420516551279382024131422956290923916061385224302160865281227039747694614470818503153208596065550232607880635930553852715540124208312103034318197989574444032043329438486042836692114751192305748651297709201997303242895521497727831474647699597195724584679287414477191757598752592936321603189885207409899072441759102772878888532754468941504808668682906599364994820197658462639381257351434352331038710881977453506559313005332023113277957559129281144332487339930281699207974983594519931655385246478541229385406899619954022902958677822335518617198628697722666688762065862278801017992886132042387970758902935035326919647996635067655355227027552427748209953896268250017851298262074556543100566374629143005765104275594640861732401326447777294615556000808320281289843482029262049698341143499600226017901409630775273887368419740912498205043645561832305239426600633377616513631748268672475631101655467403921274878650166686189268352542333547227837927394818355078148452289533676483327392333599910309371799323333816551459833633817156970664479971168970986820351881237376824709984530267061426188625172753717377864699476437330947270384479769279000657123424254091122511900480725831875737300660952217497213826569038647398807224731322521688405776412634830295018206937941359987397350437519654785064258356577587803210381304170428380488681101260939194635460774567651447653111564148527310588020457014296166715733337073191413043326640278015934521451974607054598333806440143711109699200803884966769561431305847998013223564728935478865654537026970352962381392073078558860731992025711130769633109336429456113095509525387509288635745623523533805843262162471861939388709371121173621996731635054211347681707596709236982333897295335333685480011712771436275852337334968955490816091296468295794671066672798431377005794872786516368377383162372385236792310396267284401071370024523259872867672213477)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [85080409535697858466352200908467622933,15254035992299359008612283017778204,19481311094466365248541,649558926585787729236432501060783582581652538354226366,1198462580962195445604309554368,261155132878006552507339976,32470160864543335273788,646588792515158416256295564035216054654935700834374977,1862084279737208899713297306946,2535528505666423584736448107843,170161468306633891232992272972762731953,5296681772118969946874181231071315715221860207223984543154,5296855383898468566515554498640733554190554042025097582013,2139382853850444941243904972227,2030448966096610019133438318021,377181789439702014176648166157115348774415702184875463,102314928117140862384284384875413957347581985707464,311024668748400588445006882207648234732061137033374958544115652059,309379164191106321897648062401619278943750766574314834124685628909,766339125169064921934856523690828654139712562711778800,309521021829408666232444401,2416697142818636353835506488821,28271265192193854501119666830798043699028028052092086641364893851122587135]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1772925075437947702814382427839987911773836210102755166203211449907859625947767675603553121094227944794842672120069421624366029861926684579375313974513075961555559477972031276165860661658338125140083961293059292373520240427178752014912085616249513897924571228571894330941538952482901317316267704790546204682141411849355609862452698278004578545941794546595198494535371447734299326118955816280725966316671192129354324471592073425141455799616371905556879632404214608935373502078216169510547073966361543769785357314114674036643478819624246524337322372052335864747200564149560901378998733512893807513390117128453925484501082322510552129518907068969626240665143921023872423029497855562825053143264083882897591149334639122919735227787028242617565102617883126345867302550211340030079589417518343302615456280184531735111129051787632093870247173377315825405371801383190377407615646024924959159772160605182581216545360290221161998555375942483416605632959046757718827675851323032952897255839842739494455530035053934189983696102777942350342797625016590013345215441395105583816674942212025965452935535812894878546996660170385857540495599138124886524225369544781760218442202128910296879778051871767632674200032212012047487846009483379104334148724409775189630055113913427380508030729369513291663141565984442603291816874401833320129894372784457228002509253327480008540493371340238318093233616261859393266498996141970094191622387255688747314891116554777728325122983455646448081841660596840734720124664780523541127666932553478349995928865498560208960871723274935910337344405731097665092847564933111591666767562992663630988363134320889609295057217681473417311394749528897519223239765903857292401440852464848484491711599434995806936696283362843424365174940263225966464538545863417307625724755982388533039437323485181808596119476584500503298130967767441400608930003850118836661461612913477980667710142771645033802239193388919088299943101643934818167432912831455319896372140857514497577405557005309470077842880457291414298710236781147709368498658558339308584307150331562752573345547901197101639471896895771438885349832279417931763418348015089698543826063683428594648537488721522034309269863423699939469279431461425946192761684240704009559748335666645506444309591117785211015776375830260145606558204812510926397026260795358665277404641297904358855818197420392321151845378061874244241561687972467171104535547585146533036061664214053362552838967998940257117453057950468463079186977484272662921400222687556116468832900386876372257304975606347708464531762461384042445982916957679317110696941055543300020937646266998011260647300264778532530773830662104643619480100160839241684440031283291737808207668253491813913293874574662239955038996612707219565654084219753953603015089824176542346012797913725131044959682182982235446771805570722605041496473428943745904893564931294005)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1128483881385618805554069287878209042692444519894799939,2535528504486444453575875581621,182568018140783022021826265,3109858921119466429900986963702,78926619550630131620744620123337387900120093611768,44214929737177940023702444343948118241621335004923,309521022099644417903711998,302343770464841237515899738711523136796504599900378909,2060182498991701489093278455582,2476764245764432437610655025544312726561204536695589361502,4326823743913770590786005351571038700541990760,9679214949694722147367930591900117089098160063,5394686643233398072490425804951673236985166263165045364672,117381519825432340023836334357429019554774900067839999727711439421818144549300101206956012,26063933196783357180751944887122227550087938194345591127426170825189382143]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 911450047140924031027194014045436420797670814815902862971831815481485705610186526628835180605839193740559842012586775432325435358605471154993623913262288436041502436386953058730306179463229098888770455800318294482659389893444860062057249747296193814540693194335855090750233122062595345376765738926285244116042346240397850292596320132808879096294453398995414546288600932845084243479486679263031696768745142521141152758462813997538362688661596572922979700961451770503059128496893597228329128145213138559401283522657278411958837617701351156076888741476362899998481989367850243174810647851377606731879099447205143211507770239309431119642855300528104993331245261857860768327342634901301561031912904087347719584043879005739497288732707227568099311193878339467574877481771641708233772869734598095176184249087128681912952788289238937192369136314401984725889335965704240475161961294938388138890858023174727121565301120994101987854428535554641973716854336855294073834555971465669873008942738690260642802817528451471523872283944541526521714495039367560719402664470103515154607159803179684526690498080528102521233652524956757538848777570282814533676526411577111115763436509077817226994445360577300700334783743192226370785747264325745067257451936465404595034349455283105348855942178924052757696569851496366067048751552212472574292852134716220567636933637706811769648691847889032551804287707213160763903857805941444252012459178204258014060321033146785631894364251230305339038100602210528992600823983051915610367705158480741771346582393135375340751289037569456323727135851175701956269392532523059910099885091384072622074418511720784169769693530189623891439194349202084919286916177687288519756017612391378047233033616470988378431750375085271052178615912546926062710136275968069873424326230876514456837122741441221800949488149439845416172570263494447135907459529572232279422429438824318237639031586477876555835169657279564477033590450905202345732111497380346672316867214305991149017449641415454556429053921126409940275717864118906786065364640626602070805535164724697849453525014665494950505947363741014484890616214530518973722119999039108609194598436964971132162657511922443148911994395793046910256775745647860128213940223819512127460797229536671065904254945433939044010009132668786206035326762512153912814668042882154606135438778636936286745143981978708883404947904940700491533127980019315274692223709612628940463582252515831505486030427135369433043642058323510519407793726942162767369648909782055914803128716351879728069897746291679057148160523563330345386661524028318987804972379673043479519884028006497408438863421815621335315287088238664661801112292066620615551984953794570235168389185265045420331354164748535598500250335466350178676691915580088864524234830891872770083675076101327319732315239691113436888547467286301)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [4505207918126748040978154280556897029375580285,34536322565478410049662,9244779440161534910760419624682398889352559214151657871507,957874756465781101858724820616612526772784206997018785,3783299521305050712449117706404,25111374188182318945286945406840015464836986287915986397354157,421293561427583607262889799490857700335416697309768352422589126830,613532320290991,85080896363042316620249683705732290736,15701118573208193702105767635496302538034010296,16815458861066192632015828911533701126926522558,30506011840789780482643027111467200,2139341745502133229442694797507,6866346351972768839476850896023021729844276401777173747912,549952138443206538298526488082429648492745,2535569614163210270363828639946,93546720629981966760006938847089824081539987691730,3387157494051966750932156602580,36906663265294319708304124622502055401468151126229,36906663265294319708333843646220825799630696929494,36906663265294319708304129458500517829145593829592,4505207918126747961741528990371263681340561625,5040518367006364036525370856106612130000066778,64678985653721695924341440891437777466749882915035,64679253262664078291819139320057049247087954680028,69060457571803289633165086500124929538388792891613,36906663265294319951693043493394743264500039211230,36906663265294319951693039866321794233065389086943,69060457571803289633165086500567687466736282949859,64676443368769063433303305819554695553538201147620,69061483498646536922869757174942088173182142306536,64675952659810580878554032001976080457430225836265,69060457571803289633165088919009622506353338013930,386162717001100412609009819357677222213197427366090987,386162717893222784665115775265944975842290292381636844,14168612792238378768624,37783165745836175874289,658570911057044750881333337733802629789119635933026546,28927161102461859158259,5983569022246630684361452305739355208147512409170119153908,27156814112127991044341,31879504871771583699190,34241048387993196058871,4634640696904267884117021099464562969003253461781798377720,658544238652163461903076120485605557624010915164117241,36012007788691680155898,37783183533699854129403,658531084379076913145803931268514799166447625064339708,22286135026951052515581,2416724942208502436248903014654,9317956058026252149105636498161808210973302493183973185791,3723874771755891354516119673088,454574852319145377717311745,178940503388830470720084226,76332696027356538905728285149684610315472155456725436667975939,51427412453174676620885751683667952940593402141432443732154631,295005646213127108222671112,265981981647278481251653902,302267466641313578116733199,309521317301383885305698576,227304325025471571130571025,36963890902581278744782946679993810366997793622963673587177746,51426333300905248333598054616721815304009288656862179104315667,50220050816015140337246237259014383970614853687133812279400725,309521315283707463119886614,36962615824380160488638593170188711300427424074184107131066647,5040518367006364036525370856106612130000066840,3486193907448782356449415977241,3387146615047755792576671963418,2535603467923406563660082731291,1257898213499540007081870252316,4505207918126747961741528990371263681340561693,2436527156283483226676721899806,3109852877228238113106425731359,3763488853161210035821708499232,2812711000025158366473415711009,44194719708050619851586955970294678853082425628362844471220519,30506893262559937046585814647855400,1267801729533547841065360972073,37967368907902609169784548377703849859251078387959011933083950,3486192700884326153643471722799,51428049965301943303722951225592619763974814049257554128066864,28559781940611000341638938524408113,9817835173803248191738478056167730,28558890586300848794992708804335923,15497494193489716553466154861615412,22717893338930337202840706654820661,28559227342262408222011327688759606,30831451421832417063107173733521719,15497008931874649060930056977275192,4745241893438643968638427498582272066595734080075333213472853634505017,205710770141829077234018228145162669578443088758711744406560889146,26043852017422370636793523790076219,85080734133473633892225028234083621180,17525953113526168670173089348999485,146889511369403379688679748809947765054,148219307371725046228104183661603019072,80427462394501091991190860925938227521,166828499292906827820281540474875926850,85080734083962077540762162490191436099,696956780544818852906865717762538978171204,12489457272583550074175723276909861153400478021,3723869934872273547238477420870,45676431374508842941916038742640836077945134438729,36963498580726738720706855960837305978359522342485768326797666,3923649567447739810824866518943755909274226106468324006246,295005646213179889881766252,9317947074175687476045398300111152385347010901152004233582,34536322565486464948592,855424878401906,2967213706501830120845486958573528580460167863595790948737,111947929986,873017064446339,59179064712635280152965,505897334765662632360035342138063374285669387288893831,32765308862096431929737,3776512036592494958287406236278937331006757208708614642059,74541088777135701103793977905078028421981563967885,4291478443059484922928043469222949515778002935057324890512,379621450313938518376634769,5296933198994628181053254226724040687282423315483609979285,303472260372298475667937687,2535567181847251798377905314200,2535582907033158461037272193434,1198462580962231474401328519580,5321198706520452564545181045206261408633689211092735547806,186766919199930102154062224684907026847,20771366446786321243175550312143265,80426731950412056162511819416334293410,10142353727461674522191672728607140,1725642299275955886629716091657017645273744842023881685948818931505573,357104622165884774294104397388456981414515760505096205539473807783,10304424831359697510227923646306728,295005056259649692946291114,233954431841438922986207036459745040813,10973219020360998240373470658198802275475708337,28558900509164714133658722028542386,1339513579948089040129841248959328083925432,2416681417779997295628741401024,1608234531529035093782450514028236081783166601035620087668022403477997473975687621,295010369642650810051090889,223466512517048359391325312131763544947726633193286021119259878693987319994839,309521317301386068491065816,49014700232101779390478935536132109191677208577554081236048345,127327923193013577792101238837695924470357496770006147516119313289929065289025737858669055]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 646090049038297521274669889538370311269066724518235301581885651844840417008969502503283400198814505349501282888843789480774149455063598883882373409614685032250348275827133317557702710815603914956765436291319850392085909981211485872340296352986557798572927548067546741955752783335281300469899738390261661557943361071583583552992671286107008424249536186124439955472573723076411607828308865653394272322937173500315952544118776162062953432016382483731277938065401416458979970029330364288583594416899066021335927629008338208178276463253605254188031744008324795684595050281528775666253928512668415000023678115865429844828460160679910430813897333315238994410658487506353541710829842528373264259103290229407840179025868920191097289755500011640227428243708311284213776652828320363523777387751487397881690372891865278401902369447733104572094290163749599615136419931774848859130927942260639583942661679121574112282436801955236919547432837644524447004020887204910795280984984567475090650233934734181705389433938269743036602907104953982999557990015381021579893880635807406427908049157844175898185511563576505876989494433897485672680124380265284593870333601440157963399067644502878037543682166470553424947096878580588013528715195197453321615664423622719402763554681040798582856863548406167632314800640303205289358898983253469535517625101364873264392869779043828709770396061247764613021087715916300169135288383211724808432854076827164547122603399672100810522440220061730700699975222819639713241280874220161972197485977434914586145904113847148057087236546672949084172479960589112680460657708522465220140752153300808024109359991945385186323065812185022234308075168107159241772932459803333792697616956453479024674586590271585537945856663853796460188194769124142155170816357528407654381148022551834623522956573334283468190400248769594176591550622572673784490084978956042250379756804110226481934443493147250517223432422517941780383799155310329963385376213649475224625155914657265749662271631162820413108628545417811511668205623799890874549965493329373568525310784673471376039526522825674675429510768832789670806330524886955681219743727428133395506241522432899603970830256114405211804674578827286787937859501540116314620024644124398528638497568896464344165412537288311398193033163558659852257559262215839084683860500821104598002951317173304499142541544889248127446953781006286606133331397280063045868740334109873166884783696588759420132460061714101378904067350755291888938588749602101234374449529345614061711235085234284523480501407450123246289424242126323926150438609591225084154756060454933274066463991772641473782565622496496969000397126884445046512700924950081657357847277325472220850808620968276352528179343423565534788960536065819697583707724806529853515146792535219022217573439806313436864501267913343056034706857951100206925213988229722753000422107276453831464224842727791006833112894786487979391442672343270488358054403927031660435117254267117562810667027159983026141529009032574375951905844283798724844901191862136581897104274997167385372485761698276487192555169271266098862457982711775109485608686653868100898403175038829323263983025358339511177300556612092239875383128851941914679154040351979134046396506282381100954644815904052913427428648851202978903260200344417801208746568451391859679771494498507066885423860781985636616041275108617758815890400357652558707764059253)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [295008893182348861791984152,295005647204031172940552734,15542959417569419523773405771684663528247116808417371637323779519136173025785362700933,3040806423384686451242166516731007373617471675122833611490,2535528504485832034396907985635,20771604154251276929176833787714415,2746534353002137675415673772392065580181288772380670745507,28272478501692204135912193580368060978826860821624157977790495148772613052,1344958095141238919487567035523473047608256,730398605023099657508565929731853479025592872561597381,2535528496811734298159970933703,23854983298471620747161760107112793863000831336303581744159283812478933973,14814451183148776939666120309757932695264058165727940083375069149536925460934636788708,15543159542486858051644799734395385653874167239954158115267554970096917456252014353384,6972952587489634610536436208824187694402073314793984010203375639227600426329141125241544890515199279605013503]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 228847843603238699096425766886156023470798058369460292819812263250810073267980876702139277863628513544658842128884698677364850885283898918610786595669557085431679492866287870228050197660987298323468027408845567431342746250396469805885553310235261084001958822554639745091226803635822472081638698027282607878036642459630629070817172473782463844707981314261396966475087552900379062904811564868622821298134568929737532725923435176287136749178385715103115221322802155978448801722981226131707159501686013727577532649441415174231524832264148308102549816662357712304628419253934780653513953082976867840740315089982178045668138917230450074499227225404409142082175241518090126235873817097773226771914053723998233977735770238578610263311311792565750189057680050741253001559362275534267604306512123092049007462964464665934663729536498309168388014910837581105502127308973858174501223524578789317484403096573421397555176573932052003237524835615982158390516855429184141795568472103226640689525972230587280894266843919796494699487474094253659439289563632303133102069864400963442555111738700749841288183426779306973968999511781147557077203253801165426527265634993261909043931958322143570397137108710404292425866738712594549633637334538366899760531622517236899288452542274464252383517702363541875183639060304856454450910632819198853193118947229657101218074879572808873261052642033415093089708725672149523961104757910297424129222680300644915625932554065488051728832043072015802771692500203263751385519546408327718984031493211190588294489519927852152109357235805529761173001522957461439849464361320563334616050039415676855652830744077632127941717635581091533019374209782180988194565715464430520300259784953647229987188750024390574868953142211715778714614226952050037367672614051076698768889235144748757806107918144031803192115531351234745040145002703703520561857804815210361692335673023248102925846956861210102962556159020283244494445574789647914052090633577973504158569267839110455297223824257394215335911974177599130220568674675356715332425776850542486626337773833619332841468584159278761321962388078730404904542875075721283010688497431347638644540126865920859451790757752099398786952812156911349161260838192829005958467618988758979259225536115216103536444957800772509309866563856531881700048584201217438370871642705206297922724066096394070850616467997487125020939711402107244587211051434373185263179595863300808310897877762146907120895097373418852650191635151792653721237147386989838859104140735682441851722832632392040898842385293894875092487914430071996414919318697916777163953138398563698462598932075443551618876750911154502198156396636089632191906791644395404406248294476357582865791547557904786298187121752875038684693837410296880650538633017829407952709258256777114478975984261739763864762787161681923994484)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [9946829341247988720058309941968798556655377476,2139407028233919880201621888159,294999743326995349807455393,2476167837747515523350016711901,11419310147574498602906571063192827898444438801,335270306762956259206014785557328027419410578834644450,1043083779502802365102308429313382702473263295919818007106022113648912768166985098421950930428,170159196042841087682263002459244879359]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 88901762286490321820530429316227069390169868088486916856695628056675934158134345757474630857811900947688703735682106649174724616331698467066342375997903848567052549778934677723865702486623562093973441309686103486352511976490600118781353263597800830871067883026146297270820390965029124735004614420187955265511613886595866427403111111828979915547933656009230631129467098422019762697029838125172511292645148769462892932315721557621584343673839401840487242553467475487200708830788393252136792211659849386399167360516158870846423921610695896825293346251373043676599767803441685152078924005321298922915174730291730023291389773212799134415178908258290137159082127246323073590897343636983781495521929187231196664209007853979725333221639178983242847712026953917960018076737021284622299209873572847965559893477442382551987642760601735606857614489369090056088532405907285758157480153793064276342496720687769456529478290258736226600858256518514336359328402426495996168912785056038962560318420573624582562203259791744601877792877748170499732865886295179644849221205108664444045501130188422864502881057248199130729189764204004952725415955759742471544439303547492887311690507628509374808139133408024389259112547773280264651316959774069189881460919817317502583099897137813081649229419734188254120987133419964455598746118097572561631115344818600327766873686632294480024207074827087800668796094058209752339979100964613950986837887610679139799176333170394506754661952699850560702840256277323022291802573156492962167969760343521781307198121153536823197725126418857802096532111988197274958619549405396229735536759106888731561797851529059069316387356244549645639056870184000872935481659330008944114058587880063530370938087774477684611418336458650896665392467450598832648194189175080021878918588457550122626001682175503741556290430153411139092944563727417372507331857166021100281028142682097053399393882859018590350343553983553602129338371109246646485948577545312122661616251528487504215573048364524113149874698222796886422869064060380109071877023016531947490730755175347968571025291399605406734413017554651609315079635856799693745871341475606466710244703852649299914088372749790653404350244843609809148740377444564256084410582605527699465486823004778590370198602439443750536278267005099521152972023373392539249064765606276587646024159367686704526576437289161121350820231346806320608521609899177113577489207698058825252482408532135911802362848848450012617266183368373408722478751535591355252057638970481792521608460432205774591354994888141117151480767265217732020652239017810498562423911978558791497273464135815586113484777854653889297931339406169775394303890071595368015703688863755211275419451601695912508129634578851284247248428719101032358545213203261310538700850001815460127564662806141269458597746574984)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [49015239658555522882554431879855028840921110138558178419727879,51425107286517643390777121968719266948267607264139651269975734,84416120086069619604328332739973504715,33832327020620519832999479015530190,374185345707764330468600982092213499039517795733135283,6277437005692908442317874614236174014447498558201120874474,231611126073848034804466163202228391904455943213304696962461429404781391568884,421298181325352138458468926626515222036017391525767889721028435957,38483109219960709009017264550656353892660106120526606732656730621967743436552055769442438445149375791575658323967]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 917294442035105799154620743621487321048182658795272513859652566846473568118245879876959358703429044049318419556981340056895491396404879531824223194634620187163262852298519780653544728793672501430687724458021396384128776403445828682762171747099848125637633404356335604517849013599121503352688288165120493617748860291501790392474604420920530767016536918636608958882248716890762490310531761929662306086216747683600298874690199924280600497902188009087928961071704827740102157049286502444537722253228153512828844750631956600802454380549243465703919766869013463157364840126757801397270033926994651091832830395296433837178190805081144420985913152722684245275417238022966011299708925820832888862019537588956638016688289253163809757695870201004495070614044878175799697878291631630997835281960003981215644922627315633355886139228610045887399800176990780001988870895632943308095383808932324853429997714144832370757556390618548476944326173641645818458412669703100350971789097294545759209633212961833542911089361097262188325596140098265672265300827815846099952563002339210995923266563579374224349384262447428004241647663073568267272883587347976498809851897001441295107609950212469332068287666543607287384020769531351058741112811965477178284900019866631740220653442345884214332024164847456870881965816358334161357877866970566536146066077276322425928725122481048501816058482313513635638730491143607084433971467070957712520401887391819202214191882834028608490006983860711096654371090756581742694320238982202694365582383550593544096951607110265209257408416150086735009618755918705421334921493435812124428014805576276756899938940405269272841110383296385286628220231458538830049498169094029770216465079836876509392886895430502274092911084569552976759964152503716530829428429983630275964046590562995376428640364164383129384176209973724875970511197744434742230454753561904170694370748358146710111935348398277226056659556662730668108985740107003202873050092313823334543000638752665544803245237508829092585706422849679263132956627899631760245789747653551337281691997509588101361876183753103270199844909311088485012615560337410351889853890713325477195549691761667099933022215910483665792035294462701569658110299058721100466368872625906354150553278601540313046071671107339542039305596228187363278699404106275386843767275691275859657457012984625556745744133382572455152209473290755765542863265226533849889868084384941951433640083671751813976057041415589857413087486955055407713738763695524502171796212711117050045746069952452270147200509871997282224869810428452411640614811222691612535672956596360376541689381299450889569837525671856640334143070039165984537340160959961879727103860725988531238679284491220787883507458397156801227472661090557763337191701383580413989163847756349030166646616588182446279780)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [33945450215193973841949,40926551053183408457664916845046007599064731279566,205712377079870340145268137723243062772253357568820888823017169119,45677368207284253645249359001487049371002382737643,6277404074772150054904833692619964305839196258578081440050,739374049053841918830766468308919110248998734756503928,6277475916712500740277169518217881650877199612857958195635,84416120086069619604310258960319701428,421274076984969038411939358128048711805879889782404267527383736831]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 708742333108948574009565919046656171095055679818578084635653831877520266552250947698950732122689460651549730079490739213387832130256460397567616938508840199084473354286313270296030556828652756334112221809318066604535960741410354925433537290576599902456501621645313293977257571836496848887596608660414006918380109942064088451746580366450039507431210308750351197748724086004622363586500150863327687008255286852150723917468799910396166616097805242108550648807284208290629820720366699898279502204551714200705877165205723238983341906544666328617092733905817680448528439696168096523537090475133112934683999282703567770261273500469334887201507403915979043109632009315400315159813479348435235115423930564100406095125286012419023702848385664917939850442316948304676969895463012637718626311000913540865303750709499383801213568741579806855438651663184184242764988952804489146878258984399591993499189775919558970483426126171300462317698230882349750229789485503638852404365427582643169201770155806100214305607520749960091048160985283071848138176314754932334430516923254606824030166085756824700832815091384355535746909739935229630138391795819964301464711304161587359136758331873169389382724110528852658226778801557824028994870477718917987021088094128790943568076937517786657641663279956403848398125702304636983096499211646507395657762923724975949684171163493238977727864891492790538316876480458663141646511944935032200003166068851270569714905976030323657641975929620204740125787319073219471573230656960917959371190335510798871838771876293460003154209419627462146532039100430083262300302694504645535276937263962010717803582449380143829425725279389957200518272581959882253269990603060655123621699290721189739053762612812925705636509727830832683163253008910262728036230678933588440338020093092021981281532373380081015937280765534907005175503441472372952948281669205016266592924564044145359000890029492383514529297497581649506765023346873796565824091299049127933922889873600793954360529193276145748970138363388815157335152879122482008540737804081819132547874305995924693598048055740169606337647185789768264720192809131640888625083431981210069036698144262599285648873204999846544017836954629347932779413846402018633981166704114015102601891483492531328154926654079884641838654737776468788543437855470044572841057028536836238823346790141612816261191641413606310294769443594844121596363425793049305299888879913991449019855981038799014512648467859976833041194547859694329399828499980801248733859343034309925699197876625072976922031010047042513317845604876854061015131519456314720992539562812917260036390540387428228350059079881728136863144300391511208115999558418097620181517308922775300176958762439480343147088320599724885114406117289730731175404324589207133508820800085668907378418164731948)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [359215549053707995497689277531847109653941666173084186,1339496299578436233903888876517266375565960,85080896402647935396644543494500573834,525619979149964,6130631732987143330545345278175324598313165420246395052696,4505207918126747961741528990083048698620076698,309521022099574049157309084,401529026903171312286915930617884432758880293320503504186007544478,426769706041897716916347553,85080733895791564791943529023392473762,46041806849183094198822123667110509529894786359982,227305209928726561501766381,36907198543071440126452604823183976624542240400116,696982703330798934589404045295049543508725,1181540805411853226109760735785387201159981,10142403245063246333712832389964669,766293446864318938022115419704331256210595653987263449,550777491661944102792482655925635757606240075980923869,302804980397872290581743555607827089923516869912982546202956850168,550777491661944102792482655925635757606251071097201661,295005056475738919154770942,84416120135610191504258042232677884927]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 142575709807876781039226328314347333593978497766724757478789446301988042437104833701661656922523304934154504167722210591992609541142663955410514049016266616085608300965864788552812878322466923806539567050311716224909268365343047404830690699519788468209861952662612415949415939451902699024060004747749808957674582920971201149559811163048160868792288676035989077972927733371684950349599734741342394315410845404394718769747095367998154982752841103939844096874645021726573395601896700661487190750007625804332820762063643440644492031023864439790086464871421827353970169288327215192869498633471920755641078245977489206380833897751072529792991213251924083142794757767851696132669437376179026705152672937553879245702376066278538981729594555004258645632433072864061792961341227767454391192525394226330748789312879556932481923534071308662503842817071008073231218248644194923925178808395140443946831139097914019026657810211477465579831207427743099787995417347688114712128994415025276962866025659807459282001289385696676534142340845754954200855200003235086312785162317042618681869200129133602713695912201244241154865944000898244747185081961394734132350289844760210778982862276857860689423551530317273869018827330693442304258488755252320634272499641524600199081503827630941623900894788156606078202035469440706594093930526202503410347966736693916929592660549859634824557408649490478179951360676176384697913071946564308198405549865024781097505711159642715114901831022414689606451131686080539675869814482914433971612643504839632919080439260406391608066456651929169661535277654076505114599352222666320350608833498771465781389258244626621589007971918070265823890348671565080380135416121732251355008587539982447010655535610773383269639609584239691333861782992723008738500675789982069206959976734917334967989667272871818002146934621592098349096369598080224008311774482831270327406888353941234079012595997017401669224316928153499845168045540077777520546444645594499947227362363598281910522579508386628903762651412650729470313338195793003438856410355427479486577269238872451277612977368094230199932538325535490028715040013487282448527144791187030761005756051426791841679990405531071529089686969541158576022734049057445868866416728816802838196719528242080078810471540857929257337460476930906192348150295304170119581125346992421106814019369953158504936278717464428145133510716371936287953485985217324675336429657150629732364188617214106078468700541836251227191550608645929782504042629175004162109309530548660466852762211839489063626291417967870573795014239426863755048302467207652669937646317005284435171935443591034592096467901056469951674868830755876004186771026924636869791597638378956352188841955229892921452989956082853519767414322688677174770786728058839772573279747490729433995140152248808342843107618370245181381215307260601415872162410193432364957691398309182223877682204231135521328501851852)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [227305210361142496621650984,4505207918126748040978154280556861845003494815,550784799928481327938082030399768578018750692021691837,19797771156016109693227671639188927,205712377079873334762747531285955031291082542807339596716452537813,101557443125555262396720598,261158969836807070031832536,4512041060943263269117356376435079907929805909493182555615,162180744805114668380779995450946643427,199040845724940826597933635911050008075292861833688831285389003297510230779384,2436534405707068896059181262330,22888891081847753400120503995114243491145518286714847114074602930430990689650736555519]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 19853533950880928339293347124542631251150027829290480403337129825653010953908368182900871810120315272322011431322243033952120458855902886094579165797952380830904308792624916388070337125353993408926323384910580719466100202372128876492228108006990996846372575266593140857621160506689021736754407128702203710253167369420301307831786760979457239981528858307200928538102392177847728100847843562651073395142549194699275955003373098856109254309073784226256780693358433413652484145331346706271961757237348568225760002711891290353516075915017445619282079599983090339122701317011894517720804267566086112818910869423769512827950209339872962137313207657698450638475532852696958455539104532878245867941896672392209867462408271745561772421129953870578881856932553261675885611702310077462904718931092799173743190706449990317488706844733455279417728347471242534797749014097453232348716935031252326864233976427670036460252961343539382143239227321512669476857280704967459568965260278146587680441828421245125452679453414208975394490878818428148070374075034919024560803595207187366802809853548094420018582753778159737954164378220139969017445661819706854228320278683937662239931451021966411727715131201203088769971298003974141228750359795646690044050904122038342683381961815263037387052868071413960098889718181927610484484504151053396680267431587415923924921052339694449412812702014000137831756142691077088628127978500775108904174015764501050849086624582793328388541777704906899550973753581380582190324189212899614012151523261862070379407931017274130139873970979276521297171498989469323967356903207076947427626700269216465271972040808352552976941103553696705060933352584875144886752767538115018661916655542308082282442848287839792939071366233457829048508218705156410933868199350721970572118127764303398482064179176900356875714533792213422601426734178033530073297915922741147328450195098236454817426254797328753196427681343680656648895853256550818768686242902573774612974732614504639820745971444867124376173649971298089000518505886097827281784623148156856734837566014403985654715887443796873920682848557256226100969469406690312795719658226228968613171509588043318360981969547681522350908707189945255259720272213552626132862930438679270642775220050477939089656071300433047399757497373411035134595152673094282490979680729980047543771270066917043275232178194080323200525998906939996217404264446559507745399154701802022412092627439651785821980273606868271741290290661721238900184681871256445185142028264682329346479149741855499988791607052466902633577549417957373214789278671770240621053756912389079184715436145154767990504858121325467378163628586879983859324155309132075666595893482191614669705380152444355025373301372975222402131604370713905545378679838117000105145180094122533690665861074677917799172247302742195585580)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [295012731402225464567686681,14136138155166189749656131917101237875896889802999963587831337398177293918,2416724952244666249195367851627,5321186726591352957172372284616555347515595869337260844842,253896265442083553451730731,295010370038747670906693421,295010368489570968790263598,5444082734262916421643547378466499406064103619390763460443,6277754317795894018606107528745059254390559808418248419164,44394753354860470727050580413744421198578567339250168347256671,67234472647511717091376292247297487854902620645281,27156273680172707112867,65286421910163812320962468,25475914766627096899830317935683493,550777491661944102792239267010391937561163704081770410,2416712839667407464418580916180,25713975921850346238792241623116585366992724830688420907378650,2476175091301586314510512711643,730366813258649655657162483801056221759410536230348765,696982703249362258026849917403711425931234,25713975921854731234342412752878384800426516491964540594350066,1921997894937032172685853770316251405412343,289500323243498512617006880031230728273018859966782053193525279731204358072319]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 125704395448381129203789653169470938711822198240152104104737714772369352441798153462161642553172517767337674331790038392246278701338387915575638901072619083583400865940005515864602932923844790705444421033039714923568201463097052447175944120831965955759220230433418216971647501692716148534865094810341019170453406325236179201629413044757193243059553721711798393291766683980116723098439799628287930429483679338836302482006272718030071277032065322962389819451628099345330387843450797668871805665854582477957767680454238742347336670681010115658629539076581665134199434065877303024033656404959863371567574339892740223162561917727661757795639483500318615427157642796051762910309089648086812587458194682362458964391397725620761392436600883208110594084519842705777308534770144012613140550589295013913272616469686587345371870842184637000638217921234225430405045737628000155193544346647356601660486116056419220598676108777620797276227514996888061125803362431409600456460674584135895913962792883372202157387498047413549982475554561833845696631942996595866179755686368079376649942683669393710275161973183712770995617004262955915492075582116960850889388686835873862623803324510271802092163151359011750698445892111350969450623786028299741855094254837935166451319658658841057682030441311091595614657209273232290380925396475028037158728918709364824101562399876650601712735913793118283380146536547515038190714827001453590590704640061072933670078833020813943638609102363467671807279383579367276541666443558693554520858899896732478364609446866419357767946295199666800772685213548843598767782343840167781905927405384705677345128239942252033602017588780345757331022666057435794934003283092449280819139292251197512274606695248225498446152557975866740259975020609992517815294493122003080472952116403265478291993571019524741231089169497594967113568944466705385789904542120222516803017467925384896558722729783656452405892031787690803619611838787396093900073851713935807426383927062517938859775020748843587251704524762962774253372702624506971316885639086567908024711395767280113390707815812545006108082400505243603773236866152690374798330448097844350737175310897366213013572933759070894579627761815238707822236900471930506059123124388782951648905926649860872548091059689171280832755539402144499879503053922199505368648053219266254376935522324969295149853357224480761379206203067799655911394751398725443985182948754725883833911317863961118912855967085462703134282269445973296451778392864451613585196089433515682513300425331729159965938858301293141082888093186399682563328831053191020875152313498734496776778631200583737786327289069045605867076576016037211778261539416845801704812981925291868277805515797870566691200486721784387746614738948004444801413879167897086998857997359685560803310545733332799362589895628140968924976107713182846077408947543119352657155203331392)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1725645590887672295638921754923618544602690783441439075777092941965369,15254858587497750125999069780969236939250690324,5397330290182854006789942348468950729723668811,4505273259652275406051436547594421728027535712,766336930240045799454896460973393135896212852454123883,25714074046472888911916175302904481678032023113797716765403516,15543159514440369187494769631311299635409903290110966343584399228800938449206648433151]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 27008299222137857745741880733314740670180166641750259431969793872982609689715921024751866106164167057141223594958435231901489780348549426122208891880422869417730300842571345405334414977003171540648429483338847873611799599798512150912931708230489276692487168543832295263125526918915075096546937130673870095416685116563987195827511723398917117481529577577139989912694905732126515300016644841093847825459043063259990852000146175039460096137184059155623410921690151830380225069506607679737622023786600617123192719354600428788237662639455208073193321333624261518669494547360567959246315733160293128731016464153260359946655719610368768940991223930148655581679214677146007958694521794378685870976251764035527391306939163131858129768678100526680902615203513831405584788235095186984808373596873058671269948102750167635247101787806576152753338502411362932140714986316912656005025116469313321288871764463011809723825781888139804606825623197865828698299599143614502111632139953579390558781423173284289368005530720490293435389398143520604779706000923512688739579930400154050362767725112326474915741177083344669320478694730166524184950014815504635088427413933174482627575662761561535557453684296268770930356414260550707195909186445780564896115726204458708942853915940456704428019255715088131583426947318447316423322533956806052556318108946690670035491884690796117521705480722481513670344346711787867959161624840895431844619932346988588628866701723356954354093562150194229820066302244809901098967866364507546842594134791255469811801623902540032772818920182431041887294283737581914264071996414571811094683074347349077372105227377554666891529915921180886778868832010418179120288070773195529483243528398375920475952486964061233686010883853496641068602439687709278546563566457286107611692367333616324634976068653528089428944332684218921915683152217581272339777784632552165181606694588414246335942308746787897940251908506297086236983689647791531259528708665198766011678885015866818665606964216005862806209665472952705955772925576098255051402382511086813452459250703991718501075917343374001061589464124420877874941973533318861343939650136393732103533595621007367542675488244317092100428768468940461079749869733110015128885184008317372364194660532081208335892328733738076832643217051725840056955139027667079491657982144948219403445010486481341308789609507463064246641056547957409975328800790365378571973798891069264718833723422223684642549385539441089930143440733798320414775995309035409557378175904051184630286207278271423592451741863907067802502219640303134998369125132525581419982245457089981994507904214336377490002402218696605680198808939475288883606540208817320734975978844605006190735443564612853801656219342123386556295471328018217873951148554366086731243740684733467441954974811363869534006840944337970832)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [4505207918126748011267593337707735247424514571,36906797129657866575156820554964613164083351841375,93544312013362984477558452736692935902259159951975,36907198553967786946467523951311076993143327353467,730366812946428326530913665663802748386170524232248161,9857610022910541487107167203874683846180793190,2020512801981003878644224781159,115806115271055755992771364915420322800232121442963680521963021393762516921240,5296681770657066896126380799195968590895070448048948046746,49016906956827821385215399972614671322832147701934813256018863,18554916981897254793003240806308420325017873331,649561485373487827235755832063880149168137998030138295,5140321831498770047710358763976011749656666323997316309611218116814923266898995558411879552838643,4512109907536722059229245835186273628453293218425182514165,17264127815492863357741418490639077641832164615598326498876571075713270365697922926797835805482496901504491276604825694743292623859411967]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 28490631450978648606855662530693820031729572691966720435665744838659230512108804688471890046795189566831403829647443528481486911546377071421273774277993221627524694611947965345292068459996812191115887981365300387080632121713168426202826127084065062849040613475719644851970692400753426132126207818482263802094956700824489315629601264840115480276358712371831509437863445764234956217013953880561887674765394355696517975857398547181534934179670154692798360969435905698191363044681548430195089717993271459239175645451943628443669402117087828574316250985356489842781993911042649968815285047902094722652752813269146888071451194609786962511987317547894531174675784387580048287221129858050578364117429901238635444886521150388842986781331624614870775354993538810665074693591296118487067581514511346309385830731542980765148829980686910240209140360397571759457137830334132134734248556590218638850708787365290817428482254782081841185869432401372494563121580686095705642627335757927165691307659121079489314013549889253921865244571535404218715703134965280954684290416227012680216899148536185832341146369025558324892914041197626264701519649081621735162817486911762162301807914173575991703966200931288969964075491086958281614892573328263783778303695039244552679654173998651081701375208609990090717283980871154574474251547034161680441877177311599031513713504650458150991180253815853433359316495544771178447007194913132095372660716261873109120152078222352254616506626140654291250486070646845998305542946742336343526781956540461361720697301406432652070450770540115402038187395260831083135736279921860803513581590506126552944253401155869253524605783579512267046257448510497667204889428985932727544675238887882589987768985277082205499020031259095148525187072239488465898786620862941409467724965905652804644190653493934500860354252676822352320266078459031802430871842087270372886358424653804820673784620286191975052050046101466886154644846452119754162280394329463916268896082209222866181125290964980280426310403900230558223666459512703689325509655908374511103801420398427762306311493327390651912070187596740009152377777339076465299043053909209588366692302302267069888558277361703073057666258543806336113059971180188433948481972182544745817453185697600138783148241105757818899639934843811488395961978829976017693426751302892485468171846570955490484596407698614034460720613046994494584953007044471158803961764902885927639430987070480366110776453050498902152530294376107310984416091789918040680661166060093338167022926861398671946980801287092193567119893625347805411553180122387398568300280861874188516127401765530609208439705556679587943893706619005041624317893999009364588804969203006565505487863339341366675528126834964494046021382495011258939040555056382692306675545324376472258361952162061814376432243707717370776101430701)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [696981374102783342632902305183213308931335,4505207918126747961741528990101069694199328115,461828406732355221535452532,210650096543860407080324157975235249804782662142709992092567268778,36906797129657866575156820554964577124291216600564,213351479155282403686107757792408137209,220752525375049755555594391081819890517396428552983573726817626203415787269631]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 25937311160797323646992459720245628090515172881798936320338336041113783497203238046881282229828375113954592071158438081388374513558571605669676187914156355716133115950870248056349214926673680976671766850477016303297623642177186909515043170354734876354493889219347871664485919818340388246872156572542856686470498162298495014372552000188183709113058090151363001653263864722087787288671492852542203051796018583134645831313488373960922132888388185706984992025564564042206868695712742945494661428116513041940137192647681014837859756604638391857399597066622129978413357716324383620358390536858833387118922580856150411936674245661180200157602159497394139827015294012554363220721311215798981088458316924499195132615715738862921082036720046033085105570032304254373133751616397897504732597422492036207695531926119956236698928906596962427407003587084531156535019794873231435828670076759224379118564887944312616811844610482655184628733919007441924665727210454886104426493444513850830432213371149884334167132442492234065899142502569950192519279166650935853894476613461648275028169484686238329238539093522350364226177308520609836393529581188959524704827785727556949175367660327953320466953525342600500532366265981922032567751616065006205451995268881165674215682763972462199935138164717492909452166914755188133273737279278016885250949290618415326144655709473950818893585952038569991050207006963259299773081275246392040367608609256767498213590944143393481766896773959980726762313619840290915712527802499285048400219746275885854891968077814443534810569174808791980054351155415764166328543093253283609040945315865051998394446576002436543244250763086512821523491803007327720534655386779291296563326231805322870255152085834245806140127475083800002666312940543891719608704911653336996041370069215237543490212274395405785232594922274468042547715453517633241309669529131183048877267064868239899497550494644157160772203935099143819224058166344555581165664428488903450566347444231013625057266098211033390426577972406074848381760604459419464387616863585841374048681498566308696057602155229975445389450806988241026411843710282409541800056897411129094426300114689656323961518387906243272835927744897886281472753450930489579846132886976710674252295187580514525578510262472302975976644680828483097945883997248914456281680574107601280166780704888593152227100600758568647297328507665884809440450606607696599821524428644045695214576959277898151500890558672113756859373454102156753286315767859330948940342602066348312083217892241320569810653409881610962471485659094273265056490401163705091723613142799704998114864125669887819243331358752144791623484681816455993627738093947727892450087204552087652404000493489679614017905095004211238735551228717533819520381417014182906261120318475899780374784981484769613955660162462504300252)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [4505207918126747961741528990065032101087342111,1725645590887672295638921754923618544602631353856777222098137542749728,461828554846790351815929378,4288379048182891887777912221255,46772557602507020130568796321515896530835014610758,3451210541403471927114347094658686020427075005381247048873641582718801,383169562495367605091573382445470591672700836126322653,383169561647912064958056027990036227343468557442150383,658540950273414125845982717884824388457824862815580149,696982703574217560393576499570272947990519,25714074001569712026638680412655414060966160849584868236390399]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 65307661556307446998908783249054157943037036659616743243214001608017898069553675415847986061231994919087751562921945740154985172279576582461683442949087248147337069584457124865007230916861623603381148625414003227208361967927991143475085865467364261934785897698276233069612837400007255806921575010850300870029735674183624625607025267550118656857520568724846222288609263111261127320869320126561563835747140052650998935650026207719618305562764990377599065157108450670031098903993229093021158173658060676085511549381235129159715766199346752409658043614587965729203169007998541939941980372609480185785428966207271656944507550162965120905030846218194568241800245843230977725177489843921587970126838614183691520486592538295530468833380217526996400638774838896331701276794057205381176790224994971622480099858961113581672620784510019877726665452455738997397211340353414664303521881914616543352517647604601010502088347219110427597048565482447554850807431900379099889689896687988752696533870706020208552841159633442816601675516790724627972878656809245554561623936383210685693914616617604234339495039151835248187469439436754373446145305170157266109022519395402185817040726603306348328596005481346893823827158478089521198553442617715404074711525254634306221333197507069383109524975357127707898920715436833682939442112896840545683474589186463599561379902901900737807139139224882613393056053667098067926161191763774279359266260483932864254323062761914984584539409957117056252272664249397703066392963445023735705538699562916184021551666993064697256669929123009400602438804798796709263451916759273044762552925432754928454202924113402774465535430252709081979279982104732291162717229158324290961541157069905049842912128149790894825668078688417780245691849338442607052917891988288403174497588130857212410584966515591597659067951490556609896627808715462578589269072470226204172277393155010170202613628606838498959922203520498329796988854632314132880234862425709318357003814110810592552988876604951756192486601736799819376169691194641538008104269045277823417975711218983797266736007318089355763555284495599014561015172460769065806470618202327400475031635708353656955267845896753764240103371828470979253601315030428249422798658895930668876121058362546609177104263925662523106932799364346247673963319927785639724978990466649157627447036415958295795898418988656646523098092959168750696944393811408308150515914101338392384433875544978028123337516603457639358377394605348744250416126780662979275315501160436652105083155829482566750656900106350474734576513802857358971305795489937668778334400174703364711714855822680510543465796252530263777218087467465436744634070195180979245076776110016164581307028519729175837382809184739801138923391406398737904152130289683952794230120153195585783494294202334828967763328909878347954789462206232106461428986155535887148)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [549952138443206538298526488045046253154529,549952138443206538298526488038449183387874,549952138443206547970966098700785846513891,658853795188336670750725384334585759199460,549960114703646900152763250438769230672101,549952138443206544344188639856898322395366,549952138443206538298526488056041369432297,680631866671276732412381359210218924732772,1333974011159478582262060605479213890728294,549954133177665868031335183306997969121767,551043924932657582171535929962952840162304397544777949982446226530346952712002105262242246073348847497727]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1116612923381615907132765379931643908294006706079979525271212829648077900559910134531439872137810263582520920194240440822739410624453224169549329929701168693850683813891569289913929299771490428933057479556473426259670064762946044510263524267957315301704628777677352162142818995298028498286524562535768357894632507195146991827108200133903148122910861077686856448459069993135979937400244541646677320573865029434834433719377711307349568264482891873664510481588266914913710852947231623783776164721326236966047002591050046097238461353985785963004358452402960701550946256404270295156599918138733942425378852386606731564720354783181512004331840312872099281584231385941387348816491724710697131696579157724980596814591746763732381593043153645574330687237022577375158591691528301192393457547588246129454417123872399089808807091170946888308399927233560032858602968793009274839253836015802768631965991275756218906823738550577535545879142239652187165563386262251318463403834127975402465917252054609090150680482501416414412842071358460074791839305112382632533430134324078063325954158272665339103217063576834499156729178804743737810100589292806744101909464238426899476417872043054962717281801825600598405763512286063336766404830888934251941492780598599203722726693083715082185834161927473798365143998432226562698411458374460741965827432527445093804203369590875127876210376581825127341309778599339311555303259551052476668466717121735524276968112045796048185144714049224331190984364240772220960938088388137551308121810423283662599414130997636758716221689459563323416116237115999227330681722407307662508790670123108696061884616981095296113170540363990346489276987649944655713752933553688096929789305379887101339653017853947796140558849423886925378591502597136836209069613738485371458324779936395719056568345618377860984299307403050848886273409434232212917579685969297036174845847589850852475707109342126834490743327703738490470397360332061559353026257982123538603199682926482088421962892204593534764835680367305774841751214805308042166980712493329530967724349165993848222277027768034760836797543677149344015280977974413224253210275648628108134933901405814692586982136053196883454614355777384001666571450389930304493641722663446549739936166335036195364690625853843228183680201302601869465381331561392718186077801076759953318433656605714560946534553443704898001400285427872491101735135943204373813287411968040515494706526349459181548998137501583563139697795082285344311641133843783493811797064335852913824642999396901510352108226815818909289718598739535498811299452701211808748358806285036038248918962537912509578750493282193055698470201328924981515233535042556020414148777240543182453816318361973648854286807217454142936958859601551121713194021419872776235104851764793589099473866760253283141795773)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [67132829399805485632144346682501821078]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 151 s49 29184 (Replay.Compact.unpack 151 29184 81692438519993434675407294666561148997701345251792867977366802993631436974235662117660709999038042361646548691978238987191041669990106221097559789675596750194589965872299830190355968153531734295147383323281936659917812342320929290533609500394753495760896822850823925189387142668707364734128459166394033878586280259323418317508882607977608785865837308568417364536702885672064351031194942539838307569297748271959566398233936819907263891726656778347260248417597376772231910939103612323342192115803210081390836652566292671314334596775942519885390858884842341592441886265445348073769746311572565306009324354756493940359790914270623490372448855688047054616034930373861242700861342069339015966050060332875869188619842401150167244438176374327531173401240361133536621133952410407565048898827531717990630781005970857190569179040460690088062444664)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2535320553304674174439677763584 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29334
  rw [show get s50 29334 = 2535320553304674174439677763584 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have bit6 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 36 = true := by
    have eq : assign z 36 = true ↔ Seen z 35 0 := cell (x:=35) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (2535320553304674174439677763584 : Nat).testBit i → i=13 ∨ i=18 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=69 ∨ i=73 ∨ i=84 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2535320553304674174439677763584 : Nat) < 2^k := lt_of_lt_of_le (show (2535320553304674174439677763584 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2535320553304674174439677763584 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=69 ∨ i.val=73 ∨ i.val=84 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
