import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
def a0 : List Nat := [5100441600,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,50583172648973,59379265671182,59379802542095,332092513292304,340888606314513,393665164447762,340889143185427,393665701318676,393666775060501,464035519238166,2911758290802637288882579902487,46981746712,49129230361,62014132250,49129426971,62014328860,62014591005,278079800105610851337310238,389272487235615,406864673280032,371679226531873,512417789546530,406866820894755,389272486318116,512419937161253,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,525613538971698,406868431835187,420063108370484,406868430917685,543208410681398,420062571368503,402469310664760,420062570451001,3268289863133344099724308058170,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,282920816622902522117689409,204530908565570,204529834561603,486040249208900,521224621297733,459650894303302,486039175204935,521223547293768,521227842523209,486039173369930,521223545458763,244112790097996,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,490441517404247,486042933760088,552014168559705,486042931925082,490440978436187,261713567125596,244119232548957,512434434576478,525629111111775,543221297156192,512434433658977,525628574109794,508035313406051,525628573192292,244120307208293,525630184984678,521231601340519,521231599505512,525629647851625,525629646016618,516831405510763,33021399149,31409672302,33021464687,31947067504,31946543217,31945494642,33020809331,33020285044,33019236469,26577834102,22281818231,3664450022650534889795930886264,66311590009,67385331834,65774129275,65773604988,65772556413,67385397374,66311000191,66310475904,66309427329,67384742018,67384217731,67383169156,60941766789,60940718214,56645750919,302267762492004626020765832,274910391472265,266113224183946,266113223659659,266113222611084,274909317206157,274909316681870,274909315633295,257312835670160,257312834621585,257308539654290,556419732115603,547622564827284,547622564302997,547622563254422,556418657849495,556418657325208,556418656276633,538822176313498,538822175264923,538817880297628,279308438048925,266113760596126,279307900129439,279307899080864,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220759761064,543216463745193,279309511921834,274910926442667,279308974526636,279308974002349,279308972953774,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017925607606,552013630640311,3723878398533908750322635641017,295011697808224143180173506,398064284766408,398065358508238,19797929666750622442888318721102034,305892473645230301950415061,468440545136859,30506893365331175986269552153202911,454574999821002989960433889,468433028944103,3723878398533656513547049144552,27585315141255268490995351576252649,36011917996005155180781,28883389355891336869634975299932398,345287726633204,22581499166492687241462,111413072119,102286266616,36750057930947762262268,102285611262,468434102685956,111950074117,102285480198,111412809991,236619865813851644096680911161841193227,32470161148251430588685,17282603826867026243898903331508507,295005647095979992025796892,9501211932944443765789407658273370800297382185,236971304111765484544889130,3723878398533872666546276143403,3723878398533872686337485443372,2416739461273719718727813075245,33207976841616005435708,16771336546733791791863159814881778714424381765,10151837178515426547203820084023100074241556477472681922898,2828570663971066196,5296942202943338334030453641775992195337868228794661900661,112486027638,101211738487,3733781915305948501027127824760,11151728447728343269381988608708802159084147077,28558900489821163059899554081837447,3477198968457204104,20284875877634163164006128634532238,3763492480381300689685441286543,2069153403848387370242970064074012760347024,110875087249,94768959890,696976719776319439693567222224401157886358,3723986006510153318635075801496,27747505070471363116819264557584794,27747901236672704834013159349850523,177068444054409096345698414838479767071443070385319789236267696704785924497654801941434797,146230739131404318277010443529099055538,355471774035901289119953180817583971895295927299210902356776063433,219847899718407078780164517470128804716770738318258884728152056447576499556863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 71147931557912756908212475810531516685046470376938737051783630633571974919257372037333206820666785787208513927283234641585872719869560170635442450514872678759022673304347008012801040831696631181648561667719001378671855433196033509342044330647228386563520556373746989602344615163420341552500432105151135272185278312437862259386103093769760169151724232160625149723751081089262612181450741351071858754294045800950983375639044833976220030257560717892349281359127467269657490335340264905317597331570743926891656805313964610823591687838775633341308090416456627569502454246514257537031785860155892819397603148661852107115992179780361466018184239249900170311419572409371059802603673529015096281591693517369369710284070889625215904009931620810603112325565342497287729499174727728338585537054960908512361387851865305414967664422333684590407221072748173083907903269964257108931822008600088040128864640295103835227723044511886421281465007964048551557499235370401765648957889078930558950444239352546514091411282568654798121843880703027412478229370542994679047731505297874735688885275902005835791721999638460106505365699678632236941022428857622142028370837576626329029110526081291768966431119643913224288406132390292109943380476808670023650619682304501105450339271982733546472635319651371064623970809153019130268300082147283284404391457944674550564834421532984723768463584758465708362916204669558888622181337452841904816391238052946792075348189548828868144525540288856609208574598967759915778203656972149776622602454552948070183710969737397641304354600967818332072423508750564489095704971658461506011793360198786216944955209153978543078742927340533537472804545527328408739999292437471253553029109259943382459151896730280857599801075420102955662882218844354219428722447121222195309342043392321177306583529254385780327631095458812375443029780697078530230265664029349073023849823397698124666163595815978215470625816955485445741666532877031188042956216411780722836252728042411786762614074824391322380906329872349602092184969198242271510899279576791073629855117882214915382636249753419236559435363298170484092223739401631132861081788570800007052488270179048484155845398909747095164114923619239512423473941794611756467801500733796187474135989384100487783967396273108786283277510530025179377360690226335179161457127570328069921443633319024609063794321612051727168457451738183856411311968523273166096702318553977652840145182274698698081506307134219875007362475940946308355188289366103228326066299119073990766086297780246750270566478114137986899769440641434309012004767625047586865903131154393561405889758975036727601602252198671643926907398532524315349358572422492680182392239436943970549749317735231995553888472433019766923426127818757203592534465894255189273557149178360492590361666942728084275212019684315708812410952973555171780714850827276765393308761870270415415046825252789197856803248553825985861950898257737316028550195282418726163289321658653409503967462047557546396968224405687708888046306040329018921052953516852676313233097519053520929831359981638693866217722806017886198046518969697685720739850194084101913987852310966818760577270469323830576872677607991753430928033992322463844354522383108502462588711652770756729599199162281663806620405445362179522427291661113951778177109126045123813935955630341366467737801012194590190880539466930286106004585570838190161233344424527169843927016026706991137215539801017877507829378461372500385250305951347856303286775494040789665758020898138001395634321527606084471149090873981919786525146853031964090429542375507710334701677405765734398718237935304056697382903903207156608039490743121924280766239755220514013165222892196632913400699453505147767953197658346604216713218)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9501211932943145582610661280216667179382215276,32470107067667943395950,3909597323735077487,3723985993964926163634930586225,23171650879269461594741,3909592900726428279,111412286072,11151728447728343269381986394721140575955849852,1911606726309908463647973577342,3763492480381300689683561157261,162183665868291610893845926274540933841,9501184685763073985512640561527642022738924326,10705577402895226992347561985749063910454367016,77833883553200457425289201681381470054630426678113,2179001770811017834515887461218,2228558062140731386156382589795,82218968284568326028752919996924089324231050892150,309521907741522755330184055,5395021919021996599552656821569278585007407539082738242483,85080571636512317136627024050283910069,2466237714718169757560147809206,2972668251002508216,42789630000853533748552654280206917180028573476478518926742508,257530126738967899341624302,605595699024364522586254044465435073183694914584224412670675817471]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 45979391383647002215770981383024392307495102930424523653753130469679718042288745732430342833627428514909374798933577720966399333489476187490436625138470523346906362455668027163819824950796874367983388208993673872874154282906522713029676362548576842604018363798056144269408974195991735604730143092199387607460393068711241890943639795780331883247099614486078626547856877641353966191751966293607023088892466962400936194882770755992303503715554686137299497479900847494410051703126185375377432001294256337167416527913104715214369277440210563881524449022372836836752867135050934701717331034628394578533396274037772905567219400846749060482830030111549036581379294784873362025065693242459308748850752132102252067206353401530584738966492315301435975130736397458518229778503544348185841689954694098001704125174317965770140063752773869076788972411678299842761259674114287858469954796441712316410720947194646842357359482813690280035913301727928247997019836937870354950391782661923763401485958732937791279505153507244159251560948315248688781260336992892566699929909725542242979327479723433746993963393351104705304782272689624791865929223935077448456523896550608265015829186855188249295965298293780297604488367528758391491137330691409859640477536291129439960230119883539806317393483734616863671053363083777800053682399342524675734686933159270735859167546829963836471212798841696432626086227281853591968981927867991807434997076990688289092985940735672690169355323000746208050175024508734410863056898838359603163787346465995757803914337761844230643789588608226679400890152583769989630440021558947455855987023211841302621330560553367087053520232163469568812541331482954982531097957307454954619741810270936453115204843816251033666727514058643064410373706117773744754035763472619047319217495399169727935889195589654585341284596686504562810115906142321100023820592262551337296205741994796004035708123870190766703322714901319407812561452834557376043194845603940718367295281961979329938046816638341328980093045010316384193521579164284079243422879789750364984952718036699043718809595709843367606511913301345761985960989893131797640615447456626990714493032380976515629403149398683887387455759922838223770455257880966386690063328587759373613885944241704103778187050275786164167444950833323012784856966108600706081813622498583157705274500995670303313844168138268889300363771696240382857783425347680125270618390489095562006084214451126142189111111155143356585469128796917916954390033667909519537112742016866969053157442225483313625821251300630325279752840323031781940637119879018314894263976578803541047984380839438743169232782183370119370183483758989709413856452136293524384816690575081051605542650644099536303271382773157050318628894360051612235390934231156581792949305230297639285233304113539973797679664915608304890492463488924962855205667689134720177686667347222)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2468265072335000641,3855294611787322434,28558900489820572764194748761084995,301055737060873274921718853,3098725050708694087,114097165384,2828570663970149449,2416686261009979831326678324341,2179001770663443881926211048594,295012731510465797989471379,2179001770368223919152820294805,141578684515252012562924831798641824991,3603145811899356384,4107722697297138913,295005647204097169408267490,20528185524821359583381267060364559,33207976830610420045074,30992789678531565498054730271528213,39195907353,319167042423459685991585050,24795162540335207421211,29517817253581004346652,29517817271173190391069,29517817271175069603102,30107896891158669956383,30108185121534821668128,3134852824983639330,3711348761659151652,3711348765417248038,26861305980577678693671,31583672463447323907368,31584104822205959607593,31584104822205691008298,32173968282603196323115,32174472690159777060140,32174472690159508329773,353014013965727887467353390,26566410312165588342063,33650104160455031428400,33649960036470056162609,33650104151658132018482,43388579648772437710132,4143711926126646582,3351060798986622264,4215751927441757498,4215778315720824124,4215778316257695038,120960507811135,129756600833344,116561923380545,129756062913858,402469848454467,411265941476676,398071264023877,411266478347590,411265403557191,27452034198080779261256,33650680691584670012745,33650536567599693698378,33650680691583862576459,48110946184425621394765,48110946202019418051919,3855534333513405777,4143764709665117523,4143782301851161941,4143782303461774679,48701314078768254817625,4215848693592888667,191337842971996,186939257492829,472847183615326,481643276637535,468448598136160,481643813508449,472846644647266,481642737669475,32174977212080062010724,226526510552421,235322603574630,508035851195751,516831944217960,516832481088873,4215875087778289003,20771713134087215073809799312282990,2047375332365407694500056957029581749097840,4486062474086585713,30992789678531565876379095108883826,93547479530522019664624067250888598668719336363382,295012731618618168333964663,2416739460830457272853517997433,2476177509891185314930331719040,2535609505025602480425011156354,2386981745581888718978416481671,10883961595050997543516239848597647362413991304,10884075927268475747045023285256315058834019731,101211411860,401547308104056527483254398257075869583623388062014794423483143593,730417971481037045899244713345432187183872761532945841,2149321438326321377866848048565,2179007820014908451136674862532,89161413364885015682697623372111184749302503183847,37635699906033354151401,92082574827,15543204033798167229315656053586330213647410718577739656672014283853331191140176401919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3344050907171413054356867127152048075216384898599241400669146915479793794220892135419956036364147677715509433697031411399451554388866373559616187502984213100213083971226107932575797665597267957899483673381701512122976420049713865178929887982139733519587227636914042723389961361300756397651481328646179463794264470360533852065354572390092100556146297925759138559698632126172721068692094586728719511173411296529052463429492879317236767589770110368388013528028478589516274876581230788470208006827672325319423166292335602500650548639395426574403057195798278530604497491913100069390759869963817053482372280096447530151776059192569663668322771129014368985110468225242575337503538990109184262350647060633950660045083444208025420073800643570087589470155254397306314762905835849264837515362511599829310681070811773459774761859738323718458118666919740983599671647045624163974956549272478656956237345096443606522358808247465171855690697652311107258628263494276947708031420142843989602118279238319270885768573249454229565035638303609833296553662616511181689599191562152312911059668469185226510343844713884802648498345349245715877872027686744715423236334791179484781109382020819574774775828885158587300899433807560270714754984285618904421083428650266722148257843706120583234349872803622592953697043871231350480123742906892869420687982954815149329203445169916330056263938486586521834991102531798532411326524759607263056365778633998560956270429825058130059844648160145703950006438926877213607962851801133777708572895650566921433528992807567762831140313900507778483203865897004207710147264586029563867275463905929519757659679447475557597422818827774424047711959594483859380014575870463277771736238591978760152918328923834616896676064235397660664688045365640446177626798294663283324715240249240608572301399174014649157589512466208356593330492140569800988616070516442757360559069272358044161492595040874724242804252346685720606186864289640983024842345943392404382416217438330301588984067032433842873763905351800638337464158289804592557398092808507414638301314664336339425877958392647329781624803252109103698850842607844406256930179004169349838389301128874984443176638881646108369739895893239859067030623321578156448245993576444992565923297275803563610898984294108616811136441360800356345977652684013467550847137075127071416102114396176363501209286272474304187637789063716706866968037172526611239112603731998011602076133640915322876881865382638133273210814819712455825059309049781973763784426185755625068413118925429017598100809785983005504047491907050427648007519646676857208591368633148868197897616935137115929527204657675485339438654981257559428602261148261281623251008734850657552767915367462904702793566920731891634892241545528363200111672585741372083488953402027023248923611417685949425783483987810179167856303274900992858360869264140823280282564475942566828097538814521488535147154137168235135170204582290052390299216038486232496272456405664064535481224237014742135299049249183953381081621800240759108092092797473743057922976318445190716698500994592183276581348151721586962696202001662643688029169302239770567510704211285253444749497535693544)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [32027385062549857801837,2416692306082340262381890442862,1393966071681323238699775541481266995041951,2466271564641497293737410827937,20771713129250330392972684065052325,2466271564641623431916009690790,169496773159274215773009736105616381610,2535609513438380746304740890284,301058541002038669656856289,28558900489821458297997672529565410,2525699947904613748608421697270,11374692338253528000999674354067571808320526079,10385851615283155049269660640614148,393640733710086,3224852227480262408,10883923469466493037493481116658661637579446118,2416744296976998177242364417895,2416750341606096250388237948776,30506893365320402961618717065877353,745383749050159555478813810957275983949677660618397556,19554352559233979247999911381571446,36011990053599193241465,547623098324858,2466271571725911779543372437373,3981650504696469374,295005647258146966304593801,295005647150023187554441098,162185370066057619246939099944359729041,2476113429001218344078231377811,251482546378110312668206996,28558900526089675608296515823441813,272039746142385536235870116,113023686565,3496097431305398786334775842726,26615735857470217368373908220725567459778474271611784911420824641648695208,468448596137897,2416716486811801317281138251692,162181394238423254723590143444214781872,49017520290318493811645408806982546178999783687199373726324735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18411162413130409115935964451466348854277623612006507775424092565853701747890986787321842097039027328942986707186680165464353765484746494812406528478205992533488413112103103722021908947235404628336901433922096986522955535792204635389299394788318214751731813957517519822507511748102961460218275610141711916528904854025064652382381187374743549798139329427907970462328841465060524945297917644511637496676031644079734415374882670552899894551281221272782170765562021973965825592695258329619478062103680064807688395506981729353990418584263852744735617874810885878698689794070399869115402490754768716949555480783912295327464334627467245506291312523925266072167413125687196010691022756110779633321802057422641435973875306733278944175237895213937907489644666566896723941810265414589985876284246875414983387313496025352655448475997730870085779136718611802493209966848595640888994317784267076194807572012123846542502177023735779571555422676036561424903030797295232709955382455963165493094679113043794038754515544965071174144035782958632565258946694171088399183652113415591537904557267411602236674447207030121921258330970749403550017551734324495061223176743804895822287952140027334226348583271919455599250556712779019666821766875818389102064834918011864749778567271537658927133569581533683595599036088196359570917569646876955709929840326690801922603924082801997340393688255655132839753712559491443541387332455656819559838227608762384451662788921843121552886072422454690827849073344446593588763613104058759200087673427357454922204629534286736400436498595338030045482785315729778253475690559346208576228326342141184030589051093429416583752899048551016454014016310644650620283119527945981755298353744743523365306480576005018389092608215464623079194639983127514487954909320851295888733012660149327330440691634873603770312981563167571780307656616005054801738280782585738756327880374780931537292583183611364674052814826138179496196121729604706739685586168689496355160813368466692924703422664758088841489285285378396423854330286251445399585314030481813246766533407331928539003672877634391342112152982162003538077126283840282431046322401080301959223093655562820665155586820885117578601309646324549464843853890432537952038159996417778244039122472669343540570322848247523693630535411136347185473935705098384859439566322264352536542807033405145184597367722972102008967848490837400166936247804783183427819262434237591259610568670332098569204872494318152446809302934065826290514889172503801128749101836686256162255730187240053487762475444743204085631319744546898811397151523687735922878306880165265895322227230375654869842804113839053735310064861549941411922831947100705349344825621771007832930520562618542882207160733711691246366041512845347223287328498779376054219373106339653700101022943903668724043531669307264271017110237089702798575701731941132244274878062503301945083162309319395608105858189017282068002845187704639533135695869)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2416686261453242209024809801731,278080538119499985328543768,2846466286233032731,8608964318364792093695503382267157236914362571,9087618921352024811394728581339343,562770576952741699465128384028367423519485891932100834,2109658994280714175353414523115,1388496958548881500465190639003944322734319,20771653702083816029053481523878128,10883923469466493037493481116658663836602702262,2109658994280588074563848149431,17282167995806738939523991764375993,162849983836196914215444111517342407101,687871127806771096188865425077134865741865681511604883970480445902,20284846161028591721209543445682643,2259616495039457495967058600247224975497723,3405101791461775868,22717170371062338806881139237853693,3105306848580685374745561972077932352599203103280650258997324595355158241021303295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 100676562103002669309413149104784463770591793119416641518272998157386515306465438132296358978891181268521184621459340087898725208933310876717206689944979603488007870449893662613457860011207102053799639048348064637621897282883814674969909533774871789160109623857903759099060857142862023809473351572912862480630860818759931809186737936798617003358964366608598823510832441654202379570324738011058051026624132446021983013630147019244892794337843069926281770496077448913008767605252394606763972363947734010170931713172633020978600680329169873895700427711544937147040710354626353901835268332371856850141612497380770883329753551754424165494427916311487153065887152795381235952716161354233487364298998963908054118559450223568703416502391541423397198964526334589399250885149210894807175664972436937280323245552259828870573966107672895094591139144680498981599895555885759461193111982435885026338588248818906443586653979879118160638394866340262083040288830321804554785212112935156560292644638717695938233626252917559631326505608049349922718899088452199165266347770945876042493014921050654384194660783042743201538905629874278439951493787994181300729328873056620477829034280239482716485769861200970467609963380029396407003752116957577107146169623157899102261450031079489211739461349987147692420991692428520898863804479951106124945515982864477319906370279377715849204851501044121384686995543008608128987177750155104406834365037660826780854982618759338076159204125058081835544988986722553665967035124846341442682567519364492942520836682934453661004389638414887010897831921724748289451772362449285349236672409969020213781843182090245333313774713783740848461368686465891098333842595611757459143764483705424352848282744580909243127681562591884216894838329746374475485944946262262720435427769711679016129477868112122995555438215982160190266552645301100325295071870863436860425905982612555989947535424586960209327364914532217083526610931499181891055731262790983052023624322938338823139476287796229619537558670249444342624468213144953809899456500165530411225295959363920363565346242677180412614535748964628307907501921424275648330753326142263229370873223209642331480577672367166062486642856807592674913062677535245668133838348567073672231693010409778866317811538415951359660778725755678526177560264571247032601742621849960316877137872848926110993788165627103454602459133899732909811666706966592300064741210485451447883893281331591940749522551087980027444476073041787615771884301809078293929024090981648265124960824043412101968717837065458798117643361471691431352078482403152392551235375067180908719305372428644613700308626011605536013299370337276374975070977019744155284478598256141860173783796999114619316015541516679531411600979278898218151287604951490789034851293043650109119536414592762141498249074400609092612562324440080)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655846928,4630230433353636369,88066000787961100660617647260485692011685762963993,1159812583548944424050599606263421684259571,297428516934245611226209012,295010370129103360006691598,3733781915305984529824146791183,658572011063934575057254086237948307874201673677773611,20771713134087215127826616226356012,309521907705489559727774509,110339332930,721430832225251751714952083922041848666308649750731587,5909961377589262360940582399959518490684559174986482948955,2505892906537799543916030499677,2337513710559841927693408279392,6008020119654979124024429202741387902847847163600080313187,114634300260,49820572500606946141015398403361924548514487422669877196102512,48414403605211237350028231814590868045458592382668714887715748,309522350427347328759077797,401551526389979485523162508775808114757274809029862254175421307869,401551526389988479604773882816532916460084356605934439641207380982,196327300038587285948473734224537289633984954909309606412627139910090128923647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 80493381699656846473460840371083710477006055970619692603532791741050151497179315729805147171715166658157183374338584303098354488554697418167819292283617967513359262545097093621025429271456787905064424747075071625107762028358608063603533475290493586862088565544437151274236051259938298382545795928394371892626109814996594685529308574067852780457825449601426622274690012297280761432694268816704381026280834497487176364170227184566498370111023930844005704114586836063139652651298185405707458013898659716027562750825405391477609663068635178189355359465111860720715123927028881990323443425180326902893909490365681086600440832547696340098829285616905990232874434074565823589461420412121464417655217215815675788613444605414772404321558449138234818347062164359132070751608490774055322669381751960541384970609707085172476552639260625621672016484654944041358674338794179951870124444015598182848800018151025126454263995215200662634590568482207933814348726470969625280506080752516236902766782085292077813204884230232903328975552118212267681786100868777020748866806362137510022688380572590232148111351167756109908964542159699717025196262389910654973202653138779147306175838371120692737496333843044748776199935544094461172529986397009217794056287867880693295934449571519177986534891104343742628605693197271562970590548984462124180555143598716858456031197328953446813464215261679929678586136955729399251482281248819600111414766085100537210599447112191443042054981454841024313111325715849125894129174680229831678543463919444394202618056949093106714969761228507390618547437079838523910204584453026103119126535942939870019085880267858422879164782010525111483235699604883994286599165423198714557774781964417212565582921187985321703955373689858073341140322266344632592755039206337163281251829028654338309440720851256477944934780459563295772976214311161016623853032103253782353660135531150554531081268004689204166568222822813351078084335426839549267425420751528790834249291167487977612038813938981241509316160356416610172888123660644050574490283915388694960439095612362985662376221669292530906537694608834208751923877800054113364965515297467844270947700441423527078971163059833437486638019806312832063790372601242359098665008424410372222452194390533771297128345785357385457853596034187669628099299119816871623319949990312151956132661367588192289147459364312107638678794419052886814372221702540937348615047453271635503605110924066622507075041497578236849409017714098888689858898180053661488576684507027788524042068747167882971091729192249563006424919108261241993021644301158941723880489637795937376964900640556272888554288711480143701515528945748483336115519273247208217740285684445392509009956797399092233606750559720070013566913882773332118036589268072799878034389968722111631448001103938321346255584257849)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [112487013427,115168025652,101209381941,309517775202462680950512750,37783526058004213341408,114095856865,85080409446555293239122726224929234148,85080409416844732296273599627350252773,3486308759976618446889656786160,10750118982989187347117734268628992474342858075,169494257635361510844028435956245077340,170161711675713076072135289223885757819,88064974817537780162962232863921997412786535767470,766340220224993306731931029663216726926194692720270775,26612432974071876165585884099517886,5394962040201647791558752890484051636570626099080156290500,101211872709,3535711512562530955135843835334,2416692303573204730794384956872,3249024105437943668230924929724154172179303082648145611865085797047807]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1252774286999963177194273070518081543691617484957375865959666994014888600221682469668153517546932051279986892643640627581379376668319228318668572466375704166008563515591055606198409327173446632009497967565109240909216790741888579963135689805449959420031503121725982159405882489005902609318608100248101856648206936650851259781516320950261034202533326633808051650382286746214001107668455955182746175460298900593144834629093970800008228630179863609871070182479704013684204954723083718579159499972150373036797200460187568161209378652124157352329980047661019094023278448023076539091801643402932353129639312615299186255496428478290051815527268144144422872653728822295690471447913427082268177903449422238237177141449927424853594161119804622542919393609669357402333072506383125034089615559607275583460276158912937383190411793029653980184586369372293883723935531373197061443982460446714667425579354830492181102580912254181227675390545610625515129898467540761714385728049517922417672730761515447727934851777416234007150586013223453347090437795143437955494631513491825596795268219930660491409784057973907287368748232939265192980120177229609168364870688341806284602728468627087657026823272573515718614825842279050615308354817529102512497129785205164448605071446585552867289238661984919734139458991330751863903216076649182834961428648497674759657712999587163410697186497253069907052077562025063437819897794580781790520384713547233413658868828429401145874271268468831879175331753771022912211267634282371856799670739419621346523976982377194811701140268000897158105271052692765738342161988830579885714832243316326180615751422950708249743771731342896935421828681168647784209842810034847115334209390696509123685165334239322310805399261907800396626157625141140747449662568223006709801825371045679537120595958243029911458249454787620393578530614119256018097907827574646793470156321325431582534811990076164816006110757764543862039572112067164599079651726517048390365019575120415343934756718833979989190932264345585943059422190904623902678316262474083138783660871697278012915614117608156873407567936353836627201982656587057896313983220459931259508104534736176841619322719885440881033620254082330691714003460023080242402054789533055263890356487643358377407091684073954819197552073509556983682642837905226147331172946312529638782675477803698043057920169848165592446339525642771944312830941621476984386728318040508561577766350501671321764740042470526105005347722825923068071128942024473455929010150239130191222571391121939749809395440916404788601090805004400902191647394514240464472257103410864249209901799017243382659256024617758170303372028577870747133981300675357154478876056991945317287410726782760019594869174624405207762009080610447391114280132695960699887145199786290082907828254736461882357246934008565869397662203213510083348)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20771693319789193640304440762834489,2535592584787088904005767175755,261155133526665655663468108,309522350427347328489659990,3783299521305122741461758975575,111949291105,1312270382367489027467111112752866225921676,696978713942792046971073328147257774087821,168167139277537778100984269539244154626,80392091025540583713585809370704044796748220702574,90988290411522722842793892337690254907325312245674,167502200840368185860295686196086317008,2900663432448319442,167502200840368185860079440819627007958,92084416639520900031317910198141787623477752733665,37339615071783410507749,125837897012401958626637189012377741717726198416727576093526978697053706615827099925913599]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 51911607189070004413684928356827745575335868929786515607647151875641133166630925329805711276364710031410366298913731710174482864292672591276950092715426317860621067416620627884040274042945002384116038474555426144185996647599026824614370534892520785268356039607863081756243851619477547170186077741477111677005659020340540953373250446834337330394338331444512131087782415753565771782986077671395776342626980227207801611471978728015552160217410676291446961912618420683572610779382863117685940150445481925385925182467664723938341666216072319005077058703836589177295868886112235110341993214878763496749321054464763240423919379870967200124700978611056268716735286483686009169431439259608071134760500360758686265691180495524379787167761568600248534073738060217561659646488957640243972699018376519298774806383174718851333646387666827960142991188804111940311053993254344174264640806018760634051920314420787941926218554679722566923067815634542148773249253660392111603093938825921896793208146417171366023381113446401748964849730409106835033102642114300311067817424193691172319645994632622486121527112174810480146888750466015584127687893891616590733756721021254225471254800731188498961014138519217487013407325309401707052088753070877866530059077915810853315076011924946435041848710368507657674110316213236572558144765476180864867772800659376953510578714161292085537844864380750329232840821086401009658758598101039900883524593994414623337524497778852005895290988130164467909653091112096661614627757106601760878889446360254417947426271436220108873450238348539982491216414539199791530207446244473896117744242607831648340347616565782768804797727072098892378330028153258354642377420312854515806378029978877971263849226448818934690672289987621286430304931071288020356602366995796290085753100396675071729744357664792582446911549670841277526524996562426970456455252659453158954922763392805111814135955172035494132867289485675441287440228675932172929361775533645530927092981095977486251869681605639169004323397577005714377127376208688326106067109089867746369270683378751647380138430473814605310140908435658107532281042554342124533069532968088456306995896221994596934152599551044678500261005990598241029303269128604897275077254817721959143035755032776683865980651889877671794223266590670053030961055260832607784983001681908712792277874978709319133791757605719235763176331838903474148234638632428227102923264176685160706155880608503797542110620700788807319544711406564875438096381939635296005025259314080652358082913372672506167661889975473592772986422147900213354870861439507706223131378045738066555395448450302922169111116064751172837400515734866864356514128293272901248300049431577104940327471901862676525117526982702835299215748504270712562797602475060001621622033864122546923896434224077)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [141575520350312352338626495968002547808,268413411801764561581514850,268413411711560619584594019,2594321892443201636,302259202013680962824380517,1911588588438081488895001272423,49017201531244898249687916420012860563722560620460589915414637,2139403405146746744934171713647,301051014243997462827769968,30993433484732839216586597277999222,36750112053307322605688,295011697808224134318661753,2179001774795568617424694124666,68698918304462631546463172563411223437776817594497,308312834257920928134242435,30506001942105612290022095569297540,3763488853161065929439659827335,301051014243997454774673544,110876401801,92084543627,113022509197,110338547854,3909566521305735311,3441099793833664656,3909566521306521745,94768898194,3333000191993847957,4558164037853520022,20528274693979708235415442967011481,111948767390,101211349151,309521021829358088429117600,2900667845796962465,279293744178296237845061801,111947718827,3441099793833468077,543216461881518,268413411711560621195206832,305890702523649436389351601,413470488450011326327759028,3783299521305050677269577539765,538817878433974,2139414284149948771611616125114,538809288499387,4053725690921361598,3733769825604958437173826887871,2828601454055203010,278081423725371495029711045,393664624468166,411048357058066173695500488,3477168178373075145,3477168178370846922,4630195248981483723,1916638458125018507984374061391177277513935,272039746142106232361492697,115170386138,3981650504697389275,3723869932510838033847187841245,116241899742,4053699299419365599,110873256160,305885389230775280165593314,3733781915305984538622387298531,309521760131528172884664548,2386991418316611182935186612455,30505942512520507894589773817061616,547622561390833,305894982708713084797329653,85078462236202976420017857306657693942,30505942512520507606339600282034423,4053730104537194744,2525703575124884535462131933436,36601799413621196595454,261159709220025824889741567,295009779743183624014012672,309521021829358072054554883,116241768710,3377206820907361338047855206664,30993433484724132335303426693505289,4269795122701574411,308309292032646041167405325,393664624664846,2079920626715974224237244031249,2139417920078073660926666219796,516230216621349077870453013,696978714916476474264982386933970236350744,268405146561409287078224155,327668424646941,85080409288095339661941498308821917984,3377255187534002279944459919649,91545706787,309522350427347328490184996,305885979526554850129715493,2535602258555117275268959969574,2228519375481486008107172143405,301054408372735064688075055,309522350427347330101256496,658851136975565636971691910924628455465277,116242686270,2822658046391908618701372399935,19797543371422103634332423969349968,20528274693979708235415436524560722,3525801946881099899862286213459,15659604967093457588579049094685013,301058836167914263832043862,3350812277410799959,301051014117890070554485080,301051013685478532941750618,229719520333741153487626587,20284875799048671740443613452083564,2505891698054791874441326797165,3188933404172624238,2535602259293131225977212674415,2466273990020489103136084238704,4238861454876626951274250379633,308313423688925805147922804,3733733552221550857218802983285,696978715159736631650144885105955707691382,295010370147111160102134146,2505891698350282099383929151875,2188929472002876404135522214277,658849143133859179823835915022408790712713,28558900526089675608296515823444362,28558890615315806407566541582213515,37783417958417406108045,1203380024952541197647945583918601238225299,301054408534926234663264661,2505862676308218940559023153560,4630248034129551769,3855518929074495900,4125695326173929886,3367302095947641991225313730975,30992789678530974949919636929094049,15659842680596105442085650321678760,3723878398533872664338930377129,22717170371062338806881139238248874,4017683700299801003,1911594632919551361721002009009,3260977809439728052,455778612383807453159629237,2139420337929586730020476232118,309521760131561166825890232,1911591006289756746950906519993,2505891698054629703074910249406,261158970269176840963727807,2476164204180790063686679863744,2060181287704392399250813886915,2535573240645719407059767665092,305894982168248144163709381,229723652836803212342010310,2505848169197843091267099697608,538817876074953,4630261234711536074,3405119383649788363,14686049306118177408229581032956365,15659604969511309263837104999997904,696978712888096815043700384670390925533649,85080409377229438570808282338099339731,13738309939930279880175191698543634748652790235,3387150241382492785279350120924,4486062470865822173,551988664082911,305886717450398385488667107,3405132584231772644,272040189260608449105830373,4630248025539617254,3367340786149004507199608332775,2047364698541441415170712255066095569478120,205376111140952779020607747143664017902,309522350157060982103777777,35274390528624593084914,2535609512109908829257280135669,85080409565408419409273415886410097142,3723878398533872664343494795767,3723869935315049426208776004089,2525669720331436369244125241850,85080409565408419114035370538346455547,111411503612,276875892503038181134443005,151280673815994458577855160702409853432081043563007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14005844527110226463443740032056376999496762820350339980875388678685099703625975782581850893913011315875685857119073973810737436972282622248856841379832787012081393977802230986726505120323314901499124640036103920908767030509995920137811312167012496844861771140198783426646522422325503222104539843027556536034389126650511822732196355231874443630095535716857600339958214979535922967466539403565713299976963176941191333156330718638675561022858411004648156244078578165922764028149550991970056125947804818363076375430683894574460692800343780412266029676937174650985199706329240156699654895287961101219644727953018333457822151497427029103808883192373063033897609161470167447492015806462245824750368601307346591130442738394742014715968622590206008136329861641519160959763463355549503006965319206982021422846786029620838549654590421023669110042003304406534000083811607593473581340141881441176902562840559468216499258979220490207811585378767739906986243771730482399744971466202694147206959736598762751924732089601424754107099628711799927553029061061972653903208433928175962320709411193133613533887459383605579932724272583562749092099311942291174486908831024187390935445598197776704670769011214820497018815557225768545254412250108882223831083411057462748361102223669791195491725567747989438947434422313499849400234878069531862568961301675171249263436876982032952844644913427361948770642947556794965592169566696114269878834469160502678335146467276745897034071489573551418467155094602506412763963643887619193983941541695421231213227009726939984626122675762652207482729715457092457419520712687747523677333930309954866476950442816538444396394961236622187112851474030873845024114576810941079534145391559819656718611194579505641179176477452385173676006823135999317231361978959271172586853638853472735773648886312340331788977731743693609985316961218030190162776536407763005564949405632963891915730520598693893727104449574665081932142594135879389037010995595328742746332860860327573474835999149848729217737395455644754640466132504908294201243545592699765870813080830633309221931174840753800652401025509963164563466116769605260919673737184175173061511668419733797488553656286169800778240922147483704734122190076256326513960461777762040675970363830360149943798548421647822767934122656020246248012073568943888676295653775648392628978320299270863769944037127549817213185828833833745194315693320163301524810333107110693488197220779800276415371305456070077295379004820314479384038899730434247038009967260280022963157405560542270793095573334914415126458090648326309093871679763040779008625330405551837506889076251240766864540470283019965560539866769731824925924769839413901175951997542027616416629101857408742224804037868639137149897795949943702636828714067346528913133591431219300824880087478083758842730139675700909953071180858658696495368510664426463291854521643560412236949584285606006993263443978169910022707962446860467004513650186179912820545257944461448847674999467454013821772105370635621159985694118955292701480241225209313081342299350203606975866611455443020329167335275604469423281152988145054546972853076250062298445168639688760720159693308200638675571026191588411978040881209104544948678841771250624354565297973530980948979347789921979782713550913609597130809207919965292507863270540037141204335913207105436953917717079776107611694362615608096574430677798717719359991758657025556710002512809303667023824063653572129373978462667150407274830026193649722080935623621512599516770302344718093779960)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [16815404409903687393688016553646282997443994116,261158970233148043407827461,464033369694726,3405119387944755719,32470161110855148249608,3367343204000643734258934489610,33945288105427861021196,461828554846755164491031053,305894982708768070848750094,253902021312825652406755856,464033369760273,261150115777978264850506259,227301668694507496554766868,168831915574386437210405419417130967575,305890112173789270858408472,253902021276796855387791897,276877220307995825177272865,2228553227175755047148752347683,308309292032635029942903332,261159413819881673613484582,2047288275071379202564536148503400390861355,276872497293144161027924529,4630248007016653362,4485992089236021811,165507141783267514213567019254441714232,301050276302176912354681402,80427705743796209186721612236208448059,2525669720921750189614031708732,3981527350535791165,146892432085930503468685570847589278280,102823141961,168167706273830821572112055185643938383,295012731600610368238527057,305894244658814945802494547,276875892503018377040208469,2900654636356608599,105505989208,3723878398533908695342758240857,308313424697861878548537946,309521317409670403855229531,3369037809536082524,2179001774795568617424693633629,9817686608908242480069699531580002,295011108088938316237152868,309518217924320462598316646,170161711527160271948743985524848075369,3909592909584802410,37340479921228655141485,4125765703511384686,32470161148255189770864,37783490024808610931314,4053593749522489971,4053593714894316148,2228486724447670162806749569654,2535607091159018465829089354362,4486128434318418556,295011108088938300935807618,10884026937243248534600095947478644943449498248,30992789678531565876357098164429449,257530865419563517665387158,1393964077190173596047091837218573157540505,291385068013400438760284826,2535573241531163122596215530139,2535609509748473419240485954204,3367337155829698741366789120669,2535609509748473419229479871135,37635573774458804380321,1393966072005891313583303992896390014182056,251480184870609704674927273,37635663831053085713066,20771713134087215055784415351218861,27747901236672262112155390320616110,227318677565578017557153854616320647856,302259497341747723753038513,169497097608502024696780572624475038427,2900667843649479388,3098698659208012509,37340551996411657495264,11374757678450801153619952410718597999825298269,1393966072005891313579614427823081800901475,301058541002001273374516068,35274444571820121531237,4558128829587923815,37340191303813672117097,3367453216250228667713392878442,1388520223608828779275397884855301056766916,416362875799573562303678207664885306261879358558032588556288533454,763347065630008509114360601598813819605592436277814248,17931512164243639475483996836504553,3723869934872273547238477407211,416360263740380462422944100631951121848004737978396881095399973887]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17370220440530161708411105805587830324429767066895265326183603202612813805875722578777151045533080016416075784541953966162124352678622625235081620890403859204496440307907079283717297964137990959511820944205010517948397151517608093721114538559829627887286875777112115748643149504756836867362865752609380987584736525999562728939422618869073888290069992176402643578734466997033714919857778390851347313057809201702522940628063138934533853280463062114991496205090603883242097713455575341130281782973179044984529518255866289413719000084304935820394506293550191892590103451477336172926626818761866629490222341521877502141467382082161402536525321525646952502151749967929126139426856392928833136734507991614413576226129869621869651978240937393478564839859108158350734265124572062290937966110005896004262735131755100508708696085267196836845149672582954272239266292247053275579536648703531932171756360802531707754976065989516314646454479816832639086285672538076729090524435123942166085481133173701128294587776994858554352911916851152836537034444344258585984569122937676950646442908137166553494859726475793835251762842813656155666852333269186561776143678624049157499186350601637440795151789916716401819615305909533064132912553621635470812820359374382776427252829515976547786742851040090799869037710604668383073836141029592207855381969817654892087661634486014060389672944315222602492655783295126319735275749204381450170185802012666858387011933875011249031210588119045541555201534649546202842857138871042351305428985418726714819622571832470752342666220921621719893161042558461072055210998406838841740838367226096702691533338110876580003024513064045103371035548167876769430032362259534396312259445931339812321673758003643388532371529230650944617684903437987624654199639404305672480652063505551379650516665565123073939131945211341038890656935464165413539030397600088360669653814292440722742251335240297181647660730473680722133476928389342394733254370906176866329605486672854909715252222343863306969027369830699650049618687355111319728139339518948722506188751661858385863122350591004583321200603192577624179449093716454455709748061121409595990916633907301257804655831305015524815622023770169466672194973393803719529099052468674561372036004810012324103413394644104109136318421032306038659430809328599105252624746552291638909097172896727019380911884452163874266883166265025283336106550573804980373296525687746441918135774181448580875743619604364195881367138884104749053506291057431428591919966177510538514855692488311546295526220978128835880648151025692881435251649400663937356336062261503548141497465285822489775769105868681525244791038271425119935976418387261561973989370012973182668274082795396101920089566397298594441095483343181322125514906646270291134314710437414395224133691661576281768841083536468587869278740855129456924564857328636575669424049915411640831327077681164712690363517933162074179927891382298109099934032140953116699302828297551156047634734724552695155649099791477727117944576392563290416089877966237502195214607881778221800780049101406360147469011260)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1388520223608808888805458445597238371558532,233350872963221952719135878,102822356124,696982703330798934589699265315005591987358,15165884363526664913933218418854405305583412409,3367308141019678125708655862970,114096776537,2436534410725430145578361464171,1017765271191926115415224521494822736041526684071634297,416362674981504597160075465592682602970071319963859093475071894924,30993433484724132335303425351329191,28558890615315806407443396011271592,28189489368145849656747,4745411389448496800475002541109500185796611226458928731820936265344434,50825227534338657466931363234293872151547254907372963025757695]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 184491756512475282410824456905577634262650424903121005041725522127321791498654993098376017342699316988970275624765743362744437621809460882987136949231475819208579711906821720838531614461326010668902648711325786186152050459747023354744949817640244080978246412656189548239819968909806528989600133917109322013625136381482721092329403138148351457767967057429593181632899640812119613606657039538153462913836422429883626691644981349828216027296580636695949976308501335466518463522539139324273922589805169217042946167524119991608494470785044507732561293694825211606176369278421494688990415170991951857380261371146217753540034603824972262277439890304367930690516706230361776029812441174299084309153470468918705714804002754540677516854925387366328902541534916829364337241319734952944912477162508745414126907382928552925166896843899813372280682994121731276410932910182662152177960946591269205353909628908932580268612069840941316414448665726261820748944734236305522913394904203901867820079600136878969324404018224521970424790290524667488352104013225726748208399541716548793212891353131946463646634826136182847010453207437176440725349273555736994253527240307670243285283408416771518452345146553248436414336217094660834943144786777307609257730722894079683045605345188530567874513071730126698217272667442748557461972877966069347227085624148738446833698485388851581642282539905045929466962616220057529307381911595194352265835421506738414613666263611250645320708622383960494158681490483327081144736239729929298689187856873216303094601410753646993456459910766770744223021892450213292660647193936596070388880634897468273961301680210315568294324486155354216603134157103194380223069656810173707715213150852494558760217485404033704595806529270029304517175076068283472847808858347420649211324095628130239516925223807963299873879972311032001318659367783507227099205429407995372318576943601861321184719049680771535148625815491350960350171295180209532417625452511515461102150486371320342307936579046072961185701208861981942230474643070386873812132554445036298060058491650860631155609481899061807467744943147762282390929159497237244591425056335371213301950640976556719494106467029395047411877271567789320561240030855587652006161979620793595338934045070987165591313362594257838797445276083478861579051251884934476698458744796683997768684593402006873494962008020751022595813818517342699867975326281810660336427123154931312727133718904690534069420091832754824393295332076963106226797630558335559807060950948504970869040227862102762750295918351683698099707246185513582654842028057417628825138726415531198916087220470988340060868447655002493626634781423882893664033901368883137119864687941487809944981729371828987997072674607926603779566266688899881025680429055682190916589044262947602674516192920573)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [92450550317769116130453774115562227331114507806211,20528145920411066880804085843928583,92450550317743193669517177403233470523979881621066,3729330174547207755,92450550317769780744451666573498679234644647978638,472846642587303,4269801720039974572,1916598574063458259509621684160089956558514,4558164054496519859,20771653705711036570010122649642679,4486062439458416316,92450550317743191722049322676287028308567776667461,20528264790460131840080213330143048,305894982114204948635264841,566723505860533030950018180937921190972494147808975293175499157979197886479066502630237491836110342858751]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 57846933915746321613721746700101971790540424132716391769130269304853214471901344883055037307000678207080498578847119778067240825894438272867590857168228341347482109028317108772816336908840756305906918880688194956216846826151461918773330507749277893698347269503418351573600475781035704242239102773556829380369426563040372984985149758667846963207900818170422323528367757298231351461422151685816209767809709656820993077461786279180093466682569487599071972095576990208945511051554195254451806797287669791347513747355373771338755817417873209519901050371151214532293513473764625461344681462440382705818150286735704833239609515619054575944821192041271462195605618024788328336195857456665818751038363390282838427718502487500187425583363571240574215146443856977270193137214442878043311461243065937231280965300312110411915306184801662538816281521655915557885726500248838877394139454138593061850782238028594572552351253864496375306396696910855591364113992261637486530907873405365533935418733964130614889922421160879423810983497792716314716477705132407744566655695232498682592941931972724804792060314822150979161412081121168916446188820305436047651461825075438414329035664776727927092460598255445087181399349277538268727400571246131663868349804400138394115103376518444113226672223684001111254218834174850641038699039176557996770016493238336098233524916071187840636320034474190042553254336086880898891633571749710550115633495036689317114570909350601138665569309218746890419782209822664432520433602933969315699176966920177670914492956858862356259891216176432139473628878662077760987127155510271364636902640584566420455902457269904874662970145410767251671846166553234163446102778971352159593554463328554404195617188955058644212824133646816084603056283834442813931154916852757446193309883675654719794590813270478044096687231730712894388325118163705019329597166925876279180888285751443123015497015927651995860222355689081632722078854099292712221942036454741568998062479889387527511486344104012344590456439466244272026553631790964165914965061571015054843467916441864673076631532207791784268914374854550818594909532608751640865744598585357408203334499534591765693268039516956377114485362516788420510218152837067398820752322662300959399673669876508569016909103579620468909754784312559899369793320335843762571628399159619106607066916739297042397435614626007312312590839598964430098444073511926491449781355478623844339054467153842474399563865263126456460254197748756353585717675159149098511331463669467451204237129515409886431471366723478258710879242287027054355439307786123629006356138867262761643318116433652175732890903066054130107417594420550871175767618452880382787555866519298561786878845342966507642445552983970267449195343644448388307024819292996933557263759108172322747606678473184331252999709691300)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2476109802223759482598521219092,20771653708129330787032541903136890,3098610698277529723,11419337388782780924555013006094598384135022748,2773168248785530329362929952974,22717170354137377332263135310555348,1524614557614944906539621125509312399681827,301058983327531287866419493,1393964741804221002479084519859043618007338,3387157494051966750919270115627,3152895787706755373,302259497341747719458072997,757354908202952202660518449328187501287266320451512747,58441194949686898076076,512428528085423,163513948826715592325604758328233830836,2535609513438380744113234323896,35274372443847674571194,28558900526089675608296530587429307,30992789678531565876357098969737660,85080409446566175637804836508893456829,4594223630059448767,4269832506096921024,421299992220591011485236829212597621332532753448373412263763519937,28559821553482445796155185553189316,27747218134252147845574,3387150244924393752633693907400,265991427100954327112657354,308311653612226236653709771,2079954478262363281442927651276,3723877190198438995841274096077,261155133526670056931207630,85080409416835059856608916077070035407,2535609513438380717723344644560,3477168185889270225,2179007819424666690570567657947,1334056433762129015296749988418407432301023,85080409278156758284847949072724273633,85080409446555289696609179166680164834,2525689064472805861821340199396,2864621454982064613,1388501613280131897312077593726989168683497,162848685761819060616406549930768443887,45610191103047760545173228218729569796977408113738798066389708952097696255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3826088455632793287347886292804125172395519983797797650472641039929756842242597497498248484838604431287821621380670845102587591842866012500212326142328091301389355322432444087977146357817081299690743596112699897716785129695120875055830109383360136800232476023246664039026731917342964370132393733623830893936189912929363275485855928474850780725018648959442228569269380495883842024205277902294943420284715310395375271333325440744348408394307775712456929770225262305106934540767621004349368547655157455446225667106333929966198649068673564424280118282264147221018547132881488588878676737249084907219354853731536906539692928479081980623136305952372331265579006601063530660480568918866877878297853921562992734085530279116357134519971337899257302051712376536481422655418712184124499083675793937447664522041948678335330922452824316661956133797538917376076377200782852347374328713565200255061172660818746370114281254323098056237138087721074181288516150675727020008060831102168798349218617106093432072196844164030691723587916156315782102396939347589262772900637848858150297725887678702513697846483483325031775935243370879362147717311760573145771563950183169839066404894640940442885850468528069197418510361622205913526848658355279549057284063908638611079604799085777984048720070157637971287629964706488741169131687150861792488460108512038707142171858386872201797774603972151419181893465391271835509042565166334132014087779393133551547838192714911884462094761282043828038892137265776596028363468780897392638666242833979832244650482584960546789054592347420163433189543194352179682746153034296149889027606777718430956899175577604033293706121347505455094756394185744678983626177323090440987241468851436096212123521283601103505546433218950024031420569193869247998232538850840504489852083022512644844851668720022448967712630607550075798137116149211723242363277332673289439352135785145778677757523705758317048546851155478037997821401326083346980203300589299674807926168913041594590580976909509172865535126363713665364508933976108852239517790241762962824664639022149697346278894624799890773508589599661867054368878632005832051715827323312635175736502511188796932968646161033459708301706551407349442713748828592629389698890860175777777676454412763304548580130935270712453657157500413284968790791017090061472772453895619825505722314954898433882428457433259356921187752924118804660770551530177048664559067590778902025027633224920134962110548536527669098475158963064654003576509651417082119395124006971746748283651349466790659809338053955727423270732611084749172223401385345163832463063912285644707558787312406361346055533022213965523429938387607321348778969285631630906138634943678697720674208304678013934487912679337047113387142170937072175339998310822878218507014712321140394442093899213258602149568154751455655522848579884174112798696296708191235791085981560826499687935148609921965768728854791303759031356258035498046627787758752171053669695780)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535609513438380735317409573444,265995560126508718927522377,308313424697795897379826258,295012731618618159744035411,3525801946881099906468214352500,3377255186353266526451082472223,2535609513881156660471224085283,35274444560822589336357,3723878398533872664346716023590,309520579431803472500271912,37635916076618324093740,37635916048028336597807,3260969004756773680,295005056854177621121870648,37635663806857926159188,37635807867068273142613,6277865081356184566142751337950961747344009166211897371509,1393966071762452872272037522319671197084612,20771713134083672740419935598291910,1393966071762383533127007692584784856624074,93182014782075600019180364214292917879416585333754,295005647203833260847016959]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4396300478580918910128948758808112502603097494600656870135875187431348606737896883890208888075724337717263805817331775767512162941225581262760023550590536564479591732252246638630022492272224316787053558378707802464288548095020541245911285236336537326056874426419671224929302158286068966019994133010412420525648522720798165441994161881224215905075395596368545060023159828791217505412437111948656946100242583892555911574122159317727018065047968897096591129653098850191823497923447674359137966609817184292601058532310402757056699117565563498740436460548086309169182413668315220454628454654386661333250160508134613521717303270126271063496366035464465999356361104345418843622105329050758156624258513368805996065680627912079581893057546030763806182055727047141987080430101645613521676924836723957952946235592687520495756163308674993231917270843862194357408499324780190610964958384161299921865134764179029426595489651230604312751130185199378633816940615619858590142710926318231839377895916753832026509166833479201407640253796513239553550236099634168416563989077070707791306059529579677751876095809540198170006826275480671246533042679451603225304945336425526500595691569704950365595460651384800996085022724560651650748499285525654751673263743610876622882486516043511919728522492575761810480560840407184305717467215000906394879630734018521707404119876535995934704269734523890877832502655755129170240423028400583888181278379637047613572772552934595540978768173218014393320230138231555004811422981772072304780419006030512597425953692133606275077561864401364965019236028710036854193117578879029524482135651117646497117381949232205350416714889197459493905244311088359652932886341134726013159476375144748427220122713182099531779367750002970863930225994800890799496632328794280633664884708028721794198798665637323010690562248385424431960663756393324347383398703530596102651381900158614644132108341384881233089485968335930015085139334509928920514138026064944106923759947153001570176970884539112642493092412094766511589116288286610933788546564690330642599080496595802505706766694482686218040376057196384434972308612041452524452081485148443441004935655883879155319877380576647278238163018699427385754062189974562122296835183593507453496151062662275426263220693894945274723137460948197356523414808535220386264626923288343283733819865548483789187176345219484072205796084775656381649079580836306487182480716686212111902080297729913651840877804997324047593989076630729068897780312390253691880398924564235843912295923967318248442899101148519575540369714149372047305397634497533486282290016492329148107528183580308607030898525722889781507720625146010705861664213343918682117516060896732624392497931947379343280360409404666283945423842143891265540480771689140112901633629251358780141786589625530612855102261903319342578524620342710875699622454909951719222920697194612093)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36011359356102146698243,2228553225847157128276899802116,261158970827684766871890951,261154690570570116933528585,1388501613280131897320932553352704697347088,2535592584787088904004961872913,11374605215990840502853080362509074617657338902,89161636388681852389971914991305791826246903639069,169494825839859850747184156176257068067,146889511369394916912506330647872023591,20771713129248412454085742837115950,1388519558021275104940007416586412659158071,28162468529840539347885588809065448796784407556537583424255295929576729673,2525686645587860679074663115853,27585225991437814779633172836822139,27585225991437814761618774327340156,170161873994446093104884662605880503425,26611551472499923318391359467465863,35569538438201992588508,3333000207026236642,295011697790203145453448421,763336834181066463264665913974288127327839408439569697,4594197233455869218,6253255345615578711043887654177700597315119017030897249574,162181069709958823165982806009686142332,2416724947079145512409830960518,295011108016880720856886724,295010370147117771401080261,2535609512847940792173610347976,170161873717110042143558576968635264465,170161873717110042143486514976281898459,3405132584229154268,3333061792829812189,6277865079163396843243679822234451362645622670895727652326,10705659087943738859474778786023672109449784811,1372178029284504192390464977571049884921333,37635699906023689301495,314022318109679502196013942686085123240780974701927995411796601328056637806151180822024428024380352506380456401710591]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 332958231379754204864459000135529127864796248869637812342602794167973726649411813347653365814951544732022807504431684707429611009107626287662481651573682936108438618675623573175278994726251082315211985101756573354355381789926830411363111606900409427589102548004375165285689350325231963322601461755113967692843998257702815347199621763999066782613499853852618517157039237577355775238656845685554969809366264114195607756189663213360813613989941312152307295743060789900060385616830155151853967912542643621651592335421452299025211279271257244893404924002079251330097184995269912404215444625627822652254665582399621674368485301208632513069434407870444184405722795087592059916656191180202726612644302312326813240538465256181356801116349377442447000977899281211327712778037446412407530941794301687499161485884947790316435562929875905227924734291589184157877154060535504912464401734690750296906388305022795030001883674803454104877506301089149220509505003993716663371963363930842213119847202405300533568257367351723225941876900242883895447061360764422116111490058733635090452573714068470652201937344356704558580332741163312088205100390747579642073056815432964710010404785923384695011251220870608475545819366259658359014756630655635345096577781508933623658010063604504388726136083352859244726296379887290794328024704144061472448013693192808355595821912998094149153412991354566990505957048664481219711059594891025251886083052175169683861971136177718331151933441243168810231676508978402151557423039232012753496828144482981764602097685155864605930532282251431033841998116894112511320064506495564405734829442300598610979107233952502547987337332765984626557712473750771245234848012989304001134489151599621185472757562795735885935180050940626495400565839405973125096562266116400451555090933451486700791618536430424484509053225542921758582580982196154513528659188759405719568301933531662342687163140194501816880494104425443572965094439810927061543858915775847325024200519328487981245148473894338494139145782244060648276152878098384994119027684552264168930006745221927084908511835608029379945300008389348337811278921558839574815926454422463163182654598041215313345323474270010313659077841877419499615657687393876242881422345713440044058995407554046704312845654620236730078685729958665965678482660086988489310254544455899573385691312969654202503112328961036601658271846826714512408641781806259104556687767243383331668178612262914268117157855128972541448062256309239798528777506331524301526259471795315940015625948193398923863569482097536814629045840819824144766047961749513581072707980399677749880454577504177574254527596447896318212545555232540003613838677908154446386329237207842659301017083008337566871117662162505783482603816318297941420544327154040750265266510565709197125661863357785332155108452795315172304570372465110293703366385129000111543810673998133052564986999999943363052160684489828848904078557421462371752666625310420833163399851416296)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [225978171401102459143261777304692010586,6277865072220862521832577757933213757077550464392405331553,22717160465124173262914251028999779,28883300214535773545686455465160292,3367337157157936372267916504677,766340951198835757049905233455639460669785835355647594,5517642520225549996311261365902158585298774304492442201714,6253255348175659870686320000228458848215975886858922372779,294999742732520198994538159,1225160094821091148135727857389299395309233,295012141214655439283826359,2416677796463207175065404616377,26713858069393739001532,2254113484646190218856530814700524784463586,763336834181757925010022953161883838389438673232211723,308309292032646025866489614,138857820750152151669062098935572475941899816841010,2069068997870655035339776343743965547114301,3621195402294603582,327668424519614,261151591571659518334742463,265991279761195515935076288,265991279527001735822716865,169495880515330683609313323183099523015,51226986598269193394595756857476489091083276203136496173461466,295010369138117904313528284,538787542872030,419651474213021234481851876459915510860890382212152645344314142697,1889930461763259694141539538207549640229962321900439284971515930260928945160040432,6253255348175659919723539799668347506892042153127728164863]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2603568084470559269531274573565985922226740175144784904433484444273092936575648318912551336123209195207291879166488358019043181313203927354662683777274662790321423806610856864162358728640681502332795787804743942200438365728326980481653320441622694990954897155787538504856831519530939075562545566648114015272937212990271773048920976284324657496067258384013609835116066594754388933808408170495637082037887466847658260424550675398066444689043063996277226182446773910375707447449659352456590859031783665217918834258308355846201671416253068342768305785416928272806262410703520228568683261827554516041918629807239877863460072842658297333264915349170047110423779313304571021350275425558453239954788329366905512602409104520090639266868664817137469912180434252274189267057145569063852285797182251892388914698907964642000347034341501590731511084006393634639124855065974767601808801167708825165072449103765274098817163861356940049435251081722035090891892810693965921127584097415769815522859208844821091915276559393217339079780908574247668243366714900814314318780871126516668802364955608565994191662617154387514569099413102683964635948544060354756328980886312134319766735952098534439875107878396784337337892465951089656425745684552091347363058092998617093957938751883102162845451712696750983088550850093882928812248350326464927785430392545379928572220197287169563734119467696349678201297723610649231282859160662003290007759625666604709632794361378738897766147607451173122054978593522215542474520422935584007037401102056812145058530543341976036801370050507745144523648583984199342060602258565269327965400279668201042962697942336229704304877759076191453260330779270749617253219323163353390697876184083846424230675922488662865169695676104332067430184988849036384679079849062719720093997055107831154718397251577249271301929780970671219936429350360453826399004384600308948608660305446421280672790880031334448540441252531573001739163745509600022251529369027599625243067737516107268184034151992605671007161488550695440885319296656576062360446989383062666075106301745844294607436953315154003656101573921810386486923077262677368350777007823338284232677912950436481259909456758715941004889257705302993712023495767956784586404807375552770202767909253515184799549520162645087122630109308817568267009084382826472995831155750153968656521857952310817481642745274254745189030097276128869060040221194413597055682461459647857505551517896067088317311780920443774591550563920080091980436470286310014714926536263975648090284141150820742656223146768503837307150195500093817021142863989369230680052150956303303654494911391565962599258101547065605613857806538693819950974031415502041185389765851465183092282020674096202693115442348398839971122790852145133500704896072173489874308876260419322002925895926601204821871391070809998538818621640526971890801034205353557168510324010131453)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20690543876752105810274801710051394,36602664210315654475956,265987294813891301225672949,34831632655246777528677,332092512809318,19797969280835569518417393873236329,93180765891327870731719880484868860416274263847280,295011698258590702987817329,93180765891341827625675622101534350390407207465357,33208084960996975358351,35569466310229545759120,30506893262560675186602127021322641,35434115474,464029343232403,464016995135892,36011575443127452578199,295006827147071980487455129,3909313615108518300,3909335605877944735,3909313611885719970,295010368921859365391839653,3909388382436471208,3909388382434505131,3909388385120891310,481642735677871,3909335605878337970,4017487970317316532,4017421996933460407,2720464469087760826,543190959206844,3909313615106945470,3909335605876371905,3549128999011889603,3549129003306856901,30108635386924524417480,3549129003307250122,327677014585804,88400477213506178758482018771472593359,538792912630225,538787543921107,464029343166932,309521022117658833593446869,538793987551702,4197618765568029145,4197618765567111644,3332927621004276189,3333035391398326751,3909388381899207136,3909388382436078050,3909388378676408804,32469800785501563269605,295010370038993982719668710,295010370147111172987040231,261158675986180504375538152,309521317409705596817256937,538793986896363,3549056431244456430,4269685152475918833,538792913154547,4269863279803904501,4269929250501571063,4269685155698979322,4197601170159841789,19797929666748703260823139028447743]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2428557412695386193541329005385971676589449598339550746998491574374046226400153112985942732025246719244849209333121158712787036715409995769843646594865867490872216711221325961605006676076627655971669112684500298001863479992334542647528111479053243398505545389395184232262777576974503295149521626387041530006713929176715857342486417336153831078172288419127209694817299377777119240845056398919528246785728666756137124080792742496785794708168746344820950483008063603102843929843721337390136484043597021743098897110485283851156396026322996362990266760108218893036875022108565757795804492875384378353674206317878689929366982085526895892335451524567581449570171444198649874310691075165946170867741368912434311669786348493574835810133143466487229231497672925550669689313747864227523239886662542578190464737740665319759622396198084416896475761077805266351202997615399041644710629837694377340358028435706317674356284497327243575030187537996698965800380620072002824941450546411045177628425343640199661255896480057707684266001908642593523830877664422261003450106694819391789740891167780239087822025053175262870829520785548166714508415388519236484057381602252039848314971717324799767921212303939337142232906678782956695314657438216244133761937559772043939954440474496962071536614042562920878991259186779001360638540196846013620695740031256939380461672693237841664302103617815492207690580375878293464901901878342152869154509228744281576945553001687061895329501877852647729011782880066811712881142450766751046889763129620481861234189843687405424783102412757225169664567026486680692610673601722955003408649731264674889849016883852449822348505817564867874483176202778862673090606272793364565239768734271881370365944332104919756693551737307205940923227129475778931570395672231533692863827049714685929502407028923520115566435120375324341473428688698791216728606856328690152170557899257697537130831504263316840206274209653030475335515854702602386002446502575494552632146585661829123430962215705016569614455735650211026373202288388580563814392027672196973120076106732957726306759489664645621829758851799437215675663398692740807407400666617224287685857421160522948449143770137129677105167190314669562420843519835019266680938103667262634935043127777792100732705810778537920054996629697025750578360333622254965899226407764224943164743075527764693419670835408953573803194113327591315101974706298693145247282406458784605959941962001986690754084570445089151504902522420083932470724605770841435279878543676652143901744690243431211216206573845247020307836968170178556237795965464185928434918972395690728312728322544056193416379699711047695971950116668864372305532877955812685596487967828435317171568812302165139097631318919354629741673649865449706532640138870837048409760677574027155220589159996721368614901146290610191162010648972584090922474441707179911750381667898420271393143725235639795476867972846207199463885664184078148700848589467144582987071826723561655817061535066611114409140803753870333920472884525077296963646540173807613)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [19797929617176841428231210399314432,4197618762345886211,253900693057180352771142148,3404994012745970183,3404994012746494474,551988125053452,309521021829217316309447183,309521021829358071515525648,20284846005062992234076530401063443,393660598137364,2792522055609627158,2792522055609692697,3404862071351161372,3404994012746756638,26861179837974454252065,26861179837989486637605,26861179837989486834216,340889142702633,2792563859868561962,2720464469087957548,2720363298985620015,280499716879306876570186291,297428516934245598341313076,3188794843964256822,3404994014356582969,4629973125887439420,3404994014357369407,4629964329794417218,4629973128034923076,227298716170479831587107400,2900529283439931979,2900529283439538766,2900529283439997521,4630107279459365458,2900458905568948821,2900458905568555607,1584749446703605406305039692379,2900458905031946846,3332927624225501792,3332804475701965409,3404862067592540771,3188689285478363749,3404862069740024424,3333066162691519082,2416674169685748197033971167853,3333066177724297839,3333066162690601585,3332927624226419316,49016220629304687540088747479461229204742039977216303386178170,26612115992504192394536138495111804,3441027209422123645,4629977526081434240,20284846014734398791044142944170627,3404862071350637190,3404994014357566089,3404862071351423628,2900529274313126543,2900384138241258130,2900458905568817812,4017487970315481751,2792522048093434522,3441091004450419355,4017551756753842844,2720464454055375519,2792359320372523682,1862040760768021310176846820006,3441027207811510951,3440890868369666730,4629977527156748973,4629977527157011119,4629977526083007154,4629977527155176117,4629977527156224696,4629977523933950650,4017487967631127228,543192569819837,543192570933950,551988661924544,543220756853441,3441027209423041220,222465965343991384744145605,261155133346521670568653510,261155133526670053709984455,295005647204031185825706696,295005647204097173703242441,27747218096864454390474,37783111678449780798155,309521317409705588227322572,229723652944902799149249229,20771604159083880686265386021040848,309517479982482315373720273,309521907705524752689803986,309521907705524744099869395,309517775202462693835420372,309517775202445088764474069,309517775130387494726546134,37783219778036588032727,309521317301597208548684504,309521907741557939702280921,20771663611648759644268030440977115,309521907741557948292215516,309513052259448690256655069,309513052259448694551622366,309513052259431098070610655,309512757039468324679856864,3404994008987874019,3404994011135357669,3404994011135881959,4630116075552387816,3405128185109557993,3405128180814590698,3404835679313474285,3404848875601015535,265987294922175630145368816,265991427100947726281356017,212794558642941571084333810,265991427100947728428839667,251482546378114711788466932,268409573888082164520530677,268409573888073368427508470,262354761052225871796810491,34831632582670418064124,30108635455098540700414,267204780931709796950389505,267204780931648221076173572,30108635455098540307206,552017923552007,552013628584712,552013628650249,552013626422026,4630252431102325515,4522135253719855884,552017923617549,552017921389326,285334240503034159461446415,4269929250501964560,4269929247278510866,4269929250499736340,516831403193109,4305958048057799447,4233759698275676952,4269929244057285402,4269658764196852509,4630221644776747806,4269863279804298016,4269685155697144610,4269863276582679332,4269863279802069798,4269863276580844328,4269911669321380649,4269788524017234730,286545526587043738820195118,4269924866682532655,4630252435397292848,4269788517574783793,4269775323435250482,286549955228785302861951797,286549955228758911361659704,4269801711714317113,4305962459794518842,3188794838594630461,2540322667446678334,2540322671741645632,3188794843963339586,2179001769039697793960267756357,2468265085219910471,3765255598414246730,3765220414042157900,2900529273775862606,3765255604856697681,2139341748600321390945778545493,3693261764239569751,2900384138240996186,2900458905031684957,24794892168196845515616,24794892297952102757218,24794892297939217593188,24794892297952102495078,24795396701117885363048,24795396701117885100906,24795396632935279276909,223678138114762767283827568,223678138114762767284745075,281713661005989285024936822,281713661005989281802793849,280502669871779273676960634,309520136601859309996356475,251482546053851139497538428,251482546378114710714725245,280502669871783671723471742,2540322671742038911,3693261792425685888,3693261768534930306,30107626648762680128388,3981522957050459013,3981509762910925702,2540126954376934281,30107626648766975095691,135596509685301224903184765609305322383,223678138114762764062602130,26861179736819384497045,280502669871783687829599126,280501489100014571170837399,297427631382417280946877336,297428516934219210062246809,297428516826132819005354906,481642737185691,3981663682461053853,3981663689977639839,3981663682459218849,3981663689977246627,3981663689975411621,3945494130235159463,3945494157615575977,3945494137751352235,4017692487531312045,4017692479480083375,4017692487533474737,4017692479478248371,4017692487533147061,4017692476793893815,268409573888082166668014520,285334240503047360043430841,227304030166014491901703098,281713661005971689616749501,281713661005989285024019392,4143749286165001154,4143764709392561091,4215875087505732548,34386910944130993796040,214005550966207424288568267,214005550966207418919859150,33945342142012089971664,3134881389465744338,230931693140413786476229589,230931693140550125918073816,230931693140550127528686555,3711348761387054044,288967807336567059718845405,4215751927169659870,3711403721937433568,269622632606906276981486563,269622632606972250363507686,269622632606972247679153129,309520136673969689182352362,309520136673916904034284523,302267762383909433500447724,3134819809297478638,3711348761386595311,3441091002302936048,3152834207538492402,3729294959841915891,3693261768534537205,2416686261009979831313793168375,3188924607005864952,86238320838236439354591455693865199818165680747516,2416695927988831702742238639101,32173914217384145499135]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 266452641273832899366535075814130636324913272034077522156434924672737624927297802461108330975061303603118027333801814812895208672023180585200009596918662974479552677307455682161676508402890059581869053198681149545068963633282005713877878593120022433476982949583948320373226894254207457229041760462988991278510280563931375808541595131559466614230539241974562814880864385344692435330526299514092109058083689708678156032709838545679590814949564887176148209351143314225977194026014434940842599576389032705517345110571877813444163103095298295417375902468747724931741303492374806486372103330705596128696713463738169609069044993821641218342612774230592952530825392773162308480009976769893858900791853888049297638662256472122779275168795647703540697935621382746111788720367600019830393950361977256032567342721947604966426783438184878032509936400964185168980570985381106928682456317724634520762579536063099071787633532630947433666530597005137463849327473862756880902768421965794738537180466845877117570747541992713339325712381954401369275883783173195563148247702782605531637013427451797539173376798533279870496335360586804250243399629866074329761236099956049584551282307207505587551900952427839833617539408140757563327588635857994209597563115380887635831581502054805784018253531864880864049934187990076712056650272498513181659132188612255691867873581457168890745969878632487059007145101128570733912804318781641463769930565339069352413882453615016828367830476091780545431664518260713367562079800072482185395035435972221676940720743246276211091958846319132248417867809815272250450099101232942277005116554422292126749443154676401504404157680648836257104362131500986802716627774583270612991495880600956163389222205753674264459511147980406332947636361621008324380388485777478780852474632128448551856681168338723282547774260617743499160530558197088130382054094053752359014945742368631084944308858419993714430931880803217717982829527028531742650934642979876578904813502510507631754640787051002456254755002595207576404036846307401734504234467462440121105269534619802177872881612427785666311707423761966017634212089843951942113811095390406482512813269511025483309096935579911324935035595088087864522473310369994406674761950270819137667500746818513400374590510133421773068174146425272366582416903702162462706727239320960680350788817463287583886841091535893026231006242403860996237993570848194963501546103175508958168095768813092794111714186371339268078340864403775052631690394237541446366827374527372571050131786475269827893500966112880992665639698042409661832029063483874596484088145538525837767199754202419438197279620556250389538947236320976895079077230219568446483905430540511423192379209119517374574493133158694595367791343174154772228984402154632040250246700994534323042576874744987203794030366244462219977337010176317175867525712859830234276412401910379852836533462561451791467664519791489061051678111973628416534386608810668360006943848916852679599528103035150927314704821117667675985402095803435644570372239316686719980922345473157678726327508042612170260479433128920511007100653021677521826625776621257655384569356091173764415919043267866403463093384579270736285306292114205797813096216378745118221547152276426913221599555872971307601808851908264924782497750859145782800245427932968513997197444195147187782775456681099439582605069011038146299786717379378963167608270061760875334296578049140455118681283840160993128794688040544366048124379465109446056844998326885119951892640468500565179438695706832733493887037860932570976307675671785635056730257071783378386551585693024337713005317597377484082061561396801307231161174646694684365502699872393895492081317765988541221676772284746130660188490257337207988361677494428853096773455801673785793644300009962652567640774887913431131116392496760829)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [32173914188796843176960,32173914026069122266115,22286062947366245020679,262354761052225875018036236,262351219097215336421569553,538793986372626,3981454772028716052,3981632903649834006,4629973128036496409,4630239236962792474,3981454775249941531,3981454775251776542,538793985324063,262354761052225875019609124,262354761052221473750299689,262354760872077488655479854,538792911582256,538783247905841,4630239227298985010,327677015372852,327677014455350,327661982069816,21990770869830117241913,393665163965498,340888605832251,3981659298641622076,3981632903651669054,3981393199377560640,3981632892912415810,3981659301863240771,4630186457182516292,4630186459329999941,3981632903652062279,3981632896133641289,4017696910007612490,4630190858450252875,3981632896135476301,3981659311526523982,4630186444297614415,3981659315284620368,3909309213839209555,3909584115639268436,3909335605341074519,3909562118963475544,3909388385120826459,3909388385120433246,3909388381897634913,464035518755938,3981659314748142691,4629946733313406054,4629973121592472680,4629977519638983787,4629964325499450478,4629973125888488561,4629973128035972210,3909335605339501684,3909335602118276214,3909388385118860409,4630177648204592250,3765255604858532989,3765464512067810431,3765460114021299329,4017688098882204802,3765460114019464324,32173914188804359435399,4197792511221314696,4197726519855428746,4197862859297272972,4269924863460914317,4630212847609853070,4197862857149396112,4197862859296879762,4197862853927253140,4197726517707551894,4197726519855035544,4197726514485408922,4197832090420262043,4197832096861140124,4197832094176785565,4630212836872172702,4197862857148478624,4197862859295962274,4630212839019918499,4197788097068676260,4197814501453870245,4305953663701496998,4450068853925098663,543207871755432,543207871952041,4450033669553009834,543220755543211,4630243625345496236,194651372189866627919557809,194651372802360576362460342,393666774578359,3981536154948089016,310712679785004512639497405,310712679712929322119509186,269622631183768794732410054,3909531332636325063,4630177654647829704,3909531339078776009,3332995813542212810,3333017807532864715,3441165780369028300,3333035391397409998,3333066177723905232,3333035376365024466,3333035391398720724,3333035376365941974,4630116081994839255,3909531336394421464,4630107283754333401,4630120480041350362,265991427100934532141823195,265991426992848141084931292,285334240503047353600980189,285334240394947768404554974,2476107382894164710101504373986,3333017803774768355,2900529273776125156,2900529283439801573,3333052994590618854,2900379739120743657,2900458903957943532,194651372802360575288456433,3441156977833555186,3441139385647510771,4017564951967118580,3044734649991181557,3296967002833040631,2468265085220173048,2468130931916420347,3693384924576101629,393660597941502,3333057393710478591,402469307430144,402469307626753,309520136673969680592418050,287759176700890805498819843,309519841453954130643531012,508035310171397,302267467199971058545210630,37783183744840985621767,3188911412866331912,2972668238117614857,3044796222642992394,3044796200899720459,2972668251002778893,3044796222643254542,2972595670350181648,2337513710559445538330243380498,4215751927169201427,288967807336567059718386964,3333066159469376790,3333035373143799063,252695900208841591641126170,3044734633616618780,3188920201175381278,3044734620731454752,3188920201174725922,3188920188288906532,3188920182920197414,3188920188289824040,3765464516362777898,3765464505623524652,3765464512065975598,3765323785583473967,4197814496086471984,4305900887143363889,3765464516360942899,4269872090124399924,4017688111767106869,4017666091199182135,4017666091201017145,4017688109082424634,4017648513778922811,4017666099254080829,4017666099254408511,4017666088514827585,4017666099252245827,4017630924275397956,4017630922664785221,3585298547746288966,144901349133823219849134191889670354250,3441156982128522571,3188933377059730764,3188933382428439886,3188924613448316239,3188933382429357393,3441152570391606611,3441152570391803221,3441152553748608343,3441152553747690841,3441152552137078107,3729418120178447709,4161781306925266270,4161763684406015328,4161781306925725025,35274102256442300446050,3441134978205758820,3441134961561646438,3441126189897168231,3441134961562563945,3441134959951033707,4305949251964777837,4305949273708508526,4305958076243981679,4305958076243522928,4305826106662466929,4305896488559981938,4305949273708049779,12982267467400806311717228552009077,215211524550189711525492089,2079920626715704008259601806714,1584734937823747352389596231038,2436561007091750084027724608898,278081128469113808173675909,297427630913880183925650823,288960574339203587943445899,1862017788374426322114429465998,1916636463795692325614072309806430837290383,309521021829217316309972370,309521021829217317921043861,2535586537648440792181857596824,2188929472002606168336065115546,227302258882196275537261981,261155132968157723046753694,279293744088092273029690784,34388009956585591944610,19797097653767791632988659221411236,20284826289905448847676945359844774,222468621639056402794034601,227299897410698060177749421,227304324917506126621849008,1881862307326966142293371598265,30993413601521029019040277572728251,253896560878381844193490366,253896560878381844193555905,295012731402221048802194884,309521022027578026697700806,297429992673582371053254089,178940503226575527728788941,215210638998255837792581073,222468621639056406016046548,2139341748600753815682359768536,261148049256180663871878620,1584749446704686358186202904032,166828499292906827820227497280958903777,261150115507762287208281570,143567333845580147722294597092966446569,2060181287704068120257170519531,261158971134057100184597996,13737890648908114444696006729494442468830754287,155969288980203687767848434,261158970233207414619780597,1733309505859761724858858747384,295012731600467404611925498,2139414284445529079530338072059,227305210361248067991778814,276875892286729046423385599]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 40790291398216798893757417555040901876232806316709091147913251416251778895875273630271007474252101623588626939429695562583322356272452607491924825743122888621836375305247008287365998979648305170492762221874989045358571685425491600564109188394477522516815292178564543187796407680232676553674277190334311997771943567064977262748418503427794236765308077953816912537735673655612337134999122962968337641487865100586554631287298204830098942770384879823418868279225837136821378127513913591696024137790647786181217928092396094111936091322041121821370779327145848106184596504325721161452194672611744000519422557497945948455115358893448122901193480471847218056706666149211065936939055991281998468870488364713828524236338812442880721316343647774545956400112216491880727514428659126355333203886546228509177469399479607496073556605355377266316528820258344988752014435495308042681601968161026480457837132670641128719526467442738590326015733275604648344090244472448480522126258920320566813677542943001760204945138025607613752728149045500987021241489759569829895940737738137465730128704835297073571835748079308135687777028627914780325942790111596204312202778147031344113864750761382568430389344484558967569451548503602090375873498178708945124681945271081749298292750993351064187943970259518895993862883783162505708617521866288209954157903122155582135427144418353326200743751356589777445951262219892924807816090205480457458239558619624120899120994469892464455046031327153142094065115801500464563376563499948668322902391839022806919432086652851724298755538815475065559392804560226721117268255586773746940140548907380686718764660666558675211048125539149094346636476078159350914470219261459002092715113316201517063488511378938320954152485840925101820298641799250682680717845111983886095319974262221282613366776175758927059130242595230612003098059472127498668177636527583115521124522548560944331296666075484203556014150489780257895943833305621801005854045934417461857495844775415270634206132994374880717143147596123813454280942070257050623220865147047194275970524900332446037643269948194352281172956401729319699327248494655131996072449230340312975766616024124246798250300994437165713660393142992205654531495453687096961976675227599810432469094444606514558988864560310383499938555023241553300078711069277447461891832443276720732295240699754276633306074495212783345785860012739841983444721478281020949118985595923630892608567215096511811246473503627545030391833649526724907871724245859761985346326182409023006565195261206654802302909043075153653456398460480385753265291298674230986328923557077960095836995073767108750548611986727183910784356530155613594164974438848040733106199386491111282350701176068397046649207072370104983605006560887645203118547334960789759661071355197081726122647823651275629814076538695860917606464784341458559329712363133249401779276185181932795885388184916277440265247397191299216953823548511910554668110714313947932631665552647473524826427582116018768508700526097579111790009353102911279886330145847780627052741245066827980712762064875463169414961583899907987796894513878120332333367280206732278098729479934016854610647536075241045120135949602492983828832547675863121557462444909938308956837918737709854123394754081702068358238118910383675585143505946219384491484405304163585885642178687113859939779410336067291114248160359142955867915823070920250848980999923593841207983525516016691286355086359601883308895358966461025229610202816661244877983670550383283351998578255641108547400512993468820190878986916721505173583364921030585098466789635410412937639428102226657662750171715824212524447999100372378608672971508930421546193032515846573734707536077754885521947453184610692460038157082778625826165568245311140339650770628613712611193740510158471530631232100566066398557053010968347537962188804)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [261149820359863701973775874,261156904197888751336830469,14929438187508089520926071361910280,1203318877138182205433531314993798633633290,33945288105393228625420,2535596211121753634608466638351,1393962747637560196879402538445858148464146,1333970688089399978618143241662541790295573,162838218760909455811955349453208663575,295009779653006064391697945,78926708878842811164432835113680311720594473629212,2188940354106518711008780498464,709458572217503829260656096134435033361435491167516194,267204928253599367701542437,1214212565989171554516800363926843030124071,32470161141624292914729,295010370038774063212279340,261158969818808070590871085,1393942805972002060325963785051956774319669,170159033932141251440337205470414124600,28041321078955369510460,287757109908769475543447103,20771623968550035493797628031809089,2535598631334360073257549313603,2535603468218824695829374121540,20771663611648611601989458031818310,8386082041768254829623632889326136186685208141,261146573588835516111664722,193440528647535644902176343,170161468177813165923924059079623652955,1393954106114065040293544507804626042173023,2367204931050850553443844568672,35273904049691459270241,295005056259511152869815906,210371393944979154694846055,295010370146974803480032873,20771544684763355480449786313717361,19229913211965446164157943740511861,2476109802223452991498623006328,2079954477524385385892320917115,421299389471635987807389836903542067172852371255348128030285772413,2535603468218752640433017271934,6277850110828690433699075037393116337434977442547296253571,34536322565486465267333,34536232504485276038791,11419342826653051267887532238575831983011673744,297429992673586770173769363,2347304792507642404501835003545,34977260795473318557339,2178967919116730649118830900895,261147459050506075830662817,4522067079435597474,34684058707055683253926,230930658141153024994621095,2535552680641041085551484876459,2179035627816958242905461044911,2535552680641041085551486449331,309520136169463166354863796,1393950783449644545547652123200559959684792,2139382852079341359376980784827,227316080436573298571631918611824424637,265991427100947724402308798,12982049528298380028404998834239174,19960030464274294592935722260117196,1524572014448781904819577396587117108934350,1916577303738237712725997696316850756925135,1465838286044301806773513762522,2535567196014765604528758208222,478950532773607810170341904559541096807406273936602850,1393962748205616195613820747478534190675686,4449939106989618919,298632867258570470497597162,265990098719082874792457967,20771623995146403237001125813040882,28187723939497586407155,20771663582629964478425108410545909,309521021757291681923479286,295005055701117575633975038,35124870803259837331202,20771604179638571621174652308567813,163513948826649093879038051512514000648,9946829340583293572720397065254828850918602506,309517479477901026290972431,3451187500122290870337126773197084952748338572995660286244679062239044,2535523666421370264075031689032,295012729672812405223929679,284125609867331494414268242,309517479982480116350465875,11419310151569971976482688010827401681598789462,4269801719767414615,30993413601521029019040276230551384,35273453658931121895258,766326697141670804886923431312440650287951289061357405,1176079669838054814964532404872347225012064,2416657242362676021826424551265,24351954225629182441314,20365975776477002337445484609943397,19797969277208054009418049148827496,78926708726375707749917737286058478581727969556331,32322586938345965369198,33945288105411483809648,78926708726388335415877693986851064748800632829811,140240369049117897801730494122406033268,332092513105781,2337443590205144230533671565174,287123064924724094276169424281807763321,233958488471912458624851263858265831294,3181657151071072146599869506809574063479338642302647051805747340687288,281706577618392367849551809,10393350637225582611436822441892943021262813122,19148654818123022965204587353257926,697485954417884994692185305829468557635247111507294181,1125511554571938906509871372653246660087122610445105141,2535598631332954807236491753464,11419266564850218269967228515629679133124737023]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 426308076241967643188242011581938983841425509968025031344985912619498662383457074298353119033373586302492750019523037082074943324006637935950348691176222057888129069015169697892291141174410938261380696995126006487521644575799534475789827613545909466897289994674840702256983108955091844967689807484028520424909259154953548117507562684717911123112764540422278805542126255491697640508100399311297487287745033692324705176486011786809329315806419558338738091488306453871221956422140758503641313428985720990521946922458935721070453502468594492975749317478105544197547151072119574061173067095796564977981364372147356226451842225867287260210732171643532374755593599362124851044925022883146151642511687688209740490761618145226165327064068865827873526960487994973473103928251909167325883463932469072983458621940916179908179000536459308794620224282456131222343397116362914833279402646261131345139884061442165303527720846708260115746130969893082547573445455042074633667858559688503571155485070458732404348838042689153948857045546113517190580936456047061868049488775713023162195347442308010679572344746687732577994364281297437651833257911282653843072277355528826620898009225003458523669727581261687052284860070235497148757546613078074041291612293168853518077428295123211266027979981107815590941534977088692096121131527647180342329755329180966805672879748499756375805208873242880279002348970532937118370501753172460558760604055081866530525376001768284111947873578359755049850003250399546637120679522752110977229279897421100935740392672461807602212591562288578748461893922755786237516136243153448830084676068037463408046354386280480360782410641577153559829690628817932490382646436966657932875408956124819056955187163121242472622192398241586651348688852295294937377477116313809738648834983235822116398195622276404530385017684662196548687554423744965369939892646546577878716523850241737222319116958911167585649161287633825304922758148038125426188129413954066260393400804308403071613919036533200992906084712446992280885825638585823107269713022183952612325390124984241565502686091492664075551644487212117567445811483043899158469946260072561474946681185727871151911650539223500960666785647627092107261911347832187243933601138092121033337721679323461816249616899349283252221655222711913719601157957713202971623737125463846535997751662831908935772192640039250162781827243857378802866765760125520218218255416604321990778515202852857915345452635565655314980035424113226697280029355324701449900339211282374395496467422763008360327702671297650142334971698888276123058636955506152615336991777021010962689531284281479865433845957084897462086795869045362674898481499162861832168826641115018789329175288883784690309803866201776189437117370781802163006571040536603829309738734794438977326557583330610570346538391484617935288196534401396432794734514714414522592201682658939681512659426431086695662147458515768758810353371821851481922749434671431721326580215382692964547847937913932072985488151877581500512033968660192804428689976079186411049724969247580572714624866278587641150017653116939937791271205714156140200153517363852020087205287543325254539890414917691696927110074231018594332449571837)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [35274372424055123097643,2416744296533735573023362300016,3723878399419406515654096599153,1268719560208201002372658989488884646164594,2079954476638653215677201791091,295012731618629163450251380,28558900509164714133691718383450229,3367337155829680722555200911479,17850550866327872476104103329413244,36454964027177931061374,9635038150299390840644626138617175399929067647,27747831922914379166236754385320066,28558900489821163078004112812980355,15254115192653627510328088735529097,69792412859413776463745675897662667814806175627472,2254113484646101083546334440602290145605854,28558900489821163078004112812980447,1203363411144443282389293368076417704147173,227302996751809671010334951,4215789310565005618,48598185698541197225938404941774629988216506792355,8631781203356565153937626084782490309680453157890682304939,309517479045548845933935021,421287335915909808588854786220149999753107112686852586446720121271,658542776971945929552548087427304729053286535357118925,661556031496775177603317082190643787467554855410612691,571741271727588943434594837842619247949881389764688348,2535530924107241687664913037790,28272532423244502375810636534295168820677162529326209761828171972757469675,3261524690826037734546243021238950733226244401167501736437,4758818963595122898395977194710945364102202883363845640420589955332607]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3924411342345285249042288096462985236991429622898163672300038808862291139873247652616316019827093300613959487864057744355914322887343936425858374273121371041032910496865381935768737113203899595054239515203155024575456823023416119143097372337175193377066961329803083793660139936426331424409671927192781571768504672051593648996758326691493436384971954550514787906539969708313272657684648675206495222153227312455234652741169802060334584694505964640094000051291181175733869173171414773199316133737032730212126472447221828626059551757015935942014486197011059898657841148487171450782750383380361453448334639491572512776184468898035637480909986825933852951595695950169002123252454999392700186577530435020620447387799087044850345787173065569275699747400990805663560238125791780540302406908670169583105220491517751383100367371691777481975116192015233736521579201349941615225162335854423078413123923215735842248168600274922901975101306778969584876256565941254247953877113541456216631633970787706489142539974635505269385814703197246306172920462243011586307872865045809085449468827748280305853206795764180351202576885351078896412017128620980122689943678793542255280763955726974786118252191802615921782792247092069730627028894914345413625530917325588383933146734276359470983065359889190301587059483712565479156863153540535054106688105412345430073629883661079872234754912643614806728166747449867241573778172993799357292810568402192581841694507454179567517845824121002688543134058729083222886697603361205734188211907245589408633197302557810896845219695460625307107646559145211710503527250805419989760109089983260398642135741462862032135631899040981341562023142609849210098461837848361613658938613829966130210845592096755362208715544601417430945085941687529223054134220708898120685316856103688389028499264291791806310403573005378734789668804773401072062429708101101670094147320261889151628645596924799074490820695951106021143160528945027582803433730457841467828867635133162998602413443316280748451370893547679561422211258170890429656037366779735412215005860572722063201312132623068218298134012075920276652190845881333517311283480517661430965957841106905216574627808732151096683722229168146278046506676559686918686240603578593566810780790076442655527067868016983558354698746635381343123240915601905384573162599379757985145679298861989987008982178584457162429615995805843448834002357071882929094410815345344853191417559189474169733439754447670498515484025465512186496859647969320279330367771536194400557690383984211954067070342079101219364380658264066740887699691251636254421846727310361789572226144596753118083941986285659020849647324969007756558057736342579823187819732650365952469553364799943747027621441065021955482758801024124760151410052381459015676323655518203333970152292390786248304556988432914921934393528446375012202981664533509909981135529883355178498616595420114913966375094650)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1393950118429958826380440399029102621768254,3397021115976288838954561256064,1257898213499792208667982183041,348489689724687220039090412923876876597890,10304702164991035805320445764057735,1862040760769246302469631130249,3783299521305050677263134079626,68696821881968798515293321596637903983519837502110,4610297392550742076926777413268599393323862281724585687713,19148912316904749350100104012774050,83086648750906405624236197271744297636,148219307322186890113778419954778913445,309521022117588448206273190,295012730825764712262679207,3496093804675423790061449001640,231611788776407318281915769274237528249364045796008320302341047136020115012287,253228318989209752806616308317693295301,1862077027363117149589393521354,227304325025605711818472140,1916577303657048633845954260660472230329037,139582773647307166123072249124260756808947792231122,215211524946524076824804051,4364990335613596728830167833987964686400248217827969645276,2535528504486444589916928031453,2535528504485831964019036928734,128623563362609897829503705203651732124662151822050,1465880603761299216141966260964,2179001769039679858728206482150,267203747914057069894875880,85080734153315734698247934338394602226,2436553755900015486608018258750,178940502614072778361289618,186182250858887068709829526,46773628109047305497246027324241424367216828726172,5575518454439540271772806543690050468217207711,5068680623119031551028404731900528020077813148335473767065591837244323,3370297782673924826813482349916547724866079021126345418085253731728314,8385973188634579250854657005270217816098094013,18743006656268116523824427928140738,2521996850997518739581326842377124194340217939535657881600175065159363900111546876199966243409362769823871309317597969373,2118541697159122660540805109514746012321975194195325836144708861753105043505642298141942312597256874952232379105539346404255769967613,1306835838899435329838314283643784312437759]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 271799861446270446568044540862561364199218165587832679763608005411821383038656761160467601504669571449341503659490898572375540061005264995073616284949556775972945313680892350917009986506032034778014220290323333360399571769040108947106331572404701282731815050545807166483580583119866365930851401705721263194153260509587212994845500998356126073675910316395746789789273898803854798724930543606969218131336119352467529607260267102542056364373361033613961745277222007836040867580452093286579233043108063747732328869871709966730633023733136546368175304570598078025224988170688900021657493316769208866658203480383630133022888201991224110989409034191760766874388539017239147085794299133073645350510364089134011956241888886723822801093246967013310672243636444835705377764812254712305037466775499328675805444928936561178285998537233669044992001904784036227393988538261730772401039055976527847300848503934777218600292493234536463833394208642364871298155594372566390367443931371034268180009081424752049354289649197259420146079107817177453650987397331397625333681605517956039262417679144832463092623958784904671835973495767210950181880235285158765945870619264105799780383302601839884144592464658467464920749689367622010039896404870302693109928194228298155414348517497623942757444208519224453166250533614506525325171845278828963323693962964553836363069851626962314409902995057012136436807676325073707336852741716970656842261443262860706345137170293502943140480303255860846635333959429649878159451245609395902878344019981300764150563280579882469469362882020002753767987290755479393038198744578610153884216321766904971176273799263097322730320892146361355811498787358902251453926948014151830940198195348816681310668664485496826710253720713425560774263761874026158936167812862746968097814448983751619162591491416844717971269463487247965373534556327276162524723156524316771837194234362084472436345317194921699462872437403247357708591261693907686247906776650688364260087664884341070814086356597613149410103594199517970517188894033621010916227994655098544466719416522563927810043600542812014528133913412713475405487413240203936782316534637106938617499103515428788024677558227059624963511735648314303233691765622059900847346281521323649020486905072462002143950376455780814511992250265708381413680699405737066548180949058193344826024010634685939591437752918744442352692804492125774812279283961469646397389735038409444641375331709697114502482747812875018860430159240939438228581285727097687083280902635058844160969596884277473123859846371039166155886805631506887934802740490683057185402541679224404875212191396811213893599935416335223348169664167715814675794886240661077327841606672204094242850905394679986769522010662789196851689299236346747864152822434294025671556596197510769132904972682826417839124901105086339462858378502674503348900864467175034028403624313695529116197125154385022121276238561479424424234441276493907109359413498420)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [122302606976210525231227183333777128522,215211524946524076824607820,227304324917462142935252047,295000774993570393043647571,45674647162432501594747586904716275411208156626034,15701118573203650442364221067878255382579690614,2535586537500866839592181185655,2416686253778423729694073830521,696978714916476474264982386881187235282042,15254204377536866687000707178314898,56270534033081547751724301941909327303713667562757,2307770510242852293463073570059,93547078084425386124579238983620977641053162781965,5002556376946000352811540720803510617968274504895884705046,85080896402660028639841881043818790169,4021687363271945816723013988672395777758103917272465030526,3525789856442185996880531570048,419076828215808268162798286108280190619267681367768459,1366659066207492733503746379583384257019277,26947248841662433427034153641656397252612286202622993520620385458610552217,114633653658,3496079295499336870282952588700,696982703330590948569117677810396588457380,2436519902286258062873483034022,2079918205321659540444266937768,297427631382437072156179907,49418690852008785520733807333178185123796734921901625920241093,1808420972019189037801801422446064780079163246137347164554708943831769546367057362,220754513185936165456724476830793439431909767701319230740787266571798875782619,546562247997316214245474238739084638953320786580784668829095343920113227580670910249887115799819946081780,50222797422214833598170521425677862868123847812950424382619131,6032549047142109215094356665628170185599573432324045192703]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 32514408261719325537972426615970577493833189583032007370023025910682079759482185521750313907824000158928858578397073916107334791229085112327183898496171011184168936837589287089659383621380632649298393570267510720862129776316862365472781578237558554893269958379427770132857852066181237178375891455370985575687067067067352584675349924962725757564199989905660996012348051935749028984586624187351868561481215066013406970931315951818101251641501361311713974773750960209425049353702979156863087602953767593738198803109105593737958388499922201129386410700464849452624261526086259482715042518089821954511548256449184149655701984856342773670496070225603515127111264596594779667424682678237455033080241018739013727592074301952602569507702477446490900265134986220856733381923380034747438140356935573822013624517311810855339083912201070795791714389897556377399332548308314987695348242010759271914096476424494469441140409774580926183070362161542406833156795401089804343308367490142424565849217696766453143801525260620325210482917531131380872604007817375495325210737569350368795170047377449556242946263027397379064248321283654196536507146335433980809245035380640027231448328224425825695814203108380088597664471686182015477028117211225416608989247166829144072459717938106828615336640242563463752874320811031905663071337712059507857163199298611299526174566031401914865980984755988547866863864804019401171320504185405256364816165147479224538184828343156840377606722949417225265645626910511852922694182145400260070649055108791244580384339781341427714568531955132331997415789756389013500231292794796812304399854783858094908878516297913836791708319346806111871291096091904866352415420499740430633627818413687701890230231268045658359265138346458495812118652168162955430875205011673678206357798020141908655957964532097498768290183915427723871845970055374486996597757145007508822908725037529569881991919185294322036250206800955976256738898981079330777666762658649837033542019041686078394719152581799831305584550954204488646491036502131703578661195270060306381531125425335011070066844773114264094236656687859796689880944046800104823317407816932518813541481662993583105348732939352608550221382858798075816174137379707633583644825351266592231839636100456416688576652539623252196855388445671868404403923600154966963182308474462321629113734384144120209538112992118533764201708587829898786348446520906403551110896590729176369611454015787804598111349686331064654766554582451812360843813065719600576039585660985280178357713209452509210952778655616085977756011980548294274367263457709237246902536349652723936222061628732393528881229011935694702156186257448485536192821455704216307713095290418395079499312582474634796991857863210544524594768637297929897629612654735230770759944492973603381295099670473406708501150220345877067869411308700280709530697049326677076501594260)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2079918205322091903617055211176,1214212565989171578701367990889923564486331,2720995841785400882435882332431046960264658693,85080409446566175342656931329540636422,696978713942881193163225410263440180166408,2476107376105762890976389381917,1862021415593724234675228917534,2476175091301586310109243391775,166173459780890634394043350048433979172,303463109778391991545773904,3733781915305984538622388879201,309521907561303985727094664,278081128271184132114956170,199939949216167346405362439781817518696385653475541651804060503407281297571839]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 790865777034879278900120015758412982414669179746818740810174037115382672925694291438322220053689988048230454951875150991175605660262658891642850311884896448818098853636147213003295960841797562739888746805692840239159503436577532105577681000481144417200107374321273728221574272155560780258253057440294901648531153563785876147870635882141024776813222014500921899936620623115858203913640961526231317174627488717663794729562329231309167166336228817299104848183101724449442881511950116307111738336367812702189432190222964663558563330786770102860034669993394705398748486100029966988979652474148340651673913393790491908768818892337783501780253840091358430375026878164687717949175489183888114973459047690419038185381712425356855023053083795540884936716436823872707029745636418529643110044632061390370057273123306302962380505154899850500854186660401241999958091058194866808406541574715413081801188745860247172033446878232544724629736379693824962771784454631714909559752327030074668030207479228310248289122040093927570578750156998969336965769609299112754663542408643808599178998670637106395527412207523031843298753897056845032541081623872101995267134976603850200527180833448584843446967733548692658241962851505974104458806580342991420437120354052265632866896960861434380006799937016957022172066063786441205381362760039141798838284263543315162101245572568366208763903060776264828394908847468170867485676202750731106474312674708678135656110312528639938416322232823084126743844738358064214723432882283452189160572908582149588855793162538406240395636413339893687816242186895573085239627448033179317760000705069032161480502566529486549057651578323635463814842743195689524697541389857950173502471818932684106020336917498545600169080090200442971392427161517813741240797727867227770516799905658406448620533779320017350662407574249954633280464665092584560090275517451253357775221265385552879237804171078774762253649257120296649070414214644705752332926990576947445616496607151494544491542780189932591305830455272279175274393323394924961916925056671108739117513354079402528812038786149614869250731258807788212837672486009819205485189006089576264652178942027183842543428145795082957205962182571058469658597828664683872476447388059022640241822637156513569478906663040187199171987341431208109482226294512975710079840168181258039769173508909357116766076311518521359510517044636368260007341154233019076357337286988199782848316914201822917904113748450753517867771699558921852747419021654790859146083786393385510484441743003512275118107054424389497322105796861414635286222118076645445929622158791651832987582226922387550050499127679251273655599665062550608896263230225331407567889966596193492822426146810512100896251178595216199478620994901594074417205124014518427185793253001525654811991973858742874724309)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [48258592220999225589765,1049896477030808308177187356678,2060145019929479540642561933319,2535528505667036210634339336200,20365975771641299059039754670260272,3397062224620361103849827090502,822207279377142393703076369439114132209740,5419275406055984380183455162591255103832868659004491317555,2281419161134938358446809888973286359974253,20771049441046023515519247469789552,261155131941134673973363155,51427436691715302173919166832528967988317956082857451278713322,26063933175388583789624844534775406598630138193656759956046126003444400626,25985716239466906452263171071610299268118153252134600482472939575794790246046914855423]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 129789297425834025313814013643735993115889741019537879995540101334056362435050683423849317385504263963686358527866022882955802821051880946173276577996100568773521278315586496566158771041941884101423522341755882038691067244146692921915760619429946438489494195216402017400092220699142021066814270153927417547722973330760887879343732555766361929404395837848882329861420000576050517417885519207750258278055840795279396576443835978798598886534804157147198649125540205464003739911257413259638418926386984742494432926642097677356657218697621462311932753147658447825583338845491093869937490845400164311990997284725129044624373657048726900146496460715251306520933199572275107220455312989760825964775356379331205990742119575782561031749286050176884211429742461379884426141858084860080453001760258753542337313575181133752072582819858954006006869643354405833154755558249976182337806652557332296453757347690901710543421294690708677310086079899502273634521079134777379217333735372298672998230140833049588090855103462082976920122793073737889530620222408519329992279821686008585345315135424041049557205827329639861211244702458974300933387819485525190780989453019929905060442319343126929253181559370720053437449620958180821927762505965929112455377057973920397787897281611997164210882284791557321008269758353449195594294412742264838511468118888991750969045712283696061634302863561338641082970200529154654073096705232341895719892881818353545663501741702731702684789619003202968720085927016370428812629510406470717372215938725466760393440968591542004835506708767857546129049563558955426347520515089865631941022281937365791522885216629110853764012239702044138854507301006079049699670174651814892875566721905277853116945294730434296728591216982965598092422956011211020856932050249031780401140771290880004998993754726404935209477526496395201468988367963774480555271285108704182839040283880905559269093692218022965086214557099431107340301465559552330170183594140012109220026010476633489437171719346824520883698262745143880767176629175526279610289558263436730849199555355622059521647730387893145665369594465464002774680047135619299452055009935852294083256863463459294849197296517347427913008016520747536807640646974429979567647553376625805446251974246672878604972930095094889536823874247079196346272953536132335969748673095237182969312342320178418144854309393932246964101671935592728273293875667805369272127148623393934063032449504734235619825611987354720851124061721206138389208408433133291400089454413118940109498254873324115218063131110017771475914592613509135477826537381580920113387942984696297070040833746879001401125324606452433067324641825256295278304584067410099596962977286124364039409156714392401412583485932555849430224002081802731731873510369195688927819879410629206270360750310820676350810067489630354396971360228987281193047280896584)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3496253383621626832231899873822,696982703249649489134168797501668012835362,263574018381736817709793897,250273620558495683493511822,309521906696472113339319071,26122913731888301884193,302263924560206647998694180,54081091824903780705949874699806950479457696727846,2416724941175538743136236749689,45309271753097781779794261201395295628314110477238,658517564463004753063858977217359128386510441685599163,22290531762155266695593658943240747475287149003709,19482031767178800022481,227297536119247087384544211,900471864217672443112308142641556196548289328230900639048626588970854900009096897285015225323,231601848940523586744568666040779954255207070740423092842365822660883845104625,1043086765628397801129425624432464263132632047450707241793064119889533449732754813143506011135]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 13171973317516445803798432155292972778705698433721090509202847628106578030499834464793493911475899244057125034887537892879602880652106561034581849705425993346032592606103278629555400131069146951945065145087363263306538501519100241952997558290303426938665233884881958669599684052384586036791647368357274606914124195459959180802202902306307927316409199333639242649153851371469381330606239763442105656574144507212096718409496550022596838031942225641347560120289313566693543719157597318569056666213183000509674657713925388493205976447245912529332176642664766702283726175822416888675921248735337119815893939919996808576885793477322507796548716507076562605729890933700652357541318644384086074708407798033199966042056627440411020347971839202634166055981833874880368043179141180841761124769170229079499794576314787670997898115359811768666984215945346223838151682054547722090230136203088390380751210208633221156855958632425576018234755998801735295116742875871207613811549041210831670923325188540913914942572521486250113125763973736230961908706093957913330920434985228825454035996676228723776821188744668422530157182370008904936848594909362627365518694576664671630947317217805689789196754049285676764426126004139661718443074992300213297494944648147188058028301129069665729795652785432750560334045224765626952522002168924251150431549891447384693334280171703948643676101691290591312631987598864515578628804360252495397426776662749748825545168585866919500916586229744701802673737694022805069950412016070483737650314286944428546382142252870313926814544097702144502100848853934878152873948788797861324916266409029326411447554110717287736688303244200539398899001237580372803654397610858597480140529141039738042753766245742639295688126714810981524052608688505362064996510475050672958877435202659124284837684545676870530484506229703052049056990195258425204734076417358887425551514211164351488144738533639234699886788529518391802643412482300709434528933926810299399714548648994285066406257578399419072468827511639002275682810643552381342927566305975439748192084064519332461055003291346449040674379207990092402464669465273623679518123123040822149640865730787298658526589426932430453558440294711127689419810966229582795686875384112038353531791728724698690689290481836424725683052713017214463090066109621507990026534688686074800713752430105457283229859726886234186371509543863285326062860520543340219034024163247019806599017220947176622241621242033822639701046266810883267560695304199511530426968081245363267399749628270690330313116511033926488033029802434550196828513491272317678419456885368236452847139507909468309407461709399298423332368060984571948154548547031774695157975521066340896368254368727485393931414599905405791576486062244150358212058633432467963027962871549278325470071763392732616649109874305072491149063395117113599838733455488179705724968716717266492)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [253228318989209753544558128860113290282,187402984053943327697814588,1624356273226525499034433766508,2535530924109241540995827778710,15416493375809273989673173392966847,23386747193134238006738988710651050333475122333144,522729548115847046019166930176297941976537,295009779274655323624326618,1862074615857860480610784921051,386162717848425276337206714965840911247677525011613151,170158709047117440191325819968521389538,57850827002560726189539,3783299521305122719465619834340,2720995839791315480031387190522018980201645543,45674825595619337649399366099278232806762222077416,1862084287411306759111644628458,1862084287411919125514053174763,1862084287410189730055487112684,2060145019929407421476946593261,9318279337439620022619416028098549835084007167921560110582,8655825184498134997305392479703702013097995160089260344830,1053659383129885695843366080748305732436594561238681087]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 24369546895347773918828630379594758637181885139524074435554763694883498743287821571416621798252614100632159319058399843982456952768291332369171128683349478326184231127275109104400725115905072741313601945307284892743413052130020849730130232683188961068607188666371589458290932415691829524128801139363328040267778551594422831748596968569785783945671153490014057393224144481716897866206548060244123890686152628847907370152466424092640969342932609184424517402128323511287260781666866430264452025557866986144887665263700909897159257593216962213727065551831498831009565416060916958323953898466028028924860834068873699328053429431387430697198892572195919155260044474522624098547818193694786131580201373919724312809861631285106580819529421702410685265140320090407677565154436995316473996401740525709447964587656651074911996058976917302810975985917845239747415657520152485313104164217880841371956873386259464000056234178339006744716535666802244044552860008611788180696918685831230385037214252695753145792438218587952465344323817721343250576218427234378677219796411815993185383417660297159492297241197564020893719379276656363268221577562233233133059364256210579350422688587536820279821655104558248717630644328856537404497695896330200970716649389991164352929107320980026304123280724281048071277835799637876285992393996583655745841869053335127011400623428789288280769740061608523488858026424253624633959048671781344201542009532378140594742877208649874879685300107595589398567637888029797711214309040734557762176046662470275419876852314313251471381691976518887199463132697256710431878359492872500644754543436867352380417784810285326668123245607599560372366971306110698120335936697218942646579180817006629908863352409307943335866134677102330251769751292380819641860316310089165281972574302281809018842760530284309186405830551609276259229876018097957324472512744654578914994527424176281811689055542859005536089037691830014359256280726699667165079320263165462080754024369099671366810001632030627831446002923745734879828682358902271469585687619856586392157582098786909814400722746077985853048503837160541402048858702988349783670871873349596499717601582230837811150166550757204822567367112641563948963876228414170541421911061113760222269945213491040329589389575597869554925728400154394976206869210597793915841504156036585324052576787990296905100305779896437704743912398565970635494973199964843303873547326143555818609457716120084027847320962099796345519002826868177148827663830407681513610125480783037033755711608206506016447765830257556713503106217972457614146622543664380074038474624382694780063085255327469807385172307127677716428364387151160144166412432538992251860524890951129641721701528198635131091917628220265690740441153223994441530310088907903342560860028130114009434167052735278370974036921312670421837494063729341028337254645415515709027985251133762271321312101)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [25714073989595263781113407619983261014466504735367048844429116,81488440516912331826547758967668107009205654570817,17850540996659252407963183596750659,28272465020081200243144482469919492826954491937659337700845062071064610641,146231631844632595875175642670782007123,1181599294851380004721828451145472325240695,2817569505838543367674833872973264674423283578219423144198357112997775,1393962747637243261255917841398660347643793,282921554708838226303338397,1181540140797964283257385003646131569837988,44215688136759866990823098378090565496151040739237,17118070060662480029553485417804974288202484585713926098396445097140307962,19229903306032594525466783772100604,278648679316243868127592910862670992696974757271248317126613959984432445802495]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 909341969072599341612018309516009552985522589604725834150116250544729590771414836002523929922427238263093173798763039658860562572606438209650628254058834187747026067814233679190284927455669243099471047691098394155567775379064273976716740053629871067886449460846209719757877895758565819654061025330113889539115186908871876008902798485464426032930298008955282271658616182205382224961353946620836044495120607099552004527777486998516055886873937547035353379358485180893750066853695584691915758415870491611271533655411922865986633431763973792673667765098911640839913239842346947291002422273495543663728783607701150584881045476671436059031692492027020026030408390129514218619664155793614746404400219522022221402765038318913010170798664321741253220403741405592348446520781658169740353221852781815116226378837819105304127062260260493358126336613367636652373004549111143592694305218821556586929935276209669058842557465758966331816516621394571109630943639931241394230124453091204392400866675164132582836350585226607287070512277559809682582327451987394475199065794714297222016628947953458171009863942790771189642356726879030983575481840679479661569568226643196888778279019605288623581616349279031709974296410814991447131993199344375132687347760948671091236786391731671713090831989494662747642471406122085237953123486184692395001234695440257613563840689183685326026812508330823310743830307464651515886236819544065711179479328594255560085207626005703134855148923506004389003507242014921948994807563841001761440351184481652592497631294786793061321310668426193570186811253887758185880169840084196951335649254010509959232852620036487348482903951390888485125672544379039420712820693592545998507217960566906781107219189441849163074005689858736428927742898337176331124174471075670823374750143051554342296288451525541810766393251174746841514878765310662807904017322351462205776771950455834909544547156081884724586550123387690755157579311205333693893179611504721442967320358328649966280694617441834927425338011771270531506335809528641507314125768173108816152080287918201656408965373840257597137864179151403297461566069007960607444340057868858903376604082800499434296898184370640357981256247001879127840238496589210819535963365619347141423620603191879954949128857392925031849957598775313963195878365335814982168602137912721287322442392097767331176046554654563045945330453708691193189932125236817220861699767978542270317428189796635096155573501133689188969537921505539700679383360766039027687241157201242504417628871239054625003019682476877396967434605308077889165546892805865224635757372215457458284509982835487233190242115791597109608713390151121252220753272790747632396728704696171422078337801022202972070373292415350158856872035483594264811460643324220431462478048872365122589594822637961897964279729)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1023675710514405512932405553099498145335447,36453720791757076973722,27748544975168081707646068865157276,8251972706159904779941908111781124901233641630,27747218061667197405444,1399324177317992033442748765508665617565973,20770772142470139824442782507387220,20771009875323865203289469905422690,288959394504172196780886371,2367161405736433252528250472804,766334008129285576809480287614196562318130034286053742,30506011840789780536712614140758406,282921554708838226305173895,309521317247553995839916425,309521907597321788165474701,27586226269962689858565979925825937,236611995357477056886263443175060720018,19285512618985629668659762833822121056866236104450784029460884,227305210901653616742779286,302267613945190943207279002,309521317193286483294439836,28558900489821163023976310447589789,151133437479195065113790879,51428000841637744930903374590553953652513828933428793135483297,51428148128849754674547893889974746013830728153848883798493607,197479028750439223257380037516047227817433866942956815881492384224,34643504541972847946087474830395873,1897358339496421905135721163282753739637046018792052987224260488802695369449687551]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1761519777862399247885189478905064077495946461890133093153456959228058413285324852471287436487896559872618972527609909749729695542480487734984502543318911134003238675804984648409546932342318573146662274507917362659268871274177570077568840350596525105446142862046152280863338327059003608466104270674634476901809350157807861095283212420825775792491238541533766920684408464296431133126253334457361556207736223651618165460366618000561124865769681660657403238828765853071651141410854247011076858389982024353576087382894006307431180787757784441575194333011085194092112145319715952607106040359689493891189461025426562334861774475089284891795885677352199561366725740571723519266560195553368913660750321035729091750592473985190831195505534601136694377467302052858801244989659272754706619674645257264283241754666376598145699981174071278994484298009260964656111218571989736128367954847148869015680818875671482739506869557861746357150834908042696973697799520897074580266722872953559163381731781666909055869770034585870129226294902499386770814048951567685921716854755719077561340818792192747908915176076717397455191575884661439543609694643146309321570492083782632226027552249490633147052808853110519885453408170778221542911495283106017965771657843629096871970324739989154738306434829836473990302457534276601415100932846791153138151954859189426238206124849106543716492996517847758471886069113555266889862277873263877895620348870024025531012127717727641786865115183746467178718347645803457603103358298970205488978187047208354185440924291978698126141544095846044772033373876196253953787977109014031428530847849971684989748112204194072113570829328087312149586399289035177567234764429378012546082256495309503426563274896635328063620143420888491162688644074147828488944384052477066685513154186229779817542186613810891507633590536363048416920550911467207820710773850596069666916344767856773452321507543450236981006482235624983388270253966062011201689147409304442598874875533010981199557943279379027188863417956626436629380479667328274963469308064372244850707880179773056802978791761397341703624787241655614386958743598805186820336448345593441065358690166923056719363334716102841566912463163993455463603720306528326190046627398384265221875022401547241523592019528525970050086298017454410073522599343586871344784134891119896943288601916384307731470440271210643896939661200606541009830436757358590126090697873954242439924349163286109797218319763106653734129550562577635925939557073023868041003778578216044950374768444581164917466637122878676174611160960319251786950625587513686708021896913826892798059700808086654164807793599059888398960745708120875610894491836869012808915843998549231665192781005239645215788640035704937703153824413195681620550277916868677489125263770188011297257114992883613319077837291152409844540091145755658351633242587467008201203901368874442681981970923292600)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [24106326751762600495285649110845608864432845085799162535365124,2535603468218554270910697523718,275159607076763946997125635692680595978,166172891338591739148200365719557687821,2198774960039219646396269218354,20771663541514236550072381660645976,170161467454786049934808116672653576799,20771663597138697861373962836724341,34536322565486463109754,309521907597427358463642235,18481871894498198783757389230573332410286707279510274356693646,170159196122080137613480484889288034961,411048357058066169668946579,106350248156693229353967225722731285144,1862147413749195516107245573081217633110684,11195671072365865904995880461569725013209107163,178940502614059584221760230,10142423081118832404282480452553581,20771663611641675229852597520714606,8656079630473521679771842427056164178878971741143767108477,32141016973057551872995459572551421877043860054713126711872501,965664974453618120441174818856624477248623289015812554710470468018149698338269328384142494719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 932920557989648983970271179333170774989932586554014332896469059034123500668317558935691202091837566662061525934298678346984038233104180514533365748886006376006747894003244007585554807291707605911469491348078630916913410631944832134157381277472267115705152917002861349545942357115988238607735273219753380650737103534827074355853001126611156755162190856014564809080037835375781048634148870613999666258080961106267269873323455190580695571469777852581856162979083692668379890281103484947482044788384364085947570331816010784564734302326073982243313672311626766201918779906125154386669322680335467477585010332468820752120562545859346871052897215429454275153725536466342777695623975923551398294105776038532902764404843223646788751487770389922722666286952138161114417970106269398494223272080875246452058874174319124652736624276984017467618492265056178111644210024415786508908015277694968303166362702516226640213996053105388998959254637319999801953498489424547759001230434169968897959638242769744013555371198190898027248679324508468285048636648410140194995710597240513671497586909552907909679903451329009077229520289870373985157821162524069925078314984276962155034134647809349079406306678321258109094834584245625562243730361152445990022864507529351200699049291529064479300516038051822881869407892701501757277683094266644852544395429309721985669834077001290984904339905965427552782456140936058953803211498228203812079293077969506635845179595874267241352879959570152292061067437803042430898201976317081376471236070772222837900295919070972949719508870885947490550944426936281329049054468736467182861768449091207305815574943559910813588669300791604901962757225966285532761098866250359576882618979855388754352821704061617730966727464236265023634121890601046351510765993904648752826810022834593251885775879043881510792243012452970882474112624715078227388521713664382044799786550848338617707423267673151564487131950015354939831645478460248746380297298540277809511625426932263865103374278944766408336456909974883297814244728913001202602627920780163481903175448996736578228672212156432979952345214367087131833409937145364285607150374874727396555889677087785016733572261052476559982310434928305952927510716746778258779362746975740838845278588232174094173592332802358720036195593407665718557405331120024578376184567234174543984146203830161664783158715270263037671534966561234928855358435133332775221467521050064329290805348424676311463671303937855539724510126255626242503746510465828987594115984698322519645613999241173153040414551352131329097991886501595687015970163390925369856017730894848743698138390431115440393756859417225280831182523834248412882199259029442623255255978621827879938079077275955270199910999243446794293241862778208141553574539885483612987286071432329556582967931871877219515385305553096248776520931436606500962727995975553)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2256087877746362156217725728169826599800179057270005845108,2535598632220308038011507199165,25512520140132486257493534609406298166374462204488880954428705,209003787536609169139871787991469644167914904294416811412764904809,766328160159933071083741560898122004142491088207203704,696978715322273232442685178436080498789757,517468813477573997872060073794736006377733217685025753009216832264131638307475808390708874708,780528695137552537395601771234621611606704198058063099657853212916424053930396996993567273820236770307901924199734051526452399743324378857098751]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1742980290317980054012147439998198046328675535458914068851958953821551994256836068051948580955995762977830236450855615213647555070635359649220645823934610406141083479434582429008974047355388247540879541360543327685543514595674591184686495858921406127401273807822066251523621717220595586929219695710300369413203925774341670607877886981570536363411610663651750221494678711423962704415741754424582183965539708050058466037973107726490360463035858942146912829012773824181615087613441555315012120882161491712287086136778588660080358858465406135750915294331820586986517323206614777762233879059084124663685433296764672773413550061456868110332275943744049356149240206778826356752113761199525732121809537158381171519900821875859426410537051900863659826399819329548683587127745954805378488234189480655198778532656683682361608484451544010717294916581317347532690737134200379285120109614026879355368837633409358980866965960517841933378901701078315878565401004223549072288006803813691558457141608340395329757773640680835458716347402575776806663706556697040065637585883697835126713160397701190065697460346054491147239227525495928660141083064602612805006897888739775467236826137511506778227153246453920200446779831096240529487788246820779890826767879728589364828713600503735630595402538992580430745565225715915157449163256657407307125644481876754596295348503050136224064790302378078886290940288834585038953861910667024519303544288647450786362187119737936436994624683400901605236896897232478127850525763563620409626088586548112339808119148912419246793775814261946281354135787690365444431578424864500516478759503017430290042694268649174081552484168549390837591296750539107577806917030015243149991404220968442970302898237833796809142792589895854943278833811664489000475825125663337971551357410694310946836300447994720682267103675712656704495849438902790902520185006025283501713428832649282405038887360449731181072879910225460300737643303648146215544692843752327872395047561877989988856024841306860497572123368357428149962419196579481504430936406894571157170412407680867734443482140887359803849206452491041986168831127024059769397926542872193422804879224256286471034460301792441350816788779886612232158606185228340688000693553465192663450869809499683520846783367375238378261241254336505698726544737580076832988297439881319039938382110967093193768661435062100821914975999983825377635037443098464272020889848858746008909722293852303108803396650342261923559952855768911926260551931627002020200292235283609060046603223897207809143961296267925594053282564173833067207707110389265697778490908558809672753787770723187407340776888665325449759415327086490037547063264235887783750446840508853673933960899319402157141218854307357978992355754308214246268395622686853772334041460515485121182380670630678164)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3387157494051966757516339891766,309512756895317926462082651,1181544793663738137769156596524914416602752,144231542195280534396027303168565628546,2476148492572930182280358284940,2179035620733156281831045222030,2178972751277585727135343857295,29074789135630457392798,1393962748367875472442148667154574142262955,309521317301526822622416569,20771544757308350255089959535922963,20771623995141681014752196869377818,10142403245063541571758180453601053,1307417024586530142936145743647,20771544740387521481586836091719457,28558900489821162807697973338230562,19482031696802539786019,8207131615100656385100647014734987862695595812,17526081796417994928203347501469479,2416724948111604731999782227753,1366659066207492733503746379576787187257130,80390975590776349402572895104936049348197300686636,2535586541190810320817108832045,86599637076337731674655655907313467708191131094831,23386747193134238006748892230965333364678662180657,44214706756942561896048730000115845903336864239427,44214394410394841451238165396823874124304597143364,20771524916418241695876078283935559,30992789678531565876379088396996447,3065317359052029561973162591414589703247301053584998027155,2534498293155454646936962506810178578740049167921585752910485164511129,2060145019929479674795865427866,2060145019929353439854069305243,193445989334196404470042526,6301995849386554851434437167948213801786300527897630756776,1393934830117289168279579051821067371827116,25111153389086526909636092789438011105893414283724364483809216,25111153460922255387724633024985528003564157265852760836165612,573426880883775558964548542938498439904924914381632743785845023535007548345768299496656830367646570008575]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2183948049993415385435272722050231590459589020836162850258176419087974735168779432777142199488403693700836554539795862424416860353048222413261590165330542096012918974802623042168509435215053113240929407200027707134512862637689693760798231177523263538733275208672389583575101310183061948066627435353862528418666780821987749472189553883126323954760401905758931000848126336848591783214678163411875091721733075782540412972601665860829004760572487082712423786094916936330207578368845348014459615082593794361955789916860876996158307544434768104470675020047456999003080575909939442614357414908694870353906404302583617663118645891857913317954459182779947340569938483427865994149597545796051461904921860888132726878023828386502511783672202862261493054388588633872612778171422567557660751376478423428855308270502524613060170853831069612083758767913972033751081910355745460678444905996552524536774839873074170940693615802286665836638435532995031635515644476987926301260730468555739021419136636396446969656869026770198399718727355115995760963718184238743948970943091868601571988287351614780939484924132199071173720701539053462230994761236591917908916045744887412640683652565053461318723591947925075029464143120478720829887843267482421717791486914371203923485492865797816888946997278645545147380788694885282663689183490848653135694250037909813290847262229111809937377148357485520673746856735694970402908009525784186280728892228573569189150565442715211950137189204773908316870582312188373361577212433310224761217138198646488758576641793304576230943517819977248661081405657276968325466875592543040046672546266141855894944283353378488957500483560665213459232653457708471899464070340964345599440339321605151628039285729743733760961173472571810088552188405221934474320067587872284370428260895400672073312612326098864159962617800729805635199455543184607243806429129963123403978637994641489148931033643021153338798871143036316873873195593405790946210093884678813565389025951077336841558357719348771027818246017696515946740956650131901706796381679790021819131226110001127560646486718705795733399643173287446780074650841009484996800167175647214750508803738296518572491359086985975925120273316320858428381087477365978679856452221169542971516771139137714470656639155478749326114864259957012024173342749782121821788241484747864005858964486367898187996946277093080800063976157805474375541022798121605143421759080996288454425502493141249570860128680728431266508398523929998436166408282617069652758885019801719724942001314644352154610691021015644045931069110015042549809484299010404446610808153121887156975657731966501190472814078699704345486491813054551734444688724018013820296095729003019745540027824981281199006579573224620140590659453311532944140373840895463747826162471530254362087960797968745153253143907521419478624507652362040817530803999653734092224891463465744959398233717984432392998585412150879603809224150695287564)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [44214394524731710984384686838404053950642614980823,285335421148453955318239497,653405954247493335084789007857151252222218,3367337155829680722554127012107,2535598632220019807639113584908,19960030355466986186761991059460368,2535528504486714880661361873169,2535598623364970281461831848210,34388009956585592344852,3783299521305050683860203852054,1339510256959229231974047556741453926682904,1584732519972108175907804959002,28558900489821163078034899139023131,18824235340775347997534425465770274,43390294420676245678313304633696164738492050331048090016436525,265995558306801545015480624,2139382853850444941256790135093,19797771156017880778713777266512182,295005056259517751550955832,261158970233154638063096122,309521021757291680311759163,1951196625802976387225718542652,309521316328595364503638334,8631661474948665881919332286806226122509584748166645567812,5575534789322380442889780790621033582138118469,34977260815278487687495,265982276867214867974508875,2535567191292615268062612574544,3549230175824269649,42186439476367408811387573986810019658175593757123638879089198610845684063,2178996933336257329013024510377,309519841453951931620282794,18596551996449538068925,144231623334843022827551643220410388931,2535528505667036179848013304260,43592706479599912935212356719098610680961124518248055891710419,222460651078205554094264795,2535603466890064579184571404767,43592706494579208591626113453497727452678488257456622507807209,15497563588263930024928101527310826,214417053162066042252237212262960882737287503244074619922462178054478980600307,166172729059495779901203433767468192246,5983425371982518831377173959038877454103933044877352686079]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 74197515391702854073720162465173742066952583302774467320203328449062050790716778261118742606975199361735215562968233579315900094655924535347355298954363149803432074615142827721457158040457405117222739455508952930845354134915854037375609186942410698484268191793163298549470618883576639945472950276895909311128389722959075713416351416735604969273965164225597437978462788881867763845998845397089185594657830288013884272722980771580907086805761531224510701428182865218165739746631263848476051053985366875368145017351690333053234977375683379756391936479579362505576370981002972336359175598777268351108695900512849907739519812036062152636535187079710909339537669428095134732691917742659896420937590687114937568094882648357594209853910585399438698389284810276826233051481240058994117948560217264325173104426819599337333078504116159431249072590584284547480580779133638549688032111124747779592631942277931564854656231325231789511549657085733661130553690818982600867321937170538178187587972289351224476290563977961092527001501526768062052312440026354273596886761458563154073191032224021469981937912879923823562969402459028679739965586075397138748712535040127069326548553242966099018607246806965208002529262609960047453873739404807272218838564655786815192785821027242824111100154242357854060256940240203499740487195035356522457964120696392297194896632889678842683686260792473250944009196254439876014561325715104615325099535127266506127120154877438438078041120359450576843409034679810731337016900301312769966240251546063118291845622614485965326056232710189210492506122705041687142398480747750574637245553973536475519827354053161620398285997087477123211995936372264888824440551909790923820451512241378155013166816976277405238074541994723431144088165045810262383087199398133210173156501939324171946116764000940412702092980816331294923720135904941491429061592189796347726475703818868171385241178903478620868705438900963415649811758171942851001807483128258417719836245132445186105269089397587167969888357441450894124635507696605600695747157416286535399636388331704298236080957380152841625068005229411877693530964698706184601220188387235897695190964070806197734113141076856347774543185095618979710683411515791528605513503547553872123353356276593726420762781815470771728240290253548338349828942808268930781100348466419719531937412837617621536980093076209786870295530307715531309138585904463378096719784850958748571374710262752058002888135028929642288030503198915790132900710129042555458401154138461196373744109495034812933368615355345397077046892194571713118434575482869028294466178868986083786456649880620928345722658838336349754554379752171995111253817465780187647967156702175977344137761780951354370587943777104114125667388613997464361815153833322108935461003304166711587682511959529854200678921277165280274917413222313812963469604993968919260629501081522502262596920471712230637032815820505821484245392272074429501435394861444569996031006431500255153)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080409585220295445897991634620666426,691534197045701838723091813104171096855105,17038967250566775238913589023623702496122786385,4511918320745597302034030156381046498892784403379141366438,6277850114117916709369285306512331933640334888129493652196,43592706404763721060432917597125055316426021004591097415357175,51428000650053879798107303751987519986234436735791563874390776,85080896363045947382709650666342568700,24795396738501280453373,20284756968898734161355306425996030,35126762262324090000135,170156112542091316681658199807118725902,34014286502970268864455854843751224505534136467567807200908409483800499018,649581946128496600564781625876239627922161780006474651,20771049499076234321001243649430437,162183422479377574523268365508885369779,34536232504480978457525,3289475542161956329125579895937813428771697939497968149956427187377102,3733749273570877078898041574351,5397422868256819770357688302587926526751822800,10571228424747354662625285058721382733783389139,2535567194687464722361937253343,15543159546109778483716524000587737418575952584819834074847660428053621909472534123519]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 959727925727059463895456302571230747343896815581385133359170432256094685908500481247607235429034666090040278306247112241834934830794801690058395127506623750293049033193423154792848477081038961532917356168221514687899046026891275467703093666674802620719514491058892946532167003992990706979714232373572933212977708679959357140978557159299832249455347489052297312150917003607997046822340773606110693812433754518630587876013662892244970039300712284816904394770972357301340676635944772264770857068423730565233785860254248370800406100526903097699692891987632375001935816242578501158637115543219691469985928656669426770347812977972681400982806414467383796634111403623177462742340421957387091161577971663604157912018724939573912208550473506171361671170054657887896191308329530833510940211347244292505483219617661405795141652249316935092199780417036839623921076109735293229024022365607803589699578329563994535405397785144463261430119913386881815888108607637488650713967220771655212101825123333743972330994677708585147638075352433604901819248961519117416947247229743596022237445621006882410852908624441666221826571806107507259212657715158902312900669969037265391565167875816625421703903692810113319898469078723106986321286430027685337681431058134245673532437838847174594325235060766136113422811511282449332339631715942038958986959025774733848401634775544671199211336935112747536186648044558998836910509132922234551849562664469549150036311452695229583986160205391631976179533512257876288946799226455859187478765674805990121505479643705340510072928112039846602745475452115347612313619043022279621068101919540001033076047853847660283495297049979256427214970090901617513626639786614416124933067410458813432929668943446699331895458183141343672014433394008419680969126728824877796506457999807368644248954610725008960874468613821658213336904368514057781665845628214985679414576016012205600627688030094019691773301600034781139482142884782008802934378950373862219292508342519360320887321652366859746382165371782817989833567669612605221139522363424355123540114544866848705020161063977046121102373083509676996723117626705477163465347405837195579921327908708523552326268091419361867140127072691330854282548054664357436911239681453459716466967429465919763101147908255474445187113759997971429767930239229514909664037990317896788262453315850094508062818365086330002056453760444159867735058905019934459598469084377724926670751993911022347167765937371423690130230064905060726592934186794247156527425807032097184867012191690176901860229331573582542406188360981210104571008390604061902083802761502938552482572769835226055857300090918940993972812993153175483388070614428818346599745305340864735027190526453397738707661784567654055105209554362236752216765150230556782393395165863774542237266593033880391468678611475434612973356812168820865607346331372374)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [362043144485952643597600428559840850223356089310478167299993687045,2476107379352389847955176117257,43591161649258528244452800688880807577091932792790671904101469,20771366446794585816978292242797669,5395033863871532897742779779699151304960483414303979656335,730409567712768916040561104438254665990005277121860766,85080409535697858171204295729114797231,390028374149400243427074625913587537397118785465995389066546042049,32468539656637070857459,20771663601974991489778396503758076,28272923414879403580785625787375730762698808050440509800474171653265085700,309520136421534974927131909,691534195747578101651962115841720429696271,43591161613340664005408530571107049128256561301726473727923674,1608230007848153400969281056179696502075131542098503520083720970692522505077675519]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1079058834338494529803527488367281414943104404865227015188510422141780727169053442197099886690639483044695788942133357730647874390673215628601979881100624728230319337542834615546606491994694359798729870079222049061112354769801268932148721309842669225281307648512473865081451786498539730889565124760284316281795969404603510769404810830455165981903399399233291899881203446861320520654975896933362986454167021463374249636523064058791336069350450725265920436161108820507406653947880751002157529152863128775308868418082798421492365304377835926067247570016841057418187427385828274230366747777140408891987489615673675482215567649879427790162610519105086481417367748163771428238565748041459581787641891897915772783970593223114968549708033287980100109624260815062522884889580526690316329532117086654242201440771553080385807051160219854670791688783185975865143320716954465019810531352741865803759737756423324596684544766860522717638529958638720604542590178023394207032548643241136549248333175203166478421445092063021298445641571412071800477750863644046375412675369048391813405035016342133195148285817247073487524370043107209107448646318113205606724306974649540519333464583311200241044416655756640823362869874344504851041055057649577477690000600135903404866095108155325910278446052259265494309141324291172529183280659123232673085690976930102098955989535569511772408773607424158354171423410646535948897146683472862523906284424317378976324254006199793004535125408375981640958093631246203121797872904157128486416427254199605168097572759934275346365200852487016342424358514257986459271709835652121309499964936994608981571792974031919804671482281968562329262648980313098087368486382168712093251595620133841945261833688132128528303253471178055780613352818843872257176017087135581312225397800528601360397968646322350480147218005331858609149465101779847234661815987865323561141704472179123328397223015568215529513716777115848200118223952071369957685670212824061773157201245261369094544658229095475445107653164191571629681300510402774215701773699851578569078756855411415912160836762884642242300095623432705357869462559543724365528789771198771750875951007576038998564303393659438813549673552549553417195836169951635140445663586689296714283684695046966016600843583428234755173389266654545454270819513571068098509488056265712546011546207436578552774277512078591421742395854707212113304208530121864143317327942561967134068864885474747707567498038935403890579574839491269432069310007840692815775466995099240387621788628779653482802149341533348724376896836177981146571618865376616583107706560823042282660587802852531601516934090566190592866677480790408343697506122268950002571465352380980732067445262588868545591773848442146082613125621202503723516604665812228601254706627412914645899672893437539629194300)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [85080409535697858466352200908467623433,9813003087995609515713410331308085792603657805,15254035992299359008612283017778804,390018328530502810590368370405127841441002850410533734489593894525,19481311094466365249154,302266581756288517379806852,649558924935407349334322166642858112415231455791568639,58588696765509108258561,649558924935407349334078748015843685687518128494761730,5149560463522144409714184794888682878980327916462040306819947414574917,649558925336837099784880096252695392290359494494803803,1624356272636175504723382130536,649560754354755302472467672446165241818376768984602557,649558926362671378917288760763338432832184123769903081,6277832144584735618024068270970452405225467412851380869117,345601031574897101760326172689739110563964473757012902464727331212643535575039]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 5605766492308308346152053000779786298753826893431682964432628784476656721967922851962629836542912701478047901774324970083729259073023708606782863837388323603959425896121953736913360496061995939601136945543605796464137210574682935878280321833149808618211832793839577079977950207165096128919659648469732505456984665784293570818655899975487852595016931476662793039700822082191105095913049985512116966579095120918631625222138241644619181506881098576632737515739848398524302040686737816304599838728416369783359990923190496657409398983426478987183173273459834766321612251271977127054385277827075160740559539232962129223985662899139101801208480688278774419036336380772398580424482478254364150008692410944251224804336814221710226512125085307129064518234989604691866530003275895534975438452707794668846170718090557476371701899776558053225803535488993828057259882504987269591647750040204549037304052897677615826324156882722370663837294081370988275128161597657084602717497644391352024656127333964129522634309740731907131465172342804341398142823938551812610258228626729707353680977151900031970489021753196898731488175526822623911437837162487297440297982632178245939811158058930503197307231070510376136854849360344827413018400452458464055516006201856738476139381508478644951027956051122577408892967859332709280501638549491337587823369600547222760567110215125656604614336354772291120184392230445395008194865996626827434442721774538332541709402759794641374150709466626502438902173572262804805791175507604774091164822767660025364754624719411955755439433590403044006153448690518334574068812150524739368535756907824987419705738024574742712561982304616957265491635894120717015530391116326591369120847547451880250586611352819869138534629989047547833363033575205044251611628757354799516941212733374943244523469950773601440821333785320183253275000582287185026242984740558669508473159601708749797479429464423130500999124388782053689773217713643644349372977774168083866868108242304374046022600322303327796077608512411629003403468972381861759164293512808247588113495253212012990227895751135918333770368783547235718898903656330149074841042860048759130114566047964255788724035303431035082590675395395298061607110376962697362607723607946691071818658762154083751743008815058189681061541589831173938649960242237999811727180306498595348902496190087026964590217864710547928189200505066805546725510241799945554350046861708510904973870529985374841250824553547355409894718628813970818182262751590032504072584953410961162282680501886765060116130933755369666757613147090106421074111698408326025750165312851120568372032450441534492063854014864059221927354202811577841395349626202031424330112965405944125956036003820784538652143882891579411115086493838338294243805398463727091653515391639267434894309260487571800740)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [5983572038788865088123161797606243761160524830465726404687,79291860954029217448007659669902793663024430733472,1198462580962195445604309555362,261155132878006552507340970,2416720112407803767952223394080,2535528505666423584736448108975,20771534832029731627527569276623281,355454296696410941600138625004289602361771227727665804768834902469,46042698704751176058873829725607354965851965381072,2030448966096610019133438319058,8430030174734300205006352729520023854903613909,4610033960532895251590035724301035408722701968507784288730,5983509181793019504078139327948987743396383891833031252450,309521021829408666232445411,170158709324407545182366215014141843942,2416697142818636353835506489831,3451072296924228856556154689726086837073593760472913473623486085093887]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 42580867965507701274209539924464186908520242541098322828779119810812489845977457449447609108752079293080147559593801465755329830947362085395725307361728577739847956373843628329940600655777925004151097707433083167315129857622474928129095597039934739701772227422864950635361419985746222075690367666627162790507453958279320115373150617259569616083305076198953318448058086167473549180782087282136363719128869029922570364844014147717561815018992765647453751059879553538950067272121486811750751834468820709386925439320545187177675982292650552159004304615754775733521712150186470447034018815196786512734463394239447138044938522591587992965065789550829447841100619437979715626876514497998338601403633333584250181548883411046130466809324217962851851269578936403517441321865332973642378807024128459933731566137589339250409654653264489308439280992635537207891354109984309562739996598044772001351742131696114824963534342704520584500813454478129222596498038188456723155048131476149915389890284040512306053772269588878710068369794065066137119186367662836893281061126711443969226623090025067001942738032636427730353589156583108548164218399805000550232654229822000712864903188100827102644650325510808306699406724973956753567742606329224840462992626559577408579640559720212351274191232498424408846110551833577996814882495440664498885723863448528575626982076709721776777373957216937080912859018133186087702415970690486376551634879019471068876350798572975243875638813039543776817792590371012737481524703178635888689355014753230508435647240154468396558785456918615184073564998652959577650380061467158851488073847672855312050501738122071458560885752031623451554350578186895786957640773016487638425076735253535296569910224549432651193550967794034746733770918993639866986690495733140590481249306049867141726515651818085073413083830294331763249826204524251185806371107896649810805359299684980900008560421832091623066595444484985258842420825806554594807068623658922991328876370571728319873636778940826579790052371680411841964731097171469129032183951144583474389312868163063837177682471558886630608196841106420658608352914648356362586392500571064980503619804189344454813943360661614990985757589355647331681809879314863265022859997529877622319656185193933759870993609899074411720063180372662056028008773381733413563964125816720502123279595084395773978869631251780392494284746346917616878668844241983887527488023870648009177696007565336369313780120726943268463182297236950397575100301164984923536374286990431372003742637507204313998425252178043086830194079238447360079119648137230171996949871025980592747867164273169352612579066203436363078455857337810765911717554515878273424435211210125851611522509296417010942631117870746343328620538201317488458505941148348376526927704270522802117999554146719518426205203041379961470502699168)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [20771534851374907582130056791612016,11419310148911515955226479741719239709822769786,696978715322243508581787191930305257691968,84415795379343029543531409423194512201,2535528504486444453575875582796,2139382853850480939254598359901,44213279356798037669949399404051224107211475540847,44214706620827620879962146898798368773206750682006,44213279356798037913368026418477951820538772347813,1176098279029995803786753058171191149845414,20284588605422479766244762825153477,24910506788965698637885871942419508493741643314112226996411391]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 45115859201360059678760448736443187343407825148098110658367777568333740188408342446665473516128199430239619853788472396792685428684472897880641266267664953415566110606478176651885787065666654530933461800028324870736523334685324058836987116925174800142469870046582709165896700956120892115882867812570395496311712552423763102295545831570742936621275080374352353942573479128948034273027182510522616250584052918046767493289636774436554164961580929144236926599878398666995798614440233842067474564564019961867254679103383801943786497077662437355083146114125355924821357009311192325067769163429949453011251931661161501540844931885156809552333108675461021496754620229694517071685100516246698311073887622991622378357054671058787004300002245969200055933969288232154478505921100891616180318107008609506632008470459463645604943449931096307074247944346940754497413936861569593774816176982610094005620693583093321249965939491537300537303118337842482407028963229229521659319737198970560715863688133206072741927171313715701730741322286953742490589804902633575284972864852190488587137508356032168695094384068299852960014056771914591955348345361182805314058059332903510023237805433368281103151134964427670519890033342086219960814720234442393658260014608257881368987335818746627271935990579388508850226194058932809592872215575891950353974837126999631067923143358531524962408039847887231826812438964205465652893119606708965970148073724635313066749771531057456702724381584692398244952058384872694771370325938194239794189608253637360287532874331795288635372321567366087588375890396490395893660648245780175284878518940387153388821362194241408962969610112713354901200358210400508387457217517960095020101022404581733822439744086189820944848905167956995963160325269036090095993334945515083962314100302615267286574959844571853134917274279681486225901024269727423389909355173710002489294012780146320469068089452420186387971755914560104577005836263045410664674273021895734499660577307622705933055482128784534445812849781717643026585721687833845549302379128281921556993972371747889117175665735338635479053149750326816251273092669228347531067782777532836845699051256336094461583767866841104919195694033845779889443008954875882029957903058085886225181171961992949725675696869169838818541105665214873899060989512829034299066158953063986317770234402208649498605279021975163651489000709454243260319531852083719091384294384949347068776169227845167071258845845830400680372862158098727081363690133250190636407314402643629777836010000765101083810822593123159393476569309994672808856972235938462639059900441642239431589138809954672041010947328494727185081846413343862729363017216088609010555421605438912605142395610723934512569264345254216867132076810804852179141882802345857846025511526221171960472608112736603284392224843872746009163815743495939718)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [303476393019532904718556185,34536322565478410050646,1339498958115557432478834268451795490364519,170161143213603510025399855116448652426,348489689724657505851222458943205643017423,454574999820965605759802576,233961733647573330970902385238375161049,28041825482103433354460,236630168396481928782963299904695983340,11419342834629717435670828586998769538481216753,332152812474525816642444763772346750622962,332154806884456674689107573979420488522995,680605279839493446191476075796611417398516,332152812799074082071478173181463052573941,332152812474525816642444763750355981196534,615271065390673261206508151169711920798967,7895383966340240137425829928095229956353055992,7895416633447464547518322412057543406101355769,8430030174734300205006351991506136922352671994,2854827538224637706560228072376589014261980411,2854827538224394287927168573901000167077076220,8430030174734300234720540597401946929683127552,7895073628821608241547151330453252183744208129,8430356847800792017128993536921439759384337669,7894812289969565249609494752962556454194535686,8430030174734462533611451067897507304465390855,4305962470803561736,47139003344155459363246741050566728240665610050825,319167042423466284940582154,14168612792238378769678,9813471299916087826998188088407837959034363151,730416140410965635119507273826942515584211272566463760,32469494366986883980561,31879504871771583700242,34241048387993196059923,14759124775379198205207,14758908595999746710813,36012007788691680156958,532837926312330192895598943301734819557522781061405983,37783183533699854130464,37782895303323702418721,3723869933544035845960016649506,295006827147074182463675683,454574852319145377717312804,178940503388830470720085285,4659313298040071379466043802903213864203809682580151098666,411052636774753270959332651,6277760309225424392173375150750659655575307676729509043503,265981981647278481251654965,297431761831604795537120566,411049685295701477432810807,253904972629681872006569272,215211523379097668630273339,4512193713694003551562813489677244907864624069860290616636,6277628576769009816592516422702248734021076542959349292349,6130377283356932124432609909547162955044206500275546381631,268403669200385184256384320,413471373767621662277950785,222465965307826231103479106,3723985993964926137249604328771,2436527156283483226676721900868,2535598628087192530390775520581,3248549315490802066600730975558,3367459261470054914375728946503,3486192700884326153643471723848,3367459261469784698387616652617,2139414281789306021509197716810,25070326067007295435862680506359115,28558890586300848794992708804435276,186104982232517322365671068919325678925,30911660032861337989466492813598030,233957190387813648154716796426132675919,20771386279225018552927245278469458,70709614357926635056086968529649907447464894017325274359029075,35049202246809978369700637818117460,421286129290008223774963299517125951174695584689101793526439894357,17525953113526168670173089349000534,10385792185695836846416494389255511,80427462394501091991190860925938228568,249922448552422044208484159472370605401,696982701302300468184085237422217180798298,166828499292906827820281540474875927899,11419310151569972006240404144317350303599648092,680607938701202536365380305981548555296095,4512145822842619271280087409482855581954811485182530837876,6277580686284785141374669090540742965785806768470149717398,730398602525105802586674361304375924294612375677853088,34536322565486464949666,24307414650733898379427944140479266632933807399457332098653623,59621714433636843150776,60212082380763015044537,4090253029095270880087980498363,4090296552196204942345491930557,4248757717651027156438692486591,105504759232,57998473091917868850626,108725067203,59769360522993985805765,61755045546299103083242798793962002361749342674375,32765308862096431930825,461000002816476914810464391026033010508040317253869003,523862114631083318182308460864607879026459993516170702,37780733498543997509072,193450859274640665521839572,303472260372298475667938774,285339111073832814094212568,6130640681028018449080140250442454414435140971062171688410,297410510623926146120343004,286547592640418585009413598,2535582907033158461037272194528,1267796893830773849479407361506,1198462580962231474401328520676,17606389428134829904078548920491494,9817855000187427831535869195476456,10385792185696870026214208710008298,2535598632218290407786259176939,10304424831359697510227923646307820,295005056259649692946292206,2060145022143088970226807102959,28558900509164714133658722028543472,2416686261895964027211686239730,421292759380872974634031804383183719295700976664777983310485151226,6277814190406778802822110191667994412792387034651648089599]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 503443146218618566205400957746973379585382520545435129485057530544636186780881419443250070773486855506620324586711793723307153677610945932326635207284135558052554730374675242337975635152282809982619607665446952767737364783366173921142121325437700475731666237120823942077509171601121864429038100844001577679779390738638159963077324310794644017749322551887526301245375421854310163940840712606108658851821914940986006976862987822264353140356339749529104225412573016280712860022033801011444512343607856473742848356392118678970454294608915238844270720564694556835745533872214138158600792038156954646756056558122962484238675924766068708757455169653999501339122970317018198034425769605218056258299758102130903551299891097526967009171306909373215655702220893788370967773165707230506633786742714502936582848755674656776747929799504500966295222126227214369708003764396240548724115685790484920033627424838145801309035285500563717298420620844204290213807745724461968978968622709963212139678125994161921304070807430067714583861584650944997510929064612841234137179849369581483069654199825272588155657414530999147470668304289230308986531089948412605842075383355259857183468782744327181466475121661589705643984381182363652274146909971315426415528171367792708707437010903032398182318758392318813179956017527486864122528344130190341240968072245861486212601258844736709478488099655163700096876678761885335005706263365550700498041868219267951966883286107673529696149203264410366377733813645250984760568355502145854338648810964553590124110799084329399855253042053538774631467132352412582967409952821223072156135400474640736098780335386264789600367319444953021370085830761501362624816096556813712632836757916217686155267129611280424193713788811170927277723804208289179339515407455184780725036952010401771028816920428242132397629092871818531883056898061587339632151845764497352418071198910235621948661667791858651213297180666029457175486674398502661598623394183442428028128047488844493967163508164880832473619308539011056831361052863846890089679742427147076687482820388853155130086385730759017265356472072717264301777953477356303157988152632501397745114387724761774420017865756827657583972838203243636337322438851838937982429626125849919470437982871299923711948100931815646921113177072047358493593079912255000761934611704845050172924414558705379044896367342153424401194856317825641726216544131963043852482839139902475837044478589432471050193498893383387946053850982690922029295422396959758412678417631223407964869546872797353826245826822140613099003598324486159636279292804780818423213875460103404180196092470035621392026906275080008247927327227572873966226300225951250392857117480200871784382488843250097924889965496827422353630186750176726092537901123864031714000276120376563142210640948086755267321108943027596250399135675278789959156131495036883590154629715478984884158979232196784952617194809971721248049279594675950827419122574866680686150476255765844544715824536869988875238537068146179259375087577611924324551434832926566275339808260912830576556948141945722764703706618631600411104043025840253946273256755989387105515750335351743463025302445709640322186945430888874433609170808648791824351255960028796343084044934577189249058598793636000404561659753015408698994017156943772606276640715211219453919862999105488148)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [309521317301386068491066888,5983239774426486540539374467013959490420945540012847816201,265991426019929860462763548,295005647204031172940553793,2535528504485291532071268736661,3040806421557274077795439296512122387368977404686596726426,2535528504485832034396907986587,20771604154251276929176833787715295,223678138060719571755392739,1344958095141238919487567035523473047609062,2139407028233919880201621888752,294999743326995349807455986,5983305622380615596494418187499447899247254437817401892623,6277478916811235564013274340351739119445411867855405080353,51428000650052783538063943353707116398553731329349233936850794,33945450215193973841771,40925792702611447328916763913360749501590960234387,401540878659737989962468161833656240027012666414585569488277528479,68696152805163677909191971435925705614868998414256,11419005193429330775487575127365211289272901581,127329562764571012741463122287695076859188465087361099997417599800065973004084282948739068,2446458485434239100368088260607]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1087437835711039878156752661496174936862554289004255270184910798684332054776082340498551405470995405127338989375513879349095641913309688143310400704698555251709240080601034044168355990497657506056082450475379119247182939593833417019389430851120372551926945117056838403008756485956895062639603830110411742339667988989653498648550441113342547123064299173802129930408537841839506378945197488262765320693145117104643034057015431870624729917702661953702101866009561498444684935002703375847807832080705898263166094954002070721431357669304793310510807754611249024667515571232608950255800077844365627110707300662789189587806789593141229939972438814434390873301381958975893123232642500708747056201546637707298481988188103246592621203149593832542465747148872072041115549465581011230251617229659809988826697334553756920609274948659515516868025391442449290860542976767372674935029535113888488362542703643423392286093396121042805169792971524987090661556876947874431015372024594757954259336617998761396625229628467440965196023534905658494607720463782205497632993728021930300298548656144586367593024551054551357906810640312883370215703716516479386806426446148494520021156917923530850132660110567301538817716406421493569212982920506777805771481197116931309064351352051096306568748561168415920016086972625440059359118994886442799505106364004872689171406880063614263210339087175240318102521331881818481301160148907593556373346306323995739091674635648845428406691052862262986349771198283812315997686731739204753040044113049141661374775260527402618098857517099261249026736554780481688107321316381549997319977296868567238694306828672139956600365255057435775150409688906792791211560472202705408277496616797458651038681858735002645798612083153493459584316196349398511187019722867841983410290938934200494167786920062247213405894630951978383657497680091007562401415043621486322552622685378489271034504233518555203135064892724358142711447463781544125608804761555669628266378192755634787307523559658418492632277981180956128217727216621071813188610873803706519824865524936135754455044811908227341054973202966548725454277075297686195791507519091252616437847380627879048691698541053653818242702904881768785452089284038946497857797364724221966768501783696278684921583439792446930622535810426634418824416866870114417359041659367898408858708128693995684848863081214918237258837326008057789790615710156719344597622255230004452061492182779429426420807740734831727408717766105169692690203806746017798262155659573266489572810829732132571777465011388497547847549197197825861872988826207247165974173500498885244738176468800483193821167063448875355291168019269083333444894943270818848250523486382628738485723550601702159974674705258663911964509797029780287887846181256658102770009770697430811646784996129614786988303822016428850003951298398618367436255869651891681852072195690918205)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [90255621222368219773199208894872879467203909804079,38873115950867929359302946821448099187191892588315199938533214515378937925,295009041476857592047624277,30694389211487185676565308655615862429539193217302,3549056431242731799,45675673023936881813078739619688669315472740999448,287373608167733951688873227403215462378844293549154603,362202491999076181100901890838289152985228039749525881,1143473715296168307635613552468566297469312,649545405911430342043091958428972124913741625158951364,8144351051784578873015712782412262185424794945235306446691004348585795401416740375089757420937692,13236032728122549117780043758700994370430438813595394259313534899658914536562654765564,730408836382043736552107773983110187086376994908070399]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1298491551806035555324064495676780674027489100439560797166632616337116423302747502110526437512788287454626496428793232764475958686868573204649619618300652556810116099152166325019496053739017035289659096173169555764555973212434993711510363155622273967163448338742331873925815140854502081472781366433844970128419653373359497835420934493639403862883105307711085624994460025329605698582905691624399970771246219091004925717066922233227831859351847153114100175285461783948755921829623333160332043746130514055438849334432421833109206512712755348898181802488140216199968603204761149059515115525031619704017288144615535311088746679797659105080242139421503547343993226926263252160401882700349084417529198283627777704948105986191463150322821015394207338387601685719946413079807900800244314925220750380995752379290996708661295357817855009444213724398254423793332362799351501895753178957523770776204847294604292032136276305412835338352045293129624539285950463118466100082889978415801828739347206247046354240629161651429427983581939773464997488814901272699727146365292674461546889748546812422725664265032959589761126751623358376840941903746975298417377944349815327233288838519940817288568539598505335289938957017461167326462469139361058197420859146596896416961513087197111353076949897881524634914736587229063899790070726850826492171523402391055200062203793739232134768329182446975310055656249310982988317681126592594798665600257725323819573504968238876307826684543991898123349344964419098821220345757930750402360692409385300572802096353574163963040644483408727411618802292993280215454304764811974563876893582445069811294537065240150715269428481014306763143326242879460048461315348140960114058408708047839010039126517085264361386573399244328887038599077119969300976194019667274283509777265248384783405744543584544372330670016126414868448921939144356941976337705535447101203571272023384170844013895772527760925696461413829535033558697488657447774681076654082033415982415011232320841319878825641316310472808748955923929585320894053820138466293010156827397558637158226263249519836400743811047341016157496103547004987906456374190952351308612725296173204685121989837015580337825105413033795184940649978163176767421655805828960333189761039680864591479065283884678549727483489736444247297399691750268927740884401628701504559849609600872509674293877865828074514919451254050336972910283595781636736305813830054078603809442969768232668682891876496274434549666308688581223226204214474519976858404925239287909082613284142090117880132860502672897974261008248317902882334313324651861250273762674235812398202725371816965700852754893608140731727878459808002759734340171409933422544971257973755765699548904973195414180592924352260004819147454843661299701647345497033443862857004787269387332038003013386045914667491707741)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [525619979149856,20771663611648759716404789316117025,3746857346165619213588597304824951224849031715,4315986391784194826900237362342195011177430165412253164070,100367099473929917360499226163857220145,288967807390610255246844466,261155132878085723250516593,10571250204810975675878742802990241647868666503,6277850093652031636208301582387114881649997761065719063216,3089870212414769585179531877341133759462016503262050935481,28640030157249989430477396732699325,4129916686052077215054167696064,47007940237203737163649734880368733070432373251776602039542471,1712160680035598296967264646138037227822755122646048176189916123128713,383147271963665350821678898175946204939917209022915501,383169559863634647091181504369645128255966961994195886,295010369642523277441131440,25713362899690218023568046960840295991100622072914259315418071,25714098506529299709981126496856767751717601940458956988507135]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1788243123089265476866344488071483082791101871317038094814713870980752468990196391589650228675776715322778169034177603829231830177723289238141360920569388438637015512781271165421800160219988162742814329690959724280126415644272339469973900448929623618719529123912690431016469681148879697822995808817157613797375532174709037014707056610351774725720650770827429495841973344471356209217108981017364752681129271208150463394530013083409199403057174005923536280024680817130363147044867633208557707973790350658612069364503409835240461922021864284541447002279575459023687450464373606947204676494470948800577076677839736236898313717181446928515223812504903131950356254364678632356486763700553268001312588825960339622387239772017587246549894621048016239445669399809905415833008237132885631320653264775746793491386872504818711223780050051896064164958316425977497174824500823225480041827665127350992798776174894472714003735572486345448039720190286659361233247009557553885138739278796318797928858283683773641861289508877733689339051479548258337750410617473017480999868957433466617232456277940650301476750027704401626991998927188843084050659630775219431672371776495131909342628707631991223051067204820755767495913608585732997526215797718103589130787043383845552467026719413045753986475529559156506104444461007391483017795168242249678498406594379767919085239220781651096596453883090082955124882456576349795275452625193412534360019825194056713555461491517588106124114101998455451277711420965177227151234307852627104167199152130641623370861257075118315200803639214191584666395178649430381751880651707088708051107000169606552701491089262613773283278093179959845850718421863411614138691656112505853027949933474916109674662798250070916631627626761119001033088151391329890066702468441814569545834169130007057477191996770588231028167994213811715261538673978998446817712990176129365717299504562349388292393089116720257738840908517630235026278209384769408417161019387658506550924880792709253991874930291147840893881279256844823299957068153416025668930147021523422476333777382970632667351929150581093009307756015063705503338272465371310151305200060795672912305348565848803418623865655651344167795253010563577413007104064169707271444675597293881836235687391474598492494318300048673232514606674288889045051449708987075765795028485172296195426994520281409106364995673781252316951452921445807711564819963622113334730653503529218378100072320385095888317467069740350514505178667402779751808567263256013130373346447329899596618437471444005117019654035279485248099908913016701445151058954249120133061649909536473609325832489943446990408087830245047684915968123673323022631555078079258601016087245805877874056668521039311644513993017773670494294495233603343673670492103164783261670349857778469246829975852120924691021523717687385105725728165925579201985564920)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [22717170371062338806867943756522506,309521022099574049157309452,3367343200458796810097167819881,143572526677257799496838896751829083423,20771623995146403237001118296859937,268400128506448524370339175,5709322923636314050043740512818007037375309190,412262447948007033103246729,287366300659547297174282208979051880963746013886440924,49014773791891029153313271346272876683017773135704089671656926,3451080531879986733490957247564961760732686759985786079393289234441712,127329988153280181983998885781767926346981480876052541006571261802524522010884714758202879]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 24194166991389789316731915677931500966757229455591074287105575125984407834462819759403595257305437179787172380246408784404264313757686344007366042900894299927774033726540303894009490331053808188366030417827487239764858177439762633442544664037157276218497925611039221059866125723622574600807155973966080192129605677989678590712638966390553410957347667042698578018267177876180992369754527478547413713217817057945103794124318736758669666157546242383137396219749134000318745004161334936086283373223363945665369313657042335252961521547119029575995226066348614662894131816404552585299854686359730292425024049088636232112050840811920391848234701277709015799428040919633119093692804091676624675204438003791675359277407680308434779849970504139716600398281839932007593295373859534190526853648655999969522718850176961043773757214645423995810727906816276780235523228017606051548691695635008081922657246818247721847990630317059437279672259049415287693415889530261046408186581233323613248565529818949928635408610396290229925232380242982555604116612422229130147326025628255820042724655511949247774210428916677341746183510478944393958185891974282495225734075928714027329659165451101224493885203592859876105613329913942604614373711857869427523869775132610004443517473228074658542545373434792082144955777653024488721876890696743824248173169696209792809633869486061568572712150415770467598767136362725807377684453342237735533064737049880050946534716704172082456790479874001099414078331095312699472409299173244880190616468712682487779462787087186771246569462168402806477391693271474327317197759967564864620592268411639685825782281837111382553446670647093149835546040356986907736872948757751447316520271189063639886627399159749130172543605491950046594184077728478737512635782624235775410658709287490281713341387361006593749825378887412651377356003430326594980482407979008028803516972073196658748719131669875807063106192894926764027842007805714521201538665450538419953759092820776282033387082140102884749741195363742242812070387945342956946669345999339775118576732929626741018230282825155875037985261810322277418253999106924010642023423505839410169411479986832557709770704681056186698700073405166880858899951674433172709403771432398166378957526837847858340827850842711271574555746140642711021700635763282056957671250523429546940948631441613250098839817290291967121714180234619009862965397044473668102354750294404739801448116434212589066511550511494356740565118654404746733548991083298370201694029656553117970548136618116109603045960657460870662863699938006849032900785813042685212860575650887443897790563699278749136019719345640332456489606845888149918292766228450711410716333981110980577456881930473401919839464591825789863596042922324991788630603341530305348026744481818518958243267340356115316421519641141390189400819334)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [124239058352607228393562359410718467345039623874160,332152812474525810596635020026491844323034,51428000841638478491632268610483776374676931409788895729444571,227305209928726561501767446,4282091567807604300680708392793543881263572949,696982703330798934589404045295049543509974,1043086765628442218244198556729213028490248468132308377874919923342849422639869445802218121215]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 23045034768068448532903293733397585246587177986292782895732064005954194528858297286011721513424119791898165953340017314769512579214953989304164034200831003335521776745860138848569684029991169571205021633365464386258714555005294717321144034933765645068299206878091717173863491127328332170651470520940400386107779953934111976475306298681800834274172440166622015235889295450350455594962019442710814251371564375977609829254589835746262950944645844893756833951002214838018233646274767480220007658169045558899551019846418462454191016007922521687087979823574676407608269334055538837949617410782255971283977285546427614324318552360523437860668341769336820602356524388304884565297445765093679126309423914577017448903290907211313542544519754823429623736874415533682875911915561648445654827186523829636734786740699563313424438601909254802549620936852053003915910046633998677117973724850698606260425763371576811833442572261780474108641315821383719695840505921575970041484920430500526219629373707125824864338120460127764564152773253989275075949066943761306452269829313069429405734906916087481266928865080006258299023774078995498389056367127717830224186391563263553269722516231364721293604461219869400324907150025058910294057963537664439641676376708240937500267873368271097026921044267222611171143091005959042050501055129343386721517252544132682453262376039061619728372286866431057150306733888182031254679403826415148206413183674341763428924948592623326143840025718169887528121678352452124307384274377265439086074657031259294671539562538346699151260355772752427726184126317402557074175492683541482423038467083662077229255548791681770378454558742589449281514981387498974697717165127971104374928373992611659543369504450727745674787923965051867436907170833576306290555129535524786602011053659865693564128016884486259760527107006932872245646919715444134855743697534988372514808883449160149688841035687650772223535495133901520357435691701164677590471771043178918999019430273826128090830585059518132067390433591426895771505326282439678505506373937235619302145465177145047365885701049310466642301836582893631086637107837694275818159784009433273431597206159947741182603955605772272056515665859524771509032858989563029482453008820751525497092976137822409076662425908839393579517026561383879725045478893478578958659316213261587982082624448895796058544189865355919950081626877235633511573130551616983798149948183964769383125587614162195126336129946008468900545130364393837556342070712390922699995452072663050863222353129646602801023379376893143079604031214603229922613567872139809599962326764666106618672747426495988792008611930761703066057479575355356659741787165850276591955402963441342923598566252149649573694479875415451440052866207872216261774728911750917885157898206125404466637149641163280571130813944910332432)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [43847903947465312183817105209560867169896145250411,5575534789322380442889780052607148848610437230,571759907166908133961578047319119434404121565490210986,46042698704751176058873829724869341081118437697752,44214171402942856145006750040821811327797079468478,44215420244673973859902676041045079636041414371825,3451182565215949189023450902900075529919981344963843418455544259308023,15542714821254806420033551667336217112897407152854461787606991912100339598831470930431]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 277137782544646647115698028325656799363797348693417973112277496004624185834414666436448873327514210505973475711421387774414806552399295148780939388360743940617192633574013010985952044440603420753613107051664141648534867216420517416410371818643639872337808725778027815322409382026472108928411535397246752698442648254012588103798187470961353309559819955052878756011664331467159648348055833281419628859256650597591183609411290046507053451742052256275789381373129929127466405288369715816267163821056043324267601145023180535580566087681582579541764892814439622050985432512435887425084187725560797024413344531422010034515412394489167128571409181352455280569925321870943784892680402682647251002313194648082642287828597582749007689585186554728466623253119385802092417963891958638944518569142713378540780183153638426919805490669617075662467797801854925917354458272433107896308200606126592846883813535505647284889232909943796465393633282596416360534556868026723069672067674800163411954941167192366776774914828639330356407185527949017768826748040790678380675104129630766639452940539194851573035973053052499915420778200013499204709867999899289094431640844197813215877971096228720227371575469778320943963789681231144547082269276823900022561662666144706366303398799192613978719947445306751335747401811278747323822579937875506252835703632146022902992526310314714241257139202617796280789238213407031327207558687331172372644899501240927917868755372564430726640470211545259202112083907389657517750490808528045264800525751465511626893069906050492315418284336749222632131230037286818581306831961682028705993305886405763277978810253222858395058061310920063723127718534955543759435255052167492962571031274418762160235796433413906185064172317059508627307009406887343919470801235072126656067303446902164349298253038207478191138764871662819155420708060230067184947990539860940853304779733934726315113934596730088562928907501727885876155354910070570462057998764844848762810724787840338043391290048594692328720895580920837541960173197620900735056650207121827527318947366633943668775230822453812292616122558328431919577590633506583777113301578546295123882235628219923597923854033874482739287878723600699549292326820286707288815585277934721035670143264066907227687512982862608621504519857282214260277928609129888191267340367125842266188362668881889441190941593396183159547151823383435523031182893227057124939358927059706291030277740295352397390108597603107257675596238061712318382512171222806945569917400152613159892836877722821132002991289363023828201165835325193194080488268287963877944850940181701150700211797786414602851179247613220668732038636210946537857869410408234220127014171755588505249716996489340131754156220836304380193075930755894703998626315947879752335574524362482321396045294332415638839667501289033324275282580103838283911361)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [295012731402225464567687894,2198845085706867772596064840410,93907011306034009677303850504623058754818116315868,2416686261009979848927722760925,230931693194456982004689630,40545997616519263988847048341466802922,4248764971648702724182182488811,6815493809273210378849262829693676,6815493809273210378849262829693677,3367308141019678125708656044815,2416724943979443842336330509129,5983152951361818313348069201459221304638394401518646619075,2179001769923538232430102604741,411411896080413929884592043615039977385940859727159787929549040639]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 67928352847002899634886567771829520314285524444479101528484406304296664601210058658519826904445265108872345218596093903067697727280258052030520709974332539897339000775290622946749762765247658748925480896395254123914314202451948894841274843685040414931766513398466630625306429800139936009270484355603646902769578424949202125931430908528432125373071917015885570065126163893227405300385247572116565220179138981164378619212605420711070974144331184101001349867050133790381097282690156860249829879253244251230910887333719093213083845458792391992057672899018669976841102288670186031201479083144441498548931208447252148780845644403179424722529745465258749379007841919605478709854552111591064901536658329950720443002079025705615866561701662570668693139692757848003319927284839056801594018755288998672164995909598626712789398127951445947340291447801500332312719550601716546116528933959462926547719693376439575569797026269539981898678495197160327654477788649813380060674427491251749451060191988494647857007265747420695015399987949642518652767918358186694483827836305618165237079405406713360337891332052388178552014808249524804023285959787496198317025262511070603694640400711333451078963507664276616713095717462829041749131178219698281432504319463702637194730767164827956226880317073442927013918763542447015216283397865233412044602845668895563151777228737218924854097391494373019754254887692633578578131757546426185763648378886728284359410167980174313935405405849260333246592414091839697549828398467696132570827458180057910380351762888162333463896107863625730145494185881385131204375912996761821320253368220061856290691981918238251974863538597654881620295750395301223976556685217855741726074770667581021836696894537952683773210847583453694438452827640648108433863553501588997782392803475287210485184989445808041978134864842590346013484612341633271755676911366444518960467229332567430220295815324057525605275263165623329001355449830770773291849458393707306985163502045061964611472363710553483628215637858944923981828324025479612750617380976635866444694104759757500929394814931580529167484619865052829765444516158133906537289529924472791271371696255097141642237795153564971708517841907693731748302057199297917819101586766937470510238617797560861558525579715691035094522327606627085690391452569818041994355824224285217088296985322393081340943678698177094790206482883901217381582630618545607656934201349473153822295452580944674662219137568626252790225223861585852084323315144144124301338839050451745493036791055417944873148305010133013595567561483627602849901622548461828770575144331355451832314087853638876452740243446720790835495332176299196080821407145836131874858081459870561324889896641142354361400526776986860922685554979179485769154433200087762991693365349017820751818252205451437095548001505192042741909724206236182248130565997447904779128936364)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [249912469606897050685832703600873991177,23752122602466963736250286165871284099578606283820,3138925047557703257175913301820242275499367244593952615521,45674647162430507509305558656615529394417594428610,6277664512540925677581190074230706881924790096535562382551,5040518369665793692715454110888896775879978205,25714123098296970420975393003437235321797677637319770272853361,25714123029452570419093878315723110355488986925672153852833145,42187248274767423428723995472456738730732019034128334707435264971377339779,51626023602853929941087089711358942454235772181680708615826907,15543085436461108874058692237097197123828742360527965154706349319400051631152320376297,1043071842409632597856450382338718658246342036403430956314487806715110394617131711698196393471]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 714542456118972536089678614901776402026081822764877354234891673772384702377314350557905518348384957196089065943336317430649985026771326836580823352275795092198525660307805761771800641033313261751635861085121421132954515348578093556868031206522852534389797737084440495104406288163742564206520288354320383495683932083076331260961323465782863410250026417765927224565029837326560264442487209438803314600494585158829789383371726673397189782068958532484134401237815292374245446601368602893185991092579728526518314729373600568956532090287383061294445575726362550022646016914845721509204065274250802272109687548750777093049719239148942854576861916732156116071829735609090258787264195733555494460244793219216375507406504673764985760879737910118431347844443441869392264406338434440033447824017678958181177032425670665256123550496404587897725695746871799327743696519308396767105868594170516140159184466171278366957300738333911783564658980120671614715568843336243837458230150250155777923064824238744258811442980963047520477826308408392150970610624561913189820392492671267927289961737612101463920964921815084022059461058647926265451739406557387108929395433777106766034430598595466344574231183807730759513293041600752630477147612139889226209726842153147587102259098546462058706702034216331824038666442970341436956878467034215826800841386438803544318406139103260917675553189199133971006377941297184539730635236011724029572108629935113957113889239025986858539763280266196124825953118122192265119836936267611681590918709539532219416853786472933439877325260777030136382287896012022080845961476527909389968085304138468917963142466515097909295849489286606866211946377151447294584953602619223005947534350001156314087721520667816664990886774570601134332365550165180541389310244967683002003576586604023700350667409394375068540785986357105473196301270575157325087980280770369467948175979574863736228868147975555927964166030844199037872415320769300053633218481147119336532336307278042753384909125471532270105076838546753545656057091272190119472143255527438936260465531264020322636754825005853595078148178887847068666367390011566170122219651557725346572129926823720197640735679005781916263342899032790657721801201500358253116743599944456085668763293799883314528150957622561783495527180246833833028266744033452116005540857318782922096158957449506358607304069026562547243276409527158751909654679167364595204841678148857765412856581355411224325075317101036774935111190906276408800685710109513920737242849517939468900812673998616224455115553983953544773744178566802192773073024403162938861006867793310825370618826677572436430805024358821844876160288588698669384044620315209664385725557476176452261175553338012731104651660531895944842148030337301946056976950490271359120363965527217495603009289278670538924520571981949)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [309517479982376745077567110,332152812474525810596635038047487423573663,2159119771468162565584593776369,332152812474525810596635002009894311587615,380162521315289309114581548538428773945622933749002026,383167734057072759634934193914896789184271095922323359,362049372572458411757197534034070295604460188168027225348544819110,25111349620351486221509394587602464837756424497741088143339466,6277664512540925677581190236559311981001181462519628591051,2911986910024584961445341476075440799596389672632696285659916963049436,147561833257429197462560439597172551653,25714123113268594978059698640619747833484120320113152281407483,2979429577891187471233123370640372387487353985257601396466640741003263]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2242160115328243304493288583745777251420217460383680598932907472542041673044261972976593528700699989129099529022557264354222635351032105217387010688424538515758353847196330857131908084213291512206390918864308725656856668674966219546936526964700183693662198680154984932698335655650483753252133468487156099558870218821947495426112688729749789653451590185472625030869683076783503586381755865920654104795177790775304518728532975637928371477631643914357166761425089086870371344533586935981711535509971097449081221206315379798893732495902605323545892993801182460090658261797900065495397087272300032883680119661049970718493590796231461528072313043666261715173158370732267004295226214493071607782475465667022111107143410905767329534119529284350648661256627928463204429632100546535254776815782625343171244491316400992677227817870106698894947618247990899061390440953837912499024654597248677983707419500495769878953525590756161402117113823796934624444109862400106240098971169774004146424210361418434542955584428294747751539407685270394962174961199403105650471676223122321627618875415967950432530889881363960667206396593493025343865022569698856757575222866290066896409280199587722345835301168075599297146623235052725869867694440936145805329371446137787374676973978049275113965493139664327764911833295994721151463862611638569737210710971880642407897094070386096728504982387302078821812628981860605288050796006198004793571835169762033798503338717794232941758804943268196425929751037920633060934087791080381972399745676864959269132767440357237712023845717084471449525708495897015970163113139840998676102595756474651607352960498420937111764734561761747818651200728867556378391484567132232632793798828238154560206882065489159230665311317448624652066721475889371311359335726907438857480037530745637650209819141664321583759077544202249019248868255697059089311348903396374684070791013400437215141467463755259844655807909750802564082340324493009370634735233108043026217782934690844758956724667388789773740224877387366884993015203155919351167068843239888849597596184443092876062508180691135368284094829008190842415902609432572891850370623504490162903777623835214948278495023641948311165982045257876627868566519253272581742376983878935710182883975871648129407420225595717578030438791436294995589665446204502354724023843890254179667255413783085946517738703389666910023876899321098498363202462432885130075930654132068707860696443635053494625498226796680869309137945275382455740283037794276679636516986553990448760749376497250565994645777569707648765330194715699621993609075764489098670998079703050206818544112228955297303947125385298074863924711189480205701211214050916323290719151777879138637966025410057901549565012535506575302733067752797730133405766917221421952851243734828417468965870965326534171392185768832379115170633340052924003331556088236449957841182278258473881708)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [13114363926197783905202062736789153194181596881010357813027017742793002564924379394056,3451286242650447399474423058915826242341707790318376535109470152978498,25312216875891533023368933164057556375537810081054084211044604,51426627540057499824261823550012277403963551993007008630862077,46773405036261105742164712793484805389098487804170,5419287402429832294963489189862814477912465226902872420680,46771843875206851183844496984925845625627241509292,46773628043713091048396128150667531872713547608542,46772334600491576272253919079007718267746200744442,5709682305021128525811898366488437537251127807]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 180832299523628190024126358971366356026760724367250721997619608722746078575229817920635427821907054749463966159876969505179485217336143170803430424114597992348272722031390630498680564517005880869408708205083140262617805905968641103869199687064131137866034409861676191747860693353348853947206086640647267052531290713400784600476250707587264904587491991764745867619365273343517671972786005787741434368810581111161653202335333285466096736551833254681862929873468134273966072962857818729704102756746736105446871762719791146262330304990132764832659529772678858425292677361177504687985514372002164394300159732325519738514563938899165265456231808483613991333655748337796103029176592550806248424507333312805282867173771050311939293088301806407126293464397539917580306396998166653701653282064054768229259145151897616137630147043585960429161556566416611177455649095403643382286653408123169522116604749329508037150944643224629395724718647338529287859148670032418324115832324405210925000546481070444728766321783452400858311523248975631266128279759635357783316235046597013308448182036768528854957965813586406643070856284202104990114471511593549390484476912842820354262880503313593805585608071155210903770668452697460580366523724326675785392095257839695202152729306661312546824921529555060617906406194005349807160022776219112996957422153060817591000949525488911209517706282495290656341046078160146222630003528539426568817764433106299871957827144321466928896297340264538696610347732661580994376114323625796892797356137439362186213891812237047332560366500389642438878036071019548011689478170417677811422182587830803521493547795236906379873018519098477154331468109105150787646237669275929304211190413854178706601799175379226744493853780181312397880301654355453019415455845423144148898156977551683089626685548738294678985207815204398267851154490685185493454987930192946104314177510953731975501012222841634696661074658756960568510965035965796545004747403540129702780954184190454508186898834327699749036494844561751364116821129413462719857742174298902065019465300178229105529047759755485146757355069865403789218255944168476139605729730830550961841326835733460537178700122491481232573515926251766935140424690834699928630168843408383958701248935134655932253964610809505158819495595419791995379379716798112410211826887337583049968267861772015233384949525940322163123749067621309749870431319965930983877338103546283630032099660875986217019442053839555862172594993596774314695744441098282142770422452296932288473047655838896279697270670395707009019541985704192268105183835925813085715540391635686815852971738564246443673775607367818311048148269975139630312319879558907532908485122861681832719333521402464945781303570172783815155721045926390962970507695925495824973696201827001284377145)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [696938833451698492436980043066403740611150,680605279839493446190738061909678866461447,653382690485818369113668093315137409545180,353934207595392521265898438775181383463917,25914916797031788249516999239398409518339985174621844247311345,28272923432983971841049282371905363162055004339632274716891774324054848511]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 6308759101368188007743823595924373938236862113493703680771160287367123852312385128788122949996408185080264563545159374470041886729161762587246287407749244378995708843983921728326251881022425670218450858772162325724067186592034016362981178648741994236777969704319156870242963641096214625783259240552613008115489441069662789379438929876859962098074212048180486312302763577563787556703374885654261616959834345270790720216074245793256189903058273471074936929604082319137809463748062994826032914238673184816997601129327103861896835866190096201210559736415328102256676387978783615808152104406644535040626522543519888182357581513746772004683098581107789801566737732909305240733523356212150379730228197892929589137392985308161582133498588938157087548201039310910531455528856225444300136167709090270084219768889977819256803342873650879250246059696939191464784455929876381599604805076164172719373906752378374706843800873284355455757722483763059647102520744293435536933864175755405002723637067411476040811857061601945318346603663487407232844477371320978967195084730450562906546464823067802051020693269993974035008874417482987099969841726268940730309708767447265721958705638498284461212785659262222788357813888607904469202172788654596538418707321650507653552766354377776412933552403683100519850292799303137567259490326282300462512621058872953260525573808099308172437069255208576293112553703153518394291296209627171841947377654738546354050306484443769419964941665164265850489443926363755203621736781938069030692815456744458143446444974351460722691503186242302363904191844173416133623141912360842628028686325282357445954911198136498915315216000351603761978736476106826232319483467108648887038222366496978307226454780717407500363824527738678341301652306698309723090133309449784592013879200396521347960228948457253310876023622960725733682976526622337139092839184330639148231365865789485324870396983906943595465123683528296789914072889224726079026542415183981080192705352577705092696800357648449676013532216915335002844274629228528861120373020847750263609762142130277728866477987026299501221833642895666378517944061881231551926327230982821181004361887565401496129139778008856100647176182431325608678635845057767376493657369032904609590903475559241708721392756047074069789202108055996193230042962795596502739468873831657593727647826880089970928354806458613726527301601991479628941201262604899257706597212483429925320313662140412348312032671018283567912160863920123430278394007083816446852243056263786331671264616826862895119155251842888159381585431658476290728001978629427525723884578226064423160162281658938212689065816612462805292257686039351375129631916463609212252065559313002865355472495642090999689782230946544090478953592307722750537830985549386134344275355444457018401383503894282400)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [4949462599672761717388553021191228]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 61 s50 29696 (Replay.Compact.unpack 61 29696 40307312595024289743765503286879271905960331101088770149453328433338228916433772374757980550130691599300170100396415906796671694077450519989861558591261331471579188648105354403733974276754864143441424135834552694408401572605252590117211570055139912321573119842555640857042054482249349104504669177215711593972655753084)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2378535025756344320 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29756
  rw [show get s51 29756 = 2378535025756344320 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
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
  have bit7 : assign z 30 = true := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (2378535025756344320 : Nat).testBit i → i=12 ∨ i=19 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=61 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2378535025756344320 : Nat) < 2^k := lt_of_lt_of_le (show (2378535025756344320 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2378535025756344320 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=61 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
