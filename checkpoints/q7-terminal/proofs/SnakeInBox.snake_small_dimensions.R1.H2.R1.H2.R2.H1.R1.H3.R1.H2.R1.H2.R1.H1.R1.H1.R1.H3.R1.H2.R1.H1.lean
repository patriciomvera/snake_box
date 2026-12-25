import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,393666775060499,464035519238164,27650658325,46981746710,62014132247,62014328856,62014591001,278079800105610851337310234,389272487235611,406864673280028,371679226531869,512417789546526,406866820894751,389272486318112,512419937161249,406864672362530,512422084644899,512417788629028,389274098044965,420060960624678,389274097127463,525614076891176,420060423622697,384874976874538,525613539889195,420060422705196,525617834987565,125359091191854,138553767727151,261699070038064,420063108370481,406868430917682,420062571368499,402469310664756,420062570450997,543207872761910,3268289863133344099724308058167,55572860984,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,178141555494975,239714206650432,169343313154113,459650896138306,486040249208899,521224621297732,486039175204933,450852653797446,521227842523207,486039173369928,521223545458761,208928955142218,208928418009163,208928416174156,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,490441517404247,552014168559704,486042931925081,490440978436186,226525972762715,525629111111772,512434433658973,525628573192286,235322064867423,525630184984672,521231599505505,31947657314,33021399139,31409672292,33021464677,31947067494,31946543207,31945494632,33020809321,33020285034,33019236459,26577834092,26576785517,22281818222,3664450022650534889795930886255,66311590000,67385331825,65774129266,65773604979,65772556404,67385397365,66311000182,66310475895,66309427320,67384742009,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,274910391472256,266113224183937,266113223659650,266113222611075,274909317206148,274909316681861,274909315633286,257312835670151,257312834621576,257308539654281,556419732115594,547622564827275,547622564302988,547622563254413,556418657849486,556418657325199,556418656276624,538822176313489,538822175264914,538817880297619,279308438048916,266113760596117,266113759547542,279307900129431,560817778692248,547623101763737,547623101239450,547623100190875,560817241297052,560817240772765,560817239724190,543220759761055,543216463745184,279309511921825,274910928015522,274910927491235,274910926442660,279308974002341,279308972953766,560818852565159,556420268658856,556420268134569,556420267085994,560818315169963,560818314645676,560818313597101,3723878398533908750322635641007,295011697808224143180173496,398064284766398,398065358508228,19797929666750622442888318721102024,468440545136846,468433028944084,130083280804198016664320581103066182614669075943652,3763492480381300689685440237797,16950504684325989337030410764894259761806741736,27585315141255268490995351576252649,36011917996005155180781,28883389355891336869634975299932398,345287726633204,111413072117,102286266614,3773396000105323967916475683063,36750057930947762262267,113023029500,102285611261,112484978942,99063206144,468434102685958,111950074119,102285480200,3496097431895766654288593293577,295011403236843491831714058,111412810007,3773395998924552176819246731544,696981374102783361978077160749058582122777,101212262704,3733781917667420008022474756401,696978715322273238487904338121409338806579,236619865813851644096680911161841193271,32470161148251430588729,637597999282408484354896165752065044320770039655960929,1159807931250959254224709478323100382433694,17282603826867026243898903331508652,295005647095979992025797037,696981373615926283982748220930853237166511,77833928154664266356678002031945617241718044529119,368635810494470932707312612954602133766859481705787506563774976511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1613556697649584418184778877589884461817201559497733336582650939566976145562032335032838524654163820646303536942474132141753725291185953858525944876646939656389781199795226333488142705722293174357670555004180871894845958871794744367764166602984151019468593784214910877990335850189781581604130682216424688200864717480992491171591825801181098480687658804250349310989447088482727144079823359685343862801262184968293242661383510543010927379075033706087816778703253878574317567601940451334741214349515037336679865848049468570825964363527379724710803937567000032258958617945541603829117662630218901590654768820112732491663454234159766354360970360365966598246298366656274397577085842711121240093977798567607467043705879951493352348294670269500246043379239769921899340191991218522247680025744533909569198424019125465578827885545356708846393419276848663424868148910981286538003387543723045002398297023655600223810737706168171161436406091533313302018732444602679820664777444156164935638282523800012677565352230236482969691186620675919886094219641557335056805518268924610171742165720012809419784705919366157054798386163444061300505528369014172435160636328996088344238785172552502117367476010191634521955958232729101033589684753251644333337553319146758601083668791613661880242560045664967050267255994659126425989017179219419924715887584219665105164806350871007355858903183726286958087116564248310883146736535531145921815915379628319165556282110686280728069489238030895495237872456328219271908398644635511836271075907589627725114265768784396994439116362905758310048461198696601891469242128590294118751713809335495043682072944469953050779838031555271853288448794041989680657113280102355703657522447256339175130487406975775348220328381439548881561520404811499318413578045844360023837536879608691413753139247364228270012164859987665263290790143109836549171025106752022953266465756520432762592852707691629440624192222555734130183509869464695278869215414750625753485978507277825919727005040176966875901247592653463720773467611853693020693271909443838938997572537229214001951816809315834488979161369955374615692603087051597504241866085724342766052109303580751745060950840515610869231702631721579305975447792442161980392748796641515022951635217145464568151895779072513987591022342631038792394729542024492205482861628497067702206829044136023021410870938728547271947928085104880631579772035914767497035326137998181489825325860225240994932334571253126068283346528280072188794210321954069384354814651963561375479188185106974315660399951895761511570541341787305481065244329322698022116524291158766680345614434944324910316557157427645726165385314776782568776142368799328704622149675984357950962932158599026233647892111073394032737697655781531786591130735769354260071909196940432116982714813436328053780808815568593297485352782482967189349707879137072328683985798771721820286398654226054427155032499234587293590927060774763116463446395928014235827452425789679666068390929623567688906339996722976953767334355845347457868176573293926972055858976268089026848073588245984666444556803292869860592996635918121551321378071985390304627707813721679927922017243789081527037002810000062122497856681502211665825638015492135968969731536780704884521446904297719811403052875894859682466618349828777866773665233266740462950385881618581889707683099628610604959608199383980303265460681322353079065751962293218614587784463436456618804161656564512296954475555537614537392084602492709517543902061046868285598510876728883860230937501389349321820889876203386180824175970684748519275242211801177903054217973049333155544632518794321911660817678338)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641553935,2416739461273719718727813075473,101210690078,1239237936830496404687966318850476083281439999691231836,1125505342520745533426926613802541008070635031929590369,2828570663971066466,101211738727,3733781915305948501027127825000,3477198968457204342,20284875877634163164006128634532476,3763492480381300689685441286781,2069153403848387370242970064074012760347262,110875087487,94768960128,3496085338062165424393195033217,16771341991252068620764123024893310239504110226,3763492480381300689674971222675,3763562598521722343127789736597,30831174205481346995383677681537687,141579090549694680908481199743517528985,32470107067667943396251,3723878398533872701730917684124,30506011840789485334709264214954909,30506972598331164416485742591906722,3909597323735077795,2047282957915789238776467919638220951425961,22068816671940529796077379719566258,17850630138011716246702509595726778,3909592900726428604,111412286397,3773395996563080669823899800510,696981372966780231897218115868670189933505,696982703574168056091517481936670884893637,159525534553754731898718516881628861384,11151728447728343269381986394721140575955850185,1911606726309908463647973577675,3458977827935523788,128623295813567179870875692030694344934688121721807,9318231460475222189381530764228289754783364987422489875438,814218647061002633008740402413964589970100822064534514,1499428578307980112337656197097020508859208670389895713425013437497899422886422554298110645247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 483566484606187696780816331315228332993354575099271821753058920632152383145729360680916949496461720188872012092183245722205659973426709472286279859855384894331085155075123890255479868745836781785866640498152600469087013684500468081419566091779617442542817243210866616685740464789371441948239177991779769390386321397521389952101000332561731365043356577013773418003624706575535676384071761059394841062026454238738462840061987155466645790804578967664023586944796448672841678427537196004037711927859172207737781112993493913627905421170832894257972616402793025990788104271640974094141733970732875598619725962734088869753700978781052474843187686732656046999013770002330654057693007843026541124948675269419995396316526793278284863480811819952325895440532006884656133769666364379116164830308330227701267581056255508998948641893555880346340586362105405074261233836428837497463399306006018098039293305329363038972424421002133111395706705442765293622845993963041186303069319637246506205715624840482746049546789754460854136933035296450269831148165475216022126078829395304525820325317946739757588735600634693291544492810702756172784712828606828742583920575022327961145551019763416652385186729927518450856288620556313573426149052922857540264252370393312063645304411268999398889712682247740237069233113587232100380797502424802664593055434041146698205988887720859191282907663214148271447361482020710223448546024650700994795681984431254696210273437671262069805535505241338791696159617346505957884312155010414821066353610377181230589970077382088320982460265129794044882436417520739505782907700263916593687474381584393099418418626551846123327081230443618702985609598075306040672010652636875927054155790807636492515863242701427553308373094232024713798376465932300802154361176574356489551470823088629926303328364946952276115819781315121814828355473002423002874384178821159684785981549762137377799608158934193551989901455568054009636390370585531039406896422063996529068283729112608459170748403737618413720695723362860600435492249818169439234910621506344730027970359960827979271687973187283502307053501563343534994765041729216682215456943952950803554954672288233506042282852296336404369641076593436286386248768356538666355000862991866299106752620471346714001514224223621906987258504543726433016797247693685908820821952930173921858128046337537524749688102304913037746372075103702425560557426303653434388959728927118620003137297379720871359908330038323336064396607046605430257263215045962650180147514081057619745470257114182257234983482366065885827535359451830439080259072485407448474345444651814897717513044464109643952464789720544792437993781507407666018695457229047735110520043384905158929403685383259776741594750346063984531955342616766872940602097558035684802425318368739732012348304973649046672489255372101651614264055290653951900176102144821674766299358047163667776569549326463806649082465748989)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1159807933198179540287940340107671271937265,36749247256602929567031,77833704945771102089319551479443679206179889878447,10705577402895226992347561985749063910454367665,4179440331810156906986159478199,2179001770811017834515887461816,2228558062140731386156382590393,309521907741522755330184634,2466237714718169757560147809723,2972668251002508733,257530126738967899341624768,2468265072335001026,301055737060873274921719236,4558058480440710597,114097165770,2828570663970149835,20527977483187829758926809174152653,37339615071768377333201,379621450422038109478524374,45941434528917548434661691151718668330819873051984825928002490536978847212,4745366976294434950723693987884141278469625658813096600345381627008502,939944693732013101311110370581674929474065637307258367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 30430547630827400660096823527126506642689645456269656392236636723621313449401113445486917041278958887272230336672991247757749587532223887249091052183934209096942728492500304181907079657348522469704437186455485420499345597421566884442236670051828153201547337621355207841315041753242026842461021955914006714086954773388018987527706258334208563506824632572640300579026489045175153796330698588451128176302619353785485510836404649713825531003697692997123938062421972481074451818182263056476292467283928868827566458106277725959521571906822888909221726445916690825300649298049820110193143007083775191873658380196473904937163453081513329185876550518970422572782392736320306628416136121688046349687309089618111722962126608880083662756674554480508076444198361123747894768247232147590609832609038070404646983760023932408290486017738875165501414192755609659034933561004676623842271521159604719664944746596489862977807270307559160690874300024395242552473367668611624208859882142244329894635418829900085065232740103614081888171637585316750076972698438751997288512434250504138523821406521852671897173718151472355327682886885214690608140016834518645719329936326710310050759610023705366541064206515796117394415091283825820760540778582670250251435275362301778404883394456434575233356700892643997377687490849239351243597942300506850707365521258270967165949731204444692635438553524968410341457634771938474072616507834332123829338655791276368985049919509956864162426291338142432269870934484957067722181264739569525045750841361807459654207392918549662642435399147699794029198068843766749958302422218916135841281350327998683639372313425910365666384817480015827745709145335871609150695529002170621121067864702459531922052010275648817515273385732617790958915182172042951404552662123886954981952283863272870076920364990996324361173717737108738477915851920403107714103425647404232475928790337292782369599921545960670803877484923332922248198143292177695885717435532341486378929298241383906984600011415063406887981520025133531777684975112101925096850109831292579512780960942976915307467881358934113633167398789341322530004244422892377677928479766253089216163810584178377800846857277845540209810335968556846356335382850377302201886437998360410553000933434513502364238046075009033554641493438820994964270941767045901622111303543665762829183486937693157701231713657548592251825848414343152360026752675581828052428872201655931952645422614057859927786861085160336699849020247645399261816777161063408565512330667855075357889302947063717277548798912732672358066172671575144110110141021080694040172554135137951787206240946990267295878838099573859750480727407385484396064567559981750324259297472026981083730084474730548176836337676195514612733182337086431540299511396235126850782507561793592949748356113463651855039896316881518362638880898491960919032)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2179001770663443881926211049017,295012731510465797989471802,295011255230437562432755259,2179001770368223919152820295229,1159812583548944486914889457850376448513698,295005647204097169408267939,305893801522573226440169148,33207976830610420045503,162183341597344095097311435444065572551,138853539469905245913234529062049234633521312437967,30506011840789780536686226666985168,30506893365324092436534248543590102,30992789678531565876372492133439191,30992789678531565498054730271528665,9367738266097500363859008588949920163481985273658901042927,567352831907571,39195907831,319167042423459685991585528,24795162540335207421689,29517817253581004347130,29517817271173190391547,29517817271175069603580,324003335781555780356019965,324003336069786156507731710,324003336069812544786798335,30107896891158669956864,30108185121534821668609,30108185147923100735234,39846372423459494401796,3711348761659152134,3711348765417248520,31584104822205691008777,340930363327552033328273162,32173968282603196323595,32174472690159777060620,32174472690159508330253,353021097515452191935174414,353021097659567380011030287,26566410312165588342544,33649960036470056163089,33650104151658132018962,4143711926126647060,43978947499132458473238,3351060798986622744,4215751927441757978,4215778316257695516,120960507811613,129756600833822,129757137704735,402469848454944,411265941477153,398071264024354,411266478348067,402469310535460,411265403557669,27452034198080779261734,391706724319651455163307815,33650680691584670013224,31289353326164871092009,33650536567599693698858,48110946184425621395244,48110946202019418052398,4143764709665118000,4143782303461775154,48701314078768254818100,4215848693592889142,191337842972471,200133935994680,472847183615801,481643276638010,468448598136635,472846644647740,481642737669949,32174977212080062011198,235322603575103,52243088967314674128705,508035851196226,516831944218435,516832481089348,4576127838426470214,249914660988658786462048378788653045585,9220546858445896944914377884832836848859327760074792539987,4467713782164789076,1393958758249761290440636549219833219946331,128623563427948767903466130962575941974049216567142,5983512184085791235482283689141114991861198765655697790828,20771713134087215073809799312283503,2047375332365407694500056957029581749098353,3109936301521524854325854934898,3109936306392582184694204405619,730409202158910062925083458147108763654931484042467189,10884075927268475984742812554416515031097972648,249914660988658786462498758542601787310,4486062474086586287,30992789678531565876379095108884400,5983584020911153842693656704462414701141068768868388607947,37581158773522758570642667618322128646689104005482640369762430620044666141218276847936294160765371405076427380735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3260619647569725446766905821087854741232711627604819730794974980678482970543154916617904652062641900789849437081181817015064618644048375965875499817853246773059029966185632483577424400181637528968897554024523054521914257631703284497784531585454222013454531185252657808769441497013824236734641459263701174205649158273241073647669900345965317063355560866155500216922180127181785221231445452952164237290122598648116166980532347631674777223036942595269785233734852838105597974671102116681031670592492870854242075723319639622127272429634217701647073029633023629782743348131718566288038358533502060434174865271942329274566653779017844104774710628255542676700920475254888901834057209255619507499342272573021890688779301416002073228365607249716744796003759929235261584535112952709275283972120498071228317078477916587925239527931145824868943227667298403629362826903395767104331505935435913546051157209890480000560247786466495325314788870007593818756022370739882160177554748912199372184030407471607306823732305613410583424144384133353355251133654372594489048022027065419554195233654040864585396807914158626253158810149547840911558843267631357024888430576784521876851530528360914148135214140556543278477050176574019505293862987507293131987549462849742579517514934824757635902962935313221296332434617963156874168444118245337670449442763086372574956744165289806044494612860320658746159062302357300976709140586207299742128958276220891783756460968522370111976956650184623616097421837477870008246993512244719386649382550224367487572938177213337991571193678659983570714765345524465919362349939836525496301509304385887668948460950905883102540861953993501393760126042056956358490251877465259395069517885014832118664573499026102001467022235814039898772291797008233686727764889261048592834643397317299595782706925838966297373880917907931397849897409598626263220012099935951885596294025402770406317493810982071526288802762566102351838393539131491468978223504464060723454135603694641023319098362914968871473064606492655597444093646729208952210772274040846782101937536414734184582527666252720310962219631683456661781925910839275983338542897575218882560330020374560982553239598299327745938050733947215919030083160522274713472119264759469695823233407153754475031120094075497788592206478401207609719434634934077063857045776427188075706058911263260447727153781522183934640763523639469484912246540505492833935467863584846632604194206376794581924304235222748356761690446328361502446553208602385816510063510091895028021101824908224992855957832878249978254871057755486181620408074318546787309874939735185157476015767899446024303754959318253698346673500888891516403006463642634146786551398218444373020113005202431791799988519701893047858292126821805978666029717600811865655652569087623997785640281806117549007114834825455410945792969773078258820952576236458867078887217350549377932868220645489963318031544107724828627677638323928946884322963172713469478096057810344390713996051072728025293714735418439980512457538793011546317871735590683228688572811587399990758213615199827886738357581942013069245346166035499467283052)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [89162349996183355266943766779324455425888450451685,2436561010782828160068721875179,89162350012528208534057561029586344379460784691517,93547479530522019664624067250888598668719336364353,38223563444901229500740,3763488852275532137509664201029,745384844061230474454768594795350852677885410133809485,128627398491811972173559147576616383868773358836047,295012731618618168333965648,2416739460830457272853517998418,2535609513438380711120368277843,20284846161028590099909277398276440,2535609505025602480425011157338,2386981745581888718978416482655,994193425437161750558544529461964885093783469518232497250814024462923917746399861750410385919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 160335398165706763388077473972620900909735843473436118078252107138857853545550967177919400057193685279207763184979966271793829006412238086599424132550754309495723978675949211330358081146638731220450777875453224684680894276248151867349609414404005740291288887387298949871050074278540129541197865591700548402535247773387291062708155176422160647344721892914996422344000672528699025227822737376695943563748782680272517776769660537438600250821277802215209773669060871470272886914005706678353123525522731798893310521685711426883649849715453486921896219993483900715443207425681962184087556267124520129966938801272816355178809012117514941520654854912256393593117033961334528711315134789416047304129179744417601754782287012255511798858888895332957791791278370954024077529539013425343168359304155403146346955008060446292851002651663460324569141950305674459730306068284631175971888558572473353935037389542484147226917939767231779566834843083209299847566271142951324333022880295598364139132712614139456097857922380625944004844824400839615969408879545091671499656172778555367802714923604356915853528138314806773751808217119355289929157829372451983368791798551714628032556889547800221705544539470816561241400107715596276683896648619666202879229545738620444293770819976927666441821602120973885657295023516194839746097905865418505307997861910584360371863224833897572832258210367497279776308794666085769878367464876169495927344122064725226802780528605477600956162302743849418431327572233004375982600294319104411504216424591853501861498000880612690816732668779463171426534360717113845187854788524427570849231674041962337775248410827063587013134122678450322861785007332436612157377325042387657120029078639487974088036289549507497516168262255899904767229768541569422529498984910910907390183368417731430815024626567830727526366574890825016186103635697937937794417819599192461946999166825671088238001000185674686527408602414027879609819930263569944013962279154779010352714221600612509104674355994626510632335160615927952428983413192560365168807562517279243182084067464131032615839983866290658501313424845408876038280217282727243055155839198918393698304638816565533062517631151627268216709859711371083160258960647449443868758741038319399226180977597693393628456948431034171715923896927945987558690822879039941227321233537344099361653369628400678935042775450870418886541368109862874569878276252082830359218123177869079869643234982404623196743046870407346105312899332765676416090914500471397975683007917484788076415320252386591659739315393703318405559231334195952769355410393814513097981358920162765947397732740514920173569019014151821400654548880620742710499932447946220608836247444529158481195692776531618666989883422757826477592416532131153864575680423153542487611974114436)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [27747505066844585657975389919943234,27747505070471363116819277444061763,2900663445601851972,104429886021,3268270518549306768395345435206,14720201490731832251157668634328625695224044103,37635699906033354152571,20203696715578226576055978371226238,32027385062549857802880,2416692306082340262381890443905,2466271564641497293737410828939,20771713129250330392972684065053327,2466271564641623431916009691792,27747505070472248560534801005353618,301058541002038669656857236,3763492480381030438512956447382,459410703171527897864084120,11374692338253528000999674354067571808320527009,393640733711011,3224852227480263333,2416744296976998177242364418726,547623098325674,4060598090105047969224826231467,3981650504696470190,295005647258146966304594607,2416686258943944477469627554483,2476113429001218344078231378613,251482546378110312668207798,272039746142385536235870905,113023687354,468448596138683,2416716486811801317281138252478,36750256177291491482304,309522645467146318597036740,9087618921352024811394728581339848,25476885445823421776092824539732689,23762234893601007639253,27894593875670116113120,696982703574227489305465317472948042210076,2416681425749873643331191479069,4467905097188940575,2109658994280714175353414523684,1388496958548881500465190639003944322734888,10883923469466493037488645265463926378230586283,1334067067910812081908337646999737256549328,19879148417504506129814953945111544,3405101791461776377,4413996042078166013,4630230433353636862,263574018381743420688899071]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9401481235708105589490264468278090978231842008637592070199409692753756878705840553522772375865404575273278650428697890314344640090160776719318439552445184611165741101094661464695540046434353935213050110994122357623190166939962756371539409236391655281917700574451253417359227032071619756391323150406100683293221535512090557005668685124079176630745259975288431018943219676730037480611493592619289161903646582376995856478943497409468597842786172428372300532871981033195611792674559444685412569257164990477452152133211124334676460562437136627820922537795705249410173697801658911762786525548936699585792649102843190445685731308909824761688009505074598695369414966073148313082610065035410190920356800368049354333079841852387208620469819215830360029633408438891062290872659460613788221215464671831000465730531638643753795035643610346299062481729150183664113389853045049903620531856663333751663848974813188344134932133086088032218160090941470739969755558894871578671396467943894324432438462452151973576484942984629579415099451585450879352541541211500329708141544325283640015280769467077742149735458702837115466935949514190065401179102469275886674058210824761327066790991169403877169422025230968632116721227644615264677549506400030688941532670010468412265514631433229188116041850008360333874930363176120011576088994147457187253043495876571053344940295536963726550187674756896588547811912674595968391366808184620717593975646681342620844043012176266031159965257641304386686598159296257573238131946586441447844459624212198880347580249690650739164494542684712389710011595427944228171683431574270041421054297670813556927372336814717675907199674248226920604275618360857374318096149468249812654541037324580162537096467350111712244254038386474787072549495942487567519880825985251220342448736035736832473144592785139503237401896641039459714950787372385665806476177345966022288515015108530889053747432753367335426290930838061195650196501313155411785473298850187865891061179141233177037371590929445568824952690023738120847931930233906031264820063692322619328490681562061082830925038291291368336743618433468023229246905759121085624567945234377314454136198136624417923051138049145389537916887912430606377099993731030897265099471078640463011841291081576813032933724913075183534953554444769338749531845083017975145852487427616678620113479294652923250251073822315965522920741223139812888532226647050634088626164081266164315175491361902766717844674400334535061866041859252207082890616876402118656313901776845745752932452596853490813296488773137149602817168811726336948097523373819131338896196178396687033445104056613106599698629124520669509723472507281981907915315977991221366970349359602110720300158726625726039534462568691658633900086980584157733924682629636756658693600536979924580691286513305597231301552214555737009175755062176876254327832263497485771292259798653352600659557141764935218576297173397357602675289937669308205795953790070706999662645189519939453084917)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1159812583548944419214748411525963312143389,297428516934245611226209310,295010370129103360006691872,20771713134087215127826616226356257,309521907705489559727774754,110874172457,2535609509748563508814213520437,890609250475063,2337513710559841927693408279635,309522350427347328759077972,112487013461,114632465494,309517775202462680950512727,2535609512109710710468713061466,37783526058004213341276,114095856733,112486947946,3733781919438559667069225147500,2525698738978848183778019122285,3525797111177821447951516572795,618753105612784674253660750348122485715621224846214418320229964930,10750118982989187347112898417434255015970741515,169494257635361510844028435956245077260,170161711675713076072135289223885757739,2069153403604909313643881680776333404282156,33588908374265346747397268000873775,18644816948055354893141433898491290912512154934,413467241823056553006800184,88064974817537780162962228028070802675328163651029,3773381491076774974126438882774,5909976343366920648298056370233700331886112052127887138286,766340220224993306731931029658380875731457234348154355,26612432974071876165585884099517946,84374423752553041141025218203656866172390111114944778848050687]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13294635654375294592820838428890984894840673332473957671944242509399006681362804496357601964639923888081368895376676826585974089034974787215170577800642959015960952540552061341956421939919901667703149763455284166492233811887125056157066986722194656315548931734166056589980280082211947714791304295941936214621423009018608795515137864579951350000781092609977266342998971209247591110880859317420406204104812507693353748017392352748302928532290069987753712023804475187010685918427804376545185485224579320010978857263655855899180650267277044138550756553175490313568015168053941739918650761180343052963536088833468925501211319557980145518005521260751531808065702506039405617445563670230251182086762948932971038019401245447531011021258157237779296557317884987979436439017079952613475277297705121058640907139421359383151583313184624942716462420759810535931461863717827940405410168093384831676125819529924403203500730167676824441405370302601646759445175725311958083199827215170825819814225654199639322332878322101914865534840868189265342975257757076614284948554809793316725243221793532381602471161348354463425398306160257965049119146679461819214764317857572780478116347301035614655472844563018670979914940852603773561262923442660082376043814214365646692284296117750699208868794986110086668396249428180627978367687834498728750055332818232415330177101226563770816917117123475632489146026891343280734798642564112629930122318515344739323861478334498371079638454465636981667841605839027046090526623896951981932269262621475396007076954453985972179137424938974861542012753580203970900433788935632407479314380743315483149788121436680893295740049647640378665241711653933127314335682758678605779732639777877313433280074111226617876222674062695169459359220201077610447434031137341093913213947206790278775170453888671711153253537819967078644225691204457633754426357821724513525625066143336992727499409652843778189685007490269147238440560437946652869212684172802135829338724088400366322508343600442626187303360181193200841552607500947723227106927310439230229366574050265672044514631473547243462292468934910704713738877163544484576721901174987319321806846998177255788494192328291313304368051199021350383129969266269625949803139662059208037230727838140280944171110103243339261223977425327568873822567346404739365413845262286607353455072582885559027223001176966115001911137107252330866406729413649648236932768538573947882956748873485209463760091500464368930455000665555459377972941501321294067292138835098681039101848616861265897770723263812536375468192970656969296942032710285556802191500923699680383703566639171733461406793413996038870851321424422326063865706224905215623073601284350126215242613110557831513736194662416878528622687392993017581015095384940060142277513913598723087172648430407523139163117169081861251073595293624489060564169408072875086477699424951829165832973471046689060860985609)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [101211872772,3535711512562530955135843835397,2416692303573204730794384956935,20771693319789193640304440762834583,2535592584787088904005767175864,261155133526665655663468218,15879486429818457948230325112082577981896269644,95841591130,2535592583753909079911220322139,113021460316,309522350427347328489660253,3783299521305122741461758975838,3783298311640982981925326921567,2416724951801295813707712208770,111949291395,2047375332365407694500056957029581750149009,1312270382367489022631259918015407853805524,275167477691614204853775309866681638876,109424044360015642467153783991527324778015495774316754975670369586462382392551829512789999,1065643695351606420527051358836159865096602433376395252,5648791753947922837721194218944975606718121712628159143319947106230271]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 80250474300174612285859446288300360104480388893186808589920285573411484256705714459639347576869044903240138564524301406478130368166665050161564590209810435959053508862281115762461701594758642645922356128125695357827950295973939293903916354758340013009982018873856666940549645056963677324037282125310661574317715749893625997826141370046675574758495876946939002385442727102167086571305872538592705923979367724920479840284985683165876589162725780368325044838245825154093223960299627314383782318724135282097260858661981693437594359146171620790616594355176551871042624192734799207079128925764768704913567624688018640200815378482412029026051643120391089400187274170614083438301533845332688027642549747825851612673846656028631390915535215733486162045056453598204944778835258305962120160077950005327714500084584045310241789423351221117418573138086410924562810200401551900684787304560871422294384750295790098746311673871680390898529686355472251336615861750335425051192590089435560145098886050514609271346815252756617678011330845101136466653720817292688727052568023579038502361912326630924547561078709425804236952348038851283792628620893912256853083220085069882178585411610628998178483982124406457739003109105248481445935905305465521948613597217036942202288881387864812106336781823314169545463879153096921969510433796122774892757583902092656234208880901046537771612731896813273471084582073925591555592953466323877066816671157578845089834235111453277579401205893796477122793762242829584674754116712315568361485508956435197055886015560382200724594717594704665686212402813430655330186175777276629384557946819728959272566634307347839186490685548910503787867243755264353133683247513647313179521013127203942626323738629767536790497129094910761513329569524612235727566791850130094030971143814800756063040577835798177831396195225800724491073135862743370149286303295223074373227037086075734612119855607053065582745698673247634625776831139295863546059216880725636697543819192649922692248903049213541157898892034309994817090794186752623947937616399056477465745191208739390220048655100882804705300608540852320477722652358559871485072385383545222340867990497840938005736054948139316553060282371593856053365524423558572363676077974925704539651251177144067257901045341213719191205711326566298271678649597285243058835054105804967483007284737507187243913884951825313022574008945487777824428134536114857038024998770253368334220193473276810964423853805373938259972412188582529073060317398843439873726036954861772522779676171771100483206413834681209793000124649990126150192842530816706236263315010553003922009186137595040416644873333343123325201421069984778350143280966739597528916014619728492006062029145617203045656397829829147719450400882407938780820071237162811157184077150093041189427664813116023962313242376798828183224342968271037472629281264061)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8609116764865172951459556796577227566078402753,167502200840368185860295686196086317281,167502200840368185860079440819627008231,1197935507082053698907566049918333734756863]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6616931173255220325769344024332745454054565568223598939965003698293060677298502527131891872885871980572163669993190480596722661197069182429375892012505567108554623638641057066052725894380254802494453277641552397362469185735604147651992226066798448007108719877559028040777745489358373446484817812813244029652626413279667588643483449746266984232768070029821103119165905066145572571793918492333654579216566668279370429817099379552890951780793703405456346296171555394438742759021518635927904068503768905240001198378713138696844860904799834906166201524129382346053932765194019958702873611377223644953648237774682962200391972164682283133354965868055826869538432426326111208869461396512489987337518488497185719521622469000483150269398151616043586824960172404898889294143828394511028026703844473477099219442075879974179742694535421598198440662799141671453564813987576943729717343008150680245014334458227947776991585262874203139275795506984412571461350319400205374735832995898333230893826513994777176805368190548030806902579611949366588172648469199646243865418824025638033372939480976665839521687390923272731579606829386089682331283170375569327497599409556376130717799562185658589363514525898704633009954127937438348651137819717824926626343480817593502281737077610671138470376134229095353304624550590253064004925685290429532733224560983158797817234316502926016417949295130514929922633646417491192265622232785972269278849503574424989274920174747860935296409953147858136182672386851860334983583242112683968119399386744133400362577705037862517965418739565061951887260143166308386686538658412617277365176473068336583541380979653106164978883909270659556661543622224937633789796655579297339554468051364890997911975796189721547442385079128772069851051392766480563004024165604965600727342877965504547106806558935672146959033134890551383949106915932114504237124082753647424958391918798852453457056221585737353711226452752270698363377064219821637604591527462677232919949206229802710578558389713816088558176281287430887087999601249889848088034315112610831099030528554776067309371974681744191407877971951443852241696404532489335229800563397681057465408595153009498510052565017923357102852821386103211363658833208352714520030825126547362840955759824652379992819604685315352980853449542988563181967011085863778562646684587016107363782273685158258301902347877218677805990546000940511471571393829711652371581864290701669045613338364358514748880638696428362513065373695920148747793874089493704757656127040530876148402443152831013741263820456707718444641683802470503581853746563169817626445844736405989850631219489508959862522128437076789269606017816598059133180945589119600715069742803725483879160273107024966388851887583464840522932963914447004308390846381296061)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [141575520350307516487431758509630431797,30992789678531565876407676505530960,28558900526089675608296530589000276,298635670749404501880971861,45941421039065562496568980647794974723878724460683717983758801091027935993,268413411711560619584594692,17525992690126003298043480203371278,302259202013680962824381200,5608032606064155587590070411076065881352215716204711928899337667617680,2525666087502454565111929021330,308312096280054001072415637,147559967137095173201442305608042390428,1911588588438081488895001273256,33650194232446772454313,6459258162048623613299273208893132126635278498561054620452728203154902900625416906550341769317750471475209155,13884942520978458120744659593957132360100425235047324097537492934800376731795148791990210665784319]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 28475597780980306445062708401428411194799245094331321164118487167609915391850677678829129908813976942432689292105949383387830801399357318039142112701316359900668810618489966408485359085274256198534229494989849829203519400730088123214333076034103498653094491339827710537238042323640842710879713220271510390811129683094863550233053149935509761924203949097202255735519118772641370411996256103074694642497032924233250915348465180450976032189009549163000673606163019566026318035367895598397180266583446901355847277720401646556555920712723712946215162147140383023228914359995651537182126284605678143377529853021035844149426298419393798308442883236737741586338163631278300391112795010479204106049772748912849153393112212126342307809501752548119351285217075700460427745595035635062647785388633379553843293108923585990180869720642373634986613827936792286050235775667377821246284130360451825205248283579774018633777896439109516635702180798458969003037325072145367947102740138467197722875691946500606250554005304969587570708864029652709971486604581095424744934219356182330831244391427850247325277494556201846050310370639394810429537457614062175586315663718407347439680915546868664868858676031226268591282288257316621752197970772368014298344574569116561174257156566623084850831661128860158424929272516979884525781230957570562649787842744587072117594841799642672880575304493210540142423866103639027263254744672374351062367557073657372577278040209905113991414526248641762495157235196306978484896732465786679179907544491719986133229664702667040039870329525930141620232343947996872539258046475027320265938231438234479175530407316145561632346572154813872189750071112614924829706130303931574114968834426681749760878848852725813559598996054862035077016395948461872598545563107079897004843182620130997347543842296433570499611803726267014024440083220094396883351883561607435473753351147790039305329796883489841175627194743680247771522086805353078543916386023153731824881234382198717223910403721451136333184295180493585055218984085177962303600209064164590236262768969005791320051722495185477791627142352353684857202665413815865337196481653615638542466412748366774631077828860309781087049998643675092295228466322290025799112030624176891322772894293152402253494162753565749547404389179528406140200992263907508390497014947978752097594498153331992935101872098364674396892534101352288812890958014630087633754513020647423233052340365414455797301290427004302259782241363984588704182493802654407916618816549141188006452349079965541326162710016921614930960806354670869354025238806886059482972003623185488984159454775171706168586132897258133048388710878960743355340715586294650091867789974313137246852396855462652492206501652887708271188799669989914722209356277990865437059462261174363783193470078048148606594368388824680427463539217090841433734273364955616723459471197406)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2139403405146746744934171714592,83566957985053432410660590846213020571046722171138063797986436,301051014243997462827771013,3621230590160053389,8656304126262166553413382093269658752972187888434712126629,36750112053307322606759,295011697808224134318662824,2179001774795568617424694125737,68698918304462631546463167727560028700318445479088,308312834257920928134243506,3763488853161065929439659828405,301051014243997454774674614,51428123614926781062927178894033658446537718032324304409076926,110876402879,113022510272,3909566521305736387,3441099793833665732,3909566521306522821,94768899270,309522350517476503427228871,3333000191993849033,4558164037853521098,111948768460,309521021829358088429118670,2900667845796963535,111946933457,279293744178296237845062873,111947719900,116243080413,680641835962463888170527536750125757375711,3441099793833469153,543216461882594,268413411711560621195207908,413470488450011326327760104,538817878435050,2139414284149948771611616126190,309522645665377284733543663,538809288500464,114634433780,3367343204000553657863777166582,4053725690921362681,658863766751302283940482779332308317644030,2828601454055204095,278081423725371495029712130,393664624469251,411048357058066173695501573,3477168178373076230,3477168178370848007,4630195248981484808,1916638458125018507984374061391177277515020,94767064333,115170387215,3981650504697390352,116241900817,4053699299419366674,305885389230775280165594388,3733781915305984538622387299605,309521760131528172884665622,547622561391899,305894982708713084797330719,85078462236202976420017857306657695008,4053730104537195809,2525703575124884535462131934498,295009779743183624014013731,102285092132,3377255188124370147898277373221,85080734143383198393100473984323560745,309521021829358072054555948,4269795122701575470,308309292032646041167406384,393664624665905,17526111601279579430322238547600694,268405146561409287078225207,327668424647993,310727143257196645975893307,3387273555357886358417650165052,305885979526554850129716541,2535602258555117275268959970622,3763492480381246631094869959999,3763488851832684163550658045248,2535602259293131199588933608769,2228519375481486008107172144456,301054408372735064688076106,309522350427347330101257547,116242687308,19797543371422103634332423969351005,20528274693979708235415436524561759,15659604967093457588579049094686049,301058836167914263832044898,301051014117890070554486115,301051013685478532941751653,229719520333741153487627622,115168159079,3763492480381408725489834435946,11107099720120176975757126215014334220005680498,15659604969511309119721916924142963,17282524576943847496705151156921720,295010370147111160102135161,114094941562,37783417958417406109052,301054408534926234663265662,2466248598445738116050577991040,4125695326173930883,3367302095947641991225313731972,3242734684593890695,222468621638926662837904776,15659842680596105442085650321679759,18256308055159443653868521228510610,4017683700299802003,3260977809439729044,455778612383807453159630229,16949922185389086792063238585050590917808760232,3763492480381354750471275685289,305894982168248144163710378,229723652836803212342011307,2228553230421985696149980947888,76513322417,2505848169197843091267099698611,538817876075956,25070296340731645169339422460749243,4630261234711537084,3405119383649789373,3050432971794649077610860651966,15659604969511309263837104999998913,4486062470865823170,551988664083908,305886717450398385488668102,3405132584231773639,34399838300349620723728113476445643,4630248025539618252,301054408372735060392060365,2466237714718043650172706366927,35274390528624593085904,111411504593,3773395996563116707419159274962,696981374102783342633197795423546388784595,276875892503038181134443988,272040188053505202720515545,261158970233148043407828442,464033369695707,3405119387944756700,32470161110855148250589,3367343204000643734258934490591,3367308140872104142332653872609,2466237714718043645774659855842,301058541290275644221695460,2466237714718043650173511968230,461828554846755164491032039,253902021312825652406756841,3763492480380868238557358761451,464033369761260,227301668694507496554767853,301058098532389076026009071,252578308395567444243251493329087112689,459410703171492704633398770,305890112173789270858409459,253902021276796855387792884,2178967920740494672309856380405,1851340786573205404646491160347910930572791,2228553227175755047148752348665,261159413819881673613485563,631625224633317973171051116414000811091453,4630248007016654334,4288364540335024597697246668287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2396816236099514086352918010218683268272518248735681990773405424565070767502288909850350472075500478499909605076606172134101005252282319789637271701909161799261461699771607816459768258998089877147515723046611286243320857059984820549917148323456187744387244688807289767638925690574136676908778238732544484249338364489749941225271013605936841637936448540852964411477603284332752583135463199572110590411101090693506831977907484071295923310544435879896411912093360428902610438616052871472796790893696142849266255824524454120102992343739838379874810903946164410971888280885600239307803704754505373028401649309739300184545753497499660298542533869555458251141593465582981089879061735559407588913347897707662153683865283700644566473053009280467355695113785889670331972425641406065679114866679507841911673447975374795193659375116199145781489993701647330356714450347086396742118362138684150648761985237508743625709225199362060215677323358985826062416184339824224212953839020473148676398156642436292492791717642126199049646853572903154763260411790986198247652396073014306704022125946751475348000997996521382109956219904805818444721179948940757450819248849797445534595892914306945563457949436881443118295097822328487334690356278217464459793562987832627896229384482581981882859868521039161563366172513324171513446331618118670122213518488702694702145464553160947887072245756526821145466983905198192417663615139150728010827784304691514773548181184333590270410618555820461860782026645698536967391501730778818725433055331304971419634665606161015612484011606978728856538565145876632688105993682985133048685663468512687381655038640220731184951335058115930519596002030089040908547454321192563892230694150911727403410867885915089433950190906248034172574632495266109877578849858096883348695536562031834657053373652678629072703273780573186542905520797839734261673633954238928734661715537477466062740850644756780297514863144917314174634573426082412844963597300127814624456828809950625921194262899378613165800408517055136632259875530601291246036791365149001437926565550999637852772248139011228842977923477761166279694695887170315231540841217273047319316076167382749007372569035995732318025283508050890569059519030206494536599557198469182028442055895297358435696482981060853148230825908487965834084727983218973403280117536835031229010774159545639758822316649588063811049994926657045001031653621304581675997674078411978849489881461252760014337262072288018767626155780102814122517560012662572028777017221377493267755495726400847571328623307572119364290598452352522078260842600546727767637102061522983712245474592020239511452599480941647081829013004485662978676072835529944325353934657266910164406024939584936537977679699959126841471688525144965646173926933228004171636692536589800765166416862731264415405322033707775970931008895544833973477163450100423297257770680781096747880524263242934367125290877906346464983763561457790521218797847254761690271291477184981981356326061658432525157181505960735988849823664522121296783917544126506330687431428766136978030494054917263064127641715295788464337230465870325496677339566662438505281091586891371067139573357389742744452132901373044039615180089012722616962450150139701644028129145782008523389633075779605373138390020560974377403474527080313166842701470901984057156275002544609634728183190501328782898477847626599039851205487094857543163247300839177198390251258867697224559003558029593540237484970247718570884)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3377240671420984715371491239424,4485992089236022785,301058098586432271553439235,29517763210385475905028,36749247195020614608391,301050276302176912354682377,4120019211105230444888230471178,4630230441943574027,15745023091536398202709564798879574753651926547,3981527350535792148,94768244245,90989360890887612697430911022711485025384006821407,85080734143377154207030551772196120098,295012731600610368238528036,276875892503018377040209446,2900654636356609576,105505990185,308313424697861878548538922,309522645521213707139393068,2535607095586705494855033202222,309521317409670403855230511,2069142770024421090913625362110526580729392,275160580959274943605189786606227826226,85080734133502650473727616095751120437,27666474501114692461457323891500605,295011108088938316237153855,20528235079903912113953252200719939,309518217924320462598317637,2828601454054286918,3909592909584803399,4125765703511385672,32470161148255189771850,37783490024808610932300,4486128434318419534,3763492480381300687475947513424,30830500685096632955806379701872210,295011108088938300935808600,1393966071924207005490235333394304406005339,4594096082678392412,16771407327461332594139393022149968706108171874,16771407327461332594139391546356399613815596649,33798488866542830003823,10214966459026624975600966478395274782433781383,2387020436816935488611519833737,257530865419563517665388182,291385068013400438760285847,199393368086580535796344335724540634778,18256278336130116406695217073170085,10304702164991478401066422056658600,308304272806542645945902762,126951416000700902330648004648747574959,2535609509748473419240485955249,3367337155829698741366789121714,37635573774458804381364,162184477164676966329528653120705013430,4594096082678392503,251480184870609704674928312,37635663831053085714105,20771713134087215055784415351219900,3387273555357886358417650165437,302259497341747723753039550,2900667843649480394,37340551996411657496270,301058541002001273374516948,51428270743479997838819843187676236007865879743506146632541920,35274444571820121532130,37340191303813672117990,170161143768255052534732516515558237969,170161873984538946456008863840242542355,20690563672912253272605957026686748,102822356773,128159419940173977735014207,15165884363526664913933218418854405305583413069,3367308141019678125708655863630,114096777073,5174360963117194696409208404110017364249683827,11285467568087050308893282382741188063413807088,105503631345,2738454670557751282,3729330174547208179,3459098780657952758,11419337390112333528039775472589852789741234172,170161711725259698357772349279891400703]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2513421111568580715976387651778466884959991041624369509043317126944817641682060908031114854328920030975804803379608576474789585280324475432759906201687843303270540930837604836450032675685233105078125872946056464961362188873356139294646329914610680886671613784162033093094186131568464472503332194940880803122844335417077850511854899260240140938088484670916282364111557033157306701420982129849680950367483730043383855854812922722644466461905581382012125664560901649474936335800286984890811009739827987193174041400883912398244685808826170884160206480572193669992551904348992828612071186248508980013219855379978001998575761070561700968536264356146247935646436148936745834659853082239222706349017001611381842248695708602127473218009487768398568300774546979500409379146563319924275220888279059693415221013208908092906422075754801597826675492458753566103640556310832826147681974294637682397914638170220429223812560786920533832270524705119249713606653474095322969020289618284597823070375568446713842848694500715220970081331874725303957939192607721258168872871578103882279099423333906289111213534832227918254622261511023975275919508752012159994573642053524827764249178720433883305285579009857488286986871806592014487615391199118943125095944746283746976335533236533002246094357354845469614682351651966452861325436384336941166329981246200863772447318961854003278751947861991854181231342964682585557054764090544833270360312421657177228246842018304245639334515212732214497366376092361131762174107398227989797265624937629834481035417565134476198139003684871415720896339133838574442486682857158932983970938249988268499412410769739973597426719229208265245664809294112850323663865941540371552768472103497635325375053090212934555035902001685055790392955479667083088513494960786685626389097806279173987004552207882308458917404929941960356346587575273088645330046418489240280799081093767771997875440215987869957771499986913947352803864611474190366120423845192648279116264791893489250787461080291929825387799085190560671166641118981509114274545701408416613528242642253083119513756470464665712604640820565627460291512820655792417171903810692787045276099836696931562550659789931069493940353460392086496174948778705160480894700347332872820295006847094637799253370261875837954232544159612563212197343435347894976469271355115171553405018459492854305381458176439565976895082352919312713285277791655055484288961746907055085925400000093251215799577740979198903954356362807272345844566883162887185545705213519762290344473707889686198528740847261208652760339872074343526849678476303357993524624568277670068415746537553916997016146245926124454434110962618274970274660295080526092150031521572958735728474074153193489911375888792308489130273431348898446223574357841880982011131549898628858837480952444570184653823904632467610546236228602941042257871685259224180925187531471536298585863685744897256133851873798339212231981630637859375618746209618406092327668737013123092900831779999063588803038493782631049159065797887844834701046906930346155555991739940902181156136292319489543100105168351851283651773199054660960566000739946813)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [472846642587648,4269801720039974917,1916598574063458242582298936233043015182345,4558164054496520205,20771653705711036570010122649643025,23041728506159402222755218484406290,170161387157184811581522937942889998355,4486062439458416660,23041728497696921485452814261463061,4209277832177764939280869238888,2476109802223759482598521219191,20771653708129330787032541903136914,27666325922917665504982516741220572,301058983327531287866419422,3050424506805154581182138689773,3152895787706755311,302259497341747719458072933,168166571379957874299697371483977427304,58441194949686898076009,3603101826064492906,512428528085357,163513948826715592325604758328233830770,2535609513438380744113234323830,35274372424054317787511,1377623212498373719080254356883194757392767,18466410986466946747482953167751814855688595845,28558900526089675608296530587429254,233954513109726622583165178580992698759,4594223630059448713,4269832506096920970,93547390327539894691097195169579885770489819441547,27747218134252147845517,3387150244924393752633693907343,265991427100954327112657297,308311653612226236653709714,19797890041791246993900453969013141,2228558057861086761056303720854,2079954478262363281442927651223,261155133526670056931207576,2139353838155034741221621410202,2535609513438380717723344644507,3477168185889270172,4413996042079152544,2179007819424666690570567657889,2864621454982064546,2535609509748563508813944891811,313126546044700558807411110,120903798879048162997316007,2535609513880561791650951244203,2535609513438380735317409573295,265995560126508718927522226,2525703571582568847682469276083,272036794086725628999674297,169497097677826666750340828136857348553,20690563658404406702374564645513681,308313424697795897379826131,295012731618618159744035284,19797969284462345950088678071249365,2535609505025620442019309496792,6277865082452890716966583543959798428103951031377955269082,20690563681375325458849132845902302,3437809561731836834361293001321531198905613925812980219100405445863934,4594096082678393343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 234033552729115873575779151424630765906991933281245958681474565186700166409821872252115641794726570459822107657585365854841737523076618765969546232923709149030576263358991668875078659311712229254766042633793877164948851061849539612132195963700361803778099139752670351838682204488404363500333886484901418888687655222415287103740676763055215876926644977822976182856294532712692028218350900431653232841985769700314652968874462718077126314483276218997291939992812232841153379081669200901374059465223657070054688114951600077592131666256017655217144138019097147724085994239441157465722788918462571493140254456353180996206602443372012029644467439277381158148255496435892711820830140027801630065024700300344470299050812525831690543770217814079619392814915470456348898143307513837096177940716885573779399881130218844922252767565281101738753817403892201260133979450177476170735057013205139716502825094728014679969597846818062546970113632653807449944790742016489839192979719202110780637273612406081368248155838496961450207939820550522878413923692548268236777496090879888389162138525593683080750505649595012899034370499397061485698285295596935280781998300715067439365183751882413018552618942700577370731926309208562526835440124100870958055756154533342104848318632525592328186779158341695952849172205697788964900405360872977904550788103221649445573065132842476761352437718773779394981731220518846316954965999369910628152911557925551708071928956388051482183070570853813211739725810921473939300118821056747294779721219323016873734120012275354991909982276486683722203256888487567408757644236765305852654279994878653283026275757974237689296451770168843840470333381879262230797755420972776014250974676543003922149662275574496320502487246196146172403902122578918972241350634387757561367037733787884088892506434481349908147531224682378904486786750845012263423827432291004120205136694227296025090717100381176649221412174203031282595157072456602845574666670091179933705973550518835983204140932509226559503500741050377326823417785291395735071077194482076413189202124038533167086999948401321110045309294705017433059596105100239780378976472792528266949897702947524678022504869729268630431469681383626064567371374932296434686321887005830390781112225812531374682629257473038537741669884250739079453473636616482411317673012346793286935936628742160992664055697888339417827025221509178451703008116916614467282703788416939391578556100930859840607825939273048706450305137989947665114957263890739256720308784410556296595892281815755057930301976548105757882815795548494655573661525724347088465668232447787063048396934214510495118063564307952866324524105477167793604060234844609503618533425483662189268588033053933573535177891880197290420186167794096796356633845153645243806502035459777518706207463329911865558494731926751286739447257459337368579046498788540559242767892777637118858069047926926862529438354567487181311727863487471120933118120259749020878758248515369011623800295194408328492301601862268058341101500514796001267631583794174)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [24340010744287881665600222415858194,309513495017317664118581789,169497097489648876389095816232293247526,2535607095586705459666366147112,3377255186353266526451082471982,2535609513881156660471224085046,35274444560822589336419,309520579431803472500272008,37635916048028336597899,30506011840789780482643030870502284,169497097489648876831889731595360414605,3260969004756773774,295005056854177621121870742,37635663806857926159283,37635807867068273142708,169497097489648889818397559486884752373,1393966071762452872272037522319671197084667,20771713134083672740419935598291965,2535609512995226474800957631487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 545422166972986914115743886212346249608141000680878222969159057541762529348023746176802680215870080113730310414139043280327382767346562223368343745449004985432070761950889640203672131511802838054440195332082549665588785734566120659419306879556811169984241000655148776169917909612599317206548297928271905831441975380125742739454577507601232462423456996005880506404076440259648651860946056979486671387904875281460117679555879393912185704682013420229214781771918414302503455137800626554726939321782618857476928530773666981285697133596876100469115776395887333729847336125245165143825980438797984418914629303364694523995634847909569842410144903135431590750078311827658987186830725331182647721012512803971211445471148769803627299679183294560351401891501943709796764653595211755560270421135494129820759724829728800440886531534796768282357133322175222282093797717315647014570865290937970089331800541842327018973651445483216489486941176227343991741834155568202904977091528802959327572213561166327711712490057893357196451162909625525926601743056533882671186824171105497279943055536083003062837746012272278617233579924647093342032449798479113112010367477164223520834277914875613086492169061234670318201262130886747864760080856937302356459358722771147401394422672753712860812066410513593155107090673059381920101851254482988374486559888520120374289348945609305568593096769749915489390525114667318111874482403736666048910926851440045281625741784986014105212393895309320516374390915618998988837212535100860609566926622194224500294872539213835923847940222602104643231011185940183771973034751581350326653617251551761097976881145066282613443193261226095858269441956199784896487453613929122111299230193995153184998397609956921440185141393097126514000332999890256324323763524615979256406477651027581919226599925589963190429350423010999570361325432502195521612088619594523742834209255504995838072072523474578824446595040011026885188383705027169104370510867059715706314805819339096961550384376064629372957406308343357779676472711803061097176373632562471930982319270516790486523146603193929139352347589040432755112903262763904951380682514174622776254981259216060987482180271569557407522379375461519056397999185764739968991095258249423388750594903248267779081018453360244934210537318068967822436610336070775926076495695292973456187818576274689791902367364518726807657747568461605525875709944568397583579887003857927801621128645516736866133912626423157847928676247579003237829701241652770100331119395349242239527701213984336929996025377443651111671848949174298190476209195456196636209091323180158205823354640678091646984224060766358638948220496390439798499585439889656193053879140926080139149901141883287651439990821024960502676094885153677078980227468639771644465243417746723714066937622334397323354832518000270176297679410082088594516264802374842037479417)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20690563658404403856040217123367976,2228553225847157128276899802162,261158970827684766871891008,2228553225847193157073919126594,8544987143942413681136131544866445176745689231071946498996582026643722094481352551643028924804182,5517630535910651772382718169798828264805483869811661253736,261154690570570116933528731,16772022499487229543104469770582475816322149552,2535592584787088904004961873073,89161636388681852389971910155454597088788531522744,20771713129248412454085742837116138,2525686645587860679074663116014,3693384937730354415,308311358410295443220344048,27585225991437814779633172836822257,27585225991437814761618774327340274,170161873994446093104884662605880503543,35569538438201992588537,37635880019229707382011,5709671415985387214280922161650049456648629500,3333000207026236670,295011697790203145453448449,3763492480381300689676313406722,4594197233455869187,3763624253738522689202814823684,4120019209924458653791001521413,295011108016880720856886538,295010370147117771401080075,2535609512847940792173610347790,11419370055888788271192751376399198363138010383,3405132584229154069,37635699906023689301271,1393966071762264641311226637231107669404973,253238623681456716713018460533456317774,4120172760033904295074054483283,4594166460012506468,51428270731499702293078773448535201066896263489449196924317157,684581324116353213238760242381753374259749203061366491382301208063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7384758790140044209645953849216470196663092078327375142178863761131465670895721199225512416030575659329527035955213227667827154110572009715980532504757861467749521649473210585196886235297084132826113630023395861766947233738271378945824681704732778062105450470164206215749010768745072182217958425363398781073075287205017293140741771569091551540925052248366544400136768510267421155259576079024312437190957999264381079774607852212319489087992097467155436637096056994516198136236399322942160291721590885448199423075154576756124943107776883246177195547943985899286325377920764945335705771541809857078006044788167755241612156101868794625376622282116680998156313158685196973085567730260526380088652566780132411781064554023326608573731352209722169882437168476012498787644864706006648445031681286115259662701430906439514782151150152964853797718746651890640573952462802382210513343048668638832968128145542017437636224392942454519566916927074363964512721993257430403593462520395991076120044702996614752936250999336962940525993634857066143511070958149007807737372520813355125331969635316005687736820080597899445602073627828913616694903777372430213656614137462434295619074863566010853160394149869193748644755634112162075005916525066981516447496919532091923727086575935661908505448014977293844314323662136566723504498347090807509856190141123375013658497817443090066341421238850125952263600833593168377131979396854773238567331311250820508316918764312025150457969465057454196642699908742510633807095942119946792300808980197348591692736744079370592575018879522047481196808167616038335079959720466864009372939042773075177788204287445801471801411763559411607165340130185541732445747726384660448060778254469742202541413590062826047582669664250063741614895536909324922770274475662191946156088771494473581887581799364063564773505363672894582001375524276601450954045931141286560983884948904225384299370072511407112142900558205266072530548174676625540370474921345017255461769845326252325234896095603570446130104664792298689852242402923298225319826197820276552212132137056391686838293497459842254071175644152027550292420105394507155271288137776973856758931500677892417386157377388792381231294565026479291475041439486684641794778629824304915049481073700684417117275247522093939175033240052716609965810863514050680897594139849343219529963166647079560881552828484992272067496499657491440276605689126723554466757534405921586835367751268041952925384671521091685062172268024989651457627980309064371055461015167054309565313896281040402354898367584436563873436193460836202384043671974478264254876317584297997597373389927777372889983263965800399837445742750747330930626598510789830024096921121106459346195524059508261418546536425359416104565147504026330380796477226741872321712715918584715984006489568403612092430470519290192566600464082282098745690950295707760251826516859366033594961101509354531694380251812455300790295205580937969)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [120899075936034172304502482,28883300214535773545686455465160404,3367337157157936372267916504789,3525801946881099906468215402198,3763488852275532122107911188266,309521760077484973330575148,11419370043260391906642626300088876290858430274,1225160094821091143299876662651841023192900,696981374021653712680776631060793294466885,82219102023700651114921542552096072805009541967690,295012141214655439283826507,16949894967452760922329291900006122343737732943,252568654493521373645191966818897375060,26713858069393739001687,28883389355891336869634971273408346,130939343416618824950044408346765569883,3621195402294603612,327668424519518,261151591571659518334742367,1388501612712858176338544492915199796457315,29856974738309073029393002677153637,538787542871911,36602664210315654475625,3387150242710658358597712031597,85080734133488141592878647091749597039,15254164748946138554231537517637497,34831632655246777528187,332092512808828,433248119992189,20690286353790977679462890070585218,272040188702045547884982147,19797969280835569518417393873235846,1239255477883443223502585326254441831013345097211916283,3723878398533872701730648797181,308309292032646041974288383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 395525991220804011013021543549152924464821065221582589537375053405773513586063766676679241692656461803805447820686161003641798463682145777375540417986839355975418510306521785641646265566627190195833944607750346281184156216946655109975760758246930859369761863529456505182750822576536982405573926299346355177487204723910165073944420713328696050073662949563081607124468992004784253132149660734491705806952794423287819216503488163696671772579532279751378858874621884877588962651363647581060819561038886415609363622957825063177787162299782875653158117205490875251293799349920211669371546855041509754427401233038873747163635478316834063812296138200677171898547408102981485505362263000424881501934679487848338491094999002756400082903785700257713205609976543771053796185442071599467614402175373062096537083439184706351435591244046149659752623205479321615571854728781138143026933432686965119217601078600727570953712241951769259439906671154441309987106963133325172252340358928890009038718866161738087569391227464182242807348912215837492327572975424864242634712313783854359296218180904151105123460858855441521440628673591655199770495945224801069013036166493090823492761064628175178511332942831691022518490155027880200379061672164190509404888171509975330915811027945835317227466197485839605012731263605979317410852788504647240552253039023747675480233846281427684319932285467223131147428517307316797227668324318442073708398861945172437466707209690988817660100455747669553554835321718131304738805765144395888469357632378381843876269354969570714222338148939302790129279925399759319660742757501742300456132983060114175800579212144333195229249468444759044167834532775183511597983096429582843979187842745239445408231431434478745074653414852513367688625029970025542223634515520245692859348147728943902995199517318940903201408639730049912537101419024601715644294223089835201439541286224599730468639278565935831702309259827296565386772951394008106303254141868308945795826180119811428177740108120111408740376752747932766276975686058202783309899829447019833000813227736750607594609740004886585602003526620531580320792753232596076539618970607301321339535279881778414536812393608728791461157561204166794911852997584762504584313726923911456593080907188624422732384407690426785843759123370459614132587544980625320400053879010105841025439933006392889871375634777709503811477056909651879585788838527967495702932901870217214316067509150618169019773705753658444919868582486349122439292889550682233240525960013463473559400320798010923074877349867738514429208572109749026683545107031365291584061022038896389032727156036460517033283518725611880346886559925073006263443179472707103089766058061471527995564854007305112628424880748883473380357572149957606403649636407632914479443409314285087859463416282244862232034476742944614728538884018057182726609310598640518682934482906227141549476202168062)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4594096082678394893,6253303239392330488076480917829993223214878755970535796859,35569466310229545758877,11374605211345438536799784881523797038125429030,236971303337042981392003367,20284846005062992234127109546520873,464029343232298,464016995135787,36011575443127452578094,295006827147071980487455024,3909313615108518195,3909335605877944630,3909313611885719865,295010368921859365391839548,3909388382436471103,3909388382434505026,3909388385120891205,3909335605878337864,4017487970317316426,4017421996933460301,2720464469087760720,543190959206738,3909313615106945364,3909335605876371799,3549128999011889497,3549129003306856795,30108635455094245339485,30108635386924524417376,3549129003307250018,83566197795398374330358142514172913312764144028767914056364389,3693384928871461223,327677014585705,88400477173890885771300854975585988972,538792912630126,538787543921008,464029343166833,309521022117658833593446770,538793987551603,4197618765568029046,4197618765567111545,3332927621004276090,3909388381899207035,3909388382436077949,3909388378676408703,295010370038993982719668608,295010370147111172987040129,2436561007091605847881825431938,309521317409705596817256835,538793986896261,3549056431244456328,4269685152475918731,538792913154445,4269863279803904399,4269929250501570961,4269685155698979220,4197601170159841687,4197618762345886106,253900693057180352771142043,3404994012746494366,551988125053344,309521021829217316309447075,309521021829358071515525540,393660598137253,2792522055609627047,3404862071351161258,3404848875600490925,3404994012746756527,26861179837989486637491,340889142702516,2792563859868561845,2720464469087957431,2720363298985619898,297428516934245598341312955,3188794843964256701,1822441184408178196353467167168,3404994014356582851,4629973125887439302,3404994014357369289,4629964329794417100,4629973128034922958,2900529283439931857,2900529283439538644,2900529283439997399,2900458905568948698,2900458905568555484,1584749446703605406305039692256,2900458905031946723,3332927624225501669,3332804475701965286,3404862067592540648,3188689285478363626,3404862069740024301,3333066162691518959,2416674169685748197033971167730,3333066177724297716,3333066162690601462,3332927624226419193,26612115992504192394536138495111675,3441027209422123516,4629977526081434111]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 995774257238207287542235598123670287880989173124442086555185082874695658672900002889068087311349368341500941259870294625904331058462390070935687526389302280835443049417584691200910247211908580230508872506005767354727550511698798546646498091625068972697259598591285447377784045196337866617118017147685087121276194917274825471435264634245166351644104254445686183683746424720927371179927888965096363109516055919776330057022756310795390250610757142579488564325052799400372919561211040029006717321902101701013449857017474910625185194483364957977466748530489369280292894994338195706714966811183244774512972576174789598856148363244384193884513413046328341824498113480723524075828346030001057225159434595854761826013668937486045568618740480642720610949164081752143548990608478355021673481877027888422961832736735237513822808460932324571684132540105689092343805703786639034388377973983852175994750279890779609855329451216056109048900253761440433556918148480450423330210897163057783826896062622823475327813996015243270898148568059731276852611776406719809214467678486752494893704401178793604991218763084752614590398590343907999881130803477080314030710185337339197925459002699869000667388249571321173120562731570578757012387765573016482781133939096953497640138273327007988275420712664219184210449668608724358925385984929157841358229566651855643953404752512495673274829893124107957102033292057800603001920833431398133617823790292897644337735081927594549114612753036552697403657384894568407875468065725901142052607001571253359900625317137658369432171936774171648030652979517046916604186921752978278873584036587315304271339492882675560018448366131125668146928742595612860904382351522690966728527142071591100996008330467571934385656358247449683271110487750930137485360973623042154784083069300257786097630972304656918371979270276998080875265170218711313040893859041429293591520975949065428618523851154909650435117143778367412380925656734394219181235786231463390574567885524702078092637384488795069116527817717900461918437491053860662212186969754980667662608817918096569333112779443182923979790234421872925022932111933515477874088956221033914734802463957676830817735195605860461060173104831936643687585335303601434983692684758316403922098021020621480083905670680652131142465072484474610086482567252792920992745489478883705347005149007122304234722850666019387691358919842193074944292364897239659959230589103314433049224079832164802205118785630538432093664687980082941849669170988783925739316477413467748498480653792667039576744935888877824794574213523133303120090494129053820595265787562277096245952624249754313797786346144011416224441994092302233282454727063318883595043225374869136928112674824789135248766238428336229345234003729539664212786356065130006027217297129522105036707213862914167997952002685668147887685569626968836997560228860157265371834710252758144587172265640833680895570807753334404516738794654070650589317172518230637294403194289841411501963534078918146140131339390776994919434713407496481364354912208689221909671969286486929962834699587918887566458137194325787284016453195654387760206050884156642887490080116422167698546621581734410808836598762046652815870)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3404862071350637058,3404994014357565957,3404862071351423496,2900384138241257995,2900458905568817677,2900529274312995344,2900659049165959697,4017487970315481620,2792522048093434391,3441091004450419224,4017551756753842713,2720464454055375388,3296967015181267486,2792359320372523553,1862040760768021310176846819877,3441027207811510822,3440890868369666601,4629977527156748844,4629977527157010990,4629977526083007025,4629977527155175988,4629977523933950518,4629977523934999096,4017487967631127098,543192569819707,543192570933820,551988661924414,543220756853311,3441027209423041090,222465965343991384744145475,261155133346521670568653380,261155133526670053709984325,295005647204031185825706566,295005647204097173703242311,27747218096864454390344,295005056800169633320153673,130083280787847178787715108692435880935307416842828,37783111678449780798029,309521317409705588227322446,229723652944902799149249103,20771604159083880686265386021040722,309517479982482315373720147,309521907705524752689803860,309521907705524744099869269,309517775202445088764473942,309517775130387494726546007,37783219778036588032600,309521317301597208548684377,309521907741557939702280794,20771663611648759644268030440976988,309521907741557948292215389,18644816946061349412150711904674956044150125150,309513052187373504032682591,309513052259448690256654944,309513052259448694551622241,309513052259431098070610530,309512757039468324679856739,3404994008987873894,4269898481625084519,4630186451814724200,3404994011135357546,3404994011135881836,3405128185109557869,228505427822304283288056434,3405128180814590579,3404835679313474166,3404848875601015416,265987294922175630145368697,265991427100947726281355898,212794558642941571084333691,265991427100947728428839548,251482546378114711788466813,268409573888082164520530558,268409573888073368427508351,262354761052225871796810372,17525487604537522976166258582237830,34831632582670418064007,267204780931709796950389386,267204780931648221076173453,30108635455098540307087,552017923551888,552013628584593,552013628650130,4630252431102325395,4522135253719855764,4522100060757832341,552017923617430,285334240503034159461446295,4269929250501964440,4269929250499736218,4269929247280345756,516831403192989,4305958048057799327,295012584026615990945002144,4269658764196852387,4630221644776747684,4269863279804297894,4269685155697144488,4269924872050848425,4269863276582679211,4269863279802069677,4269863276580844207,4269911669321380528,286545526587043738820194996,4269924866682532533,286549955228785302863786680,4269775323435250361,286549955228785302861951676,286549955228758911361659583,4305962459794518720,3188794838594630339,2540322667446678212,3188794843963339462,2179001769039697793960267756233,2468265085219910347,3765255598414246606,3765220414042157776,3765255604856697555,2139341748600321390945778545367,3693261764239569625,2900458905031684828,24794892297952102757086,24794892297939217593056,24794892297952102494946,24795396701117885100772,24795396701105000198886,280502669871779273676960487,309520136601859309996356328,2540322671742038761,3693261792425685738,3693261792426210027,3693261768534930157,30107626648766975488751,3981522957050458864,2540126954376934131,30107626648766975095541,135596509685301224903184765609305322233,280502669871783687829598970,280501489100014571170837243,268413411711666180753928956,297427631382417280946877181,297428516934219210062246654,297428516826132819005354751,481642737185536,3981663682461053698,3981663689977639684,3981663682459218694,3981663689977246472,3981663689975411466,3945494130235159308,3945494157615641358,3945494157615575824,481642735612689,4017692487531311891,4017692479478248213,4017692487533146903,2535564777426914143719394915096,268409573888082166668014361,268409573779986977370616602,302259497161586142177211163,285332469507516692287599388,227304030166014491901702941,281713661005971689616749344,4143764709392560929,34386910944130993795877,214005550966207418919858984,33945342142012089971498,3134881389465744172,4215751927169659693,309520136673969689182352174,309520136673916904034284335,302267762383909433500447536,3711348761386595121,2576369085911151410,4017551754606359347,3441091002302935860,3152834207538492214,3729294959841915703,4017542958513337144,3188924607005864761,2416695927988831702742238638906,23761586234516103377723,267204780931709796948554558,228496573277049315358847811,228505427714204695943623496,32173914188804359369548,19797870205722967851824703669187406,30506893262559937046592414670402384,262354761052225875018036053,262351219097215336421569370,538793986372443,3981454772028715869,3981632903649833823,4629973128036496226,3981454775249941347,3981454775251776358,538793985323879,262354761052225875019608940,32174922995128408388463,262354761052221473750299508,262354760872077488655479673,180149575989614603318113150,538792911582080,538783247905665,4630239227298984834,4413934498418930563,327677015372677,327677014455175,327661982069641,393665163965322,340888605832075,3981659298641621900,464033908142989,3981632903651668879,3981393199377560465,267204779508510738827096981,3981632892912415639,3981659301863240600,4630186459329999769,3981632903652062107,3981632896133641117,4017696910007612318,3981632896135476128,3909584125302158241,3909309213839209380,3909335605341074343,3909557720916964264,3909388385120826283,3909388385120433070,3909388381897634737,464035518755762,3981659314748142515,4629946733313405878,4629973121592472504,4629977519638983611,4629964329795466174,4629964325499450305,4629973125888488388,4629973128035972037,3909335605339501511,3909335602118276041,3909388385118860236,3765255604858532815,3765464512067810257,3765460114021299155,4017688098882204628,3765460118317052886,3765460114019464152,4197792511221314521,4197726519855428571,4197862859297272797,4269924863460914142,4630212847609852895,4197862857149395937,4197862859296879587,4197862853927252965,4197726517707551719,4197726519855035369,4197726514485408747,4197832090420261868,4197792495115187181,4197814485347742702,4197862859295962096,4197726519854117874,4630212839019918323,4269924875272467444,4305962474826904565,4197788097068676086,4197788104585786359,4305953663701496824,4450068862515033081,543207871755258,543207871951867,4450046872281363452,543220755543037,543207870641150,4630243625345496063]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22310320522070672173231072685262921673600085982752875021631254661620506090141726862998105839606575732734368514707533025310015387450117360932050899366167035494156563855868252582207994410502510810988657659386323750687439673726074617157746431950792020326409114645497013443546118241916106058016540793006421213190502567147687699717980556659550906833088629917350783963861993446171762123587853900872535744113795910193458793361586755613277720040383194309198613355507136864084527308107294663795697015194268322233441107332892430330333781252445867548792413489277194429483946986720592814319617854907273988978096885609195634759270721710485688145309612250715615950257482163691160241936316761507720903049792116907301745949654381032422006515888641282236053832680192830165887635062185930239948393444378971012610529269098587104450529375143375049001954524835169115254461798692388696412994138650147075150034406520428805846272042968895513848086426521733336570575573420964214049646868308794085127910400523983926538073798329302380774031010759046229452416472724341479374390892706234265397020138375005118540616721255217348281006416174070333568684804919536324774677911978482290534542640906324335882045490604228506154689707051324120984772859940796943228556337536903890069441168037556170258370843021420435178628181903173444207250134125531221549485925767156279793906668629426709273598212291222469104198451856048487917485150158301483521358806545930915793406715988502482355935298493618756602161496204340665892773965631925674620537238854631913294046903730032933321709453365550209129694191972674531031773227577416049564392395196476086959308832027469081087687138456342872605759323339884578289466807673064483091740630322845121740352092493936373511124502048767896335996868350189295873531225435822298846129863533873984685502673008762199349831499125701894531177000533608700020002058545627637144268961828291624408092506184707904894995086155143579804151252201953308478611526619968132660985309929862779768917221739478735738506625562683731558602781841995433397162410691549951259096320591533064208616281876237468671444420291064102739626179130237729170709380323970189347154112357105112687870334090555308110022300803345643607220292426195974665628394878855693199643953784156402146172659244535495428210514442169137247030304495860071666678652307065860242764551993550383393728543238109073818747893962083566168747078021705302290680607305121023086679117533587491958403987260640347548261807376147140135481644285822347658100222704110081243559228462623986800595422341782752803183601664053790437916364746364713427162577001890479514059382546577034411268593282656985835846292913892864365868297039474927181165422417381937859545371766837503259058024279403924360948217545672115728751412276617872755903118608115173666230515754124831245842790303718136184628243669957076210546207515155748627414375102259021801015233484344885147171606288669211038399199016948273899346292787274543222446107577668540421757058761851301670798253666940478542836731044686578390159037067651510747943706743051512346172843062275557152256146524046185533297591308079462993224001787574931567434574087868313957036505505784663292577980119609726974151257469075706333084845048424790816898390147645501381891167841582050453723597388511837981576211212359008957170760300601404051368591529739084811280014878617605871407252856717093782138499214897155831520180060695600207113578417298342550981881721749570427036878382857483586048198250843577249196481331175230649511684919361688024139687194636238779695902523211991839638746351325128144002523486535050141424689990229404965548761611806251052403756096205873901327362462477716961379597850784148353090230823353344507991222637845386997920433106182557470639548681411710525805443046456370599897048945025794532339357288043183327456218163734704073611357548151539237688114912285800672700269825482473532527497621784057397033388016410366)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [543220756657152,393666774578177,310712679785004512639497222,310712679785004508343481355,310712679784986916157436944,4630177654647829521,3441165780369028114,3333035391397409812,3333035376365024278,3333035391398720536,3333035376365941786,4630107283754333211,265991427100934532141823004,265991426992848141084931101,285334240503047353600979998,2476107382894164710101504373794,3405110588628546595,2900529283439801380,2900379739120743463,2900384137167254570,2900458903957943341,3441156977833554990,4017564951967118383,4017564950893376560,3441104198589953073,3296967015181071411,3296966987800654901,2468265085220172854,2468130931916420153,3693384924576101435,3693384928871068733,3693384937729438782,393660597941311,3224940212033041472,402469310051393,3333057393710478402,402469307429955,402469307626564,309520136673969680592417861,287759176700890805498819654,309519841453954130643530823,508035310171208,3765460118316266570,302267467199971058545210443,37783183744840985621580,3188911412866331725,2972668238117614670,3080825021809439823,3044796200899720272,2972668251002778706,3044796222643254355,3044796222644827220,3044796213784884310,2972595670350181464,2337513710559445538330243380314,288967806904151114130175068,4215751927169201245,288967807336567059718386782,252695900208876776013214817,3044734633616618595,3188920201175381093,3044734620731454567,3188920188288906345,3188920188289823851,3765464505623524461,3765464516363564143,3765464512065975409,3765398552374162546,4305900887143363699,4269872090124399732,4017688111767106677,3765398553447904374,4017666091199181944,4017666091201016954,4017688109082424443,4017666099254080637,4017666088514827391,4017666099252245633,4017630922664785026,3585298547746288771,3188858635233539204,144901349133823219849134191889670354056,3188933395314914442,4630120477893866635,3441156982128522380,3188933382428439694,3188924613448316047,3188933382429357201,3441165778221544594,3441152570391803028,3441152553748608150,3441152570390688920,3441152553747690650,3729418120178447516,4161781306925266077,4161763684406015135,4161781306925724832,35274102256442300445857,3441134978205758627,3441134961561646245,4305931677227496614,3441134961562563752,4305949251964777642,4305949273708508331,4305958076243981484,4305826106662466733,4305896475406644399,12982267467400806311717228552008881,278081128469113808173675700,297427630913880183925650614,14442541505098924770530442886296761,288960574339203587943445693,261158970269240612908381376,1862017788374426322114429465795,1916636463795692325614072309806430837290180,309521021829217317921043655,2535586537648440792181857596618,227302258882196275537261773,261155132968157723046753486,279293744088092273029690576,34388009956585591944402,19797097653767791632988659221411028,20284826289905448847676945359844566,12982267460147251430062648569312472,222468621639056402794034395,8656304124435110795894499338325936750642453065284766643420,227299897410698060177749216,227304324917506126621848803,15416216021622506637667300021318891,253896560878381844193490158,253896560878381844193555697,261153657138559822728279285,295011993460532464421450999,178940503226575527728788731,215210638998255837792580863,222468621639056406016046338,2139341748600753815682359768326,261155132806010540784629002,2139339328978659500904604513550,261148049256180663871878418,1584749446704686358186202903830,27303343091059478246680,280502668286327467560154396,89161457982718273548535276255307956977545301996831,2139339328387931393361793922340,24352170440183073256742,17526062023222714032383129681835304,261158970233207414619780395,295012731600467404611925293,2139414284445511014554293712177,16949764288381195541269676174256161663643825462,227305210361248067991778617,261149820359863701973775677,261156904197888751336830272,14929438187508089520926071361910083,2535596211121753634608466638150,4413712368079189319,4413712368079189320,2535562341126368820440664421711,295009779653006064391697745,17525249891035612668156840597665108,19960307770096206695849335431411030,157531448378707594580531146764794869080,267204928253599367701542235,230923428044288049797870940,32470161141624292914526,295010370038774063212279137,19797810808792143845019493331154276,261158969818808070590870885,28041321078955369510249,287757109908769475543446892,20771623968550035493797628031808878,2535598631334360073257549313392,2535603468218824695829374121329,20771663611648611601989458031818099,8386082041767930301166451344086930461531714938,261146573588835516111664511,193440528647535644902176132,295010368723722972020094343,32468071220708540953995,170161468177813165923924059079623652751,288967954964510066754925968,170161143768267149908631502665356948884,2367204931050850553443844568469,35273904049691459270038,295005056259511152869815703,3441027209422124441,295010370146974803480032667,18466410983133816078737676939191716969706042781,2139382852079269301783479727521,2476109802223452991498623006116,309517774391616823043765671,2079954477524385385892320916906,93547256490386307483084719099569709581601152841132,34536322565486465267118,34536232504485276038576,11419342826653051267887532238575831983011673529,709457110850014017378176800633736704932205871294461385,34977260795473318557131,1290433157317732867077861960576318361449933,2178967919116730649118830900689,261147459050506075830662611,4522067079435597268,34684058707055683253720,2535552680641041085551486449116,2139382852079341359376980784607,265991427100947724402308576,106348949735820329192693754849093498343,2436527156282906741717714351596,2792522048093435374,1916577303738099044098046678018667691587055,2535567196014765604528758207987,2178953410826303723212551108087,478950532773607810170098505739565232430281708613547515,1393962748205616195613820747478534190675455]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 41662037012051544686191939368510948186374322139275595995364839811112802356977709516080177580832604028723482143943890056486585224618477636914364644086582894952899333787301280811043989391745846497907242218363446693969053345582825985683613415402314396493974490395707587269977672860250363552390570857613579714531724158976358939910446259317827711901522686020763786386187129751985681927169750065451701435428679712192560554514406641025710837279694154920649326183299835853433827256291621935889641701608251074384608135915407982057940402837269338739064068626068024117088439814960861961460497066959507075817218600638996376362687230967612561240329349400414180749515726414000772080843085075162451276795677052856362436587874713198296522063406002805892429569457409139745432600011937563136368042699251236178752342321315636527720834075812985386300534587045780734516282642111305550516150792142869219314886927205276689491618282662948830761145549689456925431827929387898643485942322114819963771506861719473390823105142218034436840392489371565796814501412453388675075312394715998830622460019064387181993151214309182216202839489568819870646399816172070503693393806161772927085294278942836275807765002970741688470593679082623663073751369122927981966449607501066855059273998306263158671445620612049719206489351482482387739410706743318717110274330746631661920225111757622629024854622537824138521754120284873928543193615379812053622015095342152166648312417575696934187085058369583704460306907587973353713817867867710693566434511040868673046908989774891309452212462139968964129231810777222372418833280820398201569291338474557417429618415570437857738348109497168792071862336884485900888634719801360910944774512171871135387230084743292152335985197314756233099610026109208993661503734046720584556182213561849203679010305995303752675593353004856220039288506260137089783507008408703679984007325406320880955169701466660912912644201614016885354692773854499438770220816191583587184293458537753982859820380049661900562598636478926475714782709872547870722192315374189092849582640930031152088099697868937915545815087846168227466247651743476337133390344432427035170412914999752948127462118911141941868214925479269219857249201196336371836271848818274231232482005265782206799026634270938909596021054658067132365427051608736482879779525189239557949120109250198965183613296445722607891556138457602856707353082743350718087669810099204351136422952580598203079905813079282266622894984329278026591123461818668611716675700807281828183764106610308613580113485527712495168571608465515051448332510784353310372137311891981660508189446770207806675957640886303122057101193851002163280161650172589414727232073428463443848315056089988949916411467353372270618692824357087150824035934831343610853036984937393656124576115101482172184566142372670556590924430156005827898048675418362281597058942682355706310218228328532282643700529734686705079221805921467127462926314401071223973614497072502627073089216196606894877380788930675085230401321909718042103438899906806904462821694066759366368991489897344949338529880288581029199019950323158533031359726433796911362417870140451638290457070569171667591089632632690767519242517798428677179396685216101619847158854568302922656520846326513622545667304772583322040331571107508279696480888582971074566038728402203276923850459046099552163686041558018285463717198382282573045300963062597497936800048679629883578700909322532622142705632222704195962801459857744444940526493791661797956549769573879482660827558240836848215522545764483938582747327137337367997058080062528539626955681523754186452361324875424801534119934)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4449939106989618688,298632867258570470497596931,20771623995146403237001125813040646,20771663582629964478425108410545672,309521021757291681923479049,2535603467923100116571523134988,2535603467923172352289665988110,295005055701117575633974806,2198842661361722366229431203354,20771604179638571621174652308567581,163513948826649093879038051512514000416,2535523666421370264075031688740,37044827386399963756071,15165454163532204073131578925150573191020295722,309517479982480116350465579,4269801719767414316,35273453658931121894958,309516888839801699788666417,11419157641256910635331256729845535405489927732,1176079669838015199671545223708551338407479,78929295988545639186790404301720080287332014241338,16949894967448704271987055250708890649181697596,24351954225629182441021,261155133094205713235588674,19797969277208054009418049148827205,1176099609231586864968974249574314427954760,3441027209422124618,33945288105411483809356,1176099609231775031854945627376099094836822,140240369009502604814549330326519428695,332092513105496,28558900509164714133691707377104473,233958488471912458624851263858265601628,29856974723800044570442618959869533,281706577618392367849551454,2535598631332954807236491753057,28558900509164714169729300489090658,35274372424055123097188,285332469507463889959433829,1938474340883302670392034583190332042950248,2297877871589615669211180840553,2079954476638653215677201790570,1862244444553102835293899584075640397411950,28558900509164714133691718383449711,3367337155829680722555200910961,93546721076488264604156801840809511795058824623746,2535530923371389792445954537091,696981374021505145368362236227499430131334,2535528505667036074293286876807,3783433712218764044866278078088,227310239112514594129811491924424210058,696981374021534855929304634939154931463829,2254113484646101083546334440602290145605273,28558900489821163078019504096720538,28558900489821163078004110933931675,227302996751809671010334365,309517479045548845933934239,2535530924107241687664913036961,19628362629503024772774,1393962748367885433997987246779476648933088,4282091565149067209180603655702532426693752771,10304702164991035805320445764057032,1862040760769246302469631129546,4610297392550742076926777088740142211778623075999432193997,19148912316904749350100104012773326,295012730825764712262678480,253228318989209752806616308317693294550,1862077027363117149589393520603,227304325025605711818471389,1307410975825811763841018509284,562767287681946225236836034878582276557763715895277547,3268315252937081563728144906220,2079954477524385385907353499629,1143462081718740304880207864825944119778900314371799023,12750157982119837241348612786689399933797164758014403823687111212772128199978773264382,2535528505667324441010491045887]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4599006206336858982239461685593571953366625654163450188106121873129816057986727383739962154631150618440821068879092943579780120150239541372779162353382654425397913181399372748285179850510019366117099863612247363999266940812153697395607895228680534788265050710415752426166707962980058688824024113672374168658749313225089219609032571416475029649991580065789847941324826885917028944741248027347625544422670973111082550690186919545952297357339892045016663805239374053416124103913479233156584350799053437170387270865034813231658141119460345772227548373357833501384089428099245077346406719586115789850240843610953602308079553371887811179305481444638306660567940955673899960320820078675581034192910805693172715481997755288356156410628041447338355560514829062607427038196526285919030583895547463754385395987068006538612695032028343891650659512686328448513449874839394372998502836423624317137458807230016339544587545394509678198626854613752307401639284405445361582901260731830949296066568160765671809855644719570196179294806295628372170712061945075614514326454052172272104165308130009219240138088998137035484651370909826875515832174136521372482438005204859136485516830884539067049251104285445225475218821787819055519841247475773160202475902360193661493918097300009883075803286354680776113371846657013261977320352881110775001599761186260272613875806472308461234602758036388897510370423164319877582047166416829479536911966498039076699778908361938858614480227711620623306336661525471258537660477746061880161612154462413064408065903364870967479605053854112432781573311275428735230911593836407698878712842638205262423578725178963979643082926646262259260040885048756947435597724047459583966396995149331632831021850108337751251103140548002286071684151698747492800552640170320735921713895951844638416434258560086874735762856340592608646057545281801836262765585673688439765016079464756701392617016296930598952551539523178338498942110253318078668574494535139190206951986801448409371290079711376069355502114809886990207496995202627748452211297694840662816439800308113415322621851047497056273660805947293994335193360426943896227269623930179930159975053798437811239100053681585629812057538312728701965024479409139849637778298779747521652297568729959514781142276434024771494422870544801200519828276313296681702030767185295515130398441918756764940257068458632540624143206120232047295143980174458363510575943116289578419236904076280667149761867243207867691191171687953438999664786921657477317011577282012134705566703260526106589297459404215254731404830622225131378768165372035669521349407944970043146053881795110366017866324953884436314283054888911675776495964344436154930545314505605040438920433475155418691014773439815207990317754777635856670257940584036425691758680070253666213906568433815015372080835196261501466939114377486384184234925106656995950489086128975797129264012260944998431298412979002226902318929369500618738246326275435114601616813788278426473309829203304450786505904554368313736388557096265693416031381260686926210082482457294509845516286)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [215211524946524076824803365,2535528504486444589916928030758,2535528504485831964019036928039,2179001769039679858728206481473,348487031187566005745747354047017545513034,267203747914057069894875212,9087321781888836123760673639512152,2436553755900015486608018258009,178940502614072778361288800,37887460525019159251756036886896982121,122302606976210525231227183333777127532,62868275123024976572201072,3763492480381300654491941320818,128623563351684304423847698988058668094094846769270,2416686253778423729694073829496,4209121874843481996410426243193,5002556376946000352811540720803510617968274504895884703873,85080896402660028639841881043818788996,3525789856442185996880531568774,114633652359,297427631382437072156178569,2476107376105762890976389380234,2476175091301586310109243390091,166173459780890634394043350048433977486,3585247971820222607,303463109778391991545772177,309521907561303985727092889,288967364398536516628854945,278081128271184132114954402,85080409585234804917150802399112738992,106350248047708567896282029534594480308,2535528505667036210634339334358,80753496706166171644675327202280290749258529913224,661566994008027536322992908409903995159895176674818462,6277832133989116683025033822197521852246568440749545109933,20365975771641299059039754670258608,170160980676984584779034500592588044724,16876549540894263308899413710617013,26947599393363873813593046565256288392500364453122412194182236675072866757,3397062224620361103849827088838,6735522032657550489215601618445222970928085451,3464754697250837101217389992034615392645255230029840951136918933551571,295012731618618142563154388,2416744297862549735053052787159,297427631166138928536861144,102821968345,5983425363212572354312687818856997450383815916203551767023,231611125831340168624248987802496320912063888359989997115266804760678501202430,4060585995976298829747195689471]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2963828650684370510031191573385148605243778478307837524384550728305444836507342841385153628648802195385221590273495315937908655101484712277593287932517466262086946762258171745408272633912674860701261512444684608943491874693248464681527210571761177035287618458622641292494732394192756029620955223530815374069920824208636176301242885629507786818388466938315002449071894856242303775043738633642763352485407849461193313632705078519153553062147097251096180068374326139850503800884711516587436804009907690195714496198935457057924839048249038623070435207676727809902895325941885106380747983281506522490780611657622161281774882947194940539148688424877391748790364709338720472412240530948070367420931382769216763232048327508166825780314073076769033768776421787615424230407096730318337199106310763188784354769968539068442132256422292131270469316728671917371440941181448545220162836405590365219854217717961242533566509713889655808300502622074684806370368649984298968554593320872820283473639845821880894857598917245209560756514065890869580781584031862201310182588265361803991158823035418078175021766379421326194251635391044639351513778585142409234268101819496101626156209183118465817554754040276324656365239023144614367427664316096498343336795338499787668558705501152713807274995325343468703544249428652378692086588973730837557824971141744208810988159045745174437866373163718768467694711376109788574697930772994904357578315124554339766991013584295750119639688430421285119355198115407534996308277682381193800968499726116515492894971426180181085595470186182506539574983444587522965666807857474858823317096174264774875887048941170142353849432730584933280219368498398113586218819368265395657597940133703412799786912413294734850044334087259984898167438430164110121556868508363292760749406230807010674156069073857969700717302961607160498355723674112133342451596635951899528257726532745935394520428886031703474451459289406141495849269841276376992705532036201021141611112449999984627294510954602228519388003593865488320788656477078429023965590808060864126728529306475390222567737239919477874846227487161654858974511191884846433514618714184516652530228196914047315662775105340981991826226927703561440670029704482455041898617548983744110876226220953717913137777937493339293159207571019417597159240884327108398429973006097881946950364521190939657719336711712097099402130550216984271853681539613935933015923290658921722422797595761894559005718258929932480422794508163663395874642905687004220275965134689878686849191627472634681278301768955213555852101206399554554867463045879594925220165926736033821857235195053660643955799174428985689300690140263068668192092166832647173796995424971501309207669879592945642301035686270521108301363600316483506297060786433069138451468286980673084874462974669031993687854905999643104906215731436520834409672127130318159765598456329534268746873475185622508850797472398998497462373774982519741732506635426343071984699608)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [99064265418,3496097430124626995241842916043,261155131941134673973361358,250273620558495683493509840,2535528504485741876639500745427,309521906696472113339316948,26122913731888301882070,675158103431587685582816018276339647920861,227297536119247087384541919,282921259344760264836659944,253228318989209753544558128860113287930,309512757039433114537933618,1624356273226525499034433764147,58465998150304743503586455352922820138746285013820,1465880602580131108274844875583,1053649150298885521412652913815288491067893018866236310,5040316901899108316747730306013671542516497372,15416493375809273989673173392964573,1862006906713001397262152907742,5932346709840333242409159036919606002755714047]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 832488810690225891017460604295382744720193371168916513230784752877347017116843365033299308729162746256323967327798798595676019529120197151056835612954041444847485936771446256815339740172183290691897196887999996282253734715519761276081475843925011224545171268582461383814325969163473700135089770685826512270784340337787941113758450810635640294930194729406293041721744266094036369937155923060587262746032270568050408441392163776647239012867687190993843245148294781197285199274658651995822622361768210549817746309493633036880387739781796720026189310240742035786150845488697661454763045317526551367256370327184093833578381083151753799304663399901374911279466019648032600625754458307725010437156842644550282600443655709162307821138275267301903660603112889001355584806881684134651313787131643058598766525408617080498980172293672831975286864200778985592641383879195865246977526355892605190232150688776652077040178287558616818008831826640377618903812342218641481204171888159243309208175784698971250423183112127772283731683082724568179348148659301693912925100810299857524234976563859692013687216652416730019835065572575503760786855067997958326941113014709787810775877758950929255168060179962200448425732740426575402362441246020528278725200885745282538313227466240772543066695389261987299915108532134456825780914115268978591370923882906623753216559725497611195120980406672416898353226349247252280269650222133011991679111795453824730494608911372652193957976601281261026096009665156213595219369982017152753464244177533689912886618277894694851527837252032388570052708113889311227434300342499200974386418673591793354251759375467452236683204744799183112092259772082940404176555967273785779574333208044307048487918648129677694313670025984453841238195476465822638320539038460179785964590714328500142028586717307208925510499383802099794067645344394588460265010190596745436963575600467062499420780412374760698437885779615585003658454999800674880051311492445716133002238992349722566143635729213962885192168274770148314244446094606748801895476125181786393426274523828939897618284896409318712647570181475334121217850145772314173637736940214303567205924025616595933430689511254750370633008250727653307184258292002118083243528104445871493236306189728750374906554447460530607413552715678194979278057425427643969107651244838571115584445348617673124490992598897074276901337118399455829971022446487641708318140151791448069648147618533518983174246565616106829662717844115134648802918945775930256669185397693818713841436594225371224115691245125137807582541464930270367241379224958068859284292730916973065715501423609243404825836775064217416306625599748951706308099363541854183226050501217204713685837973090835201556236445051093647737027952416928238529032575055250474164741297592994069181793557172741522538870642923906577785097639795458402026748)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [348487031187486760657976395141842164923444,2297853678904484611162687847478,5620441195982423022256915279509802869737012279,295009779274655323624324152,309516889110017677432470585,261155132914114527249054778,297427630913871382464183356,2069039090078490595482028491952406785702976,5754272905713696385602197133959972303593946180,67234963367351923010837803572687719723399876066379,27155877354625513438287,7700101748240321113624198999020019234111940217122702572625,37887460445774071480797131711516392531,233955243335930953367348563525986171992,1862084287411306759111644626012,233957190397717168468999838625325595741,26774038560525118978765806822112351,1862084287411919125514053172379,1862084287410189730055487110300,3138925047558015598277786728940504813259919514117905464593,17850540996659252407963183596748051,146231631844632595875175642670782004515,282921554708838226303335770,1181540140797964283257385003646131569835361,19229903306032594525466783772097929,135591316833763334302910345939595607464,80427056746302973590760540080161865135,231608475156271392210470640071001997693628046951626685670730539396568476433919]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1690883159763718153792876064746253019084603779508994172134026093843806265803746893465810115860589240037365100784772927557083930367565329443415668012586797133828418896196214308403021263575294653009923829640680062310719890378140287503522487020160153806067407846821071964976915605754849720718334559842696038831228921986974508563310656145983654787805702113535170181804130702168553791028898013457862393128918408920144371328418519717810587704631162902535460392237573454471424258462083968012646740515565507732083478858821937148958919470240310054609941513049088157692402290362439912289693826567511679310462493670595616270431334557437692387181262662982793146242675576197812044552638453176434077967554490731711676747211426435426776983635607078802668026582925577925286850127938815386241245273847222017304650772688321099428382297410850525059311657246929338732092907057805756203889925929821693191431381938174959147177641668804749162816034309876477556981763869795154090453306899723635176157684976637537386104088820673011206974733246504341447993952153206903081313363329050673050141074547516072963630089706769218513638786491989903511219168757896172675236355069502740974985498146482384913958824298564222057488905584650829561981201889438119412026669164683709771077602415533515102149569562643636877884324594173839701352809071486974385040578022628331358410942782097601710011994404455695247649817517663061564026564324994530813535929876541478982991980365806972526187535243190718772325488281471055665872637232672005168170980647016299814563686107523289857692402466662927918146396779646515810383071365583183939151523560009528221449195618257377705397419720155218467753708722802461570075702638800063012430042106031277998913252149305369263800141695186255304162583299007977566183425225979182293869048628176422143676462030787941375745537155762604516681693296490281378860341802730807345844482152121859441689874929730333186897424627963854163271762097800333423742870817081982221798989821853343457451366177585370938130569309832382684721842732030553077558950943778797600075903328427266190786831168505230997088720537513562133004143923891902881083389884611432943069668890809294307416048715954051646800357564376687711280438036873905990714173772487648615184031225294517892911658980145372872800173415211890529947600170585986033028783507734969744709737259670520540009887257273997621689553598173414238273455314713569520931271289715797405517284344631634810408591728397687999137434529603006560831091114912819111847344002218415633750655156676664300926577994969271755178216117939952610432143200552923686431541617078322996850623713295004611489763619034399459943460813549804240560279677304988715068646382975998055631174410355936262489635673828670877866793215319166086336095994671433894967956522431306175873306155391300113142412059990458704672233005542210988964442850156818473561047028460839600102795003185950975693898849896946)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1023675710514405512932405553099498145332748,27747218061667197402681,20770772142470139824442782507384443,20771009875323865203289465878888061,288959394504172196780883582,2367161405736433252528250470015,30506011840789780536712614140755703,20771505126306263556753721259867898,309521317247553995839913725,1290506929471498934744806764433229389152000,309521907597321788165472002,29856974733472189069180194777513737,3644784427818549221701916835594,134469569977220532463045815274796621343597138558735,469077976774987722344513296,309521316905196859665039140,2436547709794907636436384300837,27586226269962689858565979925823327,236621487644028318372981568469512667048,29075095441968912056233,162184964378315542895138662998074638250,287376532241487942490702183067085843430333575852081145,227305210901653616742776827,222460799715027451334508542,5709671410667826194044822739163476548335878143]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 11567166849064850472175405987469946043518928272589978431655548492063871250104323563840516466183096446784712148750724823710852385666751928444110010090157228032207709117900876562937457668208884698015268401554195916140915724615902542610277922120423431692365410265407665779790841926869683708557542025321087402731678036375490716293734077352313702689793400832732408218679008653806651130543714331756336071662521996965720481200955355419839977879909392950185260502565032310100361290920580677533584783126754906944660627433835759941616135908752962290694746097904616813890040026687665318056485551172025088016179849121354834304738403272860799758262263804472909608767901329165542901808471981642683975137481177463892886599529694083202377278999920471343609878357557977128776927654462131850945949338316580979546035442743838391770399394837647417292892421403166371514186790624144801005821731123914651601293531344730976360779090953502686372924319547760744089862127971102279416855886340118068801620406172560481486735359514708825371262008774518274015904240655882489493059554362292667002681073043492635042775534450755643951788325121414998468529087653910681587384066188063604262238707426197215500563742753392889589513756943618101665447604619280802747428844823766904775462570296324807824059680123630014376237991567115769682000504210291270860527269546178395177592130225788757198834042556030461001766828958239187246434828936789991698059060518024709813795521534212244251660637193992338384385024949164000101261826486018316433805515297640409397927721554100642584101441389932160669301157976307373455499569428060501440581405800748909299641680442329442118028284939398189477549633536401625043899784788084915430437146979027275195065052779745777216319492912567622078720863929106744979420439304534445041590260999285573980746283965494753916390902765424400998104144881442241233976422171073238440919108623347216732708330070949582036654029052729888661617878422599197744016868793551224261549917656788287637220826733832919393833176670549024455632015808012328473446283315725993252821209522415978769583596702491842761043557387064280497107342361091343287687131192167786964159118674710326765907304009187967415573805117655931246133659553140289786257099410065582934465704864480688011310859336072317810812922788964047026286035882393046324152357111141973245278440193484066107325634938391735158134715561231967567401210116993945722236545186047891686586410181151019424683417430745790901916304963114565362457621647948807544131033926658887347827545516668448503439041567912106503977906190478972750280756827273658950980303680256807894991212408977051491938260182825530274743834379063464272623900134613056880865567733342065319661380746795680822003967174463417803624327068934341347326181584474240635083259232132415662882294847995631977323460822126923357323378861245474131220843285810116729589262824205645349)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [309521317193286483294437468,302804980937319702625919282609285642430362726347250740733646946475,694457719233811179777962012922252533239628869246140602,84775302320069925134352934378095560781051101757639,694479276606012826699889041963021801835941771682300107,11419310128965630645646246873645971821849362677,11419342833296431888207259369224198602514120950,34643504541972847946087474830393630,359212260719576482726249699964756586412461972204437895,1393960087964307098277453822588628918387083,170161467454786049934808116672653574546,20771663597138697861373962836722070,34536322565486463107480,170161468227340440968850270882579366298,170159196122080137613480484889288032669,275401352263938445411899168354863647763565598996578718,30830530401702795198805484865241504,15254711613433409667950555734681334850286993826,178940502614059584221757918,309386998651578256122395144192201695396949496953348436253315580415]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 25187335801708106777063984531696616984254800044085918048486788823591209612464862329071422652749206761284765486667688678213959952961127596821048728379181827867595420753607457195770829854691251987924309604826006805492647043180935184957806081618337453067616677792133216026537262797216555738778149416717480748674159097850866729760093179806312149822800196323468764785150512585264215961212408363023909349613818442757547150044839236053913321620950532674369564020752705580441537839102076666301478972287734100482477034600696826382223061543973628042257353561415174707638024596042239787555100571856352503920281521534708032328080013379633146486561256565322027603547417840184096581877342308159592602511266417248369987748898829353881177273972314978501726577816007355095682761281568132975052408243630850669250484022658667257887692926533808025140787584897339903208265503443053171848095258637081564043353832917230340479282996861835505801587492498308555394595785528093871082971732796262542921022051228175960405681120508365139353406369073355024176963782881446899576207607611113898759465623932230042654346002757418211438106141128997050690366104819149993803023672607466170146249247125654644029458565115376918090495606480681440090219615635145544800270717797281864104095399656918402843823222358100571037741787851424847206574686356265223579926587730310167204600244535589041748383633542473923245754949521289521031040745861767016820423391042112214731256951020203368473902611685985748390390952209962016845379545884366850732842264364157621297625884638573044805588493883036925636733918350799927521998991992365427249231197078828228296445678720219399388996882780205063304038065521272019830829511271221459918700816472954265985901333637599476353158976642655527001237768138101790891914763160937639431484357075184377709256166124475019935215482260149599095785474267078508838969247885268656735554062448537944424245376019139591502837711526016772418145053244144639815208594311494488237254233466706668562407763508334611737820616428836864827520827614470899518885146195195875064453203142322080992921686072868749752101378685926606881139170125754789262360354030928900495742837557151271045517713654047000272124730573689844817103013959071230169777110968981843265575297928559932009709807226892123327778743891985130578904633855233794506532878213405449902016962903897333131162666820586651422538742761524797097359628861189760938983566951165217564083921513040947575646680339373728412509671241352901388846919804588847309949632167980638417479799092273382213692900169076058602844650996600105049030092544440845665574083287812455513747428610537989328846830660680558788803553286513138212338519316998033673202087080022170541966724742032712264214253188112845086193169206454676950211707351160384439225338603428695456420834791708134679194715058413098381888973057964591992888531276759737191285270400686097516)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [27746569437756197061143,33618329133781548512115476402871501819990442656280,11419310161540560920952526444180803385414959657,1143432118660357444349727765742275932859284320897417869,10061125052635147214813601842741906,696978715322273232442685178436080498786964,17850105091843567815125831564968609,309513052259395887928230562,680631866995914133150873128832839021380275,265987294922151439010513600,691536856232048346562072438830242864874179,30830520495764186554722439661011661,162184964378315543928678748691175359217,170160332115212391907878313500628927305,28964152526570973050110250131800906,2476148492572930182280358282135,10304662541237633958188501883732893,4060590835221856577763650651039,3763491271455481086040643912609,29074789135630457389999,30507051718885703751330304679920594,29074608980639240209363,46406468460426949046397718689138978241979852407787,1393962748367875472442148667154574142260208,866419994674161,15543204033795847838094551802957745078196034116770786719959746551481173429488250405887]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 54231959349842133480046474733614235655088580485760845287844803026232771474903066341972567058396312246160188330486793768290372136473999294090802892091325806513260216024961920400701071048172746614162534758232022027707389637945862378649521411498866751425826195759236737434521242350584569650535760250560747985161818119710805578350933814373619489241388761732760542281120625777018754742248464945302329756142409225089849709061649189590252516211872823071326170063689100035899683719404726669373079501845889363476671716798046678857750312685797028791694741994710174597264704516164458983880536375491350552304378651924621279709414526758837927994993773300138846034562976858100093993006188802529691646562404975961868468836759776335743044612188586704099149879247144104040423216151349720480378390845102231045542577469623805408032536234242893575188050347048751984748968905409249585602757619163786385473946859567788039140611211743701213269210922693080953960765432290854887221741294938866821531350377917717610972840617533273455316984658411164341751313082809586892931769775353706813626504414702595769503746340561143761414342487306275927864319012768815422901977525652558651244011418057876822230053463445480140696025926584555579631921809324237483292087750367324682177685106730035877684142241632096451543934698216885127355268494985386538885670494492280816419167827229284482990744612980561414593331819710708868154283877836868722848212905377260231845571696341385641900592639466860303866306968221834983376396076128960088370825949707394770424292927531152317724764446083168135754151646340932139635376058112447615495517610033172528943991325715869908669995474594431897612891373890681736839330145652112678622188762517711268423695938183815676115141075262141914384510459410977015460408606855115672159618511989952404654912236331130112079714712307962220171559138133948360626108436902547588846026554722431596543916442707224185071581280193273893066228666273331712495967125460870228359354693946427984091858711096128757880839312749759096874635878056959298476952105543909615045009086956398675051876858868770701895341988372041281025425631474894328360748739422637974986825928664735658277727995616083110531124338916351201299364904686245553433442749703900975481039798854612397535817859096474640248344158749947411731613330026278138253885371616340720067367763309043966826989593891857047526374803440464804491939530315708192360742453008030202350275194912082673324810781642071945470494397196950981527352653314037108567222351237373312865162373192207903956549724181365719572741088203768351010309115254504684874150255957171209642017713187954462223551106599389154997327307735853895573300601821695791453088575991190418141834313786043044716031657351069534635306850128352820227621982090767214175498176508918353513233360202036547709460909111122278101453490934023138084148388421813584956575764366516724214514163542947786817428698568720428114895119525398759348)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309521317301526822622413836,170161224363048968507995225404590801992,284130922385447976535475275,34388009956583444464717,20771623995141681014752196869375054,6277838130533768944699549933916594199737503003279051867294,404838518061347709992002304749135822294126444313188150646673654958,3486193907448872413047189718193,261155132914114519732602035,19482031696802539783348,8207131615100331856643465469495782137542100149,2139382847946568092348486042817,17526081796417994928203347501466820,9813351512545941049565968622308100040026113294,253901430926938898808390928,2535523668783436422144662127889,170160088815503791401106830765908247830,20771604173594680392864454817105185,2535586541190810320817108829510,348487031187496664178290642146447977498027,3644709474417733114699528553900,5397264938022366523745984453859302624167347636,1238071821645478170294787917240,2060145019929353439854069302714,45676921882002218241014861977950091258871951803880,76332794110067598678772304243543260195192724636812171353933296,457382041062540558321145161185103341307377,16994191532941017083242834623635569123903817204,9342467005751965000601329473725843582549586725425972921851,5397264956631720971602062039313135053305955836,3387157495380150349634480588287]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 788832687900264822701440949672283117102448047090806892089214907196620337368622188988644794779269997479521723716192390466073716324323915922673188446958585532619231792110447385722818101416120522876023549317509468216918572098793427534616801611927009210025601007067255564996339367834991922455999036635544294061999663160643719032378835584812794887411668468765557203091890665799763055647137749037467459263992132866569410655587597175629747318268136185836014889342149576612832662336676758331367919214758206390802241318793849980387853358344111834065556414177666491440938152766449314445676994938856814186115276940699141820403812334648852324506282774198368559826991622993335182729269484901628664368421442570618886145863387414537422710943122427720925899795856528033599958279472892063806086162846677873132989573787093588931940124082945046820607087193624349076295860651236737843720213148134653783325461365040296620133848271929095767676242438740355988211378760846578764754841361155449856931795929818105052365770744346703035259863572173401298894402728879709501734550334468650503797846314644313196798490361615138791668563111178702415944394761323967631460261299423421720729021768654469258668675283453006409659224296382117238422468956469674849738945383639390542702125837370674134443233358939642328163326777000976710066413437236489106678514547660882323710518549389018045985121661929481480074136926348518986313499197778783495950776069268964948998056812687450056819918052832557074428969775239114636775596298309403687398798293747497220504691823703048350170877706795407860202831952125171732758267314022884560042125784170453407030392246285911340164555401671102660649250568070235629415884136743989910733305818167977442945133414530932286958215854256595727545275935163152732869744772565868939488904573636378107003743788200851239245618747894911188826465322135208464509172528770853982432301844465698910648158253391611094867196641092516671425393497487135578825614382907449077491212214318765772158632846008463734724668446805100388331141602980447361132405130566982277270566350617685392922909870863402667132667866083970797410543659176353141073297816830599019778273779335343624942483588848076872498968011209473113575280815814867980145689865269547239195395002437242812148630495904165676920923086232915941246948684622094238310181931691535877399249893149245557156237225768898888645648439949630259233170419680649860047037838931352081461780786906587805901564663822108497319728912994168680830785160471449306646299469304429523575867133442066577780487369266291523358092010319568062016462763995378929707290301698383977488585146057565939890908657440533903123283761895403282589901019921504354507149774496276471470941450235785797995547153241548043107459133361961834934270510067060827172971452898795842503590213145551001298421614611448897077890039209018304417635952306741116194895978875606685477513261882799344854682880996983716403919390812526526218688)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5575534786663843351390884241335752023215326811,1132582019070772789593884838958237592602205,1938453072505124126963317885601132298520160,1938453072505124126963317885601134714439265,83968790560857883665128205353010952274606923972343530946840171,124961793134527297363079825343017141946,653405954247453719791801826693355365615291,1053644765793957210438111860777045994059485239648470759,3783443383182509027734415427396,6277838130531271261237314504124742199290966386790382061385,76535034547454006116119688516890137401331701704304667522123599,83968790560857883665128208676405539518717547222981931212228434,76535034499563520464060661693191792802884539716219069953886148,344686356018302829440048958205409396957619113468455917639028812350161923753975,3367337155829680722554127009784,4961209470652391431544929439553695030033556741846715415400925873850367]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 16607922698262300964966364194220272401719019078453122359934179099858913826693449671771199958454048889945625464291627990547244179647491152898819060592205883244698112919903879864698812841921822661733830271403958461254244405949469968078911710663385763833177872953734625581356389447794537096334591432571483658155454500114255613799850811099143430620505638031732485037613610517858425555141197106353212816401139485334718602329881247320801055138574300735565389415710788397050309807235685087349435844029010985907319904041339646889994078082231392011988989281778597469738158600048239087674385285542262136836896716384461429157390455954619128704661870302885063126897738181401915307237426762233318269495303503774774381446727046384223663430322674733395024825857325552651655410506806026715757917914639449128583151918727817318077020475369845374437632318374337246973890291461813765083621426318179598792853408446677565805111233923197963759493212827360129282133784670073292828050748433798201816187498050479819904455365922501321908349242277800483072550001289239956143416783940455888965973363235586920502146041628516253366263933582417482048268564610407880496850425377612143988630668440730960835704937508673461790760767246909619753556024055763676175502317834451088514818280512648854826556239761255000341042488565746087155174291374515400233609933714179909172497881769569622868730694232288412906303925745577348599388937382180124163121166435823506636580801042134371946450879791985005623774971780775501261548759571554289992593953341626522967349428297104070252780792250393833704090778019093981775240469086170166599271753552994561861266372955510983990743454180377843688388799752353408920869167156523478868266334986050409278536537169307231035751444057766239552558935790799274235552263625893651305283773300556445774153658165851828860837755744755129603884301887431943720508240272380209954322864253736808172045729015481369130934095229812987338995775608262729640057175841583142295292155392400801632372412381029493019411807299788788701520763342875034095497947887331455481348487241876616990236454779459518762807962008961587060102700036783343412645946928258798437928134454447327238438624110315788546069049433076063319135133744077864446287068520251525189243316284287046202773883397236055335079718593402000502794138930576165306676929432948864695252680923703054810988746767566156568994591345723477808801257989488041484145921972395542745678996167633964414340194580147808177416776036736850388134987284872958510818670153373117975997255169166661012205126944124888213568271161233977363969896895532295735748906520495814217712972640500686480718343618367638677046000528199402499317815234198097794195902098658009702634861373570650780060993492852076671860686185963270428548743086691381196750526782280179160)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [76536456906872050965186229684583797540408854510966109976545306,9342655576002238375921504007970107088703762022455625009288,2535523668635592042461983688841,9342829212262023143656929949224982852170213569341333588151,204710522983215692695272933786911557817,9342739384352129479218445480073154371237241172251369425155,1871978128940227150820040263965,5136075552670609888394163608645587814643299800430840383798909318875541,344690994908388973608596911307819743618892954808003176463351653909653742569948,626988661422146085203859531872958072160086114254016543736503355893,114296567422678573398848648009490113067312978122845470020722775086557456668181995220449383290549455359]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 30024034259795061756708402706493816954667280061636618140837343210969001273072987015688575715794494884983340380011923778267010010531221799655098916749752657616354217172648960587426824719301583669233739776878144548034572877594233199890465695751526403559537703466375746374976225660750801216222139972535612924338149270913356060117728408368304096430870206611675947571591517168157179313919481878372862519266018616478547475698259006153751548918196381479058049749245369176983168307148363877669828800613000919267470857089925272904979219318454845917201071996082301668224667364259938308262848295911122684144427810609051943870206558917166487339429877050124902732925358833940412417086300330333035568104698581381772700730165605642519568964387012137451942744486330100171032235274349148517823290855712537961793066949380591057493702683279229587293896990476562754099729622739295573244407351763340783583232125143491219105097924046348797604996218312323476287204737144352788830291319195405196228729319847805859031152219653031781380807806069458265960857789547227874444263399404494284689695856951685747960007740534950364550279570189295215241048819405081649191744413050824615969166227470779730592142376337369554840796479714212906957227380235092397027509480852986896449369615732945906641033791814655739735100336682200049759673702021834935378938961689570485196264456401305811143135424925978424373292661085517756911934580167794692456929383919786912762978981448728992425192327183060199010285979702411239221547438007461118499654653438466119619299018402372898877302660194810269969310293288913739356545105471850426011787909897452355395335528517237550214374264070452825552615846070020543089851582937895744551999409811650622272426984482892472755082285643855906718755891325391740115932435407643592728804635560278686600959943788376946958224572434429058518344262473466405743052306109182426217533523986140129645946761374906432929526044277923531096799303614977180272996143431662526832272101159200749894419249269744339583757435271885912903817409407529113764183771530904548433613097022493544018419398878248841489330379767029330178320320877026360114198048676594631085703652435575654218387404229035621359423370053978956716432287095624643395049395863313446304417569214799268893854096354592007528062942995369906020315016855407719296519034281267911289242734853972154548349003141617861607179241532986833562475225661462005570688990759799260929198522574692717323010747741166965865768033214869592166305986011835035867020596057571526453693944103047517244347056016409258735141812318123683987271356999221549764202230589775451263588002723939395202993323577373627183955299628401255586080301904242325591485110470371000271111137309200943486211536361902134910578416547893612595020989789845834772090049376070986264640066463646606333608251141)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2307751163739633055309863340758,2476177510334591968354629733079,2535598623364970281461831846616,30830520495764186554687263879351113,45674780972350204247816305306935842546107786873751,16770982599232943103752733316568403291256146847,3451175981590389535094786473805853120053750753030002118911101176531875,680645826161727565198400144518654738713510,25914941316953134283308971925242134508843802097875136708496310,170159196122078928687156436324649290687,2925443848102874266941213385732054275363954143634051003377910976498676,2925453721130218194177466315547149619466984040049244804857091068152830,11419321040603603838237510980407558599116114943]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 26577565373924912962095375598120029177169666801893161655515536966444236143109597842576186502711866280134904585919695970626772466848530231106165666940536296076289073197974462444429406951354629579384401242094468872597417851010314192584841560142844604826656959402003602577744719800145350272341734401223244700833657884711263247023144137291417870306117165581643965795153399295150734502700504305850786598325173153778677442262841849516324349073473637137503712120668935112421544622580338925067553175710720744969866466542049292639457456373607311064561305132255764938539580464366515184258778374426195859968198144808276473269727303448585982331666802806480291515803637607809258635120801493325157109131429604151400388724288137910244718917719660975533395563684797033723554030811859132795188504462177122994627374171335091212987860175635491916650576878544479548389782598571324352415884692121204450050307037420668837749350584701208540212127802129593668560457298402607239715890052733050783851732112390637695153866428366915400211166402372818535420769777052647666306735214487943498937852912153123195736034750071031049676337075906173518564489002976892881702101786132467392019493533985201741227760584533529470804671791096178045245103057439608650031206117279840872494731043160427704696479365322420984795802542089919447393290023885190054034669855731413455823653447770488123552847275861422409338239358255833816877944928074908058337081365091701645662307948999364242734059255322531983319047958296289880548830563491465054974244763920950909772503445413521559547422353070005995051264033018296051572249985308915591594760149552474940416230557749503840821368672262177151652555149403385448143745787024798188929393835506427576184126933626577228429003715374760540999229491218793808396965214360129359518139746781791583062621867289790342119740971077448529295287386224761338422949655624915418804420785278342382090256374224020799420602495452781534296845816083132364247813683823310018296942180536995315022784645618477357038607350400687430889828122774264875009662594298782670791192050836103359102463477635161782995512082612851155807967397959558765077039155664648377362366032361183021887136988898817742510452533505191931897676262720662028174659634644151309572378117083129213803234504322450482847807989553967908234680906799965178301100727409138738801547477929281822805893583052764415791984098967249986876350069528896283834861038270617640197134779432734964295646823950466703476999441513849695807464632693667010763404693153771620114348653805508500106162832168065884019350877906323735375891851529480281363362764193890121619758222491605731161644404851120196596776858981713039190414347752744112036254613089862261644771482616915521670714325441745267734165949739468424126567471338299330864051732589550100776364726647085733118768263794468067000177325102759297680)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [500954136062493824407581913666524193279004,20771326824241697713866615808117872,17780583776897003295218276270787932205743300373072887720237771827611585655,386162717893021319557860075313480712605171008078498998,2535523666421370264075032480952,23041728506159402168703226862947513,253228318989209752806562236530835999941,170159196122080137612975870623984700614,144753916670573584885607119216644363176751846476726565889240097205318301404381,43591259803813720665462922048579888886573089703749744238677240,2079954476638653215676933360897,19797929626853561205993386574236933,1822441188097977417226865102088,23041778062447780691442246074551561,43591259803810431260906535429551948536934787265268541796011369,256938215478897508097990868744804860999042752360033377947214731333728165055858,49606430723597306656062919538110907311071198588784749757006103909329696668060015494346546299205809123497066253727,5122692669328587834978783269313760021375692305998621856481197498191272,16950363126861350276133911027021586199212903864,36678822898347039422474136866886645522329256219281248426091075646416867134251597129960714547350034067690447064541,14814458590223985312269960795663045717642909551994345433380267632033289867323045465599]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1283925201085276045556109334359575149299562128463131110163531249574418286430383525473902670862888561832339249208728490018871696998794526237477739375239969287746287466524878738461443930366793579419004565735916469406364411689927621178899232249046428427044402299008385950127515254762235157248174523501389497760049635603870917845340018099650627276141066069080707762865675425416086174991848892986251485312868356796665461080232897746518556730866681760073607558927404807261187781253246148693896582140962584869106500447126044590500780694837306343676771413438751498382179825106819149598750720122632180964042843815818618627983137031581772843421951743944864898883738593640618478279814268811609903462190599357337984138897088128322262383655944092347803520050887721094282220552608412668127159509893922318114959352783478487700892508657554770165451728738696178791375948764744850304919352353352229073720285546023060261029601629690238634363351810665582446301431808614341716514061269854500739609660576795859657210685668048685831705135013871568924534217991785489556320601056168658051128483372017941394832151749241223259379045740816063730186067623738894566277761471628066060096697748549550095793060292270705467253082647183487196792432166376381415575789544238537985726564120133679251691415126526592327607721973607408722922791896820015928405335431475444266534795787896732353925935875559990241351532378510732356557381957740936878803264405764443932197259388830492496763884768591368996966096498222063736195015443568515373799523300196244954519726309589428723329171370328426996012743546534661162057374927873712022047666407990036987789316208731420383718686655086747000368249161982580515914385539696861439448416362728126706402107030915951399118116494634001112607606794624302631557200071903117603963848094408471466849516303371227762343123566515103000894733020350507337607743521061986268540530002702079569205086535557377266453856028701363081321462891579816150290716750566315539663411011351119223401675849292057387140500395606612779260947494417756769865656299831216081924092248531889736762586246779857901618003995514825714140269864044908736170746723856819196300993072561654214590207349921538036066521518492505803587780130306776338014144907586885496769043471747719302065787272461298002708111524326063452438559255389986955567542702208204353291213402905487726976475827274113297697133975488340141804223756201698388727183296991135011059852789230528472469479035180936423297034503173846191326515405278099437920188600809520543701221510393697004472907478176747694905660722350117444880725494577487227016219299035864794372050521670159154650683741189653519099352560971995311191351498608383374344662624551106638636507313368285857309802563266321859283960543269252507432750247301577314065767726671736249461693051927970844154861693876810918646382271482854127487056)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1897304054997618109049679804689348321167203716993455723220150384120522942454058537,14929596681308932978015984126217816,11171272578293612589961886816454777354596289876453469119133346767043460071571505434211,233957190397697824917944151030761279229,649560388979345967088200970604940103539641794703806206,265995558306801545015480073,2074446389159606294991357841660612915416843,3065353288609708996142676193330991586952769171826652892958,19797771170528532677318195191369504,19797771156016109621097509833821986,19797929651026764449570996613697318,137396409470041825716845828321281601306563267219270,696981374021534855929305049270319038746441,25111374140283063212804816135933701474999383924690710475984806,3065353288609485988690690887099576229770042688211593089009,2139398573428091102713608949747,3065353288608816966334734968405330158221863237366413676541,17525824338742845877540747811246079]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 17104578676959406963102323408700217588073232600243555505526196493495966938864659713643442160538530840245068482568806406013686698888200967163186404327840519455038630597810761617260176396052868253479389066889856812038647310508385112617220925842518978563095282953187210420119604464821100284745216087235831151183487754987748988088872805869995969749781672726868810959782524719176678151102246663492601703038742253322911375147466289650427574228520386389850263185839781351576797573667952498062335905114335673348075402682853010358753727787575845633230060801030908877739830940153260064139954834843461419471432283974299801416974966908485663991467934786838224792572838665304113336597746674577540748580878660709533115999481837354103401623875580382938073768684768264430973932155520953961120529970230848382701541692023989492787074355246779322903072223599575553851939643742397430570568676286009393371561727934272108729063382790327638432345711232277740513116982519708322326286430486289452009646641490721408408236987229040527267833717868567948765466599160208182256225585353759438814659973099036865671867527249601057911402898527816258482565135395133107003751297540877653149922539433852718137072374509270135720693079133294704811121961072127434520271835124088191657015690377983603399018275367993173266424237196476473939455650372786006527880205560732770604741300893517458115772517111880770666706022514418317205059159882632605334322639201101726517529659600601518612625199161611863210564689726329531067386725115551695149030001409755881042542622404871758823011323080999484322732988936772541507163091482349215880235371900677997053988577664628843048692886798337703994548041231350360101960080876489382100348052776544536104978611238712044632964984847911715887530862594409715605036203170720153260021020039694702819762589399069796314031603154859272648309298834972020813123003767222897801266581800073199699497414746490569301602248583973635295653675624402062326822255213409287999396833151737638580854617296408644202899060030213256845753404768641468164628796485851167835962370241539503372176773544486874499934726146792329674287464842859952712956376870490724826257764836235100699993443908243150797621234738559473557810383761149521547429948660671981993975968532543526253330775393039957894510083797037224798181302567245907481875550086473766300947284151559860517118258918780405029808126773554819636624245015463927714096127454626886982076829476242270088585681851688916383474516560551956859328575334695538973367977374312990831070846377047025234311097672667432829456553241196570389677132991557111590191506852960930552842927623577640091209311685552188181899722727515203769942807914317185214744278497745410457163083917866193985260805889434551477046374588285790944019729781694968854994774838450951112456244020583838253325037149)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2139382853850444941256790134784,19797771156017880778713777266511969,2139382852374705366970240094386,2139382853850444941245515845811,261155132445660990427254992,295005056259517751550955776,2139382853850444910459190268163,261158970233154638063096069,45677323295415791792171988500469076230877684584778,45676074453684674077276062500245807922633349681565,1328617233046934563349871148308126406168995,15497632914109742028543227503497636,138852290470237246793935557524841239830184676741543,23854915989108908947426184800504878251773306476804108650318671389254635979,691137025473566754172034404549390695602864662156546985185201246684,309521021757291680311759325,309521021180690184077529566,2480520800732938551135648832515049478126397095607775349754427535938026,2925359920740924107747654581450874048855407871037631247596167245222398,223466402116032201612859784278417588764658851715718354190691030843702051492351]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 24643256556741138710108048380223243154492693062801163610230300206751279701198462109299419992203183792554512131267602588343907256050829842987771076230789551505037258924570102339067817692525367913241598043234817801952083471645199714490506894841480533026290336468463266007600227426422760510224480301969062052377367252192167108957372380071550027104520532077894864854428188492130960765427824834245415987368253961297974621103258221803903535552259588274010387773696449762404798088697361244450909022648631925634600256416566106766000688968116995741148709214319679276203394421838233050695864086415072058440903756541464006003730319623210407411054048552047834272903467303356521436751044635032114882362676720451560298600174413791640775804948208172951877539645835560369054723671072433828045375190618907061007859167360660723605314242891123955734784285901789443123635817650802549595582332516107320750030478049062006291090433567995539302363636690876654303884451387789023771249078002977459656042892221246448298002246706255092788072429948821587596482714348820293356062281134786783131943787882039763861515172781841607683053624960997268839386237434364454369911891115343781154085137385121272231625942777524279316591669894548829595617068747302399747415020401108843945525245405647830108818795645749924358805583875405741189727770778406856822108818910139353036061942268857872131282520453850466030195874164409273118965272397891497151766803273998565022370808589204809030009532411673218474989477797142113958229437635322030375937298092275845723351177927617049676873366914847857653512225260099699759136624227037120343339579034639304542789800278700547409821867186206717264270586554452676136884068729476090380932523883423686748978189704264000350199515713845695776236500259906019744095357495885960782737183032136111066968593452030787698344666367212123783703219687599916447149538187073333785006600503482361674796892609012968660448336114220200422255997890222519003052639072537707011723773418634614928344407061418557626878737907770265736987461175012063642174271689478697905319557938624150441823223434640357823551376589086825492193366922074263852788530519294411253076921290771521755313149231325390970841541780552551898052112129553149918306559461061978855244216448130604506563572756573731207091847097928563974452915495654272848015104322070962792033094287815659954500521594303250780466339380055429276332061628212763436209365526307675327730119882411046432215551048643323860545856921717575276433000506849977715421820217063511504348706780548457013585847171440461933156867787982436892150105742404214479327074833908544573042047202187556351389908799276644879594841007246300224239222063630474140910126147259356726368483075661060714811305464088315494812691253340601065299090508656659596761730618910017483782161953810869402326012001239264523008637673)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [42388365009856058952984241292279078079973869376004,5174360963117194696409209141979780315047678470,2535523660517745601351355519670,277818063226809448945831058095985021628,680641837828663489052670360903226650940100,45676208258155865261014911714555443812802385564430,4512041061309486259224762421551232041001668866655866868502,83085918346450797260202215567088702234,3828519785420766687942753856584315637443101583178103450993298824647460,3065242530168019808337644203632182118157227921445637739459,76334853957678629226745869863287827854896343899755809922503626,22286134879614078047179,2139382853850444818098602660813,43391839304898447150781173245565281021469847554370327087436753,8631661474948665881914678690697243054308362439987359929306,101560395325251169247056859,107432990359327908948465225090994922016828749712283584911874512415757901081810524956677119]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 34455812401859075414393180308748515064284419478423522484278233738932386186155705890617942490296899107464406930618112733218837578978288369316883099088360552408748196025159554281921468494940934608128954701429391923574541705496796870809793591195484873290901434762618176207361867007441271958766246941963901166540630258918057754778040587194593102716649876995588180342707427870170931067470416512531183977915162267334103669217542280497812602334983039030227121478436377014117451797241604949003884707722059472489015607954123722098705062364907714249910992247545467408409574452792394111131126409644822234983732990338612903691130993655148401207022039452019305213287683663430511959370726030534673645660430196852136274831410015231418947680042354614303789614016480236843115978671986064485756220175071191832506524285604212332047511406511761815437846154351057464224279252395238493375313699494683917223178466423991264598959351997699551509662632395743481148513572662490370189102286101084389590417138656501847683521817270570337294484611576570877021196527283121320657842019277318005542423299452602989188510432545135400254141777297841565720136340317423313110034143161245347413875932723356434014796742765641451356419538011941284961027973669312221286308474181463701919274228490547433050312114892592105785453051712850983423020692863007611765791102174812450663163570962879381181498527201822829041467214224572500614754573167614565698056997206218973789614445185354583652454402307665518391068565163118212217257982278395683928644214967529517146923303683303679549658786127374629834098603831659400848313189938643062177450463557638648269304358270501531788587799916249842219582055726798886982717653980742080703032929102255688350476751263554085113300605598266588279924717126943870953369383714165583277330899830709232662064229397273373530234261048433100921533497853545970926797990148394702678632820152079408416833451730070596890703011343117883869240664874841513091003217755872011122944919371725365918811354205735496531870761625088274059257816305454425316733401708100973826518312122435127690599875735523850719957307781943758390280560414285614320987161156348478801820310259812192578726011771620742813594416401795486412772887385507739656057665047611696503913370553175487259610092351338803139347279727690479588153398555197325397245189564732580112148104897424788944044545640703321976950616632299088639103463087965647976249048613492656740916063442598100579558071658346776722071783472587287503653781262930370662787128614621186136212624299976804840904858234704225569217996543256858548195263356344769759425824513404884209001726286463440984367141561840258256177404100710407600693917769584557977734921802656908822103473041906834435077498844427661408783941733786998744695280279727105021084255480328108921557923410992059263990012093)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2139382852079053137811956061287,261145687928841642823144552,45675673040271100526059514857316900252126242034874,309521316328595364503639277,3763491271455481050865130689774,3763488851832612105955277460757,79292039359988147155841871938689766869856180917621,45675182423876732852350401071514901988173110465998,4512044055558467736193414520210528314909958605108058150372,45674780972350204247816305306935788502912258430463]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 933973511128603695194623207622360248201644270466645327365162027907076572762058721407406497305015877152781474453232330158921322887962316445787954481611879969249887481839504905213352358139580126096398219113192907009187721974613548770786431026282835600029482222084846142655548750928506946927393258438127901188037157959381800380291661629771851672642601681754795871669698599308547913717165748433122096932236812640247766024631387841364112505684158803159328773834390884181188378451492435798609041635787822111913876720927123259824187507211192404648082926979308549444091458650571208514880381907420001419844030894080909301723530227588158378450708061093932846000530685952052273948751424900633946375071049060588619933220002859566026399864041464711266586491910335877814396011621075660739123258459048515751586482551627768346253138099856553816090468823574372253156007669085441798817845214453652233572984397188638104994230507656005919403022107603065383863131944603158338048107173089441966295117445943227105267330414510409164767066912247522204755297262733807292492500829383189809544449499608881013761549894606774652831566960173560891061382252868306691662421093526644089821983896384040912277195758825348235337834515547562969949757706789743348364266928790132187226013563770100608216598195350034823526874952876202110192494125255395179900728549739531922805807473795183035987205866681911258255278854141778954962829171128841809513465591859338722112514889284322050899284320250615068003605275143556801591320848749934253203635816879590801870140866989617372287357099074777786267017579842194152285705074297296917704777290990921431868323756161722477260587721866741359121946722398810967097072106099830565333546350505093556235827383886860255633440108821009502003295592075714841737803021891454985629514159363991050586626258683131768300836926365325573297844543862167387763857879076075049933734697718303886237508581741126199347819189258813243254543947089826324896506235887647094216214553497638737741567786051101129031546963529999213386373640135334120129792498719070756395237423567340932800327679346476348842645726263716949247240890729670436787556243220721115411861580691545541052490797460458564523260744505497323483610971161270683990879443476109045632522368398464304451800612129617370326969846025526129564448878232286400545915348924189415692713912132230816860173794489360902212466953670945599665296555603078657120038698514295164335398500703049736636031875426015734391823095629471790576388470597658957026836028730816722424049525316466054463807905474317902318386813780456852115573588945798682176771076437202368806350434910475706498730273140931916660271456323581325521621340232877041289549132679029896854502096443033932628458341795095356105801848294013731178336920961019449774262818108337903242156)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1053669613641194565662845018641600907965860579250034189,5575534786663843291969763831413053521840461398,34977260815278487688792,2535567191292615268062612575837,2178996933336257329013024511650,36962542207718034940077711745774159370835877661229358971508427,309519841453951931620284108,1393918876865766283916965900167154133554927,896387344712828823536987868753510977797435573650085728856410049684371410784988419667972478730,170161468227340441263691931287271003916,2535528505667036179848013305613,43592706479599912935212354060561459760944165310267995594053390,18699833461619788959380785343803407839033771108644308317039512880509169472938866530111,5174322843515676861567346148466867138154092354,2535603466890064579184571406150,43592706494579208591626110794960576532661529049476562210150319,3195063071877748403726061663493142903007550915866533206016987817465781,166172729059495779901203433767468193724,5983425371982518831377173959038877454103933044877352687557,2965951244838051295818001158220893611838993729971115534345465395042275,9679525289872459062025073325372655197949286387,64676443319771062026275011969702095928933101557749,84173531701697604486373007069394842121214005205828894955034623]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 4645191270628801244404181323703064278847398976043521605143145170989797230286527305497135917518048177967687001725905675843226304436234285069993006017108112081064713865043830187642096930997112581628835819363783101123639947946004201966005449859623017934720742554017176517274020677177043888231747785184539332584690841933380926927471616787294220713304731273756690431251310775337906878835482175500276576965914391127422041525569603708314364677453988870233482873517541258553442538215353056800998975192966600664496167480485524215260681668899311087768861286889518657978037696788667344264782886986246468614869340408377416280334486510284172604145470473293140330713446930379204959046360246816449282240585293625617191434193651177350469405321111329271744109723193512631990767446569226377896701212069635089907187733008683898153385294438732025944425605926000540878441719723451820422658846173698622714041965352190269817252164068407521890674141680350557595821768759995151158556131812273465157116921075625101874953189065500622805295236258655480423608907289789340602488803976940306456877256056421115556675175915282876603102312222899127481506849279517573051638467050785853107326868420972659394122078232400297111366382598434782533674661562020159499869959898599878936447772714814645808928019447889161866633199207811668406604152235792695718004117585258802954278105741176909876073286890568000072629453064001461601562563890976361148928053657537397598911936634306587453200068186001868570714436705654461618147284187314208848088749935104223937631490048612204434956912491929318512506756434765995209742577585618023357014046405572630064419027490291688420655069217876828520714965587731248747563569778878068281692715490109136213427069926282617115800464793515475116624198605959706343993697084094591823119329349541623875096603110170998583447127565195272553950068259052411564822255574184783672644004890760118973721833764778820323200199791875641532801433498922310814913415345078044550229444832845345852746896393118186217823741858897304145292613403951053212395780769242394120745196593314285633275737021532272965133426924252559722494652775499941524985884313880565724744646718252165141307567312850718681766909298946220691991667912732636509950274252084313624463983154533267531225994242791646294087651618405572878360331574427106142263620138825742346188822556290313256582140365521485307439436465913676870621588952676394550595236915161879019780316664757473580704534933514068173923430985392726075472131250458287606940247045851885388391696475205171332648510617769073579626603164728616877397082605330921196323184396659918982323248248319841912080057072053134967950757660825445582108684203731979053123959313077280652734882833709999195958207934920878937356155486943756658576444438821558540235235001441428676450752371504017150442255590752022764249852392468548762264093403471930049004883458)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [652577296544666476773467933829741529648101934502565931,5174322840856977451371709639765039052998989870,1248234944433847843519226348236185547711002528199628853,5709518950208928827360759429240411201628330039,696962762476675873783705716455694924306489,85080409585220295445897991634620667965,380174945328244379479391454372833165536026064853293143,2337467770493036663659427944536,1897351102822829369303867863920083766092770559221540860460577196657863307274672235,2480524096763660986153251951812574812962478530285205835986514382837877,2179001756641630293380972435577,5321375302685045581574483343375471866685744185110679410893,4512044040578075953551660095410498833627412589196733470934,15542714821254806096468112311056059073816519674924416122522179826888253201486339791092,5321375302685536197968851017084585652487742449063810980121,43592706494570073804941266123604057146746532468006420188649761,6277850114117916709369285306512331933640334888129493653810,183033650817413672619801860647332502182717297751559469018988987381692343544616009269926244,17242594616777269717297345838205653666333599498946685182870845081770974466660752316777,188763438184444053616819042146467862891,5321375304514063499777170930951665336535272202385169209758,44195308219263020212717853437495941599051091851100069629680040,109921610363365135284419889451392391325293618944495271184055661689319708554647337865206195,43592706404763720926623001223456553847567754204408339216095679,11419310086425467002224062539822398552569698752,5321375302686071415853615752039982509726286009739954510274,24795396738501280455107,33831970415302090834243164547111374,3948091678447494271466349241166617164442256100516988344785,170156112542091316681658199807118727640,421292759380708339396385463583890082995131692913889961598274132470,3316458526295330705501480071761320174560198628174017359698452334729726,3367337156862788469287585208831]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 339112002356559253059468173157420312929980830717066552516724189606626670058497074958127020426618167679871542077311132643024691263931541667773336395373321085777632068439932651717031732346108216792774712588617956205244146184194326883015902895237033104538192360695214848980291832876923174698271135021065321827662778830290820710301682968402150312975554184586014879186117576771276595880411626493662155276326640568509876213388117543246188384213766739510416173164888858571242844637127658658707085812764579956711845362431710291780806665603272108790481478615762538003303614683437988417785338451771460928388099148701069655884467332180373267455210902048648581970214865258566651142776831848315006206821949309362907278872382620467445488253805197393430966940093917971557694688126556344732043503028046049797105465330036423175799965013372946290392471781140434696544600904677883482705670704410435670830760770444906819528159315748152740330146615500061132715956187795063755775512374005354526468955931977346164163431188104466928907315864390117471571125560811296455667890219789182541478551415393582755356371466782614194490746062113130565867199274111018351383697059530507171610492014521881490803000157238210792082391602041398410863805526310001924641597969805534470389583081389762053579023703087662747551292123003362627280701426320024415539203856465236249719088898464133339009419820845305398322211308610369193546876334560578079409065171090705790168839754073290496415391161879545404099715422950511538061398051813567170204490483965606212060539254064725799725466351457652812714024761074378767379684725811916288307416358590852119285264994547924639441181536344577945318002939514731708131578802472522881652862559026711231837636912897797594394527950817624298927706154576202422019568887935728692096105417107725268194094041872436664857737430354192843163431860186717810085043813772284435602457855901774045290365384046468956797728125092927035987705935974663229333058713493095152382394516788950528954185808200544688484415003441509435274579129632251786741087748128702148048524539243848814094714854046529627550655093875167771802020357522273052951096601569473727963544587359101250506490292543815537662621712474455323185528851202482826503748163446803471149774697489377728476756502928303211819211258860298723358807732027452049155806354624217672158994363725296847225594347194936729753070182858585806972927433304419340998353460534067144828160036308936229238509911340422153090010189957292030743884292182178902007915440800396244900808800137655687723477653257524204555148120849267120536138745195308828934015419401272619899169589877940793525979705107597702003287375595351484696996564959591322875592443642825020145169280042517604249388271103563725825464165967167054711272485968089422680544170407768475771270010324718984797620050994238915871872254329425510706583524576759383147914387398524)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [295012730663685696769382972,1862084285050087471287615642371,1023691662954196221983364078344059964906245,34536232504480978459482,32468539656637070859101,11196161130149509547426120221242460339930946414,7009756091137918654690253836480694354412815131035128874783288662504831875215882726651894328663212401635777460,19481311094466365250485,1465890276201089980684429843382,40640852871619103051616832219406006203455648708587413039426705831609523133,79291860954026558910856739652943585682964133075902,261155132878006552507341766,2535528505666423584736447847391,421298183704045637746103346518500383808662379590433936473443163112,166173297293792934250501532206379260905,25312241368874115502468373193810645164263945725520256625171455]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 35502871795004958612734559988991665671938816484181024500643141566312916953274328169802804305100985175351739300880446287213188466184831793141058020416660851771223471281147021103549898789754566253487546286778757057376275498954775066281454948463145305308731104256875597985743757179056504313000171684650685027708743112447730173435843696940047063602179160841530208960651028749722053901225235338413244744730123347553530154311725597256950511481901153690472327799734987872488389013084869715805269469706269160512301715549122429011112422023640353662060198281070203766678829428066027131074009312514408792499750389411729743325252991658440090991028247343142273916596851232184514568731822495005407342135713883507200837821201916830742221791654067963378919068751044818219806828925199628574378298157343683118259895124067271286473927982621470479997197824926360458916756665740856728876722972967525059442221523851300467439378623798308732259327941472095433881910245176972054392685258875712198203802972617039002302401432514760707935825299340612313589602557159858467895511267791198800947628002199682878780474293988059736939788364810285326851058234812709355323190122027789325333503899413538065675895667258591771051463683736593618733038378729167613488823455173649454899182157201085326639312900792539624655306951941430011930377821461558042821552345175071901208191313658703681353030364500294689154943808615545034479635397372297919455869994679475336327634375174070843423459685200641030719039794330538900637874956076021081557774410712320666809626217671094050584397650649795962828171521569111051916902984987833662136596313736391095890082912600623539185152476846869959348290253476146601588111449442345506309551022215247277083467648946561675258033954018679241983853944245984885333550685666115433036598713988694522484265659540576833919128367552929249961653661152354447687130471656296727089780616464605717599032373461383790397161843550464698113569449503627293121942804436877754007713148573851231931906568711120064503627086415616005810353783882551503592814747524514582779075374661353140689152407999454885478509859954998919946740286424818452353386443279606836518428878705352103061247098303611121405729471682966619198968008136617750445480851584109951181672523626359550058326293909208168626161903187954089315963498372631630541419802535815955873078599096869984123967211559545484272967272195052901758718914627987636992448362009319814813111285791553075785885999280985299244072338743624876654119447353411785060884341685858796377341138739268036224049548300484906464532200795975745012370543297220117404457703092325891900099279148600101748809673744736875241949547198633554036356643774502832337233911408589607989280739235859467662386125352218482214856628941102637481946642107853373926498161977113831490241529202662998522260363925)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1862084279737208899713297308685,2535528505666423584736448109582,46042698704748517521722909708648146985791667723442,2139382853850444941243904974005,1239202857891776882236440837191648024096758029384572093,261146277720231247856032958,1495597204609294518602984873151,261151591103100416586177738,30108635492477640694987,309521022099644417903320274,17525824338742845138919611322621140,17039163253214665286048025959372696978743909590,2060145019929677868381021691111,44213279335019301329612620474219577540850363817278,44214706620824962342811226881839160793146453024089,9634727796829049172283675908088213802032717146,149923331067950917870968157,16771488976614928004260572665512819684288388523,341064649996954683085849021119040744109567690050786167367432815910760514477567]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1327365975663465669966300738190008125948204691882038790245694085462175731585993945752529037232274282441544564143981993398731401630519823283528055906669915610302589148164813772993924573983163223804214553900364438249843420663626927458739471218040973248887231251401716088840925634500590022896556873916862713103742084418841779843570421229574858349481730604636590833731329104668102536033744079274310356183060647570401399212403742532184943632563368330645419638042030265585933958689234499402895989957384235765919663227349294539351339221997595930621303860451726917913844855794424383730909127750767750998243763384065235669306675628093578421242456904867064581164532399844315010281698563158429563826551907045662055309101780621951622452070254963156718646896452170279592728224560508780368801147526065431238505643610652997224300513820597679454156240832956183795990519618673604636368734673239752399215240613015712588777691966140229250231758615252209593935436799438167585318863762387113064119656628984602550272390410078652001541380841156886068805447942231003827022935767341716060144959742942266929883716172532546526731671066602310098629186822743653971763219193211516350183601725811586109498252213906735935757892069781413322542963404697622748882446995013846070323882172185481637959830926394494647232322614114070041364417118186573388422372924165942188791177314179389682632714084670963260286668864628237547641044004596964249024444774826368296616648712069718694127848820581691522371486799231920046375083398839032217139044898022009567822661656960497123381972440845805056602997196680370919254180983257386841154632592301506598395175051077216062990723086663405261263762891194103839825417227851740473019152275604353149427661026341988117137260753438409474523554804152170923902628553065647042589325937928664151128246724054094350606043913472324492166095625084660766341958802630192996635494961016864891379754813777220248564567795977889842418585963976354351885585859823355057862477977040163285979457615652766888510771451896280066173189976538964284593586645363098229412856409302644357501146049473778270481794625232908991502906090098892058686906590033858412882384721237801912452774472543629943679377702844727670262877884104272236231161095050283885484381021345468971909329793098218726309463557269048864848034708199949120080261904736241483002792451621081518089543070748557707279661436391010831565845743966000456639331494491582677022578093164994820046802712253437008270831550537706807459299208487382653521511542279458890674077309344058697775439792682947891955000241698947822399243062951808198286935829205156379863391291099792515144428441088573092075678360051741373771458905550992070659240046538403368725031002386890101871056420285024634254037252095659028469334372985366561513458990140237177872486824696330530171321903360851791409061)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1176098279029956188493765877007395263241750,5397128825075598306837478085231866629792620079,303476393019532904718556734,766339125258518418349693129643087976816876020432395930,146230008974524626888741065815195410088,17525953113521151155734453689278148,3746873680384332194363834933055887878350069491,658535104222154410844874076296942451041362779215912712,11419163081788395774153060869075326272239624051,5321159774672499311134084734533961665774912632248409939911,646562481203447886890178094148691354008732566057803729,127329562972030630031914234754374801275376025724491169446315419884671309700005783511654399]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1726073436305924657493469672468791152081538167161153648358429045671187413771005917960568588639425124550974927770266214662923255814623146679661094541402900780955578360605852167282819563982091229664153595117350821597023493786928123706861806726948023613252494657758346028640188482527379881315618921895219555906389609170048972607993420740267112352938004631619258183969623219671679640336158298505722426420431943151161616755792638454551659673052141004109237471871781162914272743561199273206909856174384137071808529233394512777822766349150341164192533456735761450285777023079224037416105614392510490607999962297626026749782871758715714560731617715851697926897149287698165733215648213792686103676121344814620756729203003999234062681607361645105084767089045126563035156013546487104788544259934539576729708722073987272004769844644505998820613503568851850923134212855263800961900013263653011018566930918596065650536903818805897590096755613140869836298079268908850252292441284292641086686217668803693203886149998429491574209073545577495219257198465398858706150282922058756989541783801777103704898815432459409559026721315243842308828173411452952386848487638971181402741765125272099353506436241389972627992667774968227693654603271308092554435925075070686114033131736853355286134783891851110322213783572003751993375460274651282509255655494423174624821690924846153163798093537296439858793737173912731299617225567859025578366643206812882592157633724862258344686362314385116401303629581103321856018892083747860627426849403745387375652513654522166756836339293591162977439464755596919425437966491655544807764736579708024507660308499979612913238238164648451330705062076535804626963927761313141139074850735774768717298358981210884481434994506356580600349686851220814509706964702443451828103858113429424098838648146656221991118821251389268151241965094521303906763503031860121624219758349801604966152076010105498003507694670136190035425262095203510337165691950937434534420362611649747933280189366355117595058154853553132771062159022436802016019447951035567382498622860094958816244237312538619036382390052302888217195591749068581071097857678132203171563270110820594131843838795498246001548001662934394304677340589831290490017717216036606979119669962441189791030508152995031971533392279792529519629058823754583904285074212479031966635951582593610678525720120068474956261316624773800195181873905338201063593665843607117713775635575690137416080345810910129543426169438548961143247406129091935446594322464673871577075477983325667117934284696718697773894338672673312029455572992702945078277707867568556381327725978545051898973668188826680046041413045985206247738981235004309564398712746862761324485745417177504939400759228119232129807298615730507261735264479003042189312828558143896231600888417109613478374578178211417247440991718051704692188447648914053841646949)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [335256786133194913903856268088180250650400026943184904,1328619892881912108783016750123855933530124,80385444858959149041941560138006811107709065256983,91514336290083544234377825701497256122535918573590247272946285169894573956597681678868586,5321016100657826049410185797946105477920381340886925205776,34536322565478410051861,20771623931068611458121400266481943,5321111884186847252107261036189363218612924546650841702890,1002285364591596053331645152357399385344736397756404447658537110205437726410620889227921089023]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 135403360498770058075521879785457804617440149335124801722338756445392006288771031199455149971923240582073397446034900716789501819755333597982748232604863475733640945878430658466039286574985275635088471856853549114950950076140664569866451619538617563282433208623079341711443654175800859961631973700083490416836195118248325541351018976439874726336474070248201954623982435432726381316736681698226385929770061847063091413734005104087698147086392792454186760969158562747748310778812496167654738896119272741783891219945904124886327062767373984049033238626136876894054128831297173859288440827058903916349488740965014808742250231062167216196317320220380243395001232336826989170145284644382841259674148414952783966032762333834414371426926216146197803770830120727311781994956083127650176473723122733276356797051670428583037280624985740612893076224213114871977794876163698659188739256185893392645821814610659871449172331435073024164271050389770314991613113161050231574997026120680291293195296308520903233415947125826240529046338309760202424059007984130022897154776480705598759510482543534846189640699662675033584753954710997046255257766519521258834123888611148115830425440652315964129464118798155373517156997321085534565719542104871066941223833560682867256004818031671125342875522049063946521821938570590704552595670816421814893752060678352375793454328799035052632010527563808087950456524447420585462854305467263435873851154659846262419123366003132757309818671516180368442148685927659908064871298183321949720044793475620354922092290110017442504369737043874319612155228274408024200069838802342356933347047878396955645469922009043708962784613815509457076285491054085155309166972967415679214944418846232404193287848943862760653057523023253667594015716496899153057254511772943726181670495666514580443746015342969455178317559782944715880330408985996526762853710845054295880394069151057448210800994092765534037959118553143882165398020147378765461799969736664909662334561404972415400034358755235288077696277661087650012396468428779642480369150860737346607314875292721957698177802322463993896499374702035442308303074207744923777677479547476168257298289182846623209691816450810463620115395487148259964324709927806607243101594105192806411150028575290029355053999783763305558846488895221668222290217011207945811271908296876001975595385275757073660599630741857968219124514117312782370352066604821768029845026346553687766737522692871433132185835901204034727520302793577833357789265247945497175522222632818562357468601923382146537719755253117353229186909056457579742397291809906976216789170875674023741065872602753573810751850300237888808505203826429175777713720971259460263247981799778422150661557360082220439054059084817455447127197403082123773672)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [78923943221628246123737875305290528088053132714554,93547256490385645141558626007173070038988283765308,170161143213603510025399855116448654102,28883300220580402643788181124834148,2854805759488053951154284551944138664366465903,79289318630960971853288796513469598842967115850633,28558890605644399850649522949907340,884165128733368047786713186504761386090300574660547813661103695628898118668828743979155743743]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 573540984139015086129786682262217850731586280154611982905019710785496448518188304754628018724292678962398615866013093404452708639357138279987320900852887072412394211367951182769308822654297763660255883735143991757313635424774420582643065082903152257056186271946522803681438971382929570355584748510360354792396027443843536978213471136141541494175520923779920365982895425975968231530922829355799093021997656748782545225570150641428589534328825980390067747955716697265302843659941195134084365634483429705516757194931875880730294069485957419337320072358574589451925455937170004602269945631945827572525977783474178208365636974670755272661644234943060539531477740598505157418409561928065706773898118922052399121663849622416561476816797860919725205525437840956867809003207897776066893070236701878022694904356947435236986980255684763163188161683377841553611005459178976416780928234204814810630888195389444886120612644858335911501301919457844124107749408125658926470175771576485646749807850105846129911485798280709091567521990837287471696054592347440353574024810335120793816543992139210000263000000157647335639651115540872764606548546614863088584466025890245224439135641822923565760353832669715760301861589018271295848765988690092714212623133725950994827545857781801424211294120068978872935877825665742222164164665245042030548088812075341933370408340545948630466768225126748755867124826454633738360296979594206953408279360045420517470878160824928532551676066451482882473632050426101740663025838374551518626666849038321510548330785647494241517576077184448472381241785348727025146309274056127918794708500826239882517012796352478790144452804880058465773441400524363760928844353043859318554172374032860080936666210871580263492945964203230034004050092060924099168430369037239329504644250325933192572633605922808530867627044981919643578532015933351125638165418660490780668795538996237823063964658125106308942360375266113738208126247926601771637494573896393136877113176278450495330681605457914471194461660106050672611675298707972007015676899789028613302695493271749885534280750068088616639248339825462748550437462732983033741642772633264371396937023799244685008444606881866774449201187372620840493095777329249314624584970341427433836259746200853018363836427181243666941386211816155586637192370010918930901318307443328840704116746591017603581769820032597307428370330152799995924820269304142682472391333543475823923541581878570215710692202580911292723425305082991418662468397602236950734602296252791544744585238697654241196306101494759131277767976573855758920760141994033143837963099356399920987505019725549586650311813100874763404410059568809766370609905344739667947707893577629905568421582854629540236573750302037693892892483318613628946607784869377603861814595859120804)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [348487031187506585834263250963145345361164,3783299521305050712449117709585,85080896432359708217188662077546980629,220742585700983303913374442299608369719816022417291075938368406465219385255220,2535603468218554270909086000440,265995560090341356329395516,310374076134189037712613045148391600973117,3387157494051966750932156605762,236630168396481928782963299904695985479,2721001288296870212305070242380306089368511816,2721012178662569854776114822545468707618055497,5040278788944298417849595181919478693346043211,7895383966339915608965023524002679199960819020,7895416633447140019057516007964992649709118797,8430030172075763054080289665438415954949334350,2854805759488540738888292506371398793118770511,2854805759488053901624593427166861798792127824,8430030172075763113508666581829911618938627412,7895073628821283713086344926360701427351971157,8430356847800467488668187132828889002992100697,7894812287311028098683432426786760091119019354,8430030172740539400388514674494333324668069211,4305953665045816668,702425887348544609933157851088318917403997,2972677039846909278,31879288692395890238816,21990050276291109512549,28927161102461859161446,730416140410965635119182745366136111491660516174226791,27156814112127991047528,565752036322912152574446197837575520028864175887508841,565727921456682321516635961277477461466675366737372522,2178940106148169271462215837035,36012007788691680159084,739379166851960962169437013898958504015712676921632109,532837926312330190901675810078798426154348801264084334,34682941583427567248751,37783183533699854132592,80386336926880044833397023588223748341114983310705,182568018140783022290429298,17710892081741086614899,411052636774753270959334772,9317956058026921253111414439376903419785918207976001398133,411049685295701477432812919,309521317301383885305701752,253896560373899528607065465,443038150726597799164618832449999100651982478412768634,4512193713694003551560819566544021971471220895880493294971,766312082125123265968479013954583271346956827319494012,550804893925532573536814783618649492629861361772553597,9317947074175509070065864016621627124289929961597061719422,9317953064871791039541330488871873866504982749690961487231,222464193916022786269406592,222465965307826231103481217,3387146615047755792576671966594,1257898213499540007081870255491,19960030464274294592935707227743620,2535598628087192530390775522693,3723878398533908750318340203910,3723985993964836065257055872391,3367459261470054914375728948617,3486192700884326153643471725962,3724005336777985952314422912395,3367459261469784698387616654732,10200951879321090551161257227436256511887318231529684100493,28558890586300848794992708804339086,30911660032861337989466492813600143,233957190387813648154716796426132612496,579253160820134994379464446192233504658706349463806903179127448977,205710770043734395379664266063539789312091781013515493456232998290,421286129290008223774963283182907643842114838240904312081241761171,2139398573427604529220867089812,80427462354880965071798862055761143189,68697178655777028787448356584016933888964033144214,5575540233840332366964731958944772550614476185,522729549008282979351348374247726628627866,550799050059887456091306200559240065634338892364801440,730398602525105802586349832843569520202061619285616068,9317947074175687476032769335938308794495456762730152879558,855424878405064,59621786596798494795209,4090301396164705704361229641162,111947933131,873017064449484,61755045546296444546121586919946430326438598174158,461000002816455136074124004723457863737875351241647568,78930455431250778619349445126117190474430077363668,285339111073832814094214614,261155133040171328833480152,222464193483615634893596122,3763566225299019050816625337822,2535582907033158461037272196576,10385792185696870026214208710010338,209004190031384702481354817541827703935661320395136509383830300132,5122692664909508210271578138128492111235829087627112960882641465402853,2047366044968989874670030739734571218855399,10304424831359697510227923646309864,295005056259649692946294250,1053679842546887887496870159776635170196754702405658097,28558900509164714133658722028545522,1339513579948089040129841248959328083928568,2416686261895964027211686241786,19797513664484839046789389574891007]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 33163155355305375580284818944896853471523835016324493419917510414358122696919847135388786139232488371898292185253770664626907273533479682749382177968644970159463495370537071008944645061629536856154789306594651389847720248454793066707396522816701978093365487635959640359324830038139693710429064178025743783141128535869837897794511865684564145810757474611942719269184931580898067778379905370873906696769873318044647049588921982010184295259548358127007676046811012207892493071768671633479356499964789797058553873062244397346349026567867907450647885935160635636118978585869510526894935032448149720285834259250215442805708541218166489436043136295657237886910551624241736924191507636151431554950495250836343435147418076802694827872711976764256401127937218553258442895253153125698190407998698678893924950839880629803894451409892087023084809713313248823057513731302715050762902532622674443139392111984375376273038050336282755185501415717593980391663051737792287701187283670183854539247142933887715261665046471918292821431404239159775356242167498965980965259414665562827992286958886355429682829257953393410017632325957525017256924538065060033938960814469658553115412162799091307544213641155417352729757871187262705973877247024580857901469781639249214391680480989876746762626657427874131815821710737027808460154395168727137874143994764099882136268644858155063576166222672372966859140106147025987274340030523631228589355472044357232575065563037455148581203316951055041196166894326227750091124439491466258734134701956460088280987544682238615088994666481325064821089577420691741467858890196805484084733086695248775703076484134005891706281137892297968602658745014909040557947781185751483849306132975802192560178710002526095018135172476388886723433938476128341513834129716998531184328346370330718113142321567532232025362394854123962353082453274319847245279230526077260962812465965889272336154192074811347444375353788397636215805014551045903268481669601124957245430452092526710213351265573942830658350739646284102686733138588672634785074654621296589909664420136399927506167158325565149863730298995959673404850590800541731791288780265172227433681856707362775670749257731597685644332801124387250509384283005376657393753965319056779170405522032761843224634181189715817525983571204126693613358542175533542123628730734370274413401726957081831842514675381361701490170639390002093365204683877884426417374026662344674073255014415430354133865771284994944574589364303810707548952137770886881870507893489882045636361249889637472867948112968511319491627345403649245493227077992805792275577088704580137107292056832209306317664846331656819968919864749953286603973845686313107566640456615581393669784513235141389353224379155130167676700031623275071418117487777551389490979027931136829585414586037463333256145847799371043631303072175328836968441473537306687067412379746114473416834893953255420364578145104127916897976938076186060219873978031761682888209177079045026090863120745973243730179987538043342280867011175020279967620003329875937977092941663606028088765511076074384427741665433709515266779667241902762834255574437723557813835754639097040957027760958141059182658674253414202181616724970133967051785503396)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2416681417779997295628741404160,295005647204031172940555781,2535528504485832034396907988486,5983305622380615574715682090531780800269863326463866070537,84416120086069619604328332739973506576,11419310086424980214485217554005149795559302673,33945450215193973843475,295010370146974807775405593,6277748321619783735932337825227565588560072381122394351132,90255621222368219448670748088468786916447517566494,84416120086069619604310258960319702561,359209336779632409627560600762970442279466759945872931,2654280067161604426718857291301,318448565869487037033608543334072146310862756794305900987744234428061288916520,457377388602206888096438197670275987957290,5122692664708346631784084896392993047889471685854735153907275309147702,4315986391784194826897578825220983137161858130101508662841,44193837047489031785443342836199049600249473035970942981006917,261155132878085723250517574,3763491271455138766296455210567,127327923637707669085195809110070401806656024185686302281365586891228376423317024683484757,10571250204810975675878742802990241647868667483,8544714160725989212588456993146443013680206966091338448514141289470311300921888462802399434794628,421273272314350669163340231898550908122681361745474012696423851672,23123214749892438353622262155470493,3921922203876150990060539537054,309521022099574049157310112,309513936550057976763147941,2535569610030743232707168855718,3451080531879986733490957069153555654373518263829219171078674569127614,3163361155803028993231872668225258453250757234936024032983,20771465466279922465205423906449192,170161143659300617172629675346991474512,374179498050812848218234107235947218583219260360910715,3089885178191357431327613483025090894970536906866955544462,42075971094897352945048237205072614341832019187956710984200940804412434326,5983239774789721040217427666225295440206816900120502757336,426769706041897716916348889,426769706041932910147037146,1043084776274380535588421334119953606999381599806828920127382526688139975479842717794943789055]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 644111823325938017574016596450971554671355642735325651298817712134493869837113318231445527460007028678526053038298054814450091558601633837591218961007907084334085713440865186881701464028058827116850739831201185704139415935052347453794096483801165846332929332807433896505347226267990655239959245694053657227215995538057168145397406611397572959874317626124566220711058780724809511680509319554060633167963986527007967580922502371613799250406589140551571505342501798460369022491460275013867369992352139525381557560121897737022392833596198232933050502309562194521791572317961045854129080076121829232207299959706242831403710707529889291055289437971651998895554552671867087057615432437741614187525985774037275956270118101435098908292219495424955550734973013651527069377491976246608037919188861527853682294436271034613927850891470893714655989651450878970790556627053088112967282370611990761828726737546309522856000250840709966075956773596284453724711536639507037696348608960495271910587407194227859367553210321000841335190787421530453249551211040808422554154250056425872776186365656058029624623079919117866012815749518189022722684196646049262659574070625636613683529837330950652594468957638801534282607116442519271156703488316264992812300235257889715757613257737766184350762463523857296183076734292042031292539388522481352936658863790772323275648106388550547815791406269772068580566294921380227901117693558868887189295301738331186165592844555288089333401834177441067070893455734452456494689308776284239263141941806130019692659192592875829944435909054116923606021939588037356367800843632045106417312355133936279836835957515356883984855452952232377382770534782543163615976699910526579498930914388175235896469711304415495293922848104250709739714470623274921708069398148504283043707374490819522234584372644419917409058567611000738454570495673988372092271995602611287759815875351415686073308227486454759580828269578292320131572687541905254350868350946421856678047313608256207133554158282666527734997509543154466338982650502711451445381089296340672188039522135794820727175249677858932953185967296563126179341063046196824964982947079437521529232053687886782646509033616460892752655071971194664506078433267596894991956317335781286396124729096631754409189466566525016641943182561642380565268040656423991904551812261159304527841813442889290906198903184763004305936776378510040837784311185838818313539004640061062966838700345455658209463263044671561873485839788746927074375280829173246574180303119543265021508326689696715011519426474423417992943292872775546557882368163229795000737207859496539672395702981243479838772477278220982470868722677408080196414939378279255712221229927852497816515111627448199633721430795799277628129460178785139139652642195495857519904055909813991520419588316209365236949464371263193752548697489763951621725288479348155747141044301458360443985505022172029957314720822327039998588052400867320220412776319816019741208)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [310374076134139508021635859838514212530402,227305209928726561501768076,4282091565149067149754646066743835113346460059,51425082697739107253131724023302141666608633640855958720768427,2139382853850444941245515852204,3138925050481018889291755775290670143004680615750298397109,766293447756239844970965685557608956029986997629249977,766293446105984700279699573083965803854008246186699204,2198811229291168968606778943941,51425940982055554783768261129878630555297371599485924999850467,2519867463652563480292652270567728808994727005920279355129101429717152753453787630,175075022299972890651747399951548310477775969368728370871998432694486008440818855210805754,4799430027520494488904336294097067082655838327959392502503790022191615]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 3002073666851314770522861767822412482865959688365021042773396208370872483843711933586395222509413007872623136709200584361621707531327929003340472692981594162671973279875648108098925817279868431333495630702862909917898107766671169699299101942688925795942632065311975276279379775380218324023778816431310319357715372018670987736148482022845433191988459175309575387150387306730861866483506279007788078635532243716323284193816002786078234725499636702557698934650141038832738476842844193544062145836447405858358443849867926700074864117036416221918613427786933999710422644175777500742797521444685269265626441949764363957036200784247028921801122305208143034246983733688322233302866335934426539815794856357982150089127818953855622302163495860563740674261161993985131513299936619962154604705663467421662244449568917918901957963942149870028501810258775337716357182856952657320351293781025797055158097491450371665520217449429521807970850721611102801784813421103710958975671205251293647082006920667841095222986606259384098190507372288957799907506330028261726761712507719283739067538539322306081807414137894734363830577342946352104965316198513693742833819890642929107578047116188991954797343497613492286160604460995144440128699649639765427770617270163794751757431473775042873242406617921066472587613652428341796954735717219657147628866697106091423230881345878474333566160295519895274805821347640407809138450972723942482334756010463110899168038976483240106274868184878263420227633066875609369713283605812096809380549444613321867263118297821116920843118581843123129605932257596827451734260738831604687338864796417335200433879277113240411911864472820336758246311644923852308670774555398680916292182445355446486848179910818153428629943746148436513859849533321437859090337093147067145636885826304835913571748548346235763823493706263294534934715520792931187287211511782354642122078257270132217414743742887047982097386114642735805374852216899217376459632836198299684634855345276436211576909970057466201492296105500082798881894032442051105072934499786912498194172144405720951711130975297115911764615211839783000497881916585394311919604537959891237078304750410003712353887728204069318123352609792335125489430433502978315695378262629236874882763716610991693843856397155464293122641611836519549910003419782791182687170362297053313973130171091392615355965376240127053836413885108979424098982695812212319395114707670829117032015510497583654125695615843031347491541533978563680243068213063915599242395131513600299053172236004652733572981929417999720427090060226297874215539722638889527826879713351659921969959738803036580384881945223790118308245743720261787583462003074259720893239475017964719150414984510088715693600776825380506080715425329885427169652914026491812851292051575940910192392503312987525111786861199650956551233377)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [295005056475738919154772636,84415876746671977355680437572903529294,348487031187506579788158395349704198220693,261158969836807070031834009,162180744805114668380779995450946644893,658824549819402458466756037327476807068574,2416724952244666249195367852967,253896265442083553451731880,27156273680172707113898,2139382852078620761446905834411,696962762476675882247957647502127163009965,85080734133484514815473901388221541296,67231796318509831594369541383145772427195489348533,19797771156013747356886596829604796,178940502578043981342206909,2198811232538048215144958815166,17039175239502735727575826860633023,730365351756936083558015485512267659239228229921434562,45310832810710184964934176392680612517661919833039,1137444711604413128126974537802369591851044175914101714,3065278456436606901997836807253790097223859519167882488822,699391065778817249317273633146190776994083923984899255826853194751]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 461668372278854731185384780239291672677988248533531899228706355513004404637013586587472588325110589516825093638579752061360907156483164742251487691539067665706388947719052330411430591236731425648589724161492561246717398487183035974946013821621189083767001172970535487105174913290719781354671032240643332986216650645939216189626269476069538065179740790890536578098864740755880170169992249053845255402732547274259934468654107021580883351717861819401541447809580570381501566216584770247361921183712355224053054680071371911959490153520523003649060112538501315526607537591127494792688648155375606383156537298496585308067986527028077827098033173909877147387965793423804132201012939558065983281157985698462989696530057917901513054480540375492736280833922233598528348247164873548541089310352402675452383092402353654814431622011037356015496487921761462831508706319161244727546413784653618640532987398770179493374781757784277912820354739242247948892559547496822935379953055064101305866585864265110118126850017049421856972445441240120833660608868810641009424457919324313813468327194286299889041177436981630706348439515058671809754853802850151848241364379069447364652178157720024989063064737177002537088052375876106125368760258913593082532034634535244341880013961585413044373116225681229172070520158549486707243764222758214681588062779888925026373149829697304044227722873244443278664715626222925821570123546643862938738594295371824744016876594471237913525619659316578385757252202985905453471329686629667665689746828282396563778422128908420571615427984042224698689909416499323273126498346096765645293648026515358824378364308348312850960617749016562942063822394594205311921714364304699323266815777210144056050195412109652422138197589461791594375371991812038726997270862300187197477030409686595478067491918749790880166654173659455241951681856798546888099992440983715129721533558837196377080551584140495516329894556822697696551890197441523847444086696979085231301520314293447162410800466480584467481391294486394298908203646166215293841512198067481766374646250745748575323254808192040514201294476158230496592609674123337783415248649356971430523516772523460493619506254575876976681039910901460301495347165261004408118679735585857819064072980947230284515423168411432044579865185542737376056499283977223096990869535362149863649367944218094557330934420307293315166508746618638685219283929189932940502449013944356243084454459554594793009994043634690971808276755588260033054522663644323283506526361531436952114637017420082164058505587831167360006284022328388766494793086637770188440017888941910043045488474855758828516692022580301763801315994163370504739828699402646875954687604741013956180958197223363315552123148009850145203491385108654588220400992889586825579771314878102191805266982091526784587373142661497389671505215033925278142943094665880702346831726429141935303408737704149088127253)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2139382849865011472601759640619,522711603051027073081406194354769522486330,332153477575301533541916414192979324071068,261155133310233358740516149,422931633896342348727450321125258932295968981605066889078939741520,422943687353943898827045833892228986149094243786577946742924406165,10883237367825158505003773197303285009818480113,8344701642939101995807403719446347906251691820127542202670466655429875362192206391954538905103871]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 68545266932848687340564549513474767865446097778647075473170784721125688193909805232081687171565021173424694393899058851356222310762703001746878149490810961402446977350374803156962186832451489033612542306120297632574700331870972875327866917558647057523419194487019985887063836951921441207482550871062613030928382227862070568312118389157249281654135803634945456069611440766918226715387668429906308862072341129202165464543061340112340475976542065334442575805689605927874244196033596894349202875885887541001681703319340388320751565191763048002141204549643093635915405699435672283233718061012848083848117234598862166674422438178837251534180265020494541738555101647126796757095641543165656564409148004611843186556537152368861561109294566626095446064228295207969403718856589091814067130834082387226523798115513882161838561453929363646777836373120043896267204082979933813954245972052325463409940701157744043280362116015050847552407658313327394368169900361583009420158797696776151738700712228490422389407967248705965018698984120558837499147352339467826192766606693322431501465178509953643113655281912049550161103276707302672192570009488119762516332823626258108906710868484163736259388018359506844344381043246784225240112669010923907239673390364466120065286552835914303228904659203856954269195324780523440323878895117462910386703750963664452048507288056922863822779497883720094560022271023908999239823369516611681985226228618187217912475832396434589249616004047813619640314768970817708462854642013014207998322941909636844281444488207220975882328546190828536919901926373521314997852863276423546699600362747536290155113147721362598275979964140103992202699908720260396483251768430505580792205508528101651314252608151820378311378236307396992401272393571775337257863239602554791974579564098874845235437904474516276548323378892379833595887748167863948410949303818732653852951162947896322173639321976547803639119325826246480977874879517507013651185044804220266641289547934045269597020992492013201415937093548291654959053116692338030999224295935633137511902342682321035408742053610598807780403703786387933969901120234357116725060141436460102111080006525789110507129174826739547772055388861020915178775264190666739608544689954023264920541638042115019923303388943005080169497288893976676645252077183713455701720564251620593666033585435233794281958963113877609824786542269790672571350867753646870139387947004255974322380163757721862756775662841612278848713933161674639429195945876358357416561752262897814124801543661590216278471051651655183847739245374184883851258221270927627561126887384763525165068136889766733538890583304516448545358256943791684863227786849776115089098915405722622122997354043411916646010928155703026538188018182073891669951350278192999725665348418179417146824893)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [473710942214411934342680250884594900037134,457377388602206888096438251713471516405457,162180744597126237475716571027415822038,7302440023786185394569651461189335,27155769131878906228441,310374076134139508021488285885924536119197,1822441187802325005536764653488,243559785833161846553215375792356336285961077894552266990831169535]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 48032870689828309720432677636364039253077393813172857202125361764867987712164930807464966856635017364958769743130545948328729788182403708616395582115529076716695894834748153555082248459895150506181296832518494765648182087685793990896635089398349944045974945196141434771080815570472235311540264941401654232335207471433398799225088754296326105887612816386957767121148247745193733294115457339872228326521977321803348982215510592376019703129832861036869550529824142312278755006881404201174784508273787549751401923648069326661575036081542355966294744453732181434873667472443553644835592463304901733900532670738113571607214925008411341052356278906408267815566247647741129239962647348048739617358714044118725381055134679875081847724939183939238506986088291054977381118745430673962947755826669081068823733720445766977480006681116121838159803057610424774904926127259385206899232718560667719983867618276579357686221994257224696151845330848194575464742415129489210926279036672623741096301206010455424880961714427831872210898754713994818032397380603991011263889712899600221193605835132711884455549428936398009964385775727515315582513176665671259332204418711665890358478349529098082510771568565513217278066075382789607765995731335508349748804666831465345675846598330194509466841181540373494804814225158036912860577599687316928254502211494357817842894733539957015297454801161698940233886899413765142558362836114072247679755323368382644540785047806332172123113898262539619473065385723951274289179425684814739928113212222265081116555175094489603735513921735764385116436759618766543901052811673101635822662351856098987422574432136815688503288251395701743432638883872366242343986847727931860803435761078211728659724282833838030340495926155117042709394553687794151617219212349655984949257946454051469090667677403927396987005368529305079111567764476089039555650598791057840224082692825236222555516303760822808481240587358890354057880340867389011789026894235173927717810821910489174771362914562731698211863637127946702490906959443747093020615433288008660050635122603330918652628194114542783164342441012683419755179580674763569656979052068579259079335048051302771292748584158187381856249306565532662786075415977467049148403402955420401297796401568498826115770394521692463831970568162746486400920633879375161956562956958329620602971275893730398166942246633644293276821677167566020287926667973467517593249096500452714041228142809717624206948587263938432587707777586095018259170802896837887855204063618497239086091811664749889125787356529541283688367939622937678103152090448550979088108452721792902356403504171074701160456499356999153166669483398168465126701554916385192466106120217353483520782250297718741991731704646397058389383766443680039809787282855979780507069162940841561897679642341546989915529351855287287921007680732)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5397264938022366682216817330201211497420583062,680602621302342520128411994188711463121291,653380031948667443051342025594170006204848,5664862991368992689884415121485554018909581796,310374076702106410135174154104309358424551,9813019379010517994826675279946905590677271027,83563917142704875307868955806130115159465111284575180540768757,46051430900657372969864482361768088734290895849454931971171470392758006271]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 6045647575606402196937902703578301099419392129709742492148138001212535538406259287014840882174719575210230856992636916477228277309836059087326913892838623213877043895230307168657178727644246185766925385378962155517662523249262051505605772682257607752314138846813442535767565225828847728670496692582426187429523470245389773780065929697987956622202582629579987320435256721605757712994090246909780040924262921963123584488656384504853064257185707283787587301555645457039826854776526791866184260415687227794573064512008885156861443516017979705213427910304130091553684234250225670789045305052373709597567413884389101907260573503808510463986263075789597810935891422851245625499874591862640234287500501466455859141523162571669601818807406475302430789230083843470831777423856411888116058255701603478921587369636180832939116962180469632719815952192338434898438059306452247403682225170048673000159467165010509365804022400763039522049019195712660491013819644704227876061663783453645753832902175103932636596426658757967404806728730630050431691648393039161084533697711960131478117006999376536423319632154769850109044401162162110697411900941404038578513434746849266700713883185837168853458309912015648438201825693902164962966164254135525109638095780332853820916218505641206432224488016212448562832094325788878474297830876682517294031473043870282245257181335595224939874537333795192194681206202142709232070983407603247925262633117542283601602079567636885636406215516958150201532061235307498649852279999142517564948872176406222468092439480092456081546488841718078564136818677942967213970444796910191292889431523969209313467739603771871742023423090039620835850313724763284041324329932733040450485306577309586984231819336856187732698367322825091677069483353125002007784010815103870221935452638474941295145554306016409106922258706420447558864005546971182695516213628157919682149939919434868487516687267178576707112952461441579912579920268785389781087310147760607545763465509288215452273944937027024452982671975233707326391670541463442618834494573679202980374763554164450072792012143141975677997056264046731680210716037688991060518445711065265148673873854803665324306153899091368560127852714232418871616678004626112539659268015551092237988239631591996756233576196751602074977117244139641051280820737371803587817854928081085576255842145963974613698949701660367208859304173277745846162250917915187394050665241862561500466304708521864943140134961213333332743920537546543378853249842526434177392678978358163808014902717466736264358893813894949163849740635874531362760070010686139868701357269685345692779180001055224687334744670923752602842174940028611936591734969158049700267227444452327899309989265626793949005763551223586536646061753302855361025351875891619655998300485627736394222648235418766884)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [4624934138866357624837796628951849]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 298 s49 29184 (Replay.Compact.unpack 298 29184 1105796699194526410766137721917834208419899778061111159724447110840421489278665388132623874809681490978583359743208688732597742495993603316653410312246685736518632238196282596414051359863286734053613149834965298674516365955661787620380937696830013894164434732540609840031096891862119314119538454782657212947509111779244697371123095263102269584831969952929299803592736546329599392487755043955757806759649621431253786937552356324295879905372557824915156128434174537914537690690027790642979759972937485557281024403722643545337959511067124500410784760301703072233479630473182242879068715159160575186615048815202381689953187500186389211436960465532502797988216325634891606308407492420518780991754050771949015086789167774267504932532523628277790143619390430789791910458303393497960822212345058941763088995572032371309729076673560553135060670052405532182483131165515067194010510279372972596157818796730969042862593925162472947816411289481723406257601468273933657952192285125046017032254641837467683534080596425818109066342092538334171646279275841856341456253978734183924820314316087298689777849928243276601530094106592446797949093070298852467172964611869460576452872546641243685282503710326915824874001475542756396733617391369320984883360867332118705935822294306293385286902916773257522101460315754545521641704268068556658601700049929528936560457325815032494452655895700446243377611529772958256305337708758531577518117476503324349128490234200613742276151002421497254339457327104122378317425921479386897191249383185087386373594499852066891390789974740935742231059540185899679126731703696414499326140963236805438079890659484432366599390380489549916593675998691998734083066021636654182356506177630750669)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 180215454428823568 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29481
  rw [show get s50 29481 = 180215454428823568 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have bit4 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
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
  have bit7 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (180215454428823568 : Nat).testBit i → i=4 ∨ i=18 ∨ i=22 ∨ i=30 ∨ i=40 ∨ i=46 ∨ i=55 ∨ i=57 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (180215454428823568 : Nat) < 2^k := lt_of_lt_of_le (show (180215454428823568 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (180215454428823568 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=22 ∨ i.val=30 ∨ i.val=40 ∨ i.val=46 ∨ i.val=55 ∨ i.val=57 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
