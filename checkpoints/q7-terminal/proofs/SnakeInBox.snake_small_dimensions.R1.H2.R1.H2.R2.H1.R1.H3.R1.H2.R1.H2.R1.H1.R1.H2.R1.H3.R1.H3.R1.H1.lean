import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
def a0 : List Nat := [39464374272,28589718409218,81366276542467,151735020720132,81367350284293,151736094461958,310099059052551,327691245096968,362875617185801,433244361363466,327692318838795,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,393666775060504,464035519238169,27650396186,46981746715,49129230364,62014132253,49129426974,62014328863,62014591008,389272487235618,406864673280035,371679226531876,512417789546533,406866820894758,389272486318119,512419937161256,512422084644905,512417788629034,107764756484139,244104736247852,138551082061869,244108494344238,244104198328367,389274098044976,420060960624689,389274097127474,525614076891187,420060423622708,384874976874549,525613539889206,420060422705207,525617834987576,525613538971705,420063108370490,406868430917691,420062571368508,402469310664765,420062570451006,543207872761919,55572860992,58794086465,63089053762,58794152003,63089119300,63089512517,459650896138311,486040249208904,521224621297737,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,178142090596432,490438295785553,525622667874386,490437758652500,525622130741333,455251237245014,525626425970775,490437756817496,525622128906329,490441517404250,552014168559707,486042931925084,490440980271197,512434434576478,525629111111775,543221297156192,512434433658977,525628573192290,543220759236707,525630184984676,521231601340517,521231599505510,525629647851623,525629646016616,516831405510761,31947657322,33021399147,31409672300,31408623725,33021464686,31947067503,31946543216,31945494641,33020809330,33020285043,33019236468,26577834101,26576785526,22281818231,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113224183945,266113222611082,274909317206155,274909315633292,257312834621581,556419732115598,547622564827279,547622564302992,547622563254417,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113760596121,279307900129434,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,543220759761058,543216463745187,279309511921828,274910926442661,279308972953766,560818852565159,556420268658856,556420268134569,556420267085994,560818315169963,560818314645676,560818313597101,3723878398533908750322635641007,295011697808224143180173496,398064284766398,398065358508228,468440545136842,2416735833167861125340178550988,468433028944082,130083280804198016664320581103066182614669075943650,3763492480381300689685440237795,36011917996005155180775,28883389355891336869634975299932392,345287726633198,111413072111,102286266608,3773396000105323967916475683057,25475914766627096899847914417197298,36750057930947762262262,113023029495,102285611256,468434102685950,111950074111,102285480192,3496097431895766654288593293569,696981374102783361978077160749058582122756,101212262662,3733781917667420008022474756359,236619865813851644096680911161841193227,32470161148251430588685,295005647095979992025796878,39191744787,297431763849446150641553684,19797820673622551787526058064613653,2416739461273719718727813075222,33207976841616005435673,2828570663971066138,112486027547,101211738396,3733781915305948501027127824669,28558900489821163078034899139006750,3486193907448872443835126157600,3477198968457204001,20284875877634163164006128634532135,3763492480381300689685441286440,2069153403848387370242970064074012760346921,110875087146,85080165988320244103218655056420966703,27747505070471363116819264557584689,3763492480381300689674971222322,32470107067667943395636,30506011840789485334709264214954294,30506972598331164416485742591906107,3909597323735077180,2047282957915789238776467919638220951425346,111412285765,3773395996563080669823899799878,696982703574168056091517481936670884893002,159525534553754731898718516881628860749,1911606726309908463647973577039,3458977827935523152,4179440331810156906986159477078,309521907741522755330183511,10385811967347694962967165753135449,2466237714718169757560147808602,2972668251002507612,257530126738967899341623647,1137533503494027155905739109601053861317829527347040631,2468265072334999929,3855294611787321722,28558900489820572764194748492452220,114097164669,37339615071768377332097,379621450422038109478523270,295012731510465797989470599,295005647204097169408266632,33207976830610420044171,30506893365324092436534248543588754,30992789678531565498054730271527317,39195906457,319167042423477280056840602,24795162540335207420315,29517817253581004345756,29517817271173190390173,29517817271175069602206,30107896891158669955487,30108185121534821667232,30108185147923100733857,3711348761659150755,3711348765417247141,26861305980577678692774,31583672463447323906471,31584104822205959606696,31584104822205691007401,32173968282603196322218,32174472690159777059243,32174472690159508328876,26566410312165588341165,33649960036470056161710,33650104151658132017583,33650104160454225039792,4143711926126645682,4215751927441756596,4215778315720823222,4215778316257694136,129756600832441,402469848453562,411265941475771,398071264022972,411266478346685,402469310534078,411265403556287,27452034198080779260352,33650536567599693697473,33650680691583862575554,48110946184425621393860,3855534333513404870,4143764709665116616,4143782301851161034,4143782303461773772,4215848693592887758,472847183614415,481643276636624,468448598135249,472846644646354,508035851194835,516831944217044,516832481087957,4215875087778288087,20771713134087215073809799312282074,2047375332365407694500056957029581749096924,4486062474086584797,30992789678531565876379095108882910,2436561010782828160068721873380,3763488852275532137509664199141,128627398491811972173559147576616383868773358834151,295012731618618168333963752,2476177509891185314930331718127,2535609505025602480425011155441,2386981745581888718978416480758,4060585995976298829747195679223,4035508973682332152,2179007820014908451136674861562,37635699906033354150396,32027385062549857800702,2416692306082340262381890441727]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12063964060548284014962424336856907454299813596580306350920594828004280367933401984653179935577951757505847425848159248436760522505530356418624356191664193749703770443321198494946940362027848016231429031017219387369831529501687439114100482345328661334970239136840886936840161876253870344640571489896779972682274685194388183519223336021625310706758849674386851382503217167088224240942585829751699324522586115733406603895180172992908354431466933066910392343899024366031745767460411167383889728815329386988256117623501904922801353247234796658518332000104963792331059469912642927147082574830261720767012312216200699804865814793597967479749313186598729628262549799357559342838292636410636251827970425159665191470798097703783199552245525487470916459971696461801419924721016822302730838777850381647424360628913999632373324499911914429175310338341494446912849649253670834525556694678710966656718925390316729386000774237994192854317679557880243466061484119907755471888173966274600042292011251307207368476664858303876042252160804470065860524462473336893683476830947169347454487718865738745228414133411163368546855957921331947201892395160187116947578863522073092459495916240109622268855019415906944190495710671969623094430235653476870603808947487108239430279316247778088993576750711849837305442927734385469824504286067332365269769805247028174543393337463534151789215171559021299851701120099576068860241853520380921793679773550109000324138666140305651210219297279362062538602264391964610319957520939303793623441827034557760172732288095742543453329489994929449641322234751006965350285016578668060222000057313389508885648044260330761982430882148822928652487127041990718024442180237762252897186453691204692508231186171239527143043710006331030712009772886663110223624364848187674533560377893993960460048888919541650664470716467779641682586347583283100589874521922478733244295684917695253374499801328916976392537084757698726727456411262636393849292624177306843290207105994789947664530215187735370294048603603587496329022039839080575112081935256084747491292399859569440257644955368601494573883509947985488521786030072166742785822296815365187368005937738384828565472893925184166793812586627730176737174841743773589509504738346053292363696472458697789448211224416385569088037061256432010646338282526068485313535605524318991820749070819773842339549068241305767857592502834840176356653416282370366625823402392819785482601597268664190842763672589886080395423336089721998977381511071177384419373689724353550233778070823674394763665866530545082987386260552291116452282497126756318258370467522415149100572468714436429065635931098581783415507444498709056138104115147837577161934206113455960200803193272173087395497166845864466632668893659881466250179777571632434435737287856809541187986616704453236659707373965263043247575103932500139450538255313751456419616980979300593740591571422576870332040547434566965338755259803416884148422927710978970869435162747598025083527547235563245105925948562682469977365393538355799675798299187935583097325879506393058889573222799301553373722647680289099538328785321571599739818929547395507702491985136568150870824970183776103350710929403133895902547553487315391168660900101713488810929009534668094800643980059723063981857934922442970607661832878671889248996452868488329535080309033595262596444413220332427504673094878753230406314346831284126338060980682354208205544838470039712075103803600688921170265579410042247618543228441620800372169485275894744422717227491105279529767110521679422337353551963306963428330486650162079506360139108992455715729469463025862064686965315064599189905771595948910767612782780160970910893027389363612507643335954726895764231260612805023187291224019571177612886646887028290006550093577162818886095007806926713045120603104687150972041194482577017987255195081735989775179218759674391139804425615005566397105190300851144197454821363758583940172219897408950588471406088690192221125285502764347319683855301755994650675650003801286459157503367535679500877654511509898792962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2466271564641623431916009689600,2466271564641497324523736404481,301058541002038669656855044,2466271562427293443953771581962,3763492480381030438512956445196,459410703171527897864081934,393640733708816,2416744296976998177242364416529,547623098323474,218002235469401622465695805461166821907,3603196387286094357,3773395996563116707417011786262,3981650504696467991,2476113429001218344078231376409,251482546378110312668205594,272039746142385536235868701,113023685150,2416716486811801317281138250274,2846466286233031203,36750256177291491480100,110337495589,309522645467146318597034537,102821302826,23762234893601007637038,308312834257907733994902066,102823268916,3793203041324257920264383107637,696982703574227489305465317472948042207798,2228549600840585645072318108217,1334067067910812081908337646999737256546904,2535609513438380711120369193561,3405101791461773914,4630230433353634395,297428516934245611226206812,295010370129103360006689374,309521907705489559727772256,110874169953,2535609509748563508814213517922,102284235363,301054999245190919690523236,165508440075380148787892417523900486246,309522350427347328759075431,114632462952,2535609512109710710468713058922,37783526058004213338732,28558900489821458225909292165796461,114095854190,3733781919438559667069225144945,3486308764847117339698964206195,115169596020,33588908374265346747397268000871032,18644816948055354893141433898491290912512152188,3050424506805154581182138684029,3387146614605051960193750602366,3773381491076774974126438879871,26612432974071876165585884099515014,3525934928721257509071503889031,261155133526665655663465096,15879486429818457948230325112082577981896266379,95841587853,2535592583753909079911220318862,113021457039,309522350427347328489656976,3783299521305122741461758972561,3783298311640982981925326918290,2416724951801295813707712205461,111949288086,275167477691614204853775309866681635486,8609116764865172951459556796577227566078399141,167502200840368185860295686196086313640,2900663432448316074,3387123645457201140003091813036,233964330687431858985564340726730330800,3477194569871135420,30993988149561577994042411918922446,28558900526089675608296530588996303,10201044684313834153625895206428658640058487630116459549577,20771653708129330552812377542398858,10200936920124739174377453475349781798382444208478866936722,268413411711560619584590741,1916613864160979947011366254238134029816731,233956541588431926896805751359568647077,302259202013680962824377254,45942769036398920028558733366702386534197076731745226530410260032668210131,13885349928173724995732546578882638406038476598931553781933749089658736753833120918501232108934141,20203419368647523277397011439588351]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 743976274871310341297439406290607470622389631790224881265428600442589798271834093122709586396804049537978338599537158901313100856584958996901357351462882159343647052615478835522407902663029839898284580676472196110823669810213119055554611645168110207633921451324099954683130131498568511484986522417076315431030041180804454253090029259641965922767776829976689322661196293126989572982763656703490054773148643536256723439895782668987990677536571113007180592916701904402806766522351743817542122416797640617988214533573185440401137664433154203470343525746417615847966297735898719584679058342879668873187277223001199910611031207930414847346401363441158697255171817037955784561895175219284102137351623276363195321421482420096125536151850943207242585926689229951291325607699068956346879619585110828834510189638314753205411359386248230700690416207401899123617210515106472897035494988474069145392199854629761364316766586945304915452797775760528358454165614023797086509301573228914987850128578311655691093843371885617739779421192640074673141080386410189961736834432704498549953719246428090966700520199153938030358779022441938634577700910860693667126859205534680235143471115873267370195796139126340231806080177707804038376240329135467654836081461280979154486936153914662036684541296653626082995059624113079051427945514517382112531336260406016651481293829235796360108121520564210277632111183894624709634371652414205472767736569489801631831122741602667255050879916452511633595064099233250958989492714582191538285204568825693627572735548494677860293371612691238725584934545195769079358353991520719414338114445702437600359107140643729996922207347748982542661838936754492316014610085963344172457995415349479819551406710133472723930610652746758511199768630159556619203492745126291150053522446695031820965927576030022092218944658672454014007753670079010643585927804612893834673394948281322045197386978376268862665668878398386854287630977899140569430321260958830168077507430748255015454864569735927963326566492456557598556446952895770579307169440627766324283366142179326806757688163893871490096197334427003885589151928001804850425059898736621165879909527572878676303697242044155992452842720100003440037223462675485542270091375299400295257658134616621095995332799689436397616823775732667254207337006587888929082250622662543874787880405132586544086243521548725293850727473669706108595890578331376916032514659739049270320123686658974225500339293679365947915084726908014511008863852048615259467646227909106254041029986666741637726588860358528303584457235919376398504136125914269930513662755970924994749838197546801934879595404350795051804760957766768298147617667031000987590096158696648796362923093401979541993457170814287829266791916774319352441020269162800270090746252594319195727721623349441259395042005505450765376432494813127625972210403192661204654554020073308290514729928211031385394268421679619947164914043936248259115197639633739007219307666654946788387280702241385337225822169535052362751763395235671227645425050136922916651472591191556375179381626029276956289719637820384584916718538143804728594622600986570)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308312096280054001072411746,93181613401333134115239829275640202555552254432359,147559967137095173201442305608042386545,1911588588438081488895001269373,1328613909733387830807173509676222508078211,162184315232253784187805583845217179036,5608083622932807912959143579172401835131192309273051665179411015177727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12513096002641687030426216374463397297818846686154292579151435810605259717634463530830419050891357956629214982728710060160157868526621726545392259499407184089632529413127748864779912189706269124590522263408614841342187096248316723318608770506448528372461049092076213783738432403348641638365399237149911256777877814927310526898038745306999950796089496485730888496004192174635643012180273076953199128296880488644298648798854149524265188530664957998271822211234619525801456038125978135677768205406018013916868377937291169161965614219161255777316700860776959015800870047333039439716961302421022285490445845799378252592776067425085815330248993209797516166995388949470499039323559364692163424586163593269880336137417699831699219330040456455780404341719757542922271914230557061293849244465318975343289665566795716310595136889378692836772950161689322472981479316307790553474178010257886952236470275181912946191155965626984301416607372298844957360250724283448430363520423220586442277920671931954974440609781539889044125992299439072212721091161854152851816193804604917329574383409113385635270108272041810504216269640515799166833843690762874824075462955886603316799085690439448769967775120281638269569521207137688689935807604690141301417669364193546949899717779961274184041321736814393886308278678637051018217565745838858445309187242920175556642950974677666100431901736558110523887583900338543696725544112959435079224063251541104732713262567451828491985668100099647821282084702755766689115159001161783145646738278001674458707274844454882114249052131321196996538494615352940438804855174211041511430194548995383387295994567022143552376082138355366884102291477433464680700825836094823249910140464544785238641305672385643434566170700552776110018701850290551322330387972077314906082763372731790014181960333668686346430498643270988461912254677834194327537906319003517485660559950951246849540918230477865112442912997050664932405929069202801619505355736059833483090396065748650313543232314911247285067586772117253817754264694082462923949670611553648660581042285109448651925640053381806483956111745994040269670508662112217040267847998664153912147202948772131322897111265449198272050999095261546683458091744898579417376772834028666225661603783954410219491223871860599243994551567455945974953554687050421448805163699712655734902918267125794754030114538026182194095182518765700610838189841151760338791466992963892266499084093250706180895280743795449015449253839756418839702079287444978000981938564437461470735239232327039372043889121182901093787223675531328841805213288270066682175922920973778650593731474561338454085213414090620320442365919811670916558925314637770013641740373193796168153578849226754929111017686790533098002535048727808110496548587617545542523644150501644626957988986182620522616573)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [152007411061373991125329832077501160840332079961605,301051014243997462827767302,2139420336602033732033748538890,234629593484644387390327508725795362324,36750112053307322603030,295011697808224134318659095,1056677749787840348705240531238599638423720058288576048,2179001774795568617424694122033,15254224173691406717715146692793911,308312834257920928134239801,3763488853161065929439659824700,301051014243997454774670909,1393962083753917242428111509763975620499013,110876399174,1911591006289756746950906418764,309522645737434884141356621,110338545230,3909566521305732687,4159589762029295949455062079056,3441099793833662033,3909566521306519122,309522350517476503427225171,3333000191993845333,4558164037853517398,265987294976232021961905752,309521021829358088429114969,265995560072399538472228442,2900667845796959836,2139403403818473021456029193827,111946929764,3909566521305339493,301056917958749768822232678,20528264756611389824956225522439787,279293744178296237845059181,2505885650621626557101383456367,111947716208,116243076721,3441099793833465459,543216461878900,268413411801764561581708917,268413411711560621195204214,305890702523649436389348983,2912005025240183189678278336920686158497078367724718626942071224342166,538817878431383,2139417920077911419181570365082,2139414284149948771611616122523,680629206267975747251247172039073990055592,1911605516941763354196464768683,309522645665377284733540013,308312834311913546127775406,355471170134344972147922796399822581967687187746698144250428004019,12750254329280376611480753777889892062681491014311374054696719949012105874859534718712,538809288496889,1822466579672259847426824640252,3405119357072054014,301056917436268435808065280,152736556182827011896477696010168569419336030361349,3356883641978128907497038225744819032840448940633302570178809159882523,102283253533,2822658050524519784743469717278,696981374102783336583550101968687838140191,4053725690921359136,525612734584610,12982297185222830187940106821343015,4053699314453059368,2139419128709628192471013136171,1355828522015276652745439192563917984012089,2505891693922505007149987010363,409774025950262103836431446031943378884826235468898712482562578248,20203419379522542775383481527211851,646588792559808928584924779441780578139981577059964771,143573906237714960561152654918059431781,831964622107775628072387254130,309522350517476507723241331,2828601454055200628,2079929089491877701312470161271,278081423725371495029708666,393664624465787,103776251332241759998686127121452082000767243130754,3477168178373072771,3477168178370844548,20771099036025932394994484458198919,4630195248981481352,18256080245173125262425025298732938,1916638458125018507984374061391177277511567,2525703573944166763373861181328,103776117456972562527035363936312197373755392399268,94767060907,2822658046391944656296631867308,696962762638974782824964164994150900832173,101698112430674494945680428375707260909,272039746142106232361490421,115170383862,249905248999749882156299366282108901367,5069049235224516885597054689075292568611134447571844789078306861651967]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 758585220872889437771749937296062527575755663465930838848021742794828125170968343113061327271777476487976965087145231654946821886242995158926596223798927136027055422047346007427219246220811061579994207755182771487893920231401318890844422531791444649144119510774614157389473888174326826906019580205552620015083123246544319959362883648494376489087194570172359960912388166601975144402690653109860893779219276378459655041535950998792326214347631315318286271701589323511000545866931977202980805789651664719266144019898731558994268577383686968405101353204820076860476602667949287879293609279851971377235044499883502919597484432683883191576694895869341865619355815796061371347348156484266882187711923704638569336148656508828920068175963931956242596167651280212356802544926764167196217685323111894687779480221691729631254542798450428814433849442282481899556568299463699484818654551861727593202058971755056345741354585514247899910542109566263120743092511232422789702399224460839540042602595818569384113730778503467638636255214190737608300695241806894247349245003428006470784839413178883398778096614800045473755851943710863719981479058990540721362454577348331454889176820424441054533152878287106928664977386377411392393588030518526758513279028466576058085169917627601609954597683672481110617199342582989006494471171624641673808948785665424793189348251436147945272146689237744267100828973792180646714161383594114792292245994086376127964725571815153449613693412905642393037914668560856843623826850760330224467976874463039006916402222364177863301000799698773933745216428025136147582974013887217130315141531464412697320933693456581597079320294524354523395907537257196385835061484067458039731710277919888710599037271375184554269163378317100540279089032268750813422553313974816181223126552799041371502678000372569352394935751942985964941785569280421542776493322243740279623366803784707063028739680145765684683510712377899887196045055220858978075185268393533694125374068781447855077685667135903808058793525985740907741812099965977364940288407283524788062060189531849054922323132447026000022338527822479006523975298810283283390318934176765819939876159696186773620665716096272289333076625480443755473462281503302082832931092404613684119117659465225876027310393221993568528693417834550574617838247886233665408926662613154754286881849380477695982384647519494054091069558788558837041991637025538589994497938415911415159355916891331654143068418973044779944937344966975214327624231626550488440705217762080687327471816426880457456746247102571640327376830722285658682946844547614929049002170874399938978296959795319232373965232961654966787343812485229683369017216344119117517725700202862662148350706412965097853066180601821685023477279574813441750969907061805690610696461717906097186282704322747190903467016700471068438101827689828564144396194755341253061985283749333367085069869533287997654873540534105742950940646951495650091467292340914501718835054265554467242833357523417955553427663938864822106380905227879382673528120586915694106132077899555898661260621754485936874633055194660)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [196327300038625133156310742309500741231673834858348359104080010167404554655803,3981650504697387068,17282197735385591222415653621635135,15744968640374217482894302666854972003862583370,116241897556,4053699299419363432,110873253994,77050321003,2822616937747872391401367607404,637615173398577977986023307841447210687150041007003760,305885389230775280165591155,249905248999749882156299348689385986164,3733781915305984538622387296373,261151591625702713864263798,18554916981897254793004451798469615983517800567,18376511022304555741844574881851185563831670906,309521760131528172884662405,2466271568035752169513573980295,11285532906956231637428958987756595660571416716,101692757131730374569377403858101377464,10973191800430587562507917664693492260855814587,673538885160910845210970912489533541127965465553017288,2386991418316611182935186610634,4159745713460026236618599176651,77833928138350653030599411169147357321901862984158,90989450110206613217050088868615731601390410078694,4120019207563023184390914054631,11106990824445363494671626174796391288413034986,547622561389035,2466273985887391398776219408878,305894982708713084797327855,327677014579697,195422895305196298708847149110060665545121658290731330478997977980979074996735]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4264361696942741690398329054426985890523220317551668151795554594969391192886134750646561569640334063790662773119132670686252204813511144268588661519297442219106892692670241656901907018751276447648474125524881734759601428332459366519401678626656852197304403435020640069996445316123183743763706677882185735503509224187922150008258584495253069192207895509182234464125542103173663854131055377979603344740096280115477293196495422860323789243152803780965458868420015884009249102632929176109066489946337161533116111410941167992688209901253746506277626672054069037291897681070235566114225894182634768267518695477953248501071611531631021811231352940914482452645715745965101649524331184972163403915974351316845623205876644542318299112763049283775791554821114284669119065029720730618654251475659463870684058337903815970763181344007304746249990511502848355296927017901403394634478901741389293189476470929316922688720738682196696047638126572715074430141328723950387204880256021172062870995987265885966455606535929243712561235617533939146782187843979640443804205404849805884942047163759549148561793339756995008232346511311331830646800317095056026962487443132830836116411470668395892043014456183647846888778987761516974298189690953974163293903165037815382563338055851936968905834858515460285577175008634982726529244683819317952136487472672135331462469183891696703889407970090293351834184004669680405093844111160626900660930287959948199857846937572491284669732250720249908378192166549489350890041867254793007773930438307017518656549665990481818884790624946324517917185073815981699634096677033442010479373986649972483602385197739523506570760241026183047463146634806826217860972392770481100486021534693321437812705660347803625031979677471849659066622023798482931600933061428028076151649461349285008423970284234623671621299721036015513447599274282099753206671727565616794634952838065115668904531187617738664875240472594958167485743242561029513859797904539575475772650175784196709581001641403430720617507013010992096733940096086714108853125737202010233216624055446191173914364187050703053892344947237973131775699277934684348992333163534200653365820305454824418044524966003921130996840767491587626027758972055367700800209157832723395228075333187540055562890183808359943257108880659262529805294136421760327989173023253748691754036153578670304673177602538370978874831364116885058809571459697360244042503865291323512588699796321037762609638340057570438273123221500000199717775217939517039325657752705507364299379525771739916935291750003444130563380994426818397050467752772275644273930459660310467704961856908580160052753915028416828390211609160988002929089927054426055964007492683556261998307051038117517610378006705164278137537056692964718234615833047876000090544296577742055974248820905620624471370777185228214919131269161747501160342444016996073252)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2466273985887697643546584586762,9635081746327066922024047902713458559727835681,2525703575124884535462131931735,261159709220025824889739864,295009779743183624014010969,1881896164038803480619021933148,37340551996459176794718,308309292032646041167403649,393664624663170,253897151210256208181926531,2079920626715974224237244029573,305885979526585640750291590,20771713123204816301605542233119380,1393962083753946938481796895512651570551445,9635092638687257991459280162681668856546630315,17526111601279579430322238547597999,5296948191080698956851676071398153935386898268188890667836,23855333899553465824723707632284527455801732249012202349971622526275951479,78930678553080840662342314180459149482849177082762,162182367724748708061852624391780834208,89160878097989621955873722949993244981464033008546,646600119152891306168330305888030377340780716595780589,25401338584254993883563445551772695960353194376507364978250880466209774591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10647834896467563942944074982591958099267262450412930689023814211879613298628378671000756049170858575878492231698359532549050679391767260011257669513270449465531025619400364778736801109949754950887510620688022997898349901748064150280776785845755562203936977552421356618227247056732423598614240944128342500526670970910696874378226790103494685926189798138977054749016901991388529905578166192718084080209251946059638458938121497076102167262941868199087798904867896063612958611471414926551411281724146335728594865310232061096073297607053094342802200563184054060146586305078124815178178424497872307408370798569485778697045960337091835136414724743389799453638682050703724395000383665049002918027446676753462625392528106723046494420635058954313298218775687786639139148980038602225234250186681616940906048203425228821954927650476040413368535215601239982420977896870944161046597597631395830482125958384401798735967595346148868572497101674466185271605682954336711568988441806577459974754514866089649107665924579173736718823321361236423911421976347352187982418022331801838677062736816694315042575180195599943533464895924246723028173743237343000254471226913736950056200898920264617598555729850080232115017122377683432157690053135379228435611251834748666390371627884312471036928049554613463634492302591999319594277768560048974735411607405165500813199607646252386974409973573782808706921543085664685001989780530829393178322814646958162411245170364258913065073404147030143968808488314734705744934570502815035493507010693019258506813752224378766936133714498857047854881435466519413271735262648301370359417008547201312942365812414462206087071084650193489259973134942698683822696745108215848923279175897151407479372064723047464719594002294872327297570969488936241155621551570870360017699077094248159067525127791173984070804701588397623080895261215748979848447597549356753126870470373968452600242569890015229228949340947330587444712207047191899981786373063136215218109986867746484743934775000492235718923171284299944232850011374154384113039050231724765588186986793408537491754442171242288441888300212745213484706593796330441112996344817544748253600640978752850102988262578863458941701516412794541542763472994949155573703808882097972026289320789757378267116860252544277787891788094241885953548765139487290326758384817392563301954115001872423140777878426553657974182401202276794650256404542014456456606174221936018881500294352285159789599010793034495534648911935326369796092260637536019731611230008782592036201998311971516264502362098494813782268373315741662235990278526983466531838593132637752991120385776647691157160482548957728023255211607726155821683188422531764140465810182417081475761478202859010232479833702327221534458500662092555612522045594185503928933402303003109157465375575435394654547202251108744055950804326321527410993781294522185368224301465676)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [268405146561409287078222889,327668424645675,2525699940082239386080355621932,1170671041123166367314768671258550328269874,4053730089504807987,1225158764619896335374496846147981916019777,1225160094902656701037130306925262658477129,305885979526554850129714250,730408836828167566109301967579933023911963176477006927,2535602258555117275268959968336,3763492480381246631094869957713,3763488851832684163550658042962,3783299521305176830838654835795,2535602259293131199588933606532,18256307993497585521232940888792205,673538153785404504243908882099763312165157335126547610,301054408372735064688073884,309522350427347330101255329,4486097655238761634,2466271568036058535243105213605,8656301153570334080092175206284900410122771409028934048949,23043313114142156444537213973568695,2616195632574701287774422467220307902902751676236868207740414226566422260382833858,138256263751095364124000022573430742211,301054408678979835053251781,4305947080325700806,2822658046391908618701372398791,90988111940250847388995137968129378494418309389533,113020542177,2466237717670387346902313901283,3019869496084304212732183721661587801883151058579127434429287467719963,9634771370251978997601235636825935131720195518,9679683232072155028434579466032685535258090947,19797543371422103634332423969349076,1808405592830076187463850700894048251606900669385136532142067765742505353384697321,5709518950208847222326771007649831387543248363,649592545584188903943362432208086706336221561525018111]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 319054505341259252523429765597571854923170040315920471579632715227267352563007911890724742041617319304451073093109178663725678315002346620236506929221495347008160180235602845009194773263520886700360503240229743080251282081944762142754190092972719401235921224154750745784742067916255474657545610005326093400104128954642417999320952171794698715636606715638876920062728106807776813392197342370212737732918934406267980791954174861517186501956028796493619891745339964974977156901310381192366914780920677303388849383212883325207044640426760012147824454933093576229774574133634502892889930559945900365906266246082485607223679808825181567771766165984904003581130771706610210341025437092761701192920844043821669913511208406103233253424134219540949050706581501019650874988343828544793607024520883974847086108958283802592861056878113283091637866880344950473507131704283017380144995495464606824795478468895417771953521041534938470481221272938381719306761410766760307579208776315202692336378436235103606681546586798240916355092025162019303312921676210642505928274111720703779657208793314508564333678056080102249842734440863176775288574500485269653311910462620749491350100832763458712152379740086521611576249137860084133189244582669100146107195173227093955790504695806351898021200377330543922820219518013786447407071020983947276716044097551936241454088999287228799755675321390619602386742864838349776692680570292284223688164618177982211452560726656403029982975297820334083256863851707941242172728863514262409547294396410545468582734878384778487693569778215797227453262574947613676174471301831266219147877533831615426638505825623080040485334870717292824152052271090747760566153482406236759443147442298241480352315361127436828259668893102838939263455476496551768107990712960430564504367575159806160370206675822512423248013622920229478015898547474810146316559793302842413667537799848630613653027978152886039793654129741375252846163841541231653133673531492290928508056577853334668592685449871734945656307774211654243036578143303414620472630219657174209014359733519283371527383824535991302258569802585002738450657388952257320027133556048042412514237831151090367356241131721291004267520213575431668804913656047501759102381238853035677237867694998162555030438207634947230962307489864994881154549705165418686640191206611829072886446864693209023306950199148694466501018896956948146996627036269425269585938390869611582116879577601869081445730349864562790315113245358486671363246127633465768722109266585041210534139809782557512232403554711930999493426968427506560698112831422650960655304862633575687646370366647310233113297081025447361705860434258597482243167197748875258645029753779815564995831556061322444449089983157774689658561459010041313343947807437286193022525727376219802243421924440908809873670629764913860675980767145268409515435157735794410549173)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [408130129802363476763176150887082114905265198959096435650968559124,233350430457794278639738391,368636614282267105229157276542481772926601477887499666012466716185,345286650764826,301058836167914263832043037,301051014117890070554484254,301051014117843888650165791,301051013685478532941749792,50021243533845055299370675800869048082107500176744595551591986,345286650764851,229719520333741153487625780,1225159429233894267728608712877960985714242,115168157255,2466273990020489103136084237899,167501226145666956591578086739691314766,673533401898016111606282674950413957795829107141254791,308313423688925805147922058,36159455717450356399756,23855266499693427033447405613347374563651478319492705025059994800910474952,2466273985887697764501454626507,11107099720120176975757126215014334220005678804,43191388912107567259167392963377083797572926206481584919813889,15659604969511309119721916924141314,3459030610936110851,49016858192376252274425054976512117237268459900100260397457173,23965748380883072349023613806891774449529356642496577011787708467637526319,3356868829423687210166252294872465839937474755136845895901940732534640,123848300406178207365992810127786623723344963956121307745217980759951245291539877461368716,20203399551929437460196598840467351,17282524576943847496705151156920220,15659783230458228753205739786117021,20122061896066901328454997319131042,295010370147111160102133680,90988513353640494106011869042765794188950497533905,3356868829423687213159042005091546354709516391765275681664010809417705,409771013824158522389740740624067112698661991038163736667327995884,27894305572709016051693,1355848462382493110697730643467762588065778,11107110603837383503385668898249786633925468149,2505891698350282099383929151478,754355906486582333808843319396475652886448350284652543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5411364725173614154566008873393708529589503000490630308068349237335458014083667268410013465896236291595219813654860292025130044262219784430133108644851133376122295514608042162755350866198730243022687316093038812594856762033278285440571366680057209938291618562474528174483447162218227940634361362061515615710299789898250705767909941851135533515163849926045462697396692079102311384118335839460674103079054511735439070674588975306063997459026393888613565178026076660171904288700039233007808039625952627347924615639144346031519215612813756302428627571487885855542108526204206510210100826361719490219935228063992043397383918956411118577147247037011863113248372244841063500526991904299171866833621693006843887201624611302060715110088174681089921155243013291555247550411302324677609240911252315972183216670364055314921727512352914109834402450904764689781964644333684387328023016422057204822063179474533942740002904544959656735520977139156787589839228502629879857670422445494028607627238941751341943811970416413880284528606458808592282744133830183857963481602988356157058906098392587495640825950626861666826258864131235314038565694201407883058714315700744510409161331818467606749811531857421973600928861043281495369739815205038589441761883976501375902226914668910319786792728894257584259029800161563989109457422381841567569019333211683830619501018868472618419372647312465363574685385401029143659512797287203689742382005873931425214087839227623018985170073161992836545830339316916734534792154680185879538828473280871687865732294663638849190803175759469866028914062937050907527099834072871524126366379045723111013577312591130508439314569543577813330754997044589402420360668579687661726885041728863453532394250899983580563114946491926577743471041388944969480014404173310250949221876715848295443743090058017371726950728596744503460688616923605985809099627781473211950354383282970365944726197143169105734140737888088130430912010075716570334926184447168337940079775695431201650991663276269568282506608174429966267151749634935520338624005417747053435400229067003929773008884479838341229200561823302871201633004692913993801479592507235213452552094746121909490672431131461279554658537035123825917406688768563463265123210662941535588403791991512507336458180992034205323132818596446524798646589985674292390747082922367995520592246471515715801638880951994589969074441539220322873535328226103246664470338375640793764261198685649571265061243731869157450098786411402438935589405198495066709312303726533132128545097323806802196877909691618957472405051116672471629668885214690661121982477460554773322649617465800200846733581055529067743096526333046573142084507685721150673705633025474396091282243421576270585178420959667960222344102960538375527407360048118749959034992642493353930181791554586819745209863484725387889319195640137170250636346705462456585344648864287717293)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [35569466286038946717697,2188929472002876404135522213891,3356868829422804477766378747293859572799042681508762517934665900400671,6815454184310292236163746655019207,28558900526089675608296515823444168,28558890615315806407566541582213321,2525631025554398333770639777998,18256347678913287934654244387070161,2822616933320635788316375458030,37783417958417406107909,2831125185037226418785729459991873670000407103053536086265719792476471,301054408534926234663264580,3909566521305342278,11683499896325470354163849962365394,229722176664692030702526931,20771544739177414800245473228104150,4630248034129551831,3855518929074495962,18824215531317459691448955432083931,101209514460,2228553221272202450814935802334,107434569318843194419228916668031579787377191690949790198451556821662839870126983492280802,43392476823041253859090615874252614109407708946616994006180341,336490557743606,4125695326173929975,19797899898157845330518907764515322,261150558553991390600929787,2466237713389445674113899209213,3242734684593889790,222468621638926662837903871]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 677410919272164480584824952237931803407573996889087308077422194708783984930660287405317191485032967012169366983824794808820756673420230475536027609194697509079616968338212548686600714499989686896593452658313253495074043335733730969815402001302695459096237486506992125864571660427668017489630130646575339115799742017214142170987437021401155256631280935351884122191912979419311861698218583327379210189107410567109881820525384840478731352224540316834169780100126776643811381136699972618020231832775447355023722199372534932546261431226723364508866084936269655816541368640463086658164104155848824915590112420519272193831805342947537751739769013391141685026598935182406042688992157204353636551179175308681088506273510975774049632526239470056030991411973653286853959864485067089743977478356799938421495017703890422108040508057826812372004857231068359793048410270919211069550782354895348988394408964052681404904760048588839239332078475898930618077285222552792667483373430586359609337549461115834249619830013815088075782371213235421602246418816250755912104258028996389188455643465387728812702118989816934978763175601205012605010261456501940198234700534271730035509601471732062698499164093862781699226657822327169314916249632554303607589707621793912369543210909425633761073896353942530911642597525074304847315293703087565033182964773634251698433935936948856043775606458851551905255421577640949929386499447386428511202558427239681897159088880599260483752291482812981424681738867834611322110668386766785771717893081777624822166084042419662476838401103186317697423847659399763395938029621600795679320459044780634839539080346183993420638728620859907833356727643219900389798276478610426641809049732728469464757072526767867796806938631406088671805343827420052656319060341007592974694897018221752806997541402661278152941078253191608939208825983181333581993811838977435181076516512436722569287242521407693282376217555639608564085668276413101001258284423544349777299223216773406618157190874060618818649015779722195738787815615661523468982419995926278402139297545434329367710960588745320393025171007702087830969332362786310089371086400020793707889582664923333004839005782778015982745501155596370079586667405389048310451194102824987455689491868252720252637272913144416901190109155543553323110459101999976906638485374995895034080849682869161724548187621531847305851855320577498276376082700620214779876454443243480725234449211125175084170409747659256283573769898296620198080364043825324984117765029917368910097721867690537710202830715062352279578529687274124267850549731383669263099183675490758456351196681131429365053542876807862722652910241261057024002946662205042971330533148884831364713494021056713202136742463756755380917591313069715541004776359531063331056613003681685826581856767775368170621774859388899672091855819034552633392428575246610006930068566016947886176984669671592474341349930033278909433546)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4268572012277268817378808963587,4100212171067032228439365919236,2846554257901986309,15659842680596105442085650321678861,4017683700299801109,2139420337929586730020476232222,165508845783009060923389862553092301379,309521760131561166825890373,1911591006289756746950906520134,2505891698054629703074910249547,3138904102412898656251250532858979309158784762307140002380,115708174925,2822658050524411645567264465486,511824561475930613117934250230469743747664,90989360896332129837959536401819945035682081055317,261158970269176840963727958,170161387157154585189711884206973067955,43392256155666223236687627661999002624036322358483538023850686,2535607091896852215377641349845,305894982168248144163709654,229723652836803212342010635,111947457292,1355848462382493078051862744572649542558479,2466248598445701970702373593872,45200429401053103545657108843934159722446840024655388530222028,1053661209739203633042326170863596132047535391908930512,5296933206669608390130338323956056114736908967441739424722,2812828269813671312264406639571,76513321940,6106108834565307365669746830673456101232578636464762790893,2505848169197843091267099698159,538817876075504,1555031629845682259181345481719,1867720094186377485040376720459711942901315099224846131569017946040634753616618495]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 104001175024258406168215146439157170806840901617328035154423883551992432869241547553677263004063515461066338227611660618646830557689901983435705591740471831914749966829577947025490569215509166836637703022161600848817647212819725126389269266870973903377358903591702180455650236194333144306917927763403655059528059414903357842844021236943834046687994641624133874637998131564808895820505239299872134110203979777904161082286852757497526037012039130945323035110780551688354902683750964501362191812544364678353031355423695428501754406847032016080049745503140535957675239486000479208647465832236138063612054236359455890740530923214379260291581271584901767329086692307338043690889818410630517874482402877570895792185390326796637382055654485520850109152702149032289564458350561857475683496535509702796182503977749441760468901838500629162529107350880393586230573909123583615655515342522126124975512522594787951420635564824802365114283084653191779204463230339142075010260451211633468851520247426011111913534423465798880899523182681076893207972922677810353743232311849072617031502238107336120452463379338244182064480705888444401906060648072414478902100022497114362671525329210834123855901982021592988770644830449793648939433701632001260555909356303079790749295031912883351587438537991970716687061402159045630414738478978952516928355703319795471913969278312781138184936797639874747878365292120154455834489299401341550912672183276747410244862047133962559869162191096401921265217328385112608369129121763660431751016900605854690768070671944815217239580426242489777920504426857700681518706393877034585272957092203951441940858725652468840480768111382295779199212953533223606684814359168444117796944419620147433491968628265996218187728171250706000303886341805433785698756677952021373859031815212535520330291728907050238384138073469991783229953230814719024244520032283431988413405308800789831330625282387278318246943051514263905709673224724331890429597951993013935215461927807381704481159346771013296879545425001127294659506960723778182487850316541301393077700585731742333200726191654838303082850636197653221513065503059202888850411188756006670174201157825167868687201007814961765518074932098911441763940921917480377541326756458785989886879286087336320911993221088237441609509751099071985412675488340250521075268472980598879893804664442625322422567213978973526346351678843087518228166453271807228756668619592644103953424194223024532843534724609398390425893927021364717038462894306586748682701759399848444761966587931703225140766491325450548597825086486700674800384354895904726990337427092587162089143773072807162558708767535504606723140852409168986145331326889985896884048648127861070402066994240961255610486299319846116957595652459110024002347719358656572996691449665897334456926277397867136932405775380178953171036510229735313702448054487159556281768263283205708954182734085589831283505487815471235380891276435486612907040415500540424379178163704434196561666278892099796615046)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4630261234711536676,3405119383649788965,3050432971794649077610860651560,355459519809084995260444543869374987158699884175727278485267457532,261151148903838347765261823]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 228123439215088698615897864196582608589535973076337264710368239329096224436975481440585930803261779084222547494439228602746203490797086723241343487922259797870537541993421556335886597968739300872977460940635104968982537094992522935084252197182780942944827610560988458612361256807603896895714789934459635229149188600838251868578920133230052630745739341705771924247214467455992593422302903659760720829920352825922245083518370839454452619815405487294945606011057720888905122912774270856797095005095996828032020915460955794394630635803278733794273545268580708850155084320252058781127129463188056843745823887915491815623971559611218730337998290381819335640140928061267581377980570601373780676606659191937498409296882949663014422995387536226300536723846163798618432176851921645178530422588113046675940600405759509610819976965037301179295331084675123386978059112008593868051014452096590280734165441881897424112937268793615592493190484858915143316342720190836713919187377694727817033884113867119978491549653010476391552147923423949121756558597365390609681500638245309429788197409396911915431832373864543921590464638603101390253486984592491849295116763160040178720842963548771526193818876172148188529948357707966404492065061243637144675622256155661493068741153491847123375423420644887333060622046553351441941731774572564717495008575291762541809166493608663799750427312447445620079894179416311606451749523459536711747731535991549470024712983975256003485211172897066828287054911332032239145363150953300647743966732493718995312413291828701378271490224423960745932935279640125542346074915813656690574322615197198592900431490907890156619595623980572500131589709921846860879523720164590011379027830538233103499804110233435828895577108745009804282227668111246667664710300680888401217554879909342913482551159299786066098906926844445888568195194203391309551558549710671183611785295253301643124511347097011732304104125128914131587781259728760811899466181224475707155785294235994694022171471163655446908825761087943208053743478468590278133249122236384339102317912241100660842575017557233231705630665563856305089547750148538281197646284681198347877234689533860799577346217052125786930455278830985860941413612329983202690932067451020747973648725361930159522068192036426512450498776619481707201299883279387557921098764962119962372725046244314807905809051541739982022142902562585813641306052685505625161254536634421926659449876911353980310731603110569039655930061197533723733884568604197772137632158321793940133997788694692255576198919714146002447085633114318979570054651555113631925190847064721263695479707491025983089541522217132357842336283375793337573255014712430082803948295116449539163344611199669662204271262319940262587307722885114760655709142627499391334671570917773080261977660067377631222985443776216)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [17524833862177151436260658332739241,15659604969511309263837104999999148,4486062470865823440,551988664084178,16307889285958051210823823255578467,305886717450398385488668517,4053716893753288550,170161874024146978508079233787874289519,4053716893753288560,3405132584231774069,357114667098092493930228377548520004092817557302547345206398986192,13600290540725861430224723993040711012590544743699504761208206767319061531284899801087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 144495481927825292397932566535559843365958726312584551157296193764472050293036252398442259848067789838696862605377833958583180605572963518171980446593362696046216172112731809806016236836203087493322233646958718984751906572403412055700245030396645075696448278724396249359305807107758773188605478301165674050437827838744177144375970764337830479011918611865871868351871333183852460948250946511325999072653903241951649792328246652383584993441652824368329244489215382869582936456628501025721849093110935346533699640820578759264206186356770526587679571449007385538392872370284777205137856290657398464527328199459594775031562684693171226342874457716634668776968236782101064532220993502358301514583375691321225486157113227660974883272573171320323847491972466306983111985080525700502203893586487443843760880999693349737989194990887778556966044461268742541213300506480830895473599401577404750312395009889005279434900912115079299172100980244685061512861311369766255244143443491034006795396707805947374846342233881447460031911878132708178558373049437837112362823130555373025254192178054147066646985138850104182238262073557392090184586522539021564072350031925202703909517286652353243683605885309488716578001069489358504024933195262711971036540318725632506244276932584296254079142015086656764631938941304088156093981593093195185095648520530193287672257312597456474657393458255334800041014721935046626421425547524420138317543978894619325513255296322933869374014655559387670095972451918896075347168349690608494344464436191183160797277458612637389543632425794864019413206142089520260774007040705157340305506507041087662186839606634060893669032632616645076653205449311234879653291144801559726078955704728659024665584850450851378346786504824253009076618844148954280959665869456077994742901242277749730646277894217787264988657006580159911135175240044105880691248141486205758850167724870160450898276125517241036012269159490712439907214548191166548927739230060301740647277071491182991136110427094712182994316655924052008687199346841625037422307783372220578305635439485292851130570680475679559915071906761404884351112838601627044651959215722662460946401460942477860284948189331089540888786882860036086144715693077652318340696181167857794623875763189202726666646585662141895645316957765130861221954539929943274147791741620954941966558549373300547068463635814970709791770861472575523359447056656293434608734666349606596268062038524179329746201265079574998646535690403886984192852015411422614967293719453356684572307316810879782215728426793135218952512739365174673636671324445874112895937348245361328380060845568044793633744094132735493619790459857660801689756615091775606163053990403399027546833493008704984583380316005234412767238574456945472246446521243805411546512106664837315753780851096523937039072889622266137143629459579482917425174911922735867387332322926333)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [831964622108189970233221621858,2535534550739288597093896169573,4630248025539618918,20203191567123685623123961422194792,301054408372735060392061033,336490557745258,35274390528624593086571,28558900489821458297999871284521078,111411505271,82219102181609616216117009391727182674141669795995,1056677752508580269569394390639840846039069568494184606,3763604910925408868345191475369,3773395996563116707419159275692,696981374102783342633197795423546388785325,276875892503038181134444718,261149819495113195862010037,78929697336623003473201591502575765529690741320096,2228553220534314620686386735524,76512668070,500940842727612975655387475453718418336168,673538882395313499732577536564329066864259116092795338,464033369696715,646577465431437864232101770842372947152511217487227376,3405119387944757745,32470161110855148251634,5296942208059798533615037682009616324431013441248802384383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3080319147109900519022597153180730499384142340919614322926440474147893799423805608328386896857852751354503684023680152195649243089227056200750298408932429162904970085411646212959702759800550365488847705702749758352537756582038753926810044659898805345300478605376962574834048653751572277686335672510770582814415757101629406748332791562262980146547276575670533138868894213539886245459612245570161966490079449796809253536398060814536180237015587939000856192745802307312226641122094824929171095708788499992256864496246303188017610640495447374706921514618863059645331296899036647104203568255886957968842796435647733227163798698925413035161613925903544643147006108751305880864422008084865515641205254985844842858190067667430279514784373405806841524831310954368640080443757885238688265864630574028286929965780486540775919147423266591337054229787372574918334541492044664243789840532712219645938186848209476198426083147548163090927472840582725577888516765847436865874537297164357417611372772373642854412398670900111302202079013591256280780900479362849409532698900338766854465155862273090415789645477601206093263316055952420847263144109700624584975945908598739388442949408374994652953307006316015941652406815489944647947200417769403384298329943717529470745469347060524460976626599014967145237622011489712829700313903362590496111536511943476505334604846943833406489104762342017408744441096790323622202192607425673788626206923742098096167269443947027129702922243096317956361276599482969794147623367284320312536786112997039263662282672399197586168712633365602199932057502521879976514400332048769572237045945499249514379359830604966860025074299953657845223609292178699766352397983612457582049822516979510933238203853207733160144133476856141208330998058819047340986931482614860033401840103065942251602679521231925022309043581146478972267257070281466119578916110279204977562412093564250314281754062721915169838480918141757036424302203878178266090926567488965327477578102154257943474675960500549588660779339808736032521336527884160490774608463290826797276179116670653517444672204867996043336376657649331374263923504477880623106319141101510973249594180582836424541632907223372084975317632535704373209337821810665615573338415636913931669205920216537830651151615976490290109755572599630633276363684247069563059011797376560734517489276108027295265605074337815172552501264643690090027580770004573632374911102494922983342752025265838753893675283435713912280741188890963658055499644301337159361950256036662046711635216523670037192837825579262444562170256969384592479246755768957170344670941677100117988617962769395136563189790984869933900436960904699987648375462145298157502482768693146745933980324987265840193348402880374620951186828211670945889656118491868675306317463402121726033127663653580945504378206308051291379244440)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2466237714718043645774659856969,275400987066951409156767976056268263593178952244570698,301058541290275644221696588,511845829367529386793741775046173029706322,2466237714718043650173511969461,305894982708768070848752310,253902021222753659859348151,253902021312825652406758072,3763492480380868238557358762682,464033369762502,261150115777978264850508488,227301668694507496554769144,301058098532389076026010362,85080896432395980566785874392474594150,252578308395567444243251493329087114096,1176117557785070410533776820419128677542910,336490557746175]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7974577562300129834280866252491893335600396806521105928533216093451521576806595497865928347875914804350734739935010018815874297546047559524946077824992922837528798343609046506866738503978532820091598099327834547372243555935233660864962041670296432843261139393794955746581052185494716756708127775576856424674617856595457781429707324471098789399893624491306081527340128789031522925715714096833203067987587547615632607804011239611823631993403422323621197398527446094351058544159001309907802450924204755740550978336496860664972399643639748720249768891420641686454265012121200134191249860183042354500888343483412770851067464732201452704859290260525752261000004573425166294063362957798208565799869087911665340699129671519823779444306407508126641489838749356274809501852980378956927802959831959540364710677873411236837626776521178990465166525139502389065953799208053343878074302383927382591032328803535807249962645650243675188777124548203201618194780512368031648841593233771909364103027221360179123444681116475379165172769179144189705791009725213254988143779128428665766996985691555115907531857868992355401721123609368714888808239396720124283116975181428396717129415576081692476491546253719903358552064946136899880113239018837607874869010420556250724569663013849791049871677432261855516437383541321959146325471059221455109982507607598275860627769483636642714377810559116493381201145027784520831316123724990753894042944576492762900298151486634798223283466671383072587846375780805610983316750277771448449802685202803084043264814728473152511969830824696645012059195035909636968485446617041499593101691162498810181973342704812898093916721741482929760382691545482701954605958305845136579635672937936938736539070207087649245452277350047000981448668148563161880396443970922131577857802495337777202476750375258975214248721104937224589326394633104635668420435364358780144281676315184734194367597856106310283909864122293932862168432943111285236651738759200574153405751935314146744172056745437468559307825225042636590932037341801045896467531079164546729294100410173291877866991033751068725508445256799313516101794886404155150664105730670515598524061903180177646659503772623202873042540770104937248130484236842658976411049049083583917597876948190268968336250606790029429748398506214670832699061911436339367693653943150171457674235150424457316350176623032857637286481305411175612938403331803430403175090471599202102261483600089011397879070410598814873728226301923460240170034256865594087161328614320597769746741969951025619788029746714845890421694087387663834553551565258119268818265689955454978241650595488564683381364012078997750360838341560339833854661911440504121301757672203984753689505872349235019203323231214597926119919984305699817544826170551594368373287534129480278391823237807604622319242814999014346149462184)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [459410703171492704633400320,149555432050354591664331365840530320412,3518536352332265516799933569131354422270040856472310666882802367736874,15659604967093457588403105756785709,305890112173789270858411192,253902021276796855387794617,2228553227175755047148752350500,308309292032635029942906149,2505885651211994240328923131179,261159413819881673613487405,4540037459091303783,23041728506157336133355975471410536,1350384000979495235993874542912904873815497,4630248007016656330,336490557746635,646599388089470142833299208781714237913420783469899230,4485992089236024799,628619994813569410913279514215174440094122367703985639,301058098586432271553441257,123848300354298827928026854884646132261946289608365327293740400402128672095723096698433023]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 544709182957211987019108541446815213636441641040747394091044340047042673740357278654340938512422312307960818754726318496465825749078817101554915146112021950855376818950252130489072813039216726340783320477193135423473848572244380678479410080225489843774572469132492511141139521017651288293814225818443531228777299012545612126244102165453991237729499743074871586259678875368797932100429847388939040869696668755626999463611105062621887211991609072466365901895279664838291233399681498084506229188417757124806717404331574603339914284529839316855789980203856600157026492511795818437512623662449290535920574272059870563667943956017575237970172184230091972398586287693468469399054425837848657796888067612208056588219944672870792486465930651858185692732588594885970360470983823875906353439068965039302562264112077532378247805130018414173408908310208897074453278004523818771789862861465291591880524252061012628713994002246724070988354675281264441974166614155425619755345803713701274461506669360318883909384626830190400918702099701649512375388263661621369427028080723032191072138477214394052362845430058899388152029759304110579435483810163806075305282421121283366753412997062217781541237961016221723116739443961554365110949250108232822869113673217634706643625825050548657534153703994935480627669140886191450324818677420276803719557850564821112268293544492361271795860416709191774659488980564102054678931165402448676829935345234017579879001129021239024985029377258341545405445816825251905801154158822742405751266576347144791779441891004275993879808829922710018406706878110465576149793770509174104981785677115820748092360275243902912988619352483221824222876172119138533866589728285858767939897911753857049532078929343732820359197515016723495150155034787802428963073386901388929311387735175507836586641600901753158833665503732549302081924394771835779449786212593175240190117190849272846360896937444317866833529913026820821988032468871981258599333363606945636295347228451761313581410636355585546054611855630326623393215258583053501202282919972703572405863232762647520015057386468355329840898703402504767504533734829600809794783569102526455696843281192129434930071120856569589479825147917248810300928554641943058052069711330641418375305343181689091931395130248429897378254666565153695737597720416878944618229249442767134038731052390351315018620858061075612050355767620949954291047420854028756310435624696565334125295118979982669109649412773711673225830719057549466236583289955962536675051237716685559692826648922809890339067050876282444691499281501046024208622409027786971198351959794603837278126340363205802129540218211509542127782602837783821017888626872040712819112145863627356270145410677284834679051777430449447790855887355765395208115385143737646789103275765251149606343229496591075495074265257234775048632828996330)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [165507141783267514213567019254441717269,30992789678532008598214867998977559,29517763210385475907277,36749247195020614610683,301050276302176912354684669,143569037211412971204100623648610758553,696981373615767782922593417164850370850729,15745023091536398202709564798879574753651929020,252571250958863290673269543918372564927,2525669720921750189614031712192,3981527350535794625,94768246722,3783299521305050677263940300739,80757600544266084901756893431337685036722810925003,90989360890887612697430911022711485025384006823893,696982703330798930958641621352485758185430,305894244658814945802498008,241813648884704646470447066,276875892503018377040211932,2900654636356612062,23762162853617411600352,308313424697861878548541409,309522645521213707139395555,2535607095586705494855033204709,309521317409670403855232998,85080734133502650473727616095751122921,3369037809536085994,295011108088938316237156332,20528235079903912113953252200722416,309518217924320462598320114,208701534226686264848368706165713481718,170161711527160271948743985524848078841,3909592909584805882,4125765703511388155,32470161148255189774333,37783490024808610934783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4761658859813999033619556818274837071375818463880099391622545486845920762628369463128771594428710177330034703733450938480709179220859314267807170855058020254273091108559109340567130385739852793872366860526299042883153387753251204925971545418076349317237526561440540861970591248365689451717106397119785533510177937489190710627081176748787406774008212097357706659061080487885120696225446032605821362956420213586457524377234667140251635233186365786649927460530219779781844382836038689160885608647859284621542374011594493971080262043815556802480506620530920152007494228310291603558504435747427732236879594435348867183797823242453887658986356174838386250254909638697331977702721563420781424340866803867579516172077050219464465641539265018353536594081042561658572032635800255189427971215462023368838145099936536921839026509630756925548780317353345423772593379216634390602183768200152466674189027202113529973223107065123936713550594527311652302099658194382075580984763962555205838415903423989090053776157929711426553317795439962781110839825630354685148100003007500697347482118479787872909814621268032981718801562546489082717377194211982394174487580442698248583000193763659216948466844802259135810230927448710015197967915182716478370004453794831905499732602137514783106667024563859515066626648120383759013088240056549028661892770753335761702913293709498532515677100393880941269584524285795729704838851198234565640089447260447140099112702880741024345489016880947020479521040025230706703661771458141204079055282813736692327263866094978660035419070001408533714330588470505242446497514319756434979938288334266528404249015865658229622841217210976242554688439744943621749418382352228605069676250499443059751494889778983277335137261210675343444353877187285657615827198449763318856961046455703814099779972510843271086437049704423144569912248618720286040945860107823010415181052679497579739667481133460419206827633564436678667764169929759497409709489293476658620325755380572916550866979283662539738486496731786360159110635016771256146434976499852808494217062961210735748539724817652352488250086472060282535260771599087746474033878328919375661023402216252988325089935342969713441621156303993952009222621259322423137840480527961944386988516561877354889138958121611513230442947986623900613203032604306413883898472689643180611664215419456800057467609698218316259422289316834173866905650854120272437800110982894377140035307151259249175761257869659744664245086633097372582860537029414854906881912977422708384967326115518446133605924602154268278666915474624639202119934880935625630998686633082215513676300638837757007832646780327750058456804984791092694810277444431244219672204055391888463485467411620696961917246711352963646748428484754067225874544695663303526903983814474502737953967397618487260568653216882111703680713138193323422559324275153784872819465686528830292190531708635695098391930184959794941)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [33208156686498232381443,2535607091159018465829089357831,4486128434318422025,30830500685096632955806379701874699,295011108088938300935811089,1393966071924207005490235333394304406007828,25475914766627096899847910121713685,25477232093217512236695174521991195,3723878398533872721521858097180,16771407327461332594139393022149968706108174369,16771407327461332594139391546356399613815599144,33798488866542830006318,10214966459026624975600966478395274782433783878,30992789678531565876357098164432967,3783299521305122787643125903434,2387020436816935488611519836236,87700134735009423412305054743810055422005344710761,257530865419563517665390710,1393964077190173596047091837218573157544057,291385068013400438760288378,199393368086580535796344335724540637400,10036538719367302975897660909734995768091586877,3119722547176363657377157427520,10304702164991478401066422056661315,1388479008453439567994210458963449691648398,1039985999959138827778778063993338158035348,2535609509748473419229479874966,37635573774458804384152,251480184870609704674931102,37635663831053085716895,20771713134087215055784415351222690,227318677565578017557153854616320651685,302259497341747723753042342,4558137662458442151,2900667843649483176,37340551996411657499052,37635807592157880824238,1053683866360211352771967644257314650049991423959249334,1393966072005891313579614427823081800905148,25962603507745050052967617268822463,301058541002001273374519744,35274444571820121534926,1393966071681343049367623747492276603761106,23041728506161468258095874416718291,275170723114776029114775087257636975065,3451292827079378061684558070930269818033577728108294274289909407461866,17000242762766191133218427821267742912092763782531512694770992572790466134940400103932,20690563687422758191895700853895679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4312867962287121280924907908141973952764632352175977544796108477354571444144887785955241832637588154730878238818896876933725976142218501819096525096089563108969530308500841523894557142758509850712254956057371610491014032416342794915286050468852487730277918186637261469336587295371553541142360340501333868390813731293802625808321898436256887323267213524147297714473782504780088426090932079096291380732835053539845717140371231892435007401715225909827705736979511020417849546057845986978947505471753153208850177144962949821576814341864522707038001753208461438009824922627099635558321984416524916819420910761990849010330666101273849886102037169050513700579407879283611792459686699292617104937159329470359074599895380704669769026853910564989130540003124167542225973598074167802732174872325316125268536879327066456102506710486954944571516833498654696494573888589969418723342253352638266357476192689765272085945370297165483082267484812334832570071705654200666062609476530249907046221191092464712042063106010633666127302409985648100897977059272358722609306274636205272834459859863192862014734569787908860337574616816108370153819564299692561876036857033640918631915124840927286777160952250162527913021265748616087939232408531654169585708161175884283924626957804067597327383475703705807537845338046769530608448619746370295050776531228178941380301804489872075225580016797008366650138878961380195625674802430650770470779322594066847083498343680924424178204394882226133142253271923567715501899824373138791949627156563782713026406415475120597402582284591902227071936423470078483368076732994908360942364415699083260456418245498158353209318480978840003666129666220193860696692095395810092174800142606743729673455682389374970410030296822874623943318794858178077336585572670481482720210753099548179326832184015517442251251360480445620615672917976148148822713993308228308794381188243885302476231761018400247958290743961946144070715890475707455488256008361439924400702318997348094623298403903713584470110617181436680581008452231356275333089043968266481165092119015311603278830972163139613204816648917702202402288974966074213023306902927036392848939374546813553555597046739009289259603598790583011690952222201788016763918042551259757402006586551521278613857575571515157837239794719421525341364362970174314450296217291986719888584235892107005684219591063128899921937057670781284890433438514621031217257580491229549851960954209952968602023533560285345353849345595061639711325198890940577542746236741348501509341277330799407301328087659210577725353852889516183141445767922808944261641831087503664927079514808354295418929680839246270679888390753080290692254813779309476986518306585532954861324463628916160616912546595723765991909911247845220686592027009728633267680295816730397990243440586654915432190907077079340724302267763784732906360886689987691012269523939857635417159317734259779803116879614)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170161873984538946456008863840242545268,169497097608497178809674397524559540912,102822359737,696982703330798934589699265315005591990971,1546411240561970826565175240998202869199554,2436534410725430145578361467599,3486192702064917774345849058104,11285467568087050308893286367310016156786668396,2738454670557754221,3729330174547211118,3459098780657955697,472846642590587,4269801720039977856,1916598574063458259509621684160089956561798,4558164054496523146,20771653705711036570010122649645966,23041728506159402222755218484409231,170161387157184811581522937942890001296,4486062439458419601,23041728497696921485452814261466002,20528264790460131840080213330146278,305894982114204948635268071,4209277832177764939280869241833,27941626126718985411607755561275790376362365224748769514209229000015000575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 192839325127804508462791951820431097935403495103310933024255593527226153289882267046928203529172033450259159890141201048492325243334649309603109605572297273111287669773468836126611772329722836295372296502580320445059822611659098373292241779765497372000897154366633764636364478622519584437824195563724203684720085323029040773204653412408736605280027924786532302310524336656028578682425716817949002092489277970070662092280646498510834011881549977431068869186502242003951761001866464054896693280958430805918590582523914917155402201034373571566321607054340961529894395022243302064525581316793559117459941793358389628816912767046977107078493086085026387277910481815435967499998039515420274225455306142220063404028364600748482016026134487239997646689223394693002336225975411123454891264177124866739956526818748588915126242386874773105574058436006921240974834435977233853857516578495284224237950230973425478327598180234643646167396315967038143494766186586023536274048425273759784771494587228038322904165412435158051969469862642351709758996297471071323095152034084352595028983286624128091367971244578823029279216653923604863153954534296618719057039041515978019248864094993589178058991543871537899250319440871325353710022148200145351889548071227025987102316676902404211202326134235507973966710863738511807027876411236056106761407449586965579980165334886137451596032929174646658749763718824165395289186224017254601217171977594228132497063616506125041533520979617119255557255729950295101087805629179999993774498901889179835402872798911773688907393056983313937468533535355755105528702024469341703242880125760799530995722460404449298253190386085363503423581305547601824078265012778695916631283407190001710233912858412812129100666391371419176789738859888179567279706216865783371314848091407506511461138079086688076352718843483276760171837680428216523292952115286178664434338088724238702714764671784299720227362471260878354911816209781878625760680157352337976474549304489738237848744504234074944993628978858460270380375788510074117830819440863154378100099252930790302529222544697881501093433316643122315091104611805671041508205292918004295545017867742818303124733403880116551013460753029809640954181126277203142885511099758658184715357047306233430556051156536827736956728212415948226932597649942184172394476234750930872214885011534731700708456295296819398678642451152810568753063125647843888404903178225693676953974704137225261797265322508676761232734397041178396948110883751804242660016819263242938938383593491310706839031834276667956911002749535935755768850993057066282549349122486088931782456794153022589803667893645742355406805980963641330159270564258625914500992092919845204920581408297441706669131620140018483395345633271174401498850123486631078613948644643744543372932584615061777012407051139987473845528533513495812903029275441783189543545612354279516615316729144885388935057912155927666623485)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20771653708129330787032541903139858,3050424506805154581182138692627,3152895787706758165,302259497341747719458075670,168166571379957878284266199577350288409,23041728512206245416510369722676252,2535609513438380744113234326558,35274372424054317790239,33207039987321870988323,28558900526089675608296530587431972,233954513109726622583165178580992701477,30992789678531565876357098969740326,4594223630059451432,93547390327539894691097195173564454598583192302633,27747218134252147848235,265991427100954327112660013,308311653612226236653712430,19797890041791246993900453969015857,143563438998955224566135576427246040114,2079954478262363281442927653939,261155133526670056931210306,2139353838155034741221621412932,4107742508908590170,29856974738307892383735692444316763,25475964356764217491943253638820958,3477168185889272927,2179007819424666690570567660867,1040026541656399182956721675196043723978091,1334056433762129043102191377465473746777495,2864621454982067608,2535609509748563508813944894873,162848685761846866057795596997082920351,2535609513438380735317409576359,3837508939080611240,265995560126508718927525290,2525703571582568847682469279147,169497097697633707674127224990917899701,11374757676455985594521967316085039595628705263,272036794086725628999677425,20690563658404997016498425532462580,93547479530522019908052590535321751124778112660983,3437804626022148880224640048699591021910370372957977002791014625883647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 156593315637629358845863566311097182646953972478191217511223237858444485760454928582243194719634465678925872244926800116449272825146309920084158838091582057946567762914929516794197039228312127258443913920401427054127580070368115237378145920453843430563313832003756197658291966181271881371720626241525619604994766038541016224681833055253389323644092632074088098245942261222552760104243644249148970251784867804147621040073106639171778917878241604756476766211843141524571643661103809292147824839313466104654307005660233978747102400303933074267238928464111412035110675263307480629355126080370850869552023291156121875718420411146864413606509279928752486013033909765689545552052786679126119845595731643246845191889441986865424640068351668154775330068367750525306833582405184750342283922462935650170848967892998755294120012906453317161380054483328328055910537276363754583001774175387622086322046754114700668351154122018435385743451990277503766727092860820468228473609478957758161914104740445863598223901284446201084146006498714134637351019489682518072451087030033295575118538156571594536231204612839144066468912063056513231818740746023480370242917863566586368523510726402017661969873004386737402032608353041181105208222798825258571560407550545159714893220164426618894892275353487405367814507380441045589194727590578728419832864737730732115933808019051601311906708172891148630829559511000874343161072963435692081451488090534675372601341969152738395264594939059224520569033504501596714219492416288444614905103621474891289724778716797060874038347338342950203011359478710153943563248981282171646775302592381726990098838457644234551180995664353148132417132291532525416879813313076328740636297819455363782541240136046659563052236387307736477520570520341822451341874106152995838251839532943936124704628078825215649922710526315612703660207194166803486464917951947964395135160455538585177583679586591686831452163375227603356108933300347219434718446640474824731791389232343878559399641532158028950854475750880887312308894107026376689216144876000454601057537997579433891704182710117360692222550551811271422199579032457068297505272514438977402047757679725937943851306319678565571468416817843515882521722374638390098127015814984580807519277873459108777581215599892205150693981537618819051223119619231532603432691670701186273608585288611094258051395393562597333682710980093417977404779226465010398503323227454775949713056782973309513869131364095437852048282085788269936758423270335457460292690738224378636261237250951316565129226005792959870286914477320658189959036454826690946700543086645944717449171986037222625275897673532083065817758532997338135090814342000532313096661088438808057354032357636155973615715525466424627484555763448755268090837067651232354782836972611809810180482992636178003800172777576146250623690723033835105025922522904651248824865928361140727567411976254486892109816497295791165756103703617100450295010616246521164205612)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [308313424697795897379829282,295012731618618159744038435,24340010744287881665600222415861286,309513495017317664118584873,2535609513881156660471224088109,2505862679702257599573681387060,2416730996873926539914798478909,309520579431803472500274751,143573987109859426783292477270082631234,1388520222635203628021060658273450086020687,3260969004756776528,295005056854177621121873496,37635663806857926162010,20771713134083672740419935598294623,36011359356102146700904,5709671412660369677701887191893856704822556266,6423311598550435232545209456174082344277161579,31879757181105272927860,25475914770253874358691797645833846,2228553225847193157073919129208,31879234688781707261626,25962752021863695313028309580297916,2525686645587860679074663118593,308311358410295443220346626,170161873994446093104884662605880506119,35569538438201992591113,3333000207026239243,295011697790203145453451022,3763492480381300689676313409295,309522645683371894986716945,295011108016880720856889110,295010370147117771401082647,2535609512847940792173610350362,3405132584229156636,37635699906023689303838,4090336455013078189851198175008,25962752079892577412450061363230498,309521760077484973330577188,11419370043260391906675267592672660815545022246,5517642520225549996311261365902186390740163351558756677422,2525669720331399946787579737906,1225160094821091175941169246436365709784884,19797929666752393258261807511516985,6302295202925606600869160734652249912454521499504590632770,673538883778155733933437276586771028418679950486157174,295012141214655439283828599,295012731618552189046372216,252568654493521373645191966818897377149,26713858069393739003776,3621195402294605711,33797804233620110849936,327668424521680,2684411477176924114,261151591571659518334744531,265991279527001735822718933,29856974738309073029393002677155799,538787542874083,11374643328952303755037641634271829201831245804,93912854803721856229797317034026297670855089633279]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14434519519100401772988911445415711568136321497439081466551724919285748432779836125226440098036859998477134255549411727096437966563012637557005717939306116582752288935446196958745004406906387398806540823292670583251698105374189176197419460785541976176476301675142349814995796440944600357392600578731114536090384790070229040688980447557927408422012703157327090612018889774864798308276555266390912980026087552019490539849218098497466363633446558715557157918838261680687199314590822803182668009185652126629969955300668590314473695175158533254001336406528279207481317159474740178225302349480756310584161621105169856958748208346791350847179886410154514351029757274025851392150796006215820638516108896919506715965526841485253310702851983937236730078674221034250616589134440453062898609728005031474332448845056252704050517016267840480895526514576701677200132716491236906019054923520107853024337949684084848275878580577566992379751284086763531836724619730990600155362492125002463168438767055917491077222592153369162200976725875057453166893066421421193145373692392808703601074221815360982328218989172118097470434968237596899212706579139259802296735645969150316370995147752663766771522930730783056399487869409846482306362689126357952607148365666405262354164224275806468388937155782236491304890937113710330295945250584947824525386814950118598678653077261508347787193745672967430829944066545424561841915027436388655924395930831413802328460470652888731581218627699342868356305587017243680216108630571766187737827999715204938182858357558620779517404111477216111082389878595586756676333501728058516568650782001969542834542551231707445061358624997209903087976271839891532981588708793078234286695563991214931820042703436911227806397465621156032360395380661147658906227703343713431608480936395274026470448107587265043727737599550620397812691474560947236824767358499797717058452032612819623495308016952259476555878893221169987045618609543436994661346570591948528346271112029796843316017675225018603833651606001756877385918776412795729978071343479469213873771632283793680625753112114117683295393531262687374013030426237671607229712583633276943028440774913672262105474583581066143269174387113429572485197847621562961472109564649318228294746247222403211078135149931618962890650188805982689253333348341090312596437839056918904795008467726982893279311704982464459254052330493987896957750765625385847419872562389015922934376705974138190536354414351541732779181145686277753374947061374750926933819329979312430352569307028528505467078106418960450268041535850317455897551915121676904646626217556215267536738873062663240391667732760567789390241547886629539801993279943868661011957334275548944494736391747706783677292694567167389575507148179805143221669430141633926633026104928256407551866583758408445492021716877073568686148204116762135925458188666243748179013893138428036655056037989921388656156503786015314366472921295099669835277517850030481689275619612368935255445663460149494434027563282667534799004370824877546473466515893058058804490935573)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [36602664210315654477828,281711595204945775912859655,265987294813891301225674761,1388501612712858208979837076699724483049541,34831632655246777530439,3405101791461587016,332092512811081,93180765913121905446128571989798225862300461611087,19797969280835569518417393873238098,295011698258590702987819091,3723878398533872701730648799435,25477232093217512236695173716687102,2416724952245188607386301282570,6253255345617897852468810673509521999261766792003138533734,11374605211345438170374369251783883721653008770,33208084960996975360401,6253303239392330488082462118965688157137462496537094568368,35569466310229545761201,20771713130459698934467073844197812,28162414578680810578610583004779238021747772707103918913572548713346415103]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 23603171643113695068744805160733353122621671587659942913067250441319942183060567980720768072598231491979425614612425901566081513188191204701675055602301029100824719151894055287829298412269553616125136921792572978948320780538901701708555836966881521410143414614070785271313060222147806005634748017449404637286285885322412119120961304281567031813504584960957936455808466326136473352548170763335848638837630484487731602584767115988821287344562247617982214172212964926755234401488087650487843207489087947077064291651901080910959816356691922358103830367356537551090514833882824896956234694603721505686145004047423379605628621320054361590962461724445156969796351930016598967738423994742542909864461756125653774433734863757310993937674277573932035933813366733187613364208928903643542521258295554347343246907586423578506419547747400459452463988657820371307272617884444444803782501479150895166993759630491642542413022018013273025107655874949884857630494575987334091988645543323374461986380552736712652837149998576581191951731448901933985727128987727831210566749932411584406883609767636347506315333436562755556865584871382470340426182602744505735081571973434241780368082188429090659874117144138616023210500830291835363842727493902603232970405522717080302054816816249893885647627278179127666816911002132601339843174135275026627092872700143373050780412180528352754838199388656462269027727923013491967755339854740850305591484065579410527156931032534478288299058953183602629611685418672807710028343901423629013163363149978169329678258751399050042986920721507659531747514822069903136753631700238803236052449378644272763097550898455153720229570966902207480189687016059454390944288536881438224536479656861161706027044079834880014995307310103587258609354943087119420216193208201495973611982261321349853105684411877217075803765067419311823857436093026579492066258640479498014044619577943117214585248945268955100112987139834649473236375432085705319863968726536459870424228961465465784982287686194906386919800487678244240512446249642075300627478822530423987360547109762652400475910080275963358759103804806335030268657956319944152272584467268739395996016748876858603588476104792313207462176393391652488413098144329647864128902092451036549431915873318582858265324044570276512685617934806361578165134176568295337552999149490090481799196696419201527873129098292813009975978501290472908590539120407810913684475123481505385842363359737539305345551240900755711832801173847347920685555460040784601222621355541409882087167213083859126948541134465476920732023466482830446768269155847614886474039997492859651800404634465452777251798374313788162995212940695872543612312268739831354000201886856576664824302781909175178861796855791445245869680677660043674552049167706616263363913463602200752689745778897286151646010521)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3773352469772257303688146205206,696981371668339547112164735785372838672920,11374605211345438536832426174107581562812021542,236971303337042981392005927,2476177490852416044204969442089,464029343234858,464016995138347,36011575443127452580654,295006827147071980487457584,3909313615108520755,3909313611885722422,295010368921859365391842105,3909388382436473660,3909388382434507583,3909388385120893762,3909335605878340421,2720464469087763272,543190959209290,3909313615106947916,3909335605876374351,3549128999011892049,3693384937729833810,3549129003306859348,3909557724138584917,3549129003307252567,152006028284446755297464083040127503918705171151706,3693384928871463772,327677014588254,35702094687,538792912632673,538787543923555,464029343169380,538793987554149,4197618765568031592,4197618765567114091,3332927621004278636,3333035391398329198,3909388381899209583,3909388382436080497,3909388378676411251,32469800785501563272052,295010370038993982719671157,295010370147111172987042678,2436561007091605847881825434487,309521317409705596817259384,538793986898810,3549056431244458877,4269685152475921280,538792913156994,4269929250501573508,4269685155698981767,2416724942208124122881864776587,4197618762345888654,253900693057180352771144591,3404994012746496914,551988125055892,309521021829217316309449623,309521021829358071515528088,393660598139801,2792522055609629595,2792522055609695134,3404848873453009824,3404862071351163811,3404848875600493478,3404994012746759080,26861179837989486836651,340889142705068,393665700838317,464034445015982,2720464469087959984,2720363298985622451,297428516934245598341315508,3188794843964259254,3404994014356585401,4629973125887441852,3404994014357371839,4629964329794419650,4629973128034925508,227298716170479831587109832,2900529283439934411,2900529283439541198,2900529283439999953,4630107279459367890,2900458905568951253,2900458905568558039,1584749446703605406305039694811,2900458905031949278,3332927624225504224,3332804475701967841,3404862067592543203,3188689285478366181,3404862069740026856,3333066177724300266,3333066162690604012,3332927624226421743,1328587322333023538364013871832126879611893,26612115992504192394536138495114231,3441027209422126072,4629977526081436667,20284846014734398791044142944173054,3477194577923685375]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1303392916338719846713225538565346911647537528704633675157081473482648110012548353770860595450435206189620311620170229595770089032118041220763873593323388684070195490442390114052773403652522573436561404046429183475511540795652551592410443522018980155098725537666600559647799723472811473590573340183928195345056203405597544334667160243659835121126222390314206937529809870884620126382566688197195658136570769057624111260943559793883806805398660979960606750573263559647311527355518050518872503984087538900568576408063313994994383015670323428571941886205112095868880520483722504659830117511919552938295922444178823679005749192989455351201325361184257220329317279795700654948141809812577078786304514893926331258984137076561288402320498094520698506205806278342769194251794772675343295383212982718032756048795550217765893144489667551814539796655777367253534855327714141135573135485124440206758557636047091046502934811741186121599493278858200554685131423389864032558187118540012816573190950349197947572474808439475073089991617586096596519412726805533911635048922121907585094474251283189826523875477642056225110070170134497838317561523076491743066190069641345858768456298376895118837193161065899949896219539581286650529614390820353680039495802513029613768230416605092158923368353432902425394143021361588438761192828543454891982285094507377717900977279685163692093779393428607255426215670759426852758198628406579875392241002051015420928314548138794861256817093317058366187807071763568945909027748715328670067597562332481971740814186604036822583460382772071614965468853328242886141544572006314088217928000829527314279883162396706259239154037845030366402373688728742209612411216304968478105739845319078998535586419315359037007809735670559290100150010061465101387276197227473924428126009305645865614885923612012634281240443716445028039606578093527187960337551804346173962424136639445607340515896181664460380948346284670808748261750649733409901248266282635014206272333754123601452030067540336164956645532939600590094704653895777740441119365683387788599400452410144087401703583978115444700090991894672197622480547785727842718225859628213129117444363839844158135717214273439033395180781149284902728279518335632885373669982877908166511826342005672233863698906370615095863754014998390710443422303228405640131925645295290419426813928166488102266185329253472836029400577439011501289793217370544213007073586693520052498372579440814394632145945196240765263950458799258776832977340139694156018895110488561010973188821229594880309632999333940085960757349945426203154859562786714223458866411231394205270854328255930252344779628267045063476589126521143554204044278880796225788929873419328760142555593128609774132202297970664177358143384182388928411534680633028562512294730816155026318374103159818017966493194148833672290311406931474023627296330270143344060499102965024523186083194782328188336263563863034686950129415359992017279251844457112403032979193746092029266862478748138251611348935064237878209598120536945953904154429518432758031184865933950157642920336420664269515715169861884366146265406077602638938475903712221879654902337666367039223014446130696)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3404862071350639617,3404994014357568516,3404862071351426055,2900384138241260554,2900458905568820236,2900529274312997903,2900659049165962256,4017487970315484179,2792522048093436950,3441091004450421783,2720464454055377946,3296967015181270044,2792359320372526111,1862040760768021310176846822435,3441027207811513380,3440890868369669159,4629977527156751402,4629977527157013548,4629977526083009583,4629977527155178546,4629977523933953076,4017487967631129654,543192569822263,543192570936376,551988661926970,543220756855867,4630243639841209404,3441027209423043647,222465965343991384744148032,261155133346521670568655937,295005647204031185825709122,295005647204097173703244867,27747218096864454392900,295005056800169633320156229,130083280787847178787715108692435880935307416845384,37783111678449780800585,309521317409705588227325002,229723652944902799149251659,309517479982482315373722700,309521907705524752689806413,309521907705524744099871822,309517775202462693835422799,309517775202445088764476496,309517775130387494726548561,37783219778036588035154,309521907741557939702283347,20771663611648759644268030440979541,309521907741557948292217942,18644816946061349412150711904674956044150127703,309513052187373504032685144,309513052259448690256657497,309513052259448694551624794,309513052259431098070613083,309512757039468324679859292,3404994008987876447,4269898481625087072,4630186451814726753,3404994011135360099,3404994011135884389,4630116075552390246,27893710950215860403303,3405128185109560424,3405128180814593129,3441165773926579306,3404835679313476717,3404848875601017967,3405075402644667504,265987294922175630145371249,265991427100947726281358450,212794558642941571084336243,265991427100947728428842100,251482546378114711788469365,268409573888082164520533110,268409573888073368427510903,262354761052225871796812924,34831632582670418066557,30108635455098540309631,552017923554432,552013628587137,552013628652674,4630252431102327939,552017923619972,4269929250501966981,4269929247278513287,4269929250499738761,516831403195530,4305958048057801868,4269658764196854927,4269863279804300433,4269685155697147027,4269845698623716500,4269924872050850965,4269863276582681751,4269863279802072217,4269863276580846747,4269924866682535068,4630226047117835421,286549955228785299640728736,4269788517574786209,286549955228758911361662116,4269828109657062565,4269801711714319526,4305962459794521255,3188794843963341993,2468265085219912875,3765255598414249134,3765220414042160304,2900529274312735923,3765255604856700086,3693261764239572152,2900384138240998587,2900458905031687358,24794892168196845518017,24794892297952102759619,24794892297939217595589,24794892297952102497479,24795396701117885365449,24795396701117885103307,24795396701105000201421,280502669871779273676963022,309520136601859309996358863,251482546053851139497540816,251482546378114710714727633,280502669871783671723474130,2540322671742041299,3693261792426212564,3693261768534932694,20810305314711457545434,30107626648762680130780,30107626648766975491294,2540126954376936673,30107626648766975098083,26861179736819384499430,280502669871783687829601511,280502669691635288582143208,280501489100014571170839785,268413411711666180753931498,297427631382417280946879723,297428516826132819005357292,3981663682461056238,3981663682459221232,3981663689977249010,3981663679237995764,3981663689975414006,3945494157615578360,481642735615225,4017692487531314427,4017692487533477117,4017692487533149439,2535564777426914143719394917632,268409573888082166668016897,302259497161586142177213698,285332469507516692287601923,227304030166014491901705476,4143749286165003526,4143764709392563463,4215875087505734920,34386910944130993798412,4143764709393022221,214005550966207418919861520,33945342142012089974034,230931693140413786476231957,230931693140550125918076184,3711348761387056409,4215751927169662234,3711403721937435932,269622632606906276981488927,269622632606972250363510050,269622632606972247679155493,309520136673969689182354726,309520136673916904034286887,302267762383909433500450088,3711348761386597673,2576369085911153962,2900659047018478891,3152834207538494765,3729294959841918254,3441082206209916207,3188924607005867312,2416695927988831702742238641457,23761586234516103380274,32173914188796843179317,32173914026069122268472,267204780931709796948557115,228505427822304281140051264,228505427714204695943626053,22286062947366245023049,30506893262559937046592414670404939,538793986374988,3981454772028718414,3981632903649836368,4629973128036498771,3981454775249943892,3981454775251778903,538793985326424,538792911584602,538783247908187,2047282951019700642847627651852289485487452,327677015375198,327677014457696,327661982072162,393665163967843,340888605834596,3981659298641624421,3981632903651671399,3981393199377562985,3981632892912418155,3981646117386993004,3981659301863243117,3981641709677198702,3981632896133643632,4017696910007614833,3981632896135478643,3981659311526526324,4630186444297616757,3981659315284622710,3909309213839211897,32025871844267962449274,30506893262559937262784987995094396,3909584115639270781,3909335605341076864,3909388385120828803,3909388385120435590,3909388381897637257,464035518758282,233961733657485314798940380381366467980,4629946733313408399,4629973121592475025,4629977519638986132,4629964329795468695,4629964325499452826,4629973125888490909,4629973128035974558,3909335605339504032,3909335602118278562,3909388385118862757,3765255604858535336,4017688098882207145,3765460118317055403,32173914188804359437742,26861684241140236860849,4197792511221317042,4197726519855431092,4197862859297275318,4197862857149398456,4197862859296882106,4197726517707554236,4197726519855037886,4197832090420264383,4197832094176787904,4197814485347745217,4197862857148480963,4197862859295964613,4197726519854120391,4269924880103914952,4269924875272469961,4305962474826907082,4197788097068678603,4197788104585788876,4197814501453872589,543207871757774,543207871954383,4450033669553012176,543220756659665,194651372189866627919560150,194651372802360576362462683,194651372802360576362200544,233956379140965237546609251377748917730,393666774580707,3981536154948091364,310712679785004512639499753,310712679785004508343483886,310712679784986916157439475,269622631183768794732412407,4630177654647832056,3441165780369030649,3333066177723907579,3333035376365026813,3333035391398723071]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 9009418361849184797609106609383645592944463318402225821732348054086142336792071963216765171690791195504979591029434075647341409755335550877770910010878313185775465052178630669178961691984746130090280132253369846119931459941515358306871168548333120316196012378602129436578228405157818472583275005984828177160998567269519524051357973994753045682851624522149589978032091622469541387355582791458701039684285994761411998863388332580443689354584063867430418805900613508473173175930517958736656483907292645663671607808022389573714528569640085475586343632027717235587901059409198564398192314542064146879722905263202361123514703948264202529760955867309808954828625867826509556052259427251018668116064181145233004060139339226269708765349679687860288901642637995866750548965729812241952774808382331919116583809076246272705371407528321135869939278792470398020466233507333135428031288973589879377883241053365251765697413284066037747742187311946692216072093117394482933118266718830684899111997732661685003816520922749551383690978791618762503335632870545648894976398132691178880243872559619851246294669364627628970169277217877643135558703641379633603257972355057767971573033049482927039380967625262529816318627106712413274161601560494311620052967134980693907120816489784846292481974650256311190809744376641960071951688334601078267286474800054833538121361083116462252451302059363523217742831311231663005595391293366838391043139518282476161844029417776306789454285573655094909823685946616349029061535498070964062650428032795155148201178741828481435756536826363426206530226804497244009713158983362090859487249234167498475223402996311593859895663058894383178307148988678638319128188447749113608579880040427934593057071760175895515915106735725004890982685592080427977654256333964151369079820374003125038970657090735631258099973233038323277577711352735112990628982843785152235077924380672576551874343044795286994518774144831385596157776771012411689481179012577281132062379715838665688207076848275964564401864708926458044935306508987779662599403737561476297021843984249006186419081901300774640614121374592225486417455429189618093797950224254464317212802968284430801444391608531009586247014917217942080073774196782721687273585599064349636677157214922695699020462664226464288584029575078884141397401253370437654088237540877508209939577013138209921164614935809050717207298235545865792465470695817471074292002794941324791585667282827907341295644601928175055985661006554180426138965551398752689133688389468769446369972058934897541457323019399043258835097427978199608065324775731344318789977969773843333540932527944599057855090272749563517667554631228635336436722744763045909846059353770678266577725896610511700657854521866352192064284454000756182191327574439651186822169477112778659510094110700437146399513297868133858998870467921858122338464939334358443811091102399896758393936999498845509378795639030294799571265986584200289108212647610889301455957138514277215128061805196106851481966195404104317651662106034956120980057194058057171233221282360844865801627356581213465117171325819846732063676649999077811993651638237010822007428393734248690119988827363111886870126144198356429227133650592395240711942410293324148455879365717904234313687640579611918838198068334950654487170649710701761638104268899558980784715674473951624933460888799257989916009001934577912109499922661738865263846667333605354961354272581009092381470403802439313629051697385644546933992745327431292156080562528842198253529417972707288000386266071183003986055997995133804705816616314099572375613901760045213636660837790955829253849061472886789860207710038620339425377630813514620440260898949356987499859651309395394550100398702865492184199939269560576472320131946315006861592352544164840629974867086581532006906641724086972526945814632337685339658017682734548105077878098056763900106447955844518895545268855317171502897167823841924605)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3333035376365944321,3405128181887942146,4630120481115094531,265991427100934532141825540,265991426992848141084933637,2476107382894164710101504376329,3405110588628549130,2900529273776127499,2900529283439803916,3333052994590621197,2900379739120746000,2900529272702123539,2900384137167257110,2900458903957945881,4630120473598901786,3441156977833557531,3441104198589955612,3909478559836290589,3296967015181073951,3296967002833042977,3296966987800657443,2468265085220175396,2468130931916422695,3333066177722990121,3909456565845638698,3693384924576103980,393660597943853,402469310053934,402469307432495,3405128185646038576,402469307629105,309520136673969680592420402,287759176700890805498822195,309519841453954130643533364,4089701713528897077,508035310173750,302267467199971058545212983,37783183744840985624120,2972668238117617209,2972668251002781243,3044796222643256892,3044796213784886846,2972595670350184000,4215745300034666050,4215751927169203779,288967807336567059718389316,252695900208841591641128519,3044734633616621129,3188920201175383627,3044734620731457101,3188920201173810767,3188920188288908881,3188920188289826387,3765464516362780245,3765442532841111126,3765319387536965207,4305900887143366232,3765464516360945242,4305953672291434075,4017666091201019485,4017688109082426974,4017666099254083168,4017666099252248162,4017630919443562083,4017630924275400292,4522139652303306341,3585298547746291302,2179005396702870815664835018344,3188933395314916970,3441156982128524907,3188933382428442221,3188933382429359727,3441165778221547120,3441152570391805554,3441152570390691444,3441152553747693174,4161763684406017656,35274102256442300448377,3441134978205761147,3441134961561648765,4305931677227499134,3441134961562566272,4305949251964780162,4305949273708510851,4305958076243984004,3729365358919302789,4305896488559984262,4305896475406646920,17526081815759774970297492456750730,215211524550189711525494414,2079920626715704056644019043984,2079920626715704008259601809041,2436561007091750084027724611221,33945288105411482238615,278081128469113808173678234,297427630913880183925653148,14442541505098924770530442886299295,288960574339203587943448227,309521021829217317921046182,2139411874859382312565744090792,2535586537648440792181857599147,227302258882196275537264302,261155132968157723046756015,279293744088092273029693105,34388009956585591946931,12982267460147251430062648569314997,222468621639056402794036920,234629592840914357150179980880563912377,227299897410698060177751741,227304324917506126621851328,143563438998955224566135576427246042817,253896560878381844193492676,253896560878381844193558215,295012731402221048802197194,309521022027578026697703116,297429992673582371053256399,170155463524823686767427400600671010515,178940503226575527728791255,222468621639056406016048858,261155132806010540784631518,2139339328978659500904604516066,214000090081355298722168549,1584749446704686358186202906345,27303343091059478249195,280502668286327467560156911,89161457982718273548535276255307956977545301999346,261150115507762287208283891,143567333845580147722294597092966448890,24352170440183073259260,170160981231656687144048347234068348671,261158971134057100184600320,261158970233207414619782915,252571250087309975635224767052653674245,1733309505859761724858858749704,2139414284445529079530338074377,2416724939404651450613618491147,227305210361248067991781134,261149820359863701973778194,261156904197888751336832789,2535596211121753634608466640664,162838218760913082736952103936029015835,19877712251086989597210587263319837,2535562341126368820440664424228,295009779653006064391700262,1176099611503523782348996695149106241388329,19960307770096206695849335431413547,157531448378740236168370883277472579373,2139310312545325488148588412720,32470161141624292917042,295010370038774063212281653,19797810808792143845019493331156792,31879756987588809473849,1393942805972002060325963785051956774321985,170159033932141251440337205470414126916,287757109908769475543449415,2535598631334360073257549315913,2535603468218824695829374123850,227305209208150616826888017,46408252830417571838728360940968443548053915058007,261146573588835516111667036,20771623995127216659456479262949218,193440528647535644902178663,295010368723722972020096874,32468071220708540956526,170161468177813165923924059079623655282,288967954964510066754928499,170161143768267149908631502665356951415,2367204931050850553443844571000,35273904049691459272569,295005056259511152869818234,25476598186909184560250470242631548,210371393944979154694848385,295010370146974803480035203,2139382852079269301783479730055,309517774391616823043768202,2079954477524385385892320919437,93547256490386307483084751741157549318113830551439,34536322565486465269649,34536232504485276041107,297429992673586770173771670,34977260795473318559640,2178967919116730649118830903196,31878351864505069879198,1677037126373755789060958592469950796054439,4522067079435599784,34684058707055683256236,1393950783449644545547652123200559959687088,227316080436573298571631918611824426930,265991427100947724402311091,12982049528298380028404998834241467,19960030464274294592935722260119489,208701371739604289151116393565360373699,1916577303738237712725997696316850756927428,23761694406671751462854,106348381828349008651560858871329374154,4449939106989621195,265990098719082874792460240,37928235323162301874133,20771623995146403237001125813043160,20771663582629964478425108410548186,309521021757291681923481563,2535603467923100116571523137502,2198842661361722366229431205858,20771604179638571621174652308570085,275168126005705291215505728687751970790,2535523666421370264075031691242,295012729672812405223931889,309521907543375366842171378,309517479982480116350468083,3765442532842061812,4269801719767416821,35273453658931121897463,309516888839801699788668922,11419157641256910823507814403234443760523984893,143569361848841515875219143665087856639]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 37875673872351105120724231509000147723817918799530736551157769723420995095871534769432814397083457671418901593677928012107252471928968881239641375756461214372420188406606610067925216393138074879449252836318332527494360871359620746261501944792809003811825996448860730338592322015237572057310527943934352688411517189605501271746598888475036182507357587640112839458859842200147281989801173801153096534859155532600742459489135645165755360083698075643498485550786705907230528844623298603813583577814792837704778179838483528880314892940143582679039105125708324608409326599522118082285855731094055093678851007127826806171899798971256134583811229370610186164670597341530838734247033693270649839620386504286874961652280145883578303241038156623971446630397049716320621677703776753947601838945957516275840107093642369870874357827086707622637229214052286382736960237025671945520166021185938571878866493420240718706358989171657672170143302301649033597674723095150945472656511497267976719905283662251796212561885201916223229766880003701604096609996448866356125010820204692849570280916064212827384790216687994735658461127480968524492995876232362081325010395715599854434507474260353963211575020690020171480950057478500356711061271384062631622962400807180548354668718882299781416177783120911978507223542916169475931820969389284269420983260292213892670129386410072420962648202167047090738657514345980883921373217398888946900506543903923886367527789992858749735838686240108575174145588580589008094404540885384248438877309510829649035353850638042358759136697839356454291586832105407964098802335050712939359381893075119381254170926052819116859102579432927515849071217534860938923854589389317404131882213169026902160812455255459989316605627219262460374575813495687777433023506864333967168288741324257448610268532913065141717814044562495500378601248446492760383039959856175573588811286145595168129805726769955137657199352675892286384907995555571033401112204199678851296906095331429318279732319339185297721487251241950567226626884013529206740229099210491555418548221034326176258276482931501647214338490709302624103538092572887981634269270728783502218657300500577293943971635816005857095395166420619245603506252078125268910114578439793125023296710596379668966422219016960589408693445889869005585169801279945320120962485174972691600511108917597353502892388245437682225917660274473548318328651020090347423207368003822838435022271343379123446178802587381320701809432503859689230446538239003457596378084146053842230056119564998352141419370869514326771137532932801288318442701263272002271633956873540423369241590613423920114003816758373755780230012272692064686399305643077906286865273497838468351420243720680124428285139521341914224117005559101711191410591457843710068464886014724478033331801413977295642105619694263804945761253709134918176080636772104377290890433575105116235077777852627377241066207674538452487651939899606629351334217194583099670410108523213381385330331239778549118127833194599780275222536636146291673315799980706759677031337585657410179844297345338076991982388670103580053254651321008097914190376251523253790861033389242273222488467260368549525730833862213776848280871284515201431596667627909008780226309463720700111960991658472335495051162221998505109945160792166649837589384226129577297316173836574043437167120559457469232078435710645823879334046169603814719492468482453101216891226979910539602748705056544662351836832162445275354353841865298130376775160077671991719866347563953305008992981564459024033777823906909371251243409745986528964632062011040847954636279592769973210019775857398925365615102)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [143564412822023338623243946083131506688,19797969277208054009418049148829699,1176099609231775041526647638482669462011910,25476598186909184560250469437325320,2416724952243531265129094725641,32322586938345965371404,33945288105411483811854,143566846830050663068086574205928390680,464016455680025,332092513107994,281706577618392367849553947,2535598631332954807236491755550,28558900509164714169729300489093151,35274372424055123099681,28558890615315806407566541313327138,28558900509164714133691718383452195,92082716708,36454964027177931063334,1176152117956468608476536756226923438456871,136253658845206301322272998455496589353,1143478891396376797341141047287441841197302122817798189,128623563030447116226574949408160742638356799701052,28558900489821163078004112544546878,28558900489821163078004110933934144,4215789310565007425,101558181499771949263536196,1862040760769246302469631131718,3783299521305050677263134081095,295012730825764712262680649,20771663611646397596335467165925450,253228318989209752806616308317693296720,1862077027363117149589393522773,229723652836768020453736534,139582773647307166123072249124260756808947792232540,215211524946524076824805469,2535528504485831964019036930143,2179001769039679858728206483553,1328609252161371889694249463030917960188003,178940502614072778361290853,215211524946524076824608871,3763492480381300654491941322857,309521022045592425207644266,74543185243198306632924246551717583853469804183664,20771663611646398244932978344476785,15254972987513483053308414391003070317294010483,3496068412215102958068530692213,85080896402660028639841881043818791032,113022582905,115168231546,696982703330590948569117677810396588458111,297427631382437072156180609,2476107376105762890976389382275,166173459780890634394043350048433979526,3585247971820224647,303463109778391991545774217,3733781915305984538622388879499,309521907561303985727094924,278081128271184132114956430,1290435816017202520108163290028941621215378,106350248047708567896282029534594482324,2535528505667036210634339336341,20771049441046023515519247469789336,99064266906,261155131941134673973362845,15745725476217110841745843048331392524960120993,2535528504485741876639500746916,20771524945436446259663870707122341,269621304405304169116254374,309521906696472113339318439,302263924560206647998693545,2179001770810855476200010039469,10060907128033336792323260109996345,80387987448824057073793571561682460765266993398096,227297536119247087384543601,5888093713785456937789395595372426417846927772,46042698971547838495957448301577242401115214103026,93544580096028938348109749222161606318456935563775]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 7888731617508836235599163682963632771949435340771791150790818525355290525899726403699242532867644634255380186130263554401015988533944854030644918966417423042871386850949180497813565350061035810509571222740617858325506226912533081992796821176527479507686999583880006768741599301541025270030620881932785562277675003973434812506451945748137394528068761971955520614494075676075580930389238632505919440809276750322374234458890472446255943698177977306264653161019408341098870184744983708338506124150279028672949337163480522724308195008126932046789454171993959518636857877931211714019901905239034465259757298124306181464330263355644626730963950336504014997712177220778721195351126726542673256147700714941968224287765526146015181149425051093566055815977030374711939056597125513090159997495793780068417978747898478374523246199660601373140384353293118181715084766242650412547165854691034205397052610512927730090389934863405957015242152008967590290808810381407775014122931349050423175491756400874335825140657686215487183619140575777174146086965119521410827170307190491428445674685970714650524189327764074783895030529601346177142150004264271878951288010705854411460592958114381445402777164278835227401310890047831436692949225574525507908878339481668002963284795988890267976250728721887271382965325913145577512974288029303015936595444498050645644983139194174159536879898294927975495192564204373151120491310940923706987026128709453661383933143818424158948012458880807269103363667270078765790760225429064753464015864610581619903137370292263976875928726494579868095094054489509012607273710533545924650008301129496068433099023101985052147819589152259679462369239143962714392055600841815155573437056858339890891151520668597640629618267697947413441936556104619797791818262652135780705250945662053737075328698895977836958390581732099775445680974614143412032102428535788379835662586474357817101270730551700419914136943137028392048590685571054917504580520432241850247338605426984383486571006397761661360691515403818141161706000380083868084072756956317840775091252085236723626052475973570949670867427239316768477343783723767289935525942475742871822175104955777609298751415727128377910504308522214102311698128408764576231020616958523553248127321313950898086486964211753746007165886332292215280990223702493476334890060071336155347646376636066558421856595735823415941997894436952600099570717288614697072700787347527329787038364595354180604020145933158656853897323416681916566317141248624191206227175677716333347640558980413868341697156159216757460111220347120077534604458146439300750832185123956091149894016713524326197686813565862044604485176595779872454935583569800796346185187156909545822713850606582919244170334894553611252344514551409454893896112250244944328339318534811310567641576186065241089544757632630905395910410990309077682862595590436952630116073102887745344152753457835433995029400615657325057092113586008791292502233696535817731193317999658160995240738893455475474204581464023337040864957452951466568234574185701750380720536133499990154407626665530869699378695843129643988549988146487037)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [12576401373706770079071150592115249,15416493375809273989673173392966383,102821118759,6815523521042783863647716044358526,2139414284444898456829077341058,63809759251860272191763037622349513603,5620441195983964564617375681411018511962260358,295009779274655323624326031,309516889110017677432472495,261155132914114527249056688,297427630913871382464185266,2069039090078490595482028491952406785704886,1862074615857860480610784920509,5754272905715237927962657535861187945819194313,3783299521305122719465619833802,3644782009966909983647474402251,2480532325291764807681846013467625045766164229702500606301165842514910,28558900489821163078034907997389791,27155877354625513440227,550788818879512674172212531459176063285768054714319871]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 41103384230603476696639237099170516872951910830480929489769094001658109724233133796002267026473405927950234347782166631196472844042118057160666607150881310085565665691022292297459715799524739235102315223562023276718335242495551417177477259437573877849619834019353904201486947257995711208739851107445220897483681801850390429467206985848038415335719518220524500627515288225939953316441604691877345146193320675557498228441546431337475124580162069483679400827178815257569974831038329253361677183435237938477213316188880396710849871961935240121468373201483453536768460547722534046682964976214508640880432556121474575175092415194790997300146540879201205749804846114856421854239205942604021940357699420718275714581670775407410011120890080537019852811367139987583153496084272485251460246231486887433458138722189887425324015078937455543036221322536244100914813308370228178213571624603329126541314682809596754702483689761146060164851770969780134980006020103619878488623123931075618041393623927308672457217620695575924097922299581050598111711095461121838504843052755679319334981220847402593634676066945373274181035704630657933700521513659949340529540541523692309179915182392585348499765411360319232123628178745107143284018819432321486294997604045533278158806585077786148396865004041377461321792610643131034502974597234737808386292321932505783595773360572332655146698536833857783518803319791249904314888478570101958905698375728494137339188844103175046216054330954237454454934071029915638998388295399728190341102829960188434753669086369377196391945264293716833153921664688107474726913786104672916568774727068535001955810370569232300612715266803341597858686066043816682965422703298034965853522835431023571183802494970243149548144980819621002630768642910234921906940964840156401795279888276673898862748814009429705335885910343069082034535671028054692592391841184867744639334238925560608627479424318287350450707017347784045465453196978614686199314959688901966146137671918074667623269129282885218113430728970643189909794179172139219461389497340218840869948777696676642910099081788183286100950898310996692009368031866199487414695745699166250571141413684965637202272847876377252581276544292968088679319390212562182031971976578825992118400328844030160689878571860850289408051230877429843176829000781425914406852151848520517173382095841506644338773679456959798631228908946325586466678114580431441691243214086642368675341252797383605122843036612676411103036565160032622335359279124091868284333727275233660203941744365024392432186671905611781118257645561560974638096991523919294825305700919015372867390555969082479017386021885395964849122853886857189038694516040283615122885758343022179390095610295710952594779622590870207433769591473067424748065500682267319888775070462853282053086496808808358727286837779756159095539690569726677981481475533253047904787035728)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [55832200677874752653645143078074500099,1862084287411306759111644627973,233957190397734095791747765663678088198,28558900526089675608296515554821127,1862084287410189730055487112201,27747218061667197404174,2367161405736433252528250471440,309521317247553995839915026,2476148492572930182307738698771,4197832094177281045,309521907597321788165473303,3644784427818549221701916836888,24989077562165677968304131447342105,29075095441968912057370,11419310128965630903138984561534825155002549277,11419342833296431888239900957063935115191829534,95842255903,20771663541514236550072381660644386,20771663597138697861373962836722726,34536322565486463108136,170161468227340440968850270882579366954,3644784427818549212905823814701,3773510849090826670666253616174,170159196122080137613480484889288033329,30830530401702795198805484865242164,178940502614059584221758518,11151712076953426178616785884384918095436235834,27746569437756197061691,2535598632220308038011507196988,691536856232048346562072438830242864874572,30830520495764186554722439661012046,170160332115212391907878313500628927576,3109858921119466423308212683865,29074789135630457390170,29074608980639240209499,288968249103578110230053980,309521317301526822622413917,309521317193427235816752222,298631539093010370434974815,170161224363048968507995225404590802016,34388009956583444464738,3644784425604849852068130210915,170161143490926251438615075308177638514,49418764411785609129883093841447243922717075595051676580627586,28558900518836120690575755157488771,3486193907448872413047189718148,2139382849275256179978232546439,261155132914114519732601992,19482031696802539783305,222454748174145162297132170,261155132806010533268440242,2139382847946568092348486042804,17526081796417994928203347501466807,2535596210234580506016970196172,128621778704027924550415979180253996353027427845328,9634379307806291658465127919683158774607168775,12981970284415254559863040861455660,2179001759593721839122942969177,696981373615817339214071695524770775614810,253901430926938898808391004,2535523668783436422144662127965,170160088815503791401106830765908247906,35445518499772966463558721463157929591777488192963,46773628245196810254692401023944452720708119479749,1339506266678776496619052533774579931301318,170160494384494302715609125057649493447,2535586541190810320817108829640,1393953442635812761000262585382408806778313,546557873729449475628651402717507083835336462763496714203210061026696702797958310612601473622684475770367]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1562562565757470833986538085195517915675990275799940191224266220913769161956894351498193360463197028537765586895103618820458263253743482884858935785348906270487776328902589359228237306767410679030169900896505165927229851012149294705579481605873396486952990395290321682148174136922125963357918513804631351498728964017162548935669129361825415660582871403499398318887784645576097235361508229430397274437562483471134759036627016554404251161831730088332523120459346112720898169554025062019934686934659201680621585427993360202137160051192576066649837197393369455996346683917956303699835049952117873865774470961250160865022780891310656723643347664991145279185041731646402769039784019512941380124424652683242705484543591028560827264670127106322192396330255620462054810445634239698540927012748365466381198403120666770157251763913629714042992272346017079701465307688485922207378045089383103602218493751859428512820334288738891636771262997175821564947069170601133473215042057706474155543001325780831932942429477192272568410024376616664131215118827976711200353487392150938266454043933808161534075426597157188696129234624271365802840511300839080107127802781823238174191697378674023251435152417612462948879861304179539337198906302438786537047252404145692343377999456397576328791729133808531095831002101261298633717639439409874040149064418885541323743200722449828916498978563235092295504964419059904060081400547417168110981791096429466524720675740005733586683611371653285953429467372651814736960232478942917557997451125336982194286224050806560059764437121490107127663586714615179631838942464529227431094075742289540031458432965013601034550824389097958264512546407622560207330022727915517483581246159871740335688882684716684990904086704821607933495049468734387691180021666797796047301216216039759210257693495960119349216613848491164934981903775722545428391948737273250011484561776250878670626663409230160594023234359209465293605440022090607459541201162256732685315709693118309791098445507866076059657713502035788350159089097616585486142148748382370841158073939994922273725891455633443535255996263077786746679402629162661455069490049949178762442970361852589076615820166485084541632349848492227145635359807584230766648587701032068943633488507323401313388979961225978005116260174905939741335927859117983027015261202602104623390032437812051470254814952296114245013953691144679720992430197626368189919710888289609232669326586578158856989177025226513857432599552138132495493727291241360764458666833337115758182408473484492170192957542241899275465703285047429409222873373867923448850813824532739642308131451655722129449603752269876208977273392369929535647774749126712014261719511089163216548294277192705516498851978816784077364494092701325251235528138116869310458950811329333753081480794670920808591615780132385346903497060554183433489628692381912676536154511690132221582706911870844497168554252450283604352056119806368357297492609977202635586901277256413815796550190300580314596633180488998489584617567472749848726092296355753579924068725640483999774022410371345)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [275162771528850082796306746579377604112,86599637076337731674655655907313467708191131092498,457382041062461321697625899066604023629610,455783925712684010339977003,138849792481880680644681634519461331263578047694636,1143454042656799264086327143616326876607224961854261045,101559214607529661731882806,1393934830117289168279579051821067371824954,1938453072505124126963317885601132298520379,1938453072505124126963317885601134714439484,83968790560857883665128205353010952274606923972343530946840390,114737691882038942499511123993601401563862595946314,79761469024347376723861207189674968907,3783443383182509027734415427448,170161143490858551592716656074394093437,152006028284446755297464054021923120274901601273736,2307751163739633055309863339948,3763488853161065920631754114992,34388009956585592342450,170161143768209113647870513212121171893,30830520495764186554687263879350198,5575839697609912671616264806200583378614536168,6277808200442006111473083520376986516573486074559287805937,7596988021248052465627747346845432843157645038402694162727285967711536474266576651746455064715586338738948095]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 731376263623530498903881791823807409036205974448044684536344861259322465201551237007517344017039304494710116874214237057587593372308810464975951340438101803087140971207571573176703448473249733642913471963878924166266589225105548771460163386443483412899151075841271822448478995642854190432684523349083899579913806279971837952145073368367387192877331248984483192857939851866315886290843237742483824726933408577313013467657277447196070309034392352780588611735884206734516232081306204945757972025968088406800792804067053209227048880084967405686813512498007188417673700982791555912594465485843193307525804936500445650123848149889959853961188226656894739396680962289425006865551753739686791878672635333510005196520654892326446142626144650036573332413630751548569752543477191434062117832469123408264729487050941472091851163222462381131715560187727492544863696400089556911657813783625395382626356560735390159352631049705656715461379240383521803006160113212655751677102998833934840726987787071725597107923050724320653070072686721745922570974360980858440807152958351468996612745851393550803961450535612366374590781235295176059477261092844022982674785600004677572598910940967773069259133360998303633986613964577005199813702810354577015541209244566934666333418221252871033420880301027587214866027972965026701239785744085718419748278147741150861442841430329846644541779397337349595347804988344468326380506164509887146621451236402872912093265685953615401559199201050055152898537643048334223149203797841837786699491672937630373305721604935169128145703034781907821876482603639180686203748068517624715946779380281625280559973967156103650726022136420725609321313692060670078909480500225292500726044297235910908312763546733352871824083498823736151529289070595609973994404648296045294294723260936114454694793144020892727417897799326105131348248985456787151448775398018723184909839607363070471728374715790490855841091299372501297775127949663247267856641549359701260699676528374982110891629412895108040065599993749994653171753703257307284030999889267118574690464476286848651950651264286199087784020827402842221386392495529259719947088089875204965067076925173075630441471271934074396332050001055862256238045768758119682790819543058649055340842824651637636992194642725495520782238389796370138237235011842379780327151813798697677219754338614752688450221837452879572446885640606537215773045349253220723063183007236342786230041657129688257646312014336830584258850935870202794387233638249240256265817800309044262385636643203988120934461902884707803099807987712886156730677502702735988051103171067786210310709730465562336865253223150992505656627427123532073220559156221326157921887726237502692334672937437841023825757480259535736930594225430321415244960475857775080896886852645215450925993687692908842665634753811660946405106414541555516811101128790046245)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3783299521305050683860203849793,16770982599232943103752733316568403291256145993,680620566610561309412308007087543576348883,51426529610013805852752735702302664750841665428918868117735639,262355942148324517217061080,500954136062493824407581913666524193278190,170159196300359219305725800727160965362,2535530922336930761329349249268,6277817180637924508931015726886805504307616946857039415554,649584138738096675564875389597588816027001027500886430,107930738561967659054359419273594674892616971193515157117517697172997037581746091635952127]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 867666322937549897358601922360527461185601232157820107323967148632632288380666893161273030871204658671655311334481456619378860142289885042178190723565244233998025493853127022148694601643261357456762030844555281808539488372791980693433980288919536537168369538831595146434568317529927831510492352892717239032228139949053498679526452531983330319232141636286204815365460654108526288284990564916876053792053012013520120169455430120535608828409393116904730200818745297051794625729636987349553194267026153908312120918660479624971510378133596150365635820604218140698321140979979568952036720254797785973587709315414583159617835171121773296425172363496375067162570927372019328187913849029930941251346721272259476550491116856581006586454405676864688648534868416561908353166582521706055431680209694108481289004733379091227138412128290839778117647434994634170799094877797757382514871700346147804423645333396586693133611544292237522960653031881987814068294256512273883348216189738274801133946736939401692913436262168702105476270233501649904859908907852807144940269711150723387852891364475381045756306609084604353748199250876177291253580276126507506461099119765739656835378259889422562453657377141909386740658886928054588194897556860144301566785312742681781061123940916476120808239865971188374347620277820428848754462577490796185816605067463088603672707526930848098730454154602707019547218116996040488803616612301300374569310426996633694319348749344952453983282922528132512228130414185218071638062058141464345046427159591105889276985402298767533933824802703979851732225634771578502609290985952811247971742396196196162754896688263516709595574379794144901803053381788298866945411674051462475891553572347825959682881471396809063637628162887955284201513176921287358942652778866547201428664674358569720088258069368571023254467423796948265087982829541572342000360439820733233603317525658524625705619270332163055263188763075039995140009377689004287323903509603480417011646172266614291811545240259597984086931349784461108246176812751422409028877149115255192077806500539119172969871182995686883968286879070229015393329140353241073590505738384007239729589352088360317452920622766772650515078449415084783340801634235324861226840091346138749966063535331331716857326907619600274853257274934688136483687595796747585232835874471853649119582579082085245820904177889751237004130669318101543634683117193673501067770987542943664970246875825079379644739082061279233043063958295596770524713626340966198751726783622220478178744327971536256048089099865835619551285445965823228658644076860453790389371018828553008341912747268048656395512311653966008025241174155719682576721947456098947433486974439980677976004945611067225540008320706000447800426095114276933018878626154827383087241886414237209047448589263255986420839220686785909235580)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [19960169128078940508553665413696009,5754272906379851915951595158120156453685873169,23041728506159402168703226862946838,28188894899585663486534,9679220397535906300379796911529086679696296636,83163555831463690513231050662811638421354158501380984697703121,28558900489821163078034898870520531,31364528256701355968993025969824921028682085936185250319131247411986615132,76334069212207016870063307305897487952169310506752695517498213,1709700914666808123218949934679173360438134,9679204061321241588861881574106268078738426749,18824235340775347997534425465768844,3289468959340110905593513518484594593426679812492670886253837160958879,130084529455329796669145105623753493970733078563747,265995558306801545015479274,45677323469658308963911265031508014500338395696107,2074446389159606294991357841660612915416044,45677323469664292112554402176823130999733107215358,295009041404975945640201215]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 11181956072523662135915993967040719667102542153605385255569606366039592298631462018777470042779996783031720171271196056571145436534884348761788852653776727467621331131620424553781194344443637039178644164008938726896729903219230626833484305253373693122857315647299065995398788194581968910100651486140273197645353885826920446924118944584850487636437309934354165384314981054336363924277942705626542232412646803749190588353898427003706367860706604434595120708934082858184067540778035413242461023400963118344406129289836024731068144473461220429323401469935122837654043061384392204302185161981483084784078350188233581597007742046218309034862130690995608420140211172851878415023851748672643950768479105765786331497151245336025470048379595911179200414738126960237483815599054389864986160671903841023494276107789074586950112144086376975958180059286802740155780317384644206069483333192338142633736791684090316539273103207561471052905716781885275198348812767463864725974304131484157094453157579960624804026731797379407646174603341959853716530080476410853610426904302851854003194689307223556269526058694714350037025792553674209898582655145324035753162504955154071245550778660076540819053664710926752582715667312510011335424520658930859359434917474051738437056202259037439008007003153884141473611594972240007073020067297892003151088070841176444060540134669423249009630022127201635706555860641713411356765483507954619590379698937534340631468514068827934553409021061789587226444226771717636460379477079300271820954137214602665404521255640361791699711238391580559880936763993218929484765721863072111365487085321332549359607062918260563968358166580032541982325062806677339449863468615469513457974579773610917804579048060173239872782568773598925944028620912472795492132296649923050738191708136368860636729388026487445874026062907695489173820668772577968177609533981396666949907075064255832172264173942035741119692145101423774640528362729647378965033844329296767813039262506845127337307646919228700992511981439173758879328187800090736389658478368866915900431933500262440198936681932237862713149915770116007187980270130747474838060702704833175919197045688038278771734869400440254511875225853730532773491772625768687579811064280654779774535546803046352813675939498559994800497994998837454881440138239295908279169687013629266543052387398646742959536166434669599752624101768298121060556276097848500830355634911933578555969893738845483764288281237329335720069808741004782648255224765525150991788386145440089253303689866204905521805643394044885315483708411238707316577853103717304800994650614726353187873810810124381543284901109146627969625551330789368418452545434356114449154644126451406568540428015078542509989012211126639848602803104647554515855837102885804733570398403627390444170880486879278485569725842534688178422943454923565312531815810556453451426879830754390269)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [19797771170528532677318195191368704,19797771156016109621097509833821186,2139398573428091102713608948840,2139382853850444941256790133876,11151712112845340789462122867077162191831747740,19797771156017880778713777266511076,2139382852374705366970240093498,261155132445660990427254077,295005647204031174551424391,295005056259517751550954888,128983229165866174076626465393364325508516498066841,646588792515158420909567342633931275787280998378261923,2139339329125873209517441568164,261158970233154638063095206,680645158951145435379843776879185142926819,26947383687469695476483935024963397023911900353915687167174492964610297343]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 20462780366214854672136596219820437474493182621835254601746223685564415265850432736144127547243023237104897651256478044393624732269319601061917859303498862617654372296533895246477914215144387886478575146859188180043020475690097836999366466125862927730508567489011527115964310868257622081371160576726608106951857113388836692361204519134379957493685985122809985198991400691537265354644161318844914084832553821425548746668140881604666387550411397384867555360261842590144875317499823546205584280183710244039032781430191744647732819024577926982401021912334714912260532442498605982852761146512899145989405435127236981251811042004551492558423559497805215045169914816621873793109498236471941906944112248094246799108800539380898467887117950437444301795584242149478409144199882700861071590032407216771798409579458851795023058331901793997145403419312921848577204906454468974052268994019827522064526280105918292007640570622976414783534465033424453606379603946313476528194902776853081386742460670434765683809902111439667821812356173160783033043143566119606992586073357907894916761069567323543871723837728512369427086169285485716733298649236921402919212470095220834584979215281797924273019308087545331202710540174678495254830554013928488724090869807842832617731107872715262956838326962005028677496534061323746205106383997417475593214746568312086779244021241524836162551540896271930185315408496809690930826874767115290446347606193828015195021697432126964552118109697038835369657233865530952625887287454250699467223164407787918300351760886274205898000610654959909597196351398810348791921372508853532985282031886730087456022967735689228859834746488540931261134473547446481774814134957114656400898074672953130333896789177443808763383705212693926986389879485095422568491490000692636940983228986941265577549034561779283428420249361426706397559564864153568972151323169632828013275739996309594130203696336163213400791567363181141637473653970525197155937485575889504716139932470380795038234335468765510522850248211246635575797007740199700930153859348648588859539205925032131076096773879132506455042179752297520669851509795145798482748559053405589494124153177286973224455332242173919364167152081417095051016304375846101087856347573285034036632703222717808844337509552578296322035276677634624848570773088372998144372846608250759809592102897613938773611266843301163214143834644152640068058989735970986858817585687383386106972659888435383704226701216106387462096004991284227632795504634563201093858041939865961556579321560883591899057378452262880806261728750878361019613438447938450948171383521738609829194287864356510270574613701343673935407918682226170166667193154870450743390173458110891998620198020904602344846639251006022889391992469032783886729953753613239522109889420937685349)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11419179480482618354492351875383178631162383879,680626549759204446557623123580341218102889,1328617233046934563349871148308126406168175,309521021757291680311758487,309521021180690184077528728,20771326816993160454655685795008224,20771009826961372542746455079440144,277818063226809448945831058095985020690,680641837828663489052670360903226650939162,680628543601198123931432479290931638619931,4512041061309486259224762421551232041001668866655866867491,83085918346450797260202215567088701223,22286134879614078046115,2139382853850444818098602659749,579260996016369425285699933433432943034944494550574482225529376682,8631661474948665881919332854713695024904146763861271007155,401528223335997629158924571892976772415666410009575073236799115263]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 867148476630357796677251776462220946508614622775197276070723007021605987065882721263331648308590633977095566281421738593931142906208055924958724926521643561603649378757954904161322045067127456657446031557158197077927316248966394951755964535070530765710545245204148412419949379176329776875797616627331869533063816676546719810024881310631883638102408144158808391339273481730140945927282580354175986135378093784683744890793240914679248413187693441297007537036823301820376712743907675471789041693570813973549539322370300783041982673197720429218397531059494229222685583042094986574702392771074634906160591017945953142949406848079456303970625473110646609038076303496215300174440454817553805333802108915241674858066860248110696284151491204103528737125753106405288373822760618545642314218503011731336922321017335718472009081475151563360225322346694769002239725934414406739621928987691660250832317552764279000418448706544803607377550949544221182761171133647135102487690358025417608045900857395873586829501302882876598466374677283581435150597060016129314410921378757083521179047003934051808758673174880531560508094389854261914123677449747136500719141521244039175778836223403082554116429320439496804194929481088710103140646446588803694965454738662385797999288220819912624263582695120558963613110411122394368741747861504646782209798546367851611645897111780815857104463076501196776465567989353658364456327833449743343220322396521016253437617307365425564216607880216466580406098231460103042462331584083356093630700761622131798166161162551951875834951132832705187706607115848944046740047654068741352747659710305958637796350821496369720244577896202594530016706400898170594322573682187162855651563079046977931748244031179514080229622403481353858552539206672184280723737387034011770039193600434717155575254900741509562802380341762067629356900928856561711963424326801447560135026569171416263616657721848822834113693031046341644459991678095219700047655875003768386694769705512178468653330211115497994366847860442585939730069910688122763663265162054317206969254490106413017093506966932347621259420429075153837473424483091852043940008372198185481643061201576604196719689117713553585715435389804754848393115620300955504285668561645182922405053857472049190329631458671923352829926315400766694260605709580038544339200255792776432987929708298796194004378432870526850799575750268384206712767997915920189431656615983880094247694889135192538375749485761126882217911415974848461980388665814337938881059332819810196741183323486592836058815288902626989966722705621609345916288536840624714243934387030920943587761488769594537752500430790582804205492938787500510510354745727804045832338294651415371469004864069931183768027512201992122756305114185098206295654785896295001964468186690098098016219109464319791723314985440986802962212)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [295012141034357510748786769,2139382852079053137811956060246,261145687928841642823143511,83083565260078284840369629769280704689,3763491271455481050865130688690,3763488851832612105955277459636,8631661474948665881919332286806226122509584748165840261306,34977260815278487687356,2535567191292615268062612574401,3549230175824269506,649581946128605498898213417230731438756885449381433613,2178996933336257329013024510223,322081426016206665017341867861182663254141571560398763296123113262264181772566,24296627666446057969144637835822222633255317281787093081483269786956910913,5662010086231022534625183675646791388355734865101611238262157651759476,121360227140908993165890482829220561509738039158710170308333625578533081333362700694868361,649581946128654506870534245268970679222008399939162591,14814458593846464234794839336501912341671672712556246038455905304433178703329867092479]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1172807763630810711619381434555427984995257590456651982930147649913724646694819819498986185337028927025933096582340219755857597370386717918962923982501063113877657134909695614933296097973084770868912760553379075339609731492094919317177852546692742753608597554602938687253506237949068531222284755617164304161587026129269991622838399300954375302759187855003708348728110655754742207220640368560653895483165786951002060192997361583703762532355036272454408328252875459840000416416491149210295962018552291766558531816311099144292791989857257632180107503437157050199699943480631709383003479057217622991031457012844053907403962299042965152319832445524214676157207202235033726693851092457105802382047018921117854912521099308185083399712663101011727750189654668273313246962348641509156245018159074996064781704738370422676041342896436883114268760345255532098107987325779494023482970675488604737140239609497374858207151157618779783268144401582039084814375761725393698630518343729288006716046356769831660890330655010716084896958642052837942530151809334786291271717728722665468298799272559858593827957980226859474359640529783485440194560196499211762597199636582055859158214360797676693410110130603443654693228896587560260731654414286553395246423139721087237993650751294363999009362393845420514534182349624792249527475381305337217488923761738060733422356142961012417390341580878870827603448871347108366733731715903267460296623033224973443153520906621115360377099802582748656519179780291684911350728799358441412031990344219769165799095636165653238727811658607785933524166493160377878710431574438508046795101010145804809862714157819470619613065167804632345408358945982190996883716777855948832806294403683695273262106152550512385169191135417248546514840708873943173177715821658923051570831432844596079871368981093082969908024568719791705981928884873203866739500904243114729807876667353237920013049016570356506361580557393176152933381539836359885055082523235793119688701294643116489579695049931197878672960010914685930293538234240896249283288405118039173602503907273780301389618163719749573457741702029744552806579299569637300007051418171408647429857234527180078304467423346447749922592399428653921625606454910869159122964359629737781547790888247413637379384746775708350306578848160444972448235561531460275797911638296995547807948392322425159596931814988082059053328876727349436456479640430765982148106719498074456389358361662282265952893453031654037975014553750021618308428390254297660815250364051024141857632102104317105474030951000927525224315364332174560626291477811999631188424640495554076052900582839844047838389748741602037221159756704773617401135097974943475689969698438476781701053813938052525743274164439746034688581042024382558856435711945747347539698586387212621163052487031964115250451045434682085351144)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [170161468227340441263691931287271002692,18596551996449538069072,9679220394877206880283058678053237192604177060,4512044051175434836738620175168507133054695082936185836282,28272033562197622989457363130088304522025984339470543209941637931062186810,11419310086427089654414686075684323681965888364,29075095441981796963182,278081128415299336834929519,138256263751080854946814046342690132850,30108635527666307748723,16876708012936655694028344369107830,15254035992299359008612283017778039,19481311094466365248376,1181540803058766853597931199018747950191481,2416720115655601801582084772730,261155132878006552507339649,658842495127621253795576368288616463651716,658842495127621247750652032205313341051781,4129908222390964493297386673031,1862084279737208899713297306504,2535528505666423584736448107401,646567599135616440617265880067189602622051793101837219,658540220414641609199709085276149438477970840412672942,5296855383898468566515554498640733554190554042025097581497,58831150421519051386595013218857724721459876352960,1043086765506810502360257175546008687841157687249976126809619440381765673088707672029201093601,108428851444898309759798116910106068912970074977556044352628496337527130115697732430779391]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 58627133922527076396389345372320947955537612836560430853108347903654336902656553950079671205926140869462660178754130283377782035758413540634404118808873481470132150502698188262838899409492338525125250483473277891307977824040370313048708743410931839105814053481146169910863907261721937064595276555933563669931800251051251437362033360066881199984671220611561393524274285658440100279153730193902266580213639842596086629695942291531096840773209291357153730676622624058978644569850415962076253518354143429745595497206373609836097624332875069062040122011607204250368799144108514404075145444203484191681176599947723961464551735725978752985250894588015550493157311737673858744861890925204957048074705413701101325651986147253340639614149490201428459717077588185178448165874301460174082798238348136730495649531488114322199038066884733952973808758790954654417808763343376291514853003801544116221636979344214239543771391457316543379683113191056233816580772327764686741094644407239041238973298590703177839059608149360008374790281422239725940842805287235130371709515040299548774243741459040148128378066249605994369342699464143503080241008662531811583367712074452143188278704072421237231304514881861977539350294975717561559058434996653119405552927837539191224723112477688140322960706149974314190941992555970220206972709358752412258695490685224554113118976754804545574029044042862747957019438747658049500821355369386690553925275681118938884834304346978897564369109573856180817099271707519322695215612421415784534478553984897410373550670818387651422997039595400094676140192653138610504297948898104375642701864833710824078906639017370975524449763701743204066362575399644453940528489838653567616586175237332501065299293763392587802408664549198763172775428832994781548353578517757815737719517429774837894257832488394138833612438363918693107065165286636616406463618138890235161020377386995761123996796599463344108347180203311411771674732974516608389803261912647160661791841517728204380838436147668294709690117664848326518129878255767978577403042070900830030056975820597127279474498166391887261895739919300438544241017340289012937991630553640383999241812669032444515049099954817281049444421721382966147688886024662788728435164307985599154074551808216729014313574607425305364859158847455660963201010419024651309371850137666768797062189077790865141897021779408804867739867783360000863912842968354200024061024403531526443734742900421476231715851588808681534150514840618606656700883973731222508685799686594266107877810230592544268402799872600168988142800533260180866331266977497340676573199580416389935259405373275106477806080156611291204930742842589931907115185073636245366111848834414288724306398032990797270910027511144847509191601038638637630781370445065540690230050170205444514624546599395505269715314460588055508295122012373704944127619704083456231139499941089414050741302817)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2139382853850444941243904971914,2030448966096610019133438317708,170158709324407545182366215014141842578,20771534851374907582130056791610521,251482546378110280455738522,261146277720231247856030875,2535528504486444453575875581092,182568018140783022021825725,15254885853956009137859212679921256947897881830,17526081815759922472238680201909557,309521022099644417903318411,17525824338742845138919611322619277,3109858921119466429900986963342,31878207729510750803344,80425109268508453094562015648720016787,309521022099644417903711638,3060328028448395935784543344023,522729548359245862365302189241402149492153,2060182498991701489093278455226,3746873680384088815352111427275834909624817146,170161873984532898727263209992933529087]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 198160981951365707549523816292783729221401417783875114420097835140777298746700230134348063821807321026946510480503295754581412366506692142811058378426524151662337783862913554701985251383484182140926706198053052742584718901224568924846400293761133589154761676800469524509868339209546953321038319106669881453659884857202288428208043805906415536576962421046999062825759681091215768105766811993655881037016216663570734314115909991223143897385076974816755515898002624840757285086365192589713167387439876216189461928820645591415497350329352682386552204255604843606061022790118051904286983687256684451513752530788208090329634895916700975142608723547059211565454777132510792190682359841491416776569003707449322352919138166830958107694634422508256789526125636330985174368808737708177340605962204855633260279984813792640151209489868349829023206497765188800078761499223305558653389499646268745900774276454171486036105140357873092978293506615309566294982715048467386207155055276008993653756268442465003792804569011353073408919008521735594760224768633393943351889619740794602200544043988835439316075771840477880368899027011612914187963115480768481475919970745804290124880659597814037378323228090010363757568613879700565490435716742246449905253773994267149206201544110433299954264200854592538652896725952671198859623044121222891221442521147134392379199934072824740511617115465394815201750389599084761998377796827423790623002624061981197728916789655995174332046188808348830338682721754467033975578445384276632064841581294809553597171728190508243226105266697897002703133025200886528791450801798743143801576643199739385310303037051901863394615026295015829828690384335266430815800834732050674183529255199575572637809432440344003544223819417541074776391291496254813149196849957404827905894851623531943337326045251692752472887801102958577129488856311026987562434585874666724627228606704278252439418869008225436543779155952554254734617334279470685574563594789418801979492702270541285718773283920846628838038238944339431242717036655985936201390979880415185107860826839409542669046758803390072601031069227474429750908391768062815097116678124711757145523925242708568810399735654426220076861751437457251881826481778028464043976619557318543784978182319286979543812521032931492208837045081447957841781051316774139771584475318730009215018084496507877020182748721992782794041663796262885999621658016363107563737822558330906900024231541905757664017596302567673058000613618264888646307125514846413581710843857032966659323398449362063354545171764426957063410415368919446044544139966560321565957047459705338598582028294048908027727007617045138448192382292386234106689697576406264956049022937550047260218669909015593617424444817227323286088366058479719231694584142944109082988187653300944565592004846245996817138596203447344110830030)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [9812785269394536643597413665882371061086082914,156866591903201484608149490120790136691,79291459649507995234594927873377344141310134769652,1637958723349208530005600633595635908392375895672315609954525356510554961404418047]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 184496217721455099294928886629517766992065095875946076315507074031668817803791070154352392104894456956768683816735092499716027223689688378625220559599708879164031057629825982845033694816791077952507267138005624791762149819006458227466189371167246053185533835654223429253931988294256113963499468338738558662544718022403541502234148366774447478814723801489762095955333932024884211286671353472655751338586813779480818173805285258717072473551773711827060387436613583996606059433987027773791856445203444125448694382192652308648626969348913727296442271394290337614897982399999128472984631218711542712863801031456826904310075108647139352105068324007023045242584356421937774940244387248621713477786487855004481106547894418603225827323185142292358654441675519367673287208920301233492557055601703395277873147094118672124480945950254313821312104694191733656206522157887328724471113192772834852784372753238472498794979858731118753773086084375433339119246281465230044583791370589363754009219126588887799735222802799911442990714163243885160461969917654704865301214681941615603138864812333521357464459037949892607841001762205701452922273198835961605683388737864725653504807395365278824137291125633622507115949199881004004765440954616730522389790251376629937753985898377044121014171041323925057154802928370360147041285773789702966304044165679484258396160091572016433846151402708697608544257893125149675051493573999834561577881050506951734758254586466043988472117771775977875851311347815495047187693109667004028741945286215657591330615751348014811849610562684587030911381546729182235973182572571227545676112255427842282087127329452409280643318734457803224596288380974324502907830436300883611391190621306214078777148928027797868814205623661686857148233083488737955373438262323627711108990462595754332918019958024902746487203608716885252539013086877067189596765812049326929148713254497051435206617076940851971219591356790470924291389119900655817311814558362752247230154875090799966250018359273265456796505707773027077085964239267352200833257751943255691082070934140509986772101556532008724397877156690202119230143462365855928766885764723353620430904644010315085941831644093458915481262968147415518942528845882165026445404553744880888433884258536136220097104895623015168875164362109531441197455088784179131872875690628396678056400535158656594301954607963950435665280704613289462970974357098265815273965779436134603321315590935267465240860484266530371712484562700682661381418960228088630295165298635964452836685763105447931380509034250522461347498308189264389700784540018514923887565463276300034846362450645449148470943393882708646929771314948721070406592908962118228251975278693023571951010293839295735390966459348704541088152167876313853929000559906947598261106817152264353443773387773437)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [143572607906006375960495949711672105006,17526022453877025374696974108612657,113022130226,6815523521042783881688501759170917,28558890605644399850649522949904744,302267762383839047575394665,2060182496629887734886076799340,85080896155065975563353879781588359534,280501931785632422989289842,93547256446837478030520227552928802510721870944636,80425109199171721341146563805372930429,1181524187708750205417766485978651098798462,37783219778019406109088,18596480000437815925153,5321198706155612443883262150497952164532276778739842603431,3289320851877082942625499402002556580339606972033190648298590399814086,1056672997900147025844412482281971424491560213117163981,357099399421117427056191223170821264098374108907779046625480202712,28041825482103433353691,649555638162502233672601957981318382262921926774282751]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 42426582909825992070325034149024110333954406072129177203055443207231534071049288826809255913804611696153964211077537337091322147406914404222502667659965070488230632179682570772589578032794370492986333604361189685959629270446177549188234927995285207662441500895841245370819561051196327011673047665514642843684361339935038712842152043504074978427932264517673253451558242581778081065895029048920069253270289843643964322063543325305169416765616948002861506647518083385101499602300545087193850728910732466383127247567502441467476404020346090288760925923756262537933520862694919934348101786313153224784701537463270786005412573422342601956701180521100204511998704756655259487507878811677921909430149533848652777735660342215893886761121245260285706135987866074291343141085524719665196582814554689774111179933980050713588438974726675041617802642063429852564558427848677328339133087347994250176422859611148276278428774423209468884804405718757411142042548337543410686513441825870346509603592731596545004491224528931900725739398557933345674249428052068445341984944911443692946324084323907061402083051508419996895265368449592347699837138722995349497466768676351099354556780141310010410335344649137524586590218316572205000853437695375051291202031440640920599483724157377599591485307311729404729656636803507255764433957940255003760303496192267172236711866567439787843856146228247600227888402801822084251839431385312775004875276160297936834808438569936960277021333329133793672273579208438605486042963338542863000245461122206333944947786711415619654701858587348113275760424958549107276059696709609280907305936683210600819734505710133211646959350227623366561274248221849770641038108997127114168636474123937345787592078958126078965302385648791933829549868117859380739468549163581970718561662908538542708614189913226681598739077587658029027552962404681655269807880664980769078521475269982947409810168185946558156475237560151258781132407790143541967952448021186238581715575009923408508696272566098284433548035767195911764064261758597689016152408047039499686135738397203429318845633296178074000127919526407114259930176663412663984521573722327183264667679123386092023001406074843347672380515534096243892721496587513584157958738177106828938058685771129285935734726613868260307001952640220800182241030691947205352944548077882103346538378569118019575715195806046183975676259125137766459944096618064387114454914024054239782537991465724459462665194975465941858380090080616545416368196354513626999235768674251892269393317446882194596420234211861594970698758911510669628261105175823500308175941210093665283902746038732805085533646284296771675633637464113016533453395752804459712641741694075601745137747420626430274111234153634016905059415834004426967381514464551899496515430310540886099644619165483171432231964435269804195058420688)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [261146278386880552752536073,265995560090341356329392706,309521021829217316310243919,2139339323665582940298316536475,2139339323665582931502223383199,544507619274179417502978854665133920279227,80425109199171721341146563805372930748,170160981231625243708859417549986224836,15879497298910910801967029729940609632025860823,522729547791239355841322879789500754746191,29731443703987050812808203410458518030293456505624331196488571,11419342834629717435670828586998769538481216384,4697645168999315028630890916625798259935458400216410633534859060926965300954157216546057403156432741057354751]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 53815178851309524246571300033674591693949250609235597231605682152395645574566132725301372044347810329047642965381549134652296714103278162095113318722464707819559714349017442778439716254998446320420425172912012643094053186508993828824533362401495552718601622587200114763134185499597785922432673025371816771799530593317066140083209040733576411327315881867271008755861197709223737447890578572805115036445123392167035319295131673917797169622529868264766176210307064546926866392841321188668984208857440113969688549450624448510679920810374209871642537615100522311090902871768970439528976913988871958971848043585501703293741993095441951737665182042427075921173734037454937661826524003705880048615365344249405623030448718882910364032798883155882675129473115885809936049418902330654436202128657376214728365017014198988869665397745295749924820251804847097295092822713726131769698946868365731235061912974052437641154620457060183287269309445801854637427785181389322650031897772403789198396295744489107092708190161465163708511693699961138212740614844456428403540163605114272179349367369350724004984803243524196766918111870927692671175760550535510501348905001109757108528784997145127628923546690008741514680740965898486775747516032352598580719127361311188908701669653522641044057751097567400736895790268245590803686464588412270023149064454489093080786039745789237831060430379007785977113506923458387909942285530243738323315327954195088816503062306494057956710955389844402835006141761748630834016820146790840470422958530107203186027200917279874882424862829118749210024116622591340261951767890513916427824694327514847129048402469688863855703160682636248789024202632521874270527008093628104338083051839595387577426871169072360004034163328579573720285530721447802644322116236124385399968861519098478355355542859589978842282398769029160918432432247695704330975408250260595689192321429149904558334488574301757460620503121044238982520138440484152514339413003036431184255951498414964095141432736966576958301535743542301151593005715365550948048338554915461891962639532020847259464768401672036388310881879921819659446547825186887772416217538680361155485087330259050019067770927825894159807373180202507137271054289358491376240368174112239375999457679089587621579855081215504704245143215041971055482096600530332441625429801638208171871356376154475230556737353311596815265466966307388400262932690926162182145464468730244423027096452736700863596007254381605811266146687893003032165947946486196106773092616133347242583817355492979724065936553215059613452520204666223049104056370103620064692530314621688841774759714967792493310936001845611045213857296266059041943244664143835354887428359376942935549146134497978074147629959425500227925448513503989642055402243598867569952040050849575072169525919867213807412545917875562497143350201158881758703405639956129634)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [55832525295467241738747138839161265184,55832525315286371920747370890450361377,6815454186729177343476074010565667,55832200697685420797755998297582132260,75108197216034475996408574979850034213,117650389367830209345986456483872824358,117650876145660696986076631217903688743,125618861125195592773201357317425257512,55832768684388530483038202332379798569,55832768684382484820706279480564571178,125618861125195593511197247443652762670,117645764978440576765129796510579612719,125622106508811047282732988340323408947,117643493150486097535778497362483403828,125618861125196803174886625021209533493,4305953665045814326,702425888890086970393559752303961142647863,2972677039846906936,31879288692395890236474,1197933508290538059982083150675930301783099,28927161102461859159100,10884048646851862198293665505833128713177455677,27156814112127991045182,32469494366986883980351,31879504871771583700032,1197884991468691910552722161718230069206081,14758908595999746710599,8430362305610780460617840781659691446834486344,36012007788691680156745,1197849764330387773875899360476897780882506,22286135026951052516428,2416724942208502436248903015501,138848365217838468389297056196178538066737363082318,2139414284150309039782274948175,93545918304106956603924448402335124607402542029907,302267466641313578116734036,297431761831604795537120341,261158970269229623964294230,54081805508631188253722386131086726481459317759063,67236925865620429224597882425503904991309254024280,93543955337552754025677974693658036380748178709593,67236925636913458160405320611008077587456320527450,138848231348030404300746452165155169935548269911131,222464193916022786269404252,67234606511872604122914712174268566428644374928477,222465965307826231103478878,3387146615047755792563785489503,1257898213499540007081870253152,957856484840437918709944397074317602906945370791795809,2436527156283483226676721900642,3109852877228238113106425732195,3763488853161210035821708500068,2812711000025158366473415711845,2535598632217677814875058527334,2535598628087192530390775520359,3723985993964836065257055870056,3644646609242095470455102659689,3248549315490802066600730975338,3486192700884326153643471723627,20771623961282312071371008231267436,2139414281789306021509197716589,18555423374566254189924179131478420221199572078,957878774703210377151035931980720235400459639666695288,249912469606897050685616497825895079033,28559781940611000341638938524408954,28558890586300848794992708804336763,28559227342262408222011327688760444,3065329343732213905157967948489229439301424382907429084285,17525953113526168670173089349000318,249923746626636680276862799100389776511,85080733846231645060448787113307692160,85080734083962077540762162490191436929,15879306736797751089067906475286580788673010818,10883967038906039251530185089471015302858562691,83083565269986642333706685178955619462,63809759400425167197438666607933185159,8207545430362170206027942229734407857454111885,138848231348033062756738031669783310021396011342991,111947930768,31878153758901245992081,32468593693245193641107,6869435365625069394256967319752364454364503189,1110748779433007535420385993697408453893271,7806153813469293870531993579140179531221097626,178935780445816476536724635,379621450313938518376635548,9635065360260104811932304132835250619981946016,285339111073832814094212258,261155133040171328833477796,222464193483615634893593766,3763566225299019050816625335466,2535582907033158461037272194220,20771366446786321243175550312144046,76334069146357599053853432437546459110679952985113608931433647,1203382021391119100291639982768276772773045,2535598632218290407786259176630,10304424831359697510227923646307606,295005056259649692946291992,1053679842546887887496870159776635170196754702405655839,473728886954624217102596936319326132297143,680620566042554802888328697637841204862451,28558900509164714133658722028543476,1339513579948089040129841248959328083926522,162183341567546482049005561393746435583]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 643342107210551149883417796333813883900366674066901153570681870458325682163420425182130557483181410716350616833787381077891394967839123017219762448594383842254967490279216026845436433888067192009810777131708348526922534884759512171331213968141175425387637288186759710266647748490811156704534537141430578225899560313145559718393048066741662234341558212845970240239688488772922635430423602817812637582441875671363247009585113989967131704558762062976001167209076986555102226330677247176158877152532153488350493388205815844039217137333664520096221055682401010334299935078725091870001120224076289803481218175499377451244360137588547251321101152365551480622259923443594608803855451344747903612048073020481057651145627237234696025667944433270150473550346524977211748706778954128868742954480747502351169191412602550391771032103619092702338197320324539186889379051297068733809998228757364041428312908109869333377524415485661895645283253885550567496271981086038177685518553213533367588564993848966265780073064900665701491264834221446935083534078523813308252422785564194788920715245749692744411581575384915626339706835318802953426650075711378998979951031301321784963083320055200626315292499879663869568399044076640648693605730062238605227321772919794279355887855954083745551343220344253103108771989792711723214516414945606173567800742435582863532230264129918524684605384479501075710018868302080776075375174129113433044792425060502261706779572815735712973732515044410399811701528075892790134281407910063473872230619663366362260462067318332434760583612026117942794043823032626456955788655622291755122933624441060260810714228531865799273787274453295510936838889296553369935553382182569571320436713583626756844378049741761904288511746975500537500612623893102278365420174121775269109914994729980255529611673722468343443110602434679129085266923328105722592418106198858398767984975763393349792938201341452209720856653087813728402983112182915084198701254709682305131333933090898674001585672660416066600965165417064528597533336171657425037135137942027676336180969057677018451309642603489177040281270569662281368076962975493581236665837667234294673340563412625254281163490939407933386678624574251552566170901771313183221169753191828260425133453318091004456635703366907034908288659297297893377675129049187913058464573115527243154199949268854236894367663828353970285639922799117701370490335136864184474187709974324038286229374876913423747022533152120525109597036355135727596768838454440162265992175782710424905672031423393136930748908504049301069398887724486985751046846478482976389073619892683937769251135855015362020065187383567585422431279168183553775652339911306318999384187386364996698691297848142855679863704948587649753909064258320790516381204235729174666875192453322894593470883738212763681365815396476002314753102739796302696529967637991895083065947749874338399788180810992747532491108559101984279397753555434514920411983158785202392566801378588382495073306749527052217032003919822638746710507200002234897881941557015874562305123491798722173384854441104031113196894595441583468238713656267040123758526399321200022283601120991331361113646264277280709452510217141379772788391744382484601517409367714386262904838984)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2416681417779997295628741402126,55832200677875961579482774304781950479,295010369642650810051091987,309521317301386068491066900,89157220340169767281885829639699669600218472701461,295005647204031172940553752,5531194659046876182024389182159724378824302117,2139407028233919880201621888646,8207327649648314559142707973822735103947890313,89158201551161820331760907748464324669327318113937,93541725230384404553556823686594156967274572078858,84416120086069619604328332739973504790,3114405118903938363652867073861322212901037292349395492750,33945450215193973841847,74443583218139599175011510702125014996,27745416421692247793623,457382041062510841717048971532252769083356,658842495127621247749913964283981354688477,295010370146974807775403998,1257852265168070866125126950887,1344913560485564355500875031933170592440297,8544897493967137933219463195450910894556596143273866917064508907228339130312805367458755606929396,69999232899022374543182455477605661020986034722219661560492629485777708147677015256093552336947044351]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 13826603883007277775600154261426630778739448837451078810817603632386126621881461903089297037889340218887102980430262250823373656680786499523450457111908669586488348512190465352319869346591083940558666676893870860279215581035551902157606253274087954745026083561196329127893944052276595886779463435946053616116815539836063811976523805841531393003667775729721218240517447912316418644704100205681405065554531103118526091877102912494706174408824180220504887181549252603894859467662794862605940336181320445810302267276100772683427891053048487121809612334436146433352094524143555652648819814184553214044576749165167215651816626751111522744093025389332521977270316659290437373794379714446967869096199484044958020763306553662909930516530360674240127004006452695702138586058866550387305971434001719020128207258817524596728642559917516315135621788537027119661494828560964099117625373726485393887603721311632534728051208768323399140305099172287744214928956928933000674045022951936656777879258513495492536223257217056730131721070141557893356388681386873380655691302554253745508454874116179223255251142753380043722931062965968886201525110972848782155577102649130523974154303963707247662272376983164651041271838831789793707704183198140415876073736355615039329390002598824262518935990576112008562314517518131668844768579461489204396139326489088303125544576191705546244638868727761906923777288860480272456165668407855708946622838119541679426887336040427290855548979579088577334832228065188146214365392308373920119906837285891624528205498553502860036337111290713742946879299461079013430828181763491739442612913133806826530277732677616640800280988094894618891065418159031885126795565492043733310426910968983483554705561324041567512282116800819157263273432339776529425936208597854723058781806051317515116312432295596765390169718444279032133085397047973872892435898445790861725537603064819148901633521518210254510414121764927287164678040571592671977482196392638730331185660124713415648818337812116940711464254903639984221138891392179660493614164935755147192841716365851305803811477677299413372702651711864295785300945100886552531513203540432625865052841854599932216027255590537871972307366084830234934643213820749020485346905022077854158819309338054651984917198327687344649878772231076929444590584143410888138093991981508132470320635189707697801714189149637530551298378043337717785879246726975308456538479095505252733569628207526579313577274166432936379553531934875818688470801431626688469039805817970518288744750942029880796850179124146549191447045663179696439156571795788081222923839891671671145705082250919219416428252811197440031471963926523669565082834798496338150484820725866368095010127716541731490446147079941433909334743508790699829328994730120785060350765241427835204158301681627037057374366070447991300685433228855663536423715117232015363549508493925678606597291813894155436)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [84416120086069619604310258960319701015,653397977256886238380162356555309662789754,152879232176882277075528826136543387814,119851921321030611762158057569299045095783889297586,261155132445660985058287803,9318123674726569573584283528167345236655473862863088705785,1339496299578436233903888876517266375565583,3525793483219698919146614546710,6815454184310292398315326425719064,309521022099574049157308698,730377045152947741052838619017760165000787350327058716,426769706041897716916347167,83749153011702124342572619574422987053,227305209928726561501766067,63809759321197004683174331213412491707,696982703330798934589404045295049543508412,55832768684388530483038193536286777793,571739446144317632197609099542277080069470607319949771,15542744514692334700355549489217502173324760789009218468538753811976068912388092649936,51426652233602317905267649313369822722812255178297622105612799]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1360867222325228085245803303304426722598651526082347107272472048530806135266788771259653641309329420476948941503473439990481060399804337348911957920882051903335030714798674162035171866906057481963295222137196273490306927754045583751086310095312053030315549270649799943504824716857175804366809575361810083443014922244968971855928274515450857096093268563444938103799724183257543933724289795489925942312695391840794891521677474626396151933639421255467784426644116708852963924976891836188306709826015601865309623555990746019624189136235376395607938302114608960595396710451255788239077011078673618678910173696507322943447098053877768999107408548150223027596073614816904934059324340158912761407689073639686888225025836817399853308817214262412668187152785100467411100494975812192546039315344806442905878879599481434509619680462008429553504182173152313207060662536209298548594992245026827350519623486218312006291775051754006720434067387996549633398946778560209508665371949847836412398712822674442285278217318378721540707871722670598141391934312124853921745996870022424922203236975809171083769540066722697709299817108500911289614790929814895160894871189702613612156058986247148734706416337700396415032843937043100322629417608534753563046574981909226031815930883072090084080567549601475724952321550261754830162818371068461179793533717623190339982635995659208594062603620310309530886928246342894204284561747715729068567844985725308030793536455313337978038791354164338872822347387759113190690945979904893246851597799522179606545446244528653422705261171365223549351311778727146412187955276778416929314941974842481257953989297761865854459171419858478150077222135235017602553034618224068391856596449351165286069705957237893003204821421231847890990706617530427332592692427099091829595251416639082075650016829915018717319097808067554928252399454037384852658958312984495923735759459331562108963459405747886790941969686497563770740243364309656919070504144535824123018260877821424102311777281538207642584331152903008230655416111075840564620895886953430841500042721763383413022951415728246712243961510696741659618330156763130691315242508952589237636717361005010502539120266791277030192272980122345659621545022527017571980674365959370554684093070362120776440811454536215390062496540264911733915503962872404846456098692164847177292894445409101166073699685646833060037747837499991422549986186735480104109853981929133462854846149143513111668962101995222054408773928793097112211347382983816589770006443796253281085065607970453466566139547760707522405063654331977718317005658597038002709821373121434736595486302134625466735511185386961913881522413716350008583928482846776190206040749176210929300762335444955949555749196986476859220881186306719863372617938166597547881284320853776411242235223061057832652717009128746281096639596045895432424915492911869174068592573157791802330856)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [295005056475738919154770675,10304702164988674459927425531798261,227305210361142496621650768,4745352159922338220172748695546628531383387264441616901020390476931942,83083565260078284840279533587477488521,686089676821880450795257680501911631094738,362213089625606424062529654252797462333552544576627690,36012007784290412422124,28272842511996311818203031008337752188285570358287298904664193246664877055]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 42874262592324616627842991379025678910060369861215560044795500740446433633143136450306636902795291045676832216769737769594438892668363889480765343558277409859641266614386576782117326740378234170962494132687310585151789352571799939371199136725758349017006981417504897851572728772188777181030092165618386278660105579916718054273009348705342466305934053568120241848221236347807511896126597429851394838016057663190675520882407848523497800702340797806451441745068081469179317291305781687472544497342200556836657958566179629048744347878454202822113880652838175443286361365593246583571468591925208756200112807958862783985550007878209367120658382801604820558686585325000133970797377348221274964104779504682561278725190167424475272717717259164644062233909728794746051197783611254727452993724468005279550332902064647560718538830105267965510984874869328824372934878352977349215925629537487824093797397602553814563853538854377357805854652922059254328646217013960993710016683488577829521601934668850655003795846927193852362981304634259877083788247596976473405743347180966422661426322599922550711309639631603960200933684657040819196815643305257289695692587382228690663239086324816627430657918333122170620972919728027559502188492062479725763447423278416455943654581350112722022200663440739356565528283900227724144480835133660300411842903498161768037615035451393127152442539484074279913997996591272873197960008128304267216640677970052790775032843233720097826720825407035981454913449567944243408159797266113537002473720355242813840142016393635818593404481309472847981093800687179858447159181336954445861157278213245207883484172576947861195575795453123102394986756964262384625888008687924907089524336892650646665472427744261681170926533813003861040171149626234665448643135523979468615189151298616279264572651394237010048840875056045049964875198159771981725853324119116350958078318041758864311890895585194670666838358470476423705133623368128638236753766555525764811965657416337337864166056159492799662719345077383686470943571074199689019106595346830988879698902599166353618865066774496433489035585128389352162668440601639833619202598380590759311705966715964443455085006783021176067820610276715562970428671981677212028550269370984812445217102995873658555616866886058430967544452345611135031722509468457055270598679700402028995132807260620214644265658228225913613897970132464084326535698116901678174461099779324064987548347726418536988946483517627373854858730544842580736595772050129630629872187425311471497333792900155363541312652603682858634736779323747168682499413443833686055198859402285415488884821091473220783598349774234802924150563400992047001817844462375539531466112128266318013658777988161349891582532661322307975025732877242957991793409540714681197126004594514423129256191572311259387856552277357855840)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [6815523521042783791592319955952874,1001871714298265076270835157392044452930922,49016931725203352092250976631277305725974141735954338885592485,19797771156016109693227671639188903,67236212236330223312636853179352340789998030874045,730410663794313753393846797327318275078567845434254784,261158969836807070031832514,18012919142334065363773543466427843,1208826540965893476169986700489417403688388,89159807357290533654423138397620146032120190232027,14814451179531709687273592352057422657307185738550542162317295004000317370601666962943]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2123331358890524296222697750100055424740661987153222497207788000835346612782416664677253396518217181701460717909906271186435689706533889336398645832486897009953855275657949560138694141052014361578852847619934697158036729946192123626538797002722853050071193636133883300502319624344745157673248820633994112454702530051732446063032999364554005649083240988152173833174219820160701156784200225191311996263769591694983980150466772009120066280587125061530378137322428683151829271190540414608930699698610613662320931739292797171836230768404514721789259648507693401390760481167748025179525252506519474567294291605274479048484085043561625287139763650201562193395995706501143700467575212909207334537672584944566900936058203640579447434461643608138916877030428851987144726960484426259218694935924132749880543872188143713766971155829407323453038456431204343111245249233909086064212565776273519246348544486477976412843219303163647676205026265520143084708051135889076173163163059928721441032960174880661651417255803022867763678862137558437025240126073697590884867206230877319125056270900368873434440628824329231062659271835465114311076618227340537901043537700531130212967751975983381129515225381810712778378934252297278412308078090173446634082119571213619091947654984098726031716600625111778823287563007036055532486036337214068935020230256998838384759201558457231923197594541562926912695055855502159745275227628390229378738160660004481448769583672037520551155293814869029095369424684055335469902138018287832727688575397951588423923173076698619539110695271220976806128634035519820131419519383137811092602899502332215481092600472711647666756177591857884791418911285629981563761903276593295268673323002305816298289306652966042244111456526386183305241111577415960613037241409781022005804190265303301623805643181644000092288995829257502157090480751081212150216506407747902875345369758616288126406807497716360185055344422902082505202290170272737295769393413311136434659793473592884252867658032676737921720502805183051309586746275742254035347288071814094584602532166920739823152378239841010220587446209509181170937206493915099962097549164972700116934314567956983915332871977980947770387284760267377515003784322667080200917629592158380680126947505870450443678272929592985213049793067341707171669778263583353132385817710344144540108709612582354860907173066385877775292833516751615614021852468903833739650986094328335934177858267531577317328894429911360861003172928318889691197200990771211793863599850630714004655781321266750695201261808775905269471175271107159636802583424648184124473655035688172275761184102420153496425307583173499582422897025668807510672729321607137418143591122174671819205319970063170964393967238940721866105369499948142947051175239173133286799923112059856202036241812)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [8207354878218545178144588880409007177420957252,2047366027769437173489626813517765262567079,3179184777706134166669339158184,1725622548199047166503537741847477016913410446705027516416680878335659,295012731402225464567686829,3289501876661840998760729555011176793111267017294031601805223693051577,43592706596346491494412039106214930070709073404224603504699173,222464193988045187344394039,3138841237381069053262609008158154285666031454626309662523,19797771156017879625717491373467458,730408835489518440927630624876669426065950004505405258,2416724952244666249195367851851,3138841237381069036926397021091176622284888330979504219981,89161457982700992042790220360533944519643057907534,220752525024534248585745922695068202030738428419967143173947894914132832610153,884165128976238712783485261555521078007599689204898448224353171087139641586580604079931844551,36678877942317378200875955226787935090449163815699482815490004163557374527837687976446796926349479988107331954687]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 52933231117797102203570767367291536958490976096512825578444293595003815400053659702918398441380299879518698022062631217917701863920377530278939988893190938145715025010024707916832468522942593439145313526912065632608999808263740067343257261154423427801210531877973629082239125823608544037271868128141803729884543907207588087710837895602917486871880060021623744218862942779494020785558439562600868207227834638565713263802148144676268676479398273622400839024914365790961532701475857770668794484601252729823858074642836861912024916420586656899733640167833436486720182665082899616349343007126037319027698646969060763564165300439843080826994672126370842610531361498620267363254431361441475532109097279950747139117004084290098964933224625283231475378551273850750417216157677174027443687665228085264002124480335757718597150964400384340050177802164052510804593138718394177011726036125004884837056398947944741073923399287743061050512963002716420212462656281294243827153497776611677361721265577674350344709404133100692955104039061797480630085878054756924705466364173008243696075838732899990018057751180877281655455627940014262140429898544561193810391831910536487881082797989938846692705607360290145080832143526101966703896186984703421429312362449995716792209876738719770027876852237544493451236188013184215925005650127705905732022781916711085902428509584398626926664763035379951985948890243805461703239208736499665649150631575731426385197113056910274946457410586580701528169043501634327093937494451865823073157184744208351952284135790831235363190689887740305192203118056156688717663766465137492932188923030321868275773732658288073342932815364461535330104026075305071452486669027888840773926095051727050184642507944647945961417219791736429329702221081023669333463772179027801695841215654740638298624717941533794012395881277841973264077097250140165231175790014275299749863531194580017611144976836071580131958454394580851648144364996948114243345744303086843863573810686473090032371383045092428498748863311619334112490279111773924106014174149412252279738765644977521347605411006145884615252863330876024287316431857612479612230132810989021974920217376640515173070575681485623230960902176356011048559533808905782908820856905691207069656229847179920207659877324020352215470831722525193833245659180283398107832255157197299789352470947574496465357441191983405097190029010211595793771030205566876777945695474639396613172206208241871881713064794434845724342910843506019109448261736896726515067692588307872032302971307439366096287084226463087446229353307518562623862951865976193734854160194513686098653479264846088103625477375655297445627224865436570995324039172248621043003000082626914757265205872113102032118443588285135601175095269754390566913793416362723153012442880044816491559199191328460770041915259175521371885176722377249705)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [253896265442083553451731116,27156273680172707113151,25475914766627096899830317935683776,22728766788543378647234,19797771156013747356886596829604046,1328524176376750509154402550371839633451219,730375949071190557533059674578362341705882511104731358,9817518212789516675180497006160095,7789277252424349632785771877558665,6815493810481840942465722376972733,19797771187438735099141446534195647,11419310061836371663055799533795320357382711756,6302352061181424469913554453330851760926624712357679655398,8386366383321633859502962376970161900088891325568105245169,261155133310233358740515314,19481275078863485692403,1904769036300401349486376658497469381122007498395231810336915816984127891516975610,49016907205275429167302871263123227662607636770603445777099263]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 119302922844598333586242748771993798319035600204150580217051912358106714298667142695106128795410262505097645932567343515442446095228004493433683879487078696822408684023088022365438357181360847749241064900133639958607061044251801997396528650607104303757230012589859542751104078062929710669641291721458249819890648453032052252925397870782864050723309442412244435866749667456824477423081120875300683900684923993945481458736946556229885584062544707326371452069352336532665733721407034317791609946341809518996597127452665647921062683425607017254002022176722766556125902344237664348519418532108931579455833251597991600961132354158534527122654989865550550028235680772762952684587128632916614282094056139704502555516910210366827736476054027152065969256135204270348098074853876329030199517467882929848566495667447310017460829872588904923607566146078719456001632017935493169919885385306329440863084351082875874253170667557547644607653665781318238447840347454110170071910703747892615732865293304544075889257307633736964458808168663882490381169842011129341899205795024998012986379286936197789262781344224673210876035380225413254649749610725288612631407866262850093740239066675879298518814197689907480017447250037762463282472463307206851673780147394845298748966924259693759796855639170748172097333188391177794303883348188704619607436984778280941160754524920708244971356051218834884011569051791603866708247299896078144675643779817917035534996990451203469501004692033117058002504995258160682255206080154558368151181107368981488288615207305566229827544216238961547396920452416010760100832460904094790357432188365279183868833225335683644038676443631624740368021048647183839218549279371641219893299463946364040913932111562448647861371289260737414534886266174811752219197291938075890313411705101594678789047338951748514668587876935973747278245204510754591210476238459566219211142594478122868817318998912267586117320205318659874437010437200732163768442054189904625414586017088884089265260236772017763669896804402356463691824481714756246359546517841966007186761271680575421784813675857136592046944516587347497196213474416907137261131707393851420310624043066613245614964681977258957800609785769247295699746711010002481014574440422917445501746276302773097516120319516900130355008860182269853089644674553771857449257383102960588265855486855552193543094563304917726746565113873484323057410118267508520017509477042534646155871794954954717970342692583319250492392769176334865286600231816047593883646377169836436018922498104496518135164008043875637965382158773041764207534881519268628387255530023939857483146683010876545147870441620640421232170350547785470519107419326351906692513397253180982524930689106625572080353260938894597659428759913385303179679563746183696663494998328787075930201043052508111437397221919975196932987310719937660497202572915170)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [6302352061181424540692286691756413746701843328185938405927,57828233270828150763731945643223214693,11418983390764127720599290014094819451564386943,1328519524078616697053841747453537157311176,139217888957801354763181832291379290194311538469588,1328518193877065251162688663297008815237906,210650096543848436285966672076965618226875163266064688039896214302,2139312730249300666421401021216,89161234256493548916081126335444561673269916396342,89157264723848210465161932977592030264921851882332,1393960089749099711392450242079882007210867,1137466269021395971759111631967821764548313411322309527,522729548440375500779170784992664565771180,49016931551590109575603221879679514155701923046205129645812735]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 50762685683474387476531484679937794080146045149896168249666016674915031732910666902056131431526026700354594915760547282520848854451024714228219838781539084936999318868121132558487661850798336994669141064321298620478242401385234974742042276246069620744767703292666032646650388516670303839728189884026891189840923528598292833686381495935711292367316520117792941441277128493791822353601115101661616296191441054940231552778365314657427915727025429520726189825169796884163177152753412381961139585831791038108956139428218594283005387329515141448258479233214521176800244141674092073194805613402911552141826610067782215292953890408211760914089281849603205662562206425345879922410480761951349539953719628848739946916334138874468560191912387614842227070823975382291434319326355221334716169516373177947796808705377703939501197966652694573818536385859443149568640987501076762865064220102216876655096021483436328510047639824151759562239906716179709806111913546551375781650056025430991095778846251903089801977854171911156656754643253117401231186939324629881299362349785919206397193636740381437953418188230635254895525349558845180050673648822161410025644481678933016125758605193110838153059953115144842874166869940192013755665062825187859030770889554973588970856826467785917981483061114080988402183077964160219375749640359996817844405502921846731584743374151078326337605935920417870660114132998853466348625516722926052682197098595206042966010382268645776173384868877431212230419942834711218198654415954816662702412477224680247771617513850752114990984047527634176134505631934854436293333226217021224574793578540437051021155142460436064114016696463420047401779153666556702781650165568918517509817985598951685108170167881276809716002058529797519183504177369670371194452687351636007272365053049176180749154802762747481878554842258280659184433603748839442199402942999849426805036410570673735347091659844769299651753725800122042396187896042108138559909283842149502088802389476661632971816603129371842358847375571139576762294431258965327955198422950396205704547471013502317883872973719019115371446771544037068104651346033285996264057759522852081435781238350641966192545921381055760117676236359323479732739350292384574323847973390102946134668731032743208959684345649256728994499448847401706210514849874840765889544128360643551284631352259421942293473023768659201543100044757337561812203087335923474497903489878149452320844929073530980944116504437475449739597308513766148640890897622823072473309849926952675441067200847729199965268700651040586960298403831625697215383698724591207387375767731067938068072020095044992934429382402102853246295798110691512734465651933734114644961481442914716442738298707082891880934824643167636312822628050054366754562553320619370781227714486415576349768851836296514170097140232541595982223251408)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [6815454184310292416336322004970589,461828406732355221535452261,6815454184310292380298728892984580,461828554846790351815929095,85077407263659178963918284178067746139,80753675133947704407385748992102537525013208296885,80753675133947704813271625552678739016738865868234,9679220394212511623961685152293748968649846236,14814480852164613725901992831180850717070123382394657580777198671137149569386240208383]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 55668576087211590742303114931085829601736933226956135015040942865215307468226854237830857619593487974870318657144577591199184112663347804038141190056546570326203786598947302054532149490886496824107051652071248580809936583715459328306052390744034463668036452730847486831724306206193099847406914872830606382306932995866004812530408274351086498235640552939050601589381551222930987116653049680949472919219032969685086439999092132496699794516561191483900238742031533480343237126114580569273088785992074097156001068458037571118607516600806605347990652481486961330070475119975176692330738962074376684931249494773110541314245485531622322395085035412138065954569782109252190276369086698786840711460135627605365221581133185816525175010862595906267203602493219226013139010195034136285878575684405483396853942972175566545241930267476317576814846429382348006956583011377610679573605424522093527841716904529422073006669282045604471179362723492978870421290097665777167360415063982739736385202200282487078312303786483826027316399205020066612947742689491534077943741916999757001873428285012690388040588442853465849198289091051493455830836826044247378442004600337481583702398841984917679737560733935057302734709332827767013734020394198869359799572951874929736128569983525731038160610067314954700822239845434033695103357791038819687891627289905958469407929600773037394754200783837692629825255958780478598335228573279883973480669384031011927069789446506788766233522704285008777836460271017459278379541608177670004105789579783780348494658218643542264506276706737543651555128208346781242802546485820339603081535001086620900437326191627567701812070247580034516632414350491006754673311307375656115413442170748040709746319203384527114536386678310623997001310445660752545407776998218028686302172734520073287487454579565356887190035394353569774777378682622214505785176004169294774949204525551932219330048246153539533782121278870741693455371428727798387281711182757088804816135108319316898818977151710056715257518880568923381790995213208240822101591204746873215841727796541633352902509049619065220842797663592085128792827641179560630227114824827764986410324449087307759293091604648511610853983475912555528056186634777510032145972561092816753592454575567863148676032520280758007715985110447529654306015319950143239100608257575541117805481024337049421902850305339944880414665501139602025792923093981721232110004853245511177292712241193431211169692245447017576694707911103258643617397626845263569212811847136694579849790770853553832511536279227971047407404819414142210438084433721255220694389115493122652550528889748848515075823910284155632438657098970588404367878802858452890067691549491278400038913333410394112081363022319965836896957768134465239788160689035246038673385737380904430937429261354504205519654204967741405233435697066519276321)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [831964622108189987828360474275,831964622108189981231290707620,831973086064792943307192987301,1198427516209657797260827881126,950839508352581742281003036327,831969459287334099419668868776,831964622108189998823476752043,1238041597466789966057599856502,2426464035180755029960759111544,10304325786480572609727691919388671]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1388817770226873690340161194790443822721448652055938167675920029038586064957682047175234266175622541496500881702887205632613225932819427706217192587754650772140920866502655287860621410307171185479258633650216468145340420718367154399718985354201461436026767531024757861800733386696905919095073070875109224195769760428217632165216054539697734100476651162087141403240911689849617301535683981860218781564878182941258075664928349080532725703013025995487810094265338027189859614597576017588556528471537317038441831395314779102645583327775871563926407729451191422647487987981842030692715991986509117824964093464745649547201986084137732125859144396894608535816444305793660206226393783846305533460094937223670315446633855782150708560988419037437524269570210897490223752696799493169349310547375437084402497425756862596124326334683794536726490370434020668995998567467833544109150208040371648752401351783351311351749424644493726001507853339205180022482355014392304875279717020798070416922010665070811923274044556986252950747318919430322936434653600685623254771887823164746265572413906918419001009490654810409746151659538039882061915003150654210513039473463879453943997447768486060098448382031013845453367596289882900002079013264325014301383703051314992271950324006914580313679311735749077777800530595179338031653890763897765843844524491861072529565794834582241616532162913152790154871226980500267915432018005710939430149197801259779760187105376155030965338004384147990561313630636169975185687610210042882697676430255861178837169923584319813648160988473929642540886802453448103522677368881367608596115331270011035332118802104611706571994069078667251578313794505450359899887133923836385836146560370965638777424088640556710324960788307129460986837004024889600156104608974422371109447910715064250341528584689046715894849415387475804860322074185899529710513198163711853942061817908328197040666249033132886513518782575617376422341104476116257280747431207055996757296166525932398982700290133619661115535889324931073711448025846507947114769624402896923579766793072431889522506905601327524719418061885249232080613574867604537415370564867589660984162896271688786784926554340939926130704881664704118964168069266397886745973840229256791850614870289081942839011805602866909380781048972941074369593232433198107017898003011675554754868328951750225548921884997622005790891383746582758093806225041422498237222244788248749085011364424120798690920479647423209811040819391939832272497478144033998726507152189701816523343668444408659062591235677201133484055185290258779039400334528412321684816718788266461394215787726369464740449609352785378170538858243620741935462383427107346362714585402561251017092854885723335863809813383736934836825492637941196246604906709663233384113763718988459128675089547322673372261617)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [101558181409691158475632762]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 123 s48 28672 (Replay.Compact.unpack 123 28672 441299807524422294976465502574228038397828796662615933946193555353687319737747418365922920832363098824964565842899858918110839570068072810442072800246063595849293623418765242836137455902296028151438469559981006708987886890900228490859768192298042525687409557834720046742929768064255590002568073169186739141130416536933472606943018590162866967239850642437553343622131727910836192745830353688001940172972732562666671827150843283419067619227525255665791195479837517812372105194964882608077039701932304628285528941625327610132220402348915879900479254559829848778849340585069025743927361265463796452329359719306576661916713335804216923494553066613052467689208411469241510342939341280094646386178333638721390)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19342813258091091872186400 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28794
  rw [show get s49 28794 = 19342813258091091872186400 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have bit7 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (19342813258091091872186400 : Nat).testBit i → i=5 ∨ i=20 ∨ i=40 ∨ i=47 ∨ i=57 ∨ i=84 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19342813258091091872186400 : Nat) < 2^k := lt_of_lt_of_le (show (19342813258091091872186400 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19342813258091091872186400 : Nat).testBit i.val → i.val=5 ∨ i.val=20 ∨ i.val=40 ∨ i.val=47 ∨ i.val=57 ∨ i.val=84 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
