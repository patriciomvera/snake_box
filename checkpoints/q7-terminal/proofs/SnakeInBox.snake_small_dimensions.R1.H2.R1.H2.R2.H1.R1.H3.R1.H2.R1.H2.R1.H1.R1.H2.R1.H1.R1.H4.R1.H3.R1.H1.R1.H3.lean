import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,28589718409219,46182978195460,81367350284293,81369497767942,310099059052551,327691245096968,362875617185801,433244361363466,327692318838795,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,46981746713,49129230362,62014132251,49129426972,62014328861,278079800105610851337310238,371679226531871,512417789546528,389272486318113,512417788629026,107764757401635,138551619981348,244104736247845,138551082979366,103365636231207,244104199245864,244108494344233,244104198328362,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,420060422705200,525617834987569,525613538971698,138553229807667,402469310664756,420062570450997,24430153782,3268289863133344099724308058167,55572860984,63089053753,58794151994,63089119291,63089512508,282920816622902522117689405,239718501879870,239714204815423,459650896138304,486040249208897,521224621297730,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,178142092431433,244113327231050,459651433074763,490438295785548,525622667874381,459651431239758,490437758652495,525622130741328,455251237245009,525626425970770,490437756817491,525622128906324,204533591281749,208931637792854,490441517404247,486042933760088,552014168559705,486042931925082,490440978436187,512434434576476,525629111111773,512434433658974,525628573192287,244120844341344,525630184984673,521231599505506,525629647851619,525629646016612,516831405510757,33021464678,31947067495,31946543208,31945494633,33020809322,33020285035,33019236460,26577834093,26576785518,22281818223,3664450022650534889795930886256,66311590001,67385331826,65774129267,65773604980,65772556405,67385397366,66311000183,66310475896,66309427321,67384217722,67383169147,60941766780,56645750909,302267762492004626020765822,556419732115583,547622564302976,556418657325185,538822176313474,279308438048899,266113760596100,279307900129413,560817778692230,547623101763719,547623101239432,547623100190857,560817241297034,560817240772747,560817239724172,543220759761037,543216463745166,279309511921807,274910928015504,274910927491217,274910926442642,279308974526611,279308974002324,279308972953749,560818852565142,556420268658839,556420268134552,556420267085977,560818315169946,560818314645659,560818313597084,552017925607581,30506011840789780536712618436202654,30506893365331175986269552153202850,468433028944040,30506011840789485172599460515844265,3763492480381300689685440237738,27585315141255268490995351576252587,36011917996005155180719,28883389355891336869634975299932336,345287726633142,30830778016307463190435649757548732,111413072061,102286266558,113023029439,102285611200,86176993474,468434102685896,111950074057,102285480138,3496097431895766654288593293515,111412809932,28883389355891336815585175990833357,32470161148251430588623,308312981921943310526550224,1938453072505124126963317885607733932200148,297431763849446150641553621,236971304111765484544889046,3723878398533872666546276143319,3723878398533872686337485443288,3724023470665244109966185074905,101210689754,33207976841616005435613,30506011840789485334737851785154782,83163850166398374274693694128317235811814346280381393734602983,2828570663971066089,43392550526511827632377476233428957780815012511630201286168827,112486027516,101211738365,3733781915305948501027127824638,28558900489821163078034899139006731,3486193907448872443835126157581,3477198968457203982,20284875877634163164006128634532116,3763492480381300689685441286421,110875087126,94768959767,85080165988320244103218655056420966683,30506893365331175986258556233093409,27747505070471363116819264557584675,3763492480381300689674971222308,2816385695874967195155961347039663060057399672686077533884645681580906556735394101,409051883999542,30831174205481346995383677681537337,42789654520780726101142496311069733045878555067697423443169710,3909597323735077302,30506893262560675186628512347591096,3909592900726428090,111412285883,5709671412661668118386673425865560719585219005,696982703574168056091517481936670884893121,159525534553754731898718516881628860868,11151728447728343269381986394721140575955849669,1911606726309908463647973577159,9318231460474374750167638644738850625164549737795651244495,943046287179107641894742602856206016830363032653710212308124459801233421452379999199118475978368019239423]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 60801671246987362447099552623577191397810075810802445597710959840059148040688353195153233612959069916793458103732538751892524565174565429788539110347749300737074381352429900168452791873373355487890055095847298703534709104868090018781300187663740893552266686424200725960815559871475888187309253699635247643982498265023657567514290700899084046106847478952605583722816095646396409097779931510422882344201126508655858924462545808268866848958356713609936894165372048018066793505028238615800645870889939465512880529998613672900710322168697949786038570341427485049225886511414960172980839065469922729765793040208104430078393516209792344138018964252755951422007505669784311349899535577133814303341699074205958605645575086463940636158488696204041340928867712289027615553984991029805539570416308342171990282476868177089548835961097488992370725853130291667625964086888615870339729726734238875960555617880952938396939690782213698533289778025630800118033950059276708117898630102059473646852245503904903904415469779225390364429366612899737206711321975966072371138655564132755156411161039706854637679100991572722871306898654882180684449676070740454021879836952229542603785860559998021679763101871240915928901186065587612989896591886303912851979439560173097815608443839908652928714451542715970605394052245432951725878766932840204856320477977216762058558897305679970063561286146246882525463907954498922944357925239131164308667274828548883883063059903929579268729753548984326596078753697551739008908889355411477967225707457721437153182086731738156768477009054315294242511668042557556064792841952953866729797333777755400611907350923162244698454702670960524597884970256361488290340119556991380591940353217278584842976624079512631468355912231349560005260210247594095278901465230734378112032001289004348699869421125484113774478145008431643239394662820230180758973011067061144098502508255428489596644783334936966152962333477951186462405241061960114393839439207434847114135822939007946984406394983082920833018503581679832871524758140781809798181325562677292621058295238709131791369127138087092704103630273218821547316150658030752750475895675961678487683756834166199686107835473254984588662399709891825070848541347420149369848347446471298199079546600296417913057439071738957814271886299852182035965497744677142260844791172309155359232210143490234882400531057102792263457112938741389910273166131037190597665520047616059225806765768000282964481997297646725396431271036570742386713399804855554269114689853360698643399023599054201888577621688764823575692479234748473286870204219815906144745137954393933783411808534769173932548599915751706916823900882083647201592832892431340198752540653208674990365684834129537519956839325323774052397205425901969280105750129785528841187742656813605122453033548260012331683562068470507189366938021330449675178997979857904948136754132733005878708649216779726309907068465075425058951480368973423029005705369623629292831229397218322056359130251147121192453318515120394564090887300932941609095150844316259892585060880294786444925374269102500801283722166651441499981580524387494206325559649848887906379282438557240814238899786628373624192926861012470666324435721163339835524994655960220601909242572701614667257562135284993189320381429174236390632101864431818465616763890403213312264046731314369310283635197034128098822884511103320395720578144640693571540213627367980258949429365161399980352460486736250844958368616420205899691284074726684307480820013929478017951212959061966120877252271201803503068712121993606654876246883543507183043675465797563912399993072437327747152206798106091086940079697689329828111054379417602)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [350531845203644073621555113019760882008916109792301883395435565699,2228558062140731386156382589578,309521907741522755330183839,3763492480381354750475570647714,10385811967347694962967165753135894,257530126738967899341624148,42789630000853534952863689684565227425766439419000885551174548,2468265072335000470,3855294611787322263,28558900489820572764194748492452761,301055737060873274921718683,114097165216,2828570663970149281,4558058480440054692,379621450422038109478523817,3369037809532736426,757359659332469253903837848724380023995148059283985374,416362875137610355536993259919380346790407210398312421027228718071,2179001770663443881926211048441,2179001770368223919152820294651,168167626293126507056887721882426053631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 658719008425016904129555339538055877969851016376245552849375608504721400352429698219923858463225686354210772251900935161362044408481152590687229154785142040885088828449835884137007088805906888356198396988518222231051519555414393058964491562550669762977400161893127608538850345389805629272703074394709313683395793790961917403575099134419912018033602905968618492170703025174759509410090081782459228333119354882463848444184854734677652350694805656576030197291902152221823458525027841381940084018497471419555239469150122537702564813253325589703253327015646130911875822803656835525322739044894159649108696721473578837281691812109688053050087376232561276298380977523969865663865659400511874381748371805884104133110674866978444537306415984740431156046568801430120489058016151244536726809342581776165349202740750559503467035650254927758583386433662629983388744495728703301925181706231873774651670095452479720590477999202984611580843600935593709389431109224685587258574998618684265216859125761304726703179626920000111306063082908332993900047872135879986238437597296950378795939380742680036812556785993864945628898348328264751891701732804618667646522313060798371707375707636265829028463551515487041172601892383956937755823880455215294449008411905269537142558228885270543814922678440025696247953084229596313078483984661199538752612950655603822932571546028395548743863730566205387970351067151629655126666288032135656142639729068348976720636215290329955018857107383431917562604132443284090179383637837460044065506349326020617570604369321813840565792334952479900914618946543461486891931963057150850690735432371024729664593231916925487754931989706583412308717907078264567421380181243987561739593100701052950467648606591218646681865777557300406850918938153400645420249315688446321070806927243429642965857683766227599999844459887172744521922257311046591148297989205537607498237435409227877338539777234309511085375646320923176338566128621029891732123265043582926898773322145851038494239004847191801401203882670461996533715053481760601862799529435543739557181609936526963613235150569536719124887877838346275748883877329072325659994404226486754454409296989700828979274749088006750251295823264297711171974073972902644097307676388322244510680088432762165700481357914820914618289958934704730466924182155657406872258632941356150723534010917342568350375506959529430309824471311408662338434393404820390340867813181365046085642024881700935171001937379043102222290907558503151375746940722584699978276917805129374535503798543562840285667581025942656802136913078008618361163974826464387724874209405276958600803595293300855472559731598448419710099647621049511447822077877997865552942069682915335446444172580166205456751124202778432796955073036154077879730910698670579766856254866800257667670641517322863465968530421245449915544363144319468)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5223331528956265498554423346002769077030970838420080202822,25962752096817538851023880478266440,305893801522573226439742545,33207976830610420044884,30506893365324092436534248543589467,30992789678531565498054730271528030,567352831906914,39195907174,319167042423459685991584871,24795162540335207421032,29517817253581004346473,324003336069786156507731050,30107896891158669956203,30108185121534821667948,3134852824983639150,3711348761659151472,3711348765417247858,336089347386791491111818355,336094070185633119124132980,26861305980577678693493,31584104822205959607414,31584104822205691008119,340930363327552033328272504,340930363831955191593768057,340930363831959589640279162,27451601799733551109243,32173968282603196322940,32174472690159777059965,32174472690159508329598,33650104151658132018303,4143711926126646401,3351060798986622083,4215751927441757317,4215778316257694855,120960507810952,129756600833161,411266478347402,402469310534795,411265403557004,33650680691584670012557,33650536567599693698190,33650680691583862576271,4143764709665117329,4143782303461774483,48701314078768254817429,4215848693592888471,191337842971800,200134472864921,472847183615130,481643276637339,468448598135964,481643813508253,472846644647070,481642737669279,235322603574432,516832481088673,4215875087778288803,20771713134087215073809799312282790,2047375332365407694500056957029581749097640,3109936306392582184694204404906,4486062474086585515,30992789678531565876379095108883628,38223563444901229499567,2476177509891185314930331718838,2535609505025602480425011156152,2386981745581888718978416481469,27747505070471363116819277444060351,101211411648,111411238081,102284432578,5709469946223156043013043959928746906203985094,104429884615,609134273762505,1053715655224404656260171102906525287379524951521137870,4035508973682332879,37635699906033354151121,92082574547,32027385062549857801429,3050424501049752422387882792150,301058098604371898172445911,301058541002038669656855769,2846488287203333338,3763492480381300654490598872290,3169357424292756897252252849384,8631972789051608322764595488724853165201670619470664570091,2525699947904613748608421696749,85080896432399607344496919866110645489,30506893365320402961618717065876744,745383749050159555478813810957275983949677660618396956,128623251168472122859643859377371497537420535829801,19554352559233979247999911381570859,36011990053599193240878,547623098324271,3773395996563116707417011787062,3981650504696468947,275160580959274943604685319674409391573,16994496445219478692866010967479810858715715039,26947666761975597881926522057568354858487763122284023910523653575855707645,291377246233499840252909055]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 37308767999079674972975730603611986158781561267391592267018135176821472173252192200990583790130568596759134014530302297172179339188301081221199255583067349880702739063019232925701514866676163909588170345627896557525048820077359323767403986302335131798990070765296111236734599346341627813045513172175050732989633499596808230325628563252773500891851550946061098908466600377929170042498512697285866518429658231809431521667028089381456737071596864674296175056638681414078801424248850164751470601158647375009363803114460473528832429999758542035417500267107410454693658325834500126486929205607541485716802743989666434306175152223858340020871215590082983468748531508572726854945167474749796804622840357633462777937003845242662027156696064043674779517654065056936192258043017375863398186963546102742972804954299199997534326313580335265460235238561950053917441150472517934017249331158784902808356652306320588808834513169069000903507735309607879118809337328540389764695340406282668567327158671950201229715340240347124913111352885118052516920084805520143674232038175696703446497120478512791513581780601759776608911706649436886332482619720377673686673593094121734467839782453790292202238481616291385600466261261698434668859505411609544464020873085211942722941512885262943084973955453391379259199450200788509657771418146821995391932965612051717373999337703689806361320254567274828812118185911669542450557510731270005852193352556066103379459599280519849989385391032169862814438679989399932213089107242620599361287005074082683638271265330256163607850752113126773282590143552984545899883964126690050836045570767946252572548478444201083078398990061245632131718354677506966335718823529949148048233480887628702070213035766943702542908996877466835398619242120334416808701965748378089610039888989029985435520622304273267024600162643685178397543347874572662151240510959313662093790668260884353632897600559917816212688417366625671280468539980103204217945194736490339668444171602764413454506120582981327836398434658067602966123268689418897914636920296321179824889061471434054629835189679493441111665734161445058260696426983803666639907648780346937241692265118785619320874835270105189645165261038034682026066345756351265652847875070862315279699835601934808884598783979896409055391436010580079323810601189686093802557577696141641526242194670974134147535287319259529917965473169004393569754371859680916225449981554384373944272886857147074013405816974259546755523088908514928309243532146849952876146781978139652269080448755724031793048956480941982736468580501796276353045847200568363289967987611797521592588129222572236347738287241004011488918592453860172188705024588381462320909321275369268139897562294261581286385551618527281694268793992503613790130280224821871687831312311653221054229211299847957212192852966467405037797353420745024125293377725054482996678988187577298192300930960603166175297105198709807582090369522194893289950227154636019633211227684577233805372727314180590390337347171029492993375892476981342560165132024253031552017844952706740788250090215999262516038471529159305269473350530432355057964223679737241030250309308126023473727949840835674432323801774482730522536331816)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2476113429001218344078231377411,251482546378110312668206596,1916587273921850910391467805476986654004746,272039746142385536235869713,113023686162,3496097431305398786334775842323,3248991193538844905572950757408979709479244434996733823436005821093396,468448596137493,2416716486811801317281138251288,36749967902938632197731,278080538119499985328543332,2386998669362771676685198956133,2846466286233032295,3289510102780224350821108649605512067686494521763186440450902249051872,94766929633,44195038634758821311869541740686687056362052023378207902045938,1050898964644139659874939377718158842173172,36750256177291491481350,46773717312046046712997605638513705534516770936588,27499846909638843808993633851955644315167160609286441810578176792896902998,309522645467146318597035866,102821304155,3793203032468739777818262509404,696982703330798930958641585321491863443294,208706645572185471189752418629435692901,9318680468489364821984563647182534089635374158963810146158,562770576952741699465128384028367423519485891932100473,308312834257907733994903421,696982703574227489305465317472948042209153,2109658994280714175353414522758,169250823227017357787601901598853172255018512034683777152257256922729721641434551572493945455364361578324586929749602356934350832,20577798250617895250833360298800058586185325869758545874258606433642644047503448447849286385563596055985274435070105628743679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 412165125657242931223898557130911079235228425514551143930345678102411380709331971205046398584650697399489647964265550058840719263195456556210190433921115525292382122075570084302649878576344854182295376470773897946120831693381018389417340324703612588829231112997312317969358125697750570667104105004741179239490303250972254897219974133597847152017649006653214387943643189931750329253513063986788238680692327896897903075593061687438604511060014975166679039982686771175413933241710681358444460409839894527651226246216331920243386372117294687254102841716088580883388355053348352337520829684785138415527323475674301952883111548940772153917109106628513357902048673998224605150718612166847664645574202510130001920328051244151152554169083961653002534071626188932815485798537193345638602925723030880377144121413457498981396883869743457624038579918953083956363490777509156360344443449278371916281639039563792752911055766962060111588686870602007018801796100137008833969870849008409184272888399456813013158739788504102196824004557668094873161720372251754959493504622977385069459370913485912762807023307682984837913432690203355972091150898062010324298530281492803869168688846872624741720165462868811821437523796313104559664156241367436559292555529557309566499794815811412475559066316243133829971605468702744449319660237999586745335628535272420796798596128532165374873225717185075088711270852382292242693579960844633979639592250562754378486108059353565745922330234744793045625934649225276615735294112033231602193907785963041539066702167398685661232183348654700196551517526322428916560424017392136649145759121687918256915826955335632952336388231932328582035709310779685824570053995455195512428039435893136435349086680399169267137226192895476478895636004760805782324540595851323749224324589412377274028207610138645148678411223171469032928385377495427297906713054396288582959728426175924418861640000449967298359854014923338445725569788785775526501200781322319505412267181252506530898205982310627095036803624601132541788736257615626831333905852707910785908088431020863510225369336611778151044587085265397204990742893353211820643058280101776128736566071910622014465245015309030824618905744147509748150267097794423796127322975437565391843773672396351907012715202002359713472068499179276041010654697361711716896124100991897779789091073677531520926535546651464115372121079924376623194799026289036855812353798914745146125869458048636078350411798912025106721361750457074401302211543330547476712447193918901404380805242563554184553400956822293517548153482505212831995238596313441104984692994285859158391274305301681128547035379098546680908001540808720447200918339348183208798597151552786306640912316304177425343554129570166818905156919228154633349659281364067782764238863127158298563283870084093304854846764679772362731170859858231338505312670848265)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [401545901518259484012776638372065932647289411669783020556530391177,2109658994280588074563848149130,2109639647925627311953611724939,2069121502376488532262019579972065099389069,101553901350693110162790542,13737890662200313272906749523541115590641064079,3723878398533872666537954482320,20284846161028591721209543445682345,2259616495039457495967058600247224975497427,4248716608564269051576838265052,3405101791461775585,102314927883056505791840081372924224602166291339494,309522645683396082896181479,3109856503267827194049862637841,987861115283758384816159220931956333818506703064537364,297427631472515647007332630,560003451682045459423961728594414795404339337278524731643230758009114660735573976083635623986020976040447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 290727845955544954710899017154748175006770856505193851272790082040755853476028450047884523333597332915587079909553849148572707450698491451757695036218524457916823898917675416660579324991530129475028671119090344810095276748763745426539792168360618289232774922029625766333654489179208337576086408092168352979004203268309644704027805433556092838222809727819886011393830999915241903357118297087260359249759192289616710329519711732593695403916974956985563350768007945410243278651800064474699902712639106825656968916874171401300968401897837659718843960705313385208172832643563231038465966288583207898278440940417989959008779923419702139814031958188528221226886425079092378594493911784472554155397524497744510793363824141113035769614469980340359168780015001258572408750405180957124010271859146317361266822913713392715227036820460338040591578187176457733192298877319335227703969334609095435961435766504099768737230114241227747735259860279051293667178030050904274231996844531762203574667748655827818496077871263711575480294362377151568553143144315104537346522760672243947735935316748089763891796091148227939420240072463194004681451940324939938575553213204448054995493416526973135540227283639202923210834802590746384395049505339526827374668624638079071235454768752986758973236711621378243740479608568496319849149632507689408867640855026347585708698041562163578095292160008092915691825636957244057805476666075353340715630419251426032366582690920228270076916388139323752037172134529883018329986836003124541820063200441233833318695315758479431091647074564923333294258840963743793677986113326501846394684960401742506118008204714073488021924184777591230412388511074780364499332477819921963658528069918724867867573927314755600094275218390570247622901701836083781600777449928787384425881427187801986543976537090372400684819177810143119970566826209014942601131574307839928811607296841011298452036741872595661218607357298210762605581217582303225437914685923647947368711657273212863029920972642130572954054778256412472945281302171876361498361095597474595190913632924566729043287922589691392302791704075348474875031661946704982789746182192493612258607430004404261612177718158404012661055890145859871793152835897244037262000200420914121350426284031576538898021432446883020128646880498026927511227680015356907368148020439600991413593022567609061380005843000838083609611600566737108381340768896683169409291326892066219916160091124844045189553719961532544105619518080046004437474321971696327842064090042164034664307774606446521614313923505539863778423520486686492885560345606237848084424233904292575733095347228242511965136351982879136351884795436193117826975924039290597477221995178873604404670064203242236942814361031804651662272939025665775263328808174012966498821890867692051500698533777912)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655846925,4630230433353636366,42789531885209726964157828072409431501860455189533899469789987,297428516934245611226209060,14875137350332630587430590508155014661035176178159553985705208019973065763810888293178,295010370129103360006691644,3733781915305984529824146791229,24297018684414656276399970148161369819575196890080323615735558170275650391,20771713134087215127826616226356056,166173703189637101787670385428721015644,309521907705489559727774557,26616099857888038800319658835671159641804538769213132413530262808130132872,2386957563523361230085222308751,218039090035812229624449549501537891038734675226275471320148262181997092707306,110339333099,101210495980,110874172397,20690533973234595540424794495196142,4110115682525797128192438311919,3119763651097492908273138932720,2109672292907686023008383409138,311035115390602430387173891002887898890562899991344224435048356863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5910187750820054243786666476897732306543357660353565596528704721413345506203940726881832351203942133707115877746219140963963743451055929002045855408515069268306879125822444704063245813233595660526756134835963855102001267917526971651875110760233347288278494428033998189761012597735259267532821985692678630692353379909042057095119270438801652806494434008699135568473058391159915746623228346119586813577015552054336322385531290467671978064011289461416906201281546232124311947420467382817273700693258015845604971596513574091004190482212163815114791735826863642136029366357745270283519980690020261784167920811345645365099203774540053590377848765975750901274790001201087123265303666477327652192735771321761415870448315380719271591299750425925987490231666521650939671048527634938564969847774285081187541226351661379497043865421107770868386629711602322235342987890750595291053878130182491868867866247346102243124451336844077725878755442594852973971260176370201854363739621973350049635225508868039211854343644152609342428736671166496692942799096514769468056095115696184073029893133147434782587421608033934255225227091116636814315683905607594198980839823818868962452472557965695393870154413963597320972454739914056145600723858049455397946793925575580123983396957483384664484247020211744901976042554868372812744326175921259992716717532414930178676057875544836045969869569401367101371117818836355190588695876508236109150598373930326162896349923154537500651909243954685257826534537315775516871982971961810758864661146112496788594261377194202749599195919464487862620785041061021156479253110582962596828338342400308122198096079836378337804435791270021980021076723666592284160135820403726320097959595541653699208996479677774208993423818786526411642477451711812745876749913904065618433933551129210846067248178392292286759230890237305347254195175721106213938385565892878615015684019992588024377016222057958140584648717026019112393458555078345665163808806045276275089012612043306599620131070830880279471047481276361939423789329810812784077054389531058260791864378876510819104098301019478481291232393289782071684248787031906258512256406693283056715795132053843949276640143677799627690352640808065359822594593456233370274253429526379992201217858453283201831891934962006680285004267703050843429523666522143573200750484197665850168911202434344512665300597953293956978503663107362014547216967196241592381560067003941635039572810359721639927714097311935202825473503828714007174272615313308830256222406373404660925387346056768182308374331650311121993837066498862451554488716903200364718581292451647600865737941586549363543581740228511174744031025853502279620661459762464140722179820328976452150361238007003040993440199719615181246498321796071004600278968257382730389588351408602063902360352)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26616099857887235061578314148136949589689291409457454995135285907398499360,2386957563523451315283724344353,2535609509748563508814213520418,696979375635865440794415236090391373356067,102284237860,218039090035812229624498601334756729307354992955618272557856883062886086646884,2337513710559841927693408279657,1815812664835526194754710681815259218976073365223097089695461794986377812875058296,114634300537,1786176225573373785084294276645391874054737592815753598075234898174286552082324661,309522350427347328759078070,20771663611649202150032199376641207,20284846161032871924516318848425184,112487013709,115168025934,101209382223,114632465795,309517775202462680950513029,44196019479799846752905081502577614232149620582077234039004567,1808427304619965519964109049536862433474414902998703535122621364550286228419157488,1303827370599226825272964554679957496612718122095121698583228558008714348403338921835341258239]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 94562330497862597726756393132881431961558902631544594030452070510902080862184015744482260297122050402230560545949846344573069382935597354499686111011765377162899599318043231300041466387865400104540709022525722036024298711219428346167565017324284985455672464018966649020675782976025252090879248536793474647545252089247657795613989170501288514223899441966611437010182238282736188420800704183133700020878243663030372852889002681176485328564617781991123679902564127218184417788133582491915553101007622602455358302074920380281865356543804209681419441505953892207347309003347358485454034437236185597928638646564673945309736593387597304755008446458428464925893839620690494851771860500874759778436275845309866772750097581782960136055288428355400516658814298175608207796139859780474879870196456284288911537687539978787111440136184328459382509365976532705708549659779834863145479764397766128709840922341446430417808048821583132278048248158649538302821670777006270678997387200269949966219066242107599757132418213355197862287321468277999473729906446818465022988399091950193739638426631292765912084862416113556369915769417139824267370645426314120555001180483209227958527723674276515682972270182010339593150012164465722976232139033129570259659763169756320880775423968784347511638391353104013751797878266108853306680365734763968777183007609652202840921805216797666638718580208049246981754387501746744817466018097110308866623287233489429079615310211719825360771796059333738364002733750727876525554408169727524985092134977971524949056068553239565886497501941899520405969546876579434241942206793660786204875828974649265305553683794469771606628650379828673762263107394330030916651445076674312032375700445888915995638094028233150114073820677809892840452574308099062936664751135904234328602816990364854254008864625717465066048197987962828794375312549894722867150918540165085029688098467674503416482219500895658667783906744111387829917768570854990804922257862869352206731025087542469106480268367553008212014429691586084857229950044355620876619572051226715689165241104064461868355469426693017084545625210844954589015037370212081048074002686063590991030299244641418847906733716072158140281782996679466090144663594178609651639060137436167264211534518160119499082207121009467152379341527754785717281631170287772479004651736699769022546658531257620518100943061084788666041533582429267184600460169858567387651467474920057201956908980739702209570264500846756648555825797197015057911715593761852872877350932667989141791620873862658065872730298480416144938166827600259223787274474280682858176393260738570514500777450715229850941152302541280733672637072596612633186280860978922319290090041164121811387242192696878874299597761050171524026152364297362270282415864152590520584013734471026492964245446173215043442905697281340363637113115172)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535609512109710710468713061957,37783526058004213341842,114095857300,696978715159865378626698897816232640388760,3249035627183500373727821238912470441771978835871354896356513619025767,26616005450352057939861404788010356468759046116915869464744066765564583895,112486948824,3733781919438559667069225148378,4745347223409304014177995878726157926486230886293136511014823132700650,2525698738683646180421382447084,128620753131108250464220185276969672703223049527281,16770857370669050256152377949178691675337007096,2047375342101033628895058687714883169689595,3109936308754360037619549937663]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 609067304501399531116792982260297178213611142255108750464993295396236630566467717775228992726716097590796970401042755864272695840777418054655960173874403620505053192066904792460395435334560361211176323135947151831120692106550453695923060689522421919232541668039335211290325605979472308048253704204461651147184722897602186480721907832386902404593718018150296641157493159449799889639592645011105482592523239468988261626399054614477849097796163182989096559707189224669811081925875492190776494672951341216562519619467331021829548479658279743845273097638210031156483955073195153070963237897945169372887751472049646358380998707678663071081199019265706752895590678785466377455875605338913886247326748479317025851964230187603344868229632270487401579982467238862879012111613042507903189080800216772304405924999089356128938375339694219264033667379644780717207743921474174467967606180708429811207285402494846004896056814520126177239450634721316476596560938815407878337327790935667392378632272641581247423881508193831647788452908671824865695276658021881512664853728573460586413372633472903022366084066747993003634226760442200963879141115291896093525260287734757184405615269655576928668013333722247199608685141723234352875774613164444401450044509064544114198109668724293234041847067399242386756268861255745893121896359247232627284329684907024709196066913107316700832640265683853689445034852216844223663933559153555874278107508643340768230593989916982185939710099485371980743348652932044654597607702886801208199063023149957736217657272053296666684458339220130309844020326596352868071118978732209922068203420221197238909087237436060668135869664384481894722508981030532279981176491683216484292334557103512348604811223650510722190515924335039904106216722981458703305455469201525070745108203032759513198875312630567658167926864644771688310127067034663116618000363911485729125714947876178842476546204872653249128709972245481388746386170616555655563985536387755392634507475956676684529289725428426554658962355223113181909600408975282477525767276693696304090120195165517225523360439807402937294590991789021039919431225043275821927810294191610711718433745898322206406744740127580762415610525256402506648224151821455036361360010292322795295973894513503386269308258019959502063696558892969325517130472165950252507993257857590432612993409116647113559455260989103243333207414532477593946798279929505499252781540183870264692000453495937482342092860588934159847693097214149587658033382185474592808474882595844937168820778024678772856106695706938464449804223136844129905811736496703505174521853678366931897975618406829367568358400491031136858178631901497415207395480289352346545420121364516571161411477169022584899507209506299900212731618761408498467242260275496149034074856)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20771415992205140432098727211344051,3773381491076774974126438883508,28272963831761335898257538428789917026008820673268264793242184798729314489,26612432974071876165585884099518656,101211873482,25962752021863400147132920974057676,2535592584787088904005767176397,261155133526665655663468750,237277583079404843588110059891242180820,113021460693,102284042454,309522350427347328489660631,3783299521305122741461758976216,2416724951801295813707712209115,111949291740,48414231878903308450324168865994885494786109964814908333138141,5709649634589617181709917370910577794564530398,18466176837629571614000147156401085865495765220,20528215243840060803342805264376101,362053791848230575940024327658212344141124432170513575801902244230,3356875413852102885011983759473525407701935869609964149846985473958319,3477194569871139248,167502200840368185860295686196086317524,2900663432448319958,414711344464456646082029260522825926589312603466768260640989946331,4558058480440058332,1875130787676601985493856504743961458702289226665114184445137666582623500034417151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10133530231588558635077424164745188966730155426986303359349499590746446559155247237281200215717473002347098293885802821590965461685529031292169116357643063009617576755268362028771073366811538626342760487269684733583736404677927602405638492745353467377427137406792275723319193106522241961601989314710251297477528828984069488881359179016126307868245495650077599308378054243966269978454292334433716780591377037180572998203953164927053695327782046317281585994679379230983948985846456739203613336687799145109878743426109210529654591476577623710353792486652919026942694807428526765560214303162371044640902882128978883629390706746371985221916076393062791821737829869196032959533188323144032975635842300809639155596653928624065464426140890378976273782249805088201687726569817205597965228674555913522072498834034291070254345096669818931913881168757513965544937162751201458328955723132767932015171117994846130360838997587496495645299933797509935976171516060431876403276320533679340269498237300011832488187000893199655235179146180217146079702002671139185004754870220128161739788527245928030741892610297724849785885993077456049633139475049696029944902493305891296983837090857706617589251800377878152767492507227192153491818728796186922316722817309812988159882858314532446250743632670959069426790102983064536807598771589441843380877369399648137026761719174235473365167423479350920364663899140811754288324575781283199374848262968255677256738677302220683136764849685927652832897910745167577146190914329058795813592166747576878517907656809734338152767101623482209041048135514537767627110814971773807480090104588839646186316055532672539993893245631369367937397612519089490185014153764671256817024049226255420177264265001954669203410087789850452238961111795655872150868903004933514631551024775440717883982112689035638390217423594778311924809475775043585304911516649003069683932678389619340417369784848811372004935131034942618869380186690487914709748199316961189013256626041726975549606458168168274039255201042231089812628258545228254261564496446144652256704822512608150263637952641628425040363417392113675682799883187209615645608457161240514040068202786883046306048308593734130797169232984852172163420055036748741127523531709958064858032167719315729855888951381718423209980666458673405940184716380190654513363695602847970200795871510811635025355653372754461358081530868709606606686446866457637870951308873549434630795628635119936598392069308289992889248043720121890676816596173635381558964069846974308823792108180773343994455506930871323409659033644556428722279920436553454860092614683303761364100697745263511107482396897330173414622565139465274468254978650649180110118041043532817827464570990232443669028456366416518186493486986731684694198296815799199760603022169249982314332092707401485050199223153753097826608231327577732793908729689)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [233964330687431858985564340726730334746,5223295601226399622560834217362093804744777108274169684523,301054408931359562184466988,3477194569871139383,298635670749404501880971841,206901766672406732417382929102357053498911743802704697086830294706540754872487544485225160,268413411801764561581515475,268413411711560619584594644,17525992690126003298043480203371230,233956541588431926896805751359568650980,302259202013680962824381157,206899884482167789083044960412281703691350123957939381943469663551282840824104911651644266,308312096280054001072415599,4575870552166605685,2139414292858685480646556492668,147559967137095173201442305608042390398,5983515176145553587961698303743831407216922363413180425096,1911588588438081488895001273226,2828579462211576715,154826825370314803611116219011556692330456979782268463331136476528006248918556077720391465550659378207474747422354445621023375168910328767439,34377452579793043918159691906029256349623679245658749735272312397831865853306038680553530517011764403286777431388919448380412,1388518230497120700768223384508551147037695]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17176259266661279601709613555828638341465674642657430695576336576079644303160964508463397866131754067990550519263638886196984485589518276998103056840410553003929592017394667876073831369723072480233477921984623447880641748442774534195532092529392819651192750669473346711850868836981873011871268432951649182709459384288881964693337978799942633595139089963732192203766028372576552634489107612233463894154469374581616621866656414616554883576890117014673735320760511453934341577832359772097291079760753451143583387231913729918359433135837097161062742719292575552975418542650753871180470021721906565317743634332773718880901593310911580985759801594780088510300086576552508458927306956893211686135138056453261650833613453268000290182900565787304791012487597125680640912362197004713061603677888427749543513112384812541814993164784186068142148089522824623830396813169055839684656622766659989943414068614330468410433093303747449620205002140916888785137002238512588374051374912307772761633042069277477881770749279024777658792310028484420712570304165361414310586515518753996543969526490972328875615618357762949231948422181000664873517894746377680484110340740996938332142759573749515314787201546440605081928646272756508500777966139517834913064858827834193493526299247236917564870637546491729040193244006804695648501018266936495887612228115605863753185550508904454775765560499069526109753172678850400866165956642747368743336619300036197055739897802820154763052095218408137324364107314345143077204028442245104642782719302123082862426615983522029844794703226329886047712002942348023278084422410163214957289823476308487871086417106458298282447419099295293085859298043630807995156192321809275344823232912324127210894749800712517819859068665044859103420291583133599427001394864538977710279450887578793952499009539160550034478423225916339937751202620225274365249629756493386915672069362125382822536830264867826166826982427335646278343520139855228184454187437208223830097097124344209644704538426951221973714343915684366534006129648357228022241702519345307437293887799587900068656237602666462264674470498542814544514447116221514166574801219340737445342554117267014880274043693886023378287344144933576014380826218387274394287059827548608344891702742130273522789120303963892347864006996283460419068453801263639154313986440375949486748659182304768534893558351742800620382222232546253119945190446525083850005867728067791802768291551191820584684941184098014510827751121476710253552582527734844497774260673068918589644614489925568250865235370388170466888521980356076509894546259867355729827251599072206483591040155536749497424963802788932830800545764254523690273529185680765888443728363648000619388559470033346756225022931449254501724015679289929404637123159358460933166393383741654389913254000116906511388430123150371087456061344349100267104560269405539778959108954325578626821223123812547436162848509)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2139403405146746744934171714653,3083076573937438993989740373062983488906093376347522993867430123024415854380360856,30993433484732839216586597278000286,31732021037371931010208,36750112053307322606758,1922085629826206821500825207885538451530929,2179001774795568617424694125746,2534542733027877786956782619831962396140137189873138469737934702945465,30506001942105612290022095569298618,30830500685095895032009041818559676,1897362869031305682240679273038018392568050611267976473657910863279913591281984708,110876402885,82955904198,92084544712,113022510281,91545838794,309522645737434884141360331,110338548940,3909566521305736397,3441099793833665742,3909566521306522831,2535607095586705494845100041424,94768899281,4558164037853521107,20528274693979708235415442967012566,86177916119,115169993944,91546625241,111948768476,101211350237,309521021829358088429118686,2900667845796963551,20528264756611389824956225522443494,279293744178296237845062888,111947719913,116243080426,3441099793833469164,543216461882605,268413411801764561581712622,268413411711560621195207919,305890702523649436389352688,413470488450011326327760115,3783299521305050677269577540852,538817878435061,2139417920077911419181570368760,2139414284149948771611616126201,309522645665377284733543674,102283257084,3367343204000553657863777166590,4053725690921362689,18255753396360871402773919924135172,101210301701,4053699314453062921,1225163413347464398971616966073839002461460,2139419128709628192471013139735,3733769825604958437173826888984,5397411966592600905304080495162152976099452190,1355828522015276652745439192563917984015660,3367337156567550485514051790126,2505891693922505007149987013936,409774025950262103836431446031943054247430333270775422936226080067,642530211840993306454961979872010243286342,658863766751302283940482779332308317644105,112911037995273799295070503723747773343366512256346,2828601454055204188,2079929089491877701312470164831,13738402495404286789200062148796603257789752674,213351479115662273667680698567716644200,3060342529211794655077980972393,3367337155829644656380692014442,16772076944665936893269504980603792530277180781,3477168178373076334,3477168178370848111,2535534550296134325560849868145,4630195248981484914,149553809368458242149785807251198354804,1916638458125018507984374061391177277515128,27585225974511820179247453560251769,9817835170175732827109433073608059,272039746142106232361493891,115170387332,3981650504697390469,17282197735385591222424451862406536,3723869935314923325417062147465,15744968640374217482894302666854972003862586772,84567303573,3060335275214119078536250467734,116241900951,4053699299419366808,110873257369,3733781915305984538622387299738,18554916981897254793004451798469615983517803931,309521760131528172884665756,2466271568035752169513573983646,85078462236196931347891602451451225507,275159607037146236453777428983885473191,79098477658871145200465887592534648233,30505942512520507894589773817062826,547622561392043,305894982708713084797330863,696975390548343466654173791035206272689584,30505942512520507606339600282035633,4053730104537195960,261159709220025824889742781,295009779743183624014013886,102285092287,1881896164038803480619021936065,116241769922,3377206820907361338047855207876,30993433484724132335303426693506501,308309292032646041167406535,393664624666056,2079920626715974224237244032459,20771713123204816301605542233122252,17526111601279579430322238547600848,696975387951878081210207442167602361279954,5709649634590590866137211279969364507026793942,4110115690790947402684741461464,268405146561409287078225369,696978715159736629234064565714914112054747,111409931740,91545707997,309522350427347328490186206,2535602258555117275268959970783,30830530399283615339979525578434016,30830500677841897176270915827017185,30505982130228542017157719531496932,3783299521305176830838654838245,301054408372735064688076263,309522350427347330101257704,2466271568036058535243105215980,116242687469,301054408678979835053254127,113020544496,233350430457794278639740403,20528274693979708235415436524561909,15659604967093457588579049094686199,301058836167914263832045048,308313424553731295431009786,20771713137713254428672784123569663]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6781532685770912302438886125140445380860053183915818855967107054597651580283534728356307903051128838075834893199028226356544528939882543002040482148138330922380267009004107712557164691636486609013568399230824907883620892755161260994937520808531306007193387179172456958833070390214767358337718197714501418838101582011257487405774096030515395273332571258092700687753122106040404938950966341778515021565789685684240188006062408421789544741306006045015609339778057057410532200716987207199207783514201504358074907511028934217230528140857979155228629712501685494975777794668878920059149853055795136068006488046683144580474172374869102785810185867720372092602074013129911841542433548787514412424863485954493611254040340048366977601878862473449555716479391940209535253748511979316327218455067324559878020342680820793420267353528483932284721647007944690576338986179427521444021171093186235913510929183327450194926918275027378097176853894985152783878867847561700349664564447199390758280558609236481842911850911743424316427735619907253148946459646082223192387165908799807403054826955925972785411714238700099959698028803090288833582618795264958622308212061348991025023212810114938090994744174118824014954572753514319394371433631309027645940446642772306073960515528719127904371536264164263524443982712416680961409952407066762693435956028619122945366345862408000150614271237334407552610102162476895498649159115962769665243713876599841771999511234118005382506946753682489777637668996419814786005824415845488096376471781161458114164286002450164369840073319851392933801946157304937614617894057402425380109592953597821319979318209605334313826454979368853072552958371133628806256879881051575565275836793826489865691126488539920494315155039391278174277714846879187978839594963648038961678010791954365485251781889592131156019289291603262750744718466494403824839047465670305959197379609817287836835623006953870567629713376650183424540740979672935894240351828145011229080663835482559526029677878485541861252819729898515607623025399752184110833184970541776491931929673748290179595428820528224943517979390376310275293381166976848842522968084019162180811681946423579268219711666879474178727196121746373093565005039805252046095758778645725338264581127440747015971242703245747912587017338448828703602020304376654986647517976880922333501565470128695128848000230911457121680838786447633919404575701448268983421255001862910909300896777341806027981081721914906714064684367276930867218480318498015911036833741774524789395970151418801059920857848671437809527472870778698259809211691523162649402614128482545637732067042040636681578308109051043303761176431143603208410694189122404010212000663507295641775011567889946609741101697222314808888669312107108801138586884637742320188516337715626210638887439495544550232611299368945685811561628480450796765625921256418545391349297907376613127896504328834673971393970781332878173707676206201859923535845786417880944080628979690388949698235360604598949486515866153476628476387453795746392961173879715916219351798939801398816138826329997541348396226552735684231015688980914653152219754846382630641711773690826172604198971692871692467811608780427006453137355646508173193258475299826649503503416322024839793066353639929)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2228553230422868340097043965446,2505891698054791874441326798343,115168159240,30830530399284500837703067544495626,2466273990020489103136084239884,3733733552221550857218802984464,696978715159736631650144885105955707692561,295010370147111160102135319,3405066598230664728,227990083132607032586468191676630220595171051177955945519384018987288774485536,2188929472002876404135522215458,24989077518643758166336331831715363,28558900526089675608296515823445540,28558890615315806407566541582214693,4323598591941191206,2525631025554398333770639779371,18256347678913287934654244387071534,1125508632103991030462686182256869025419969172814439987,37783417958417406109237,301056917436033109177443894,1203380024952541197647945583918601238226492,42185973751597887160077751101282834082034676673230275928008258,261156462124604322755126852,7047667111283299090505407549459020693644125769,25962752096817538851017276697519692,2466248598445738116050577991246,4630248034129552975,3855518929074497106,3367337155091774904431989630547,3356883641978128784767802401887973033060468498161643100483506441692766,2846554257901987423,18256377389476297719883186290271842,3723878398533872664338930378339,3723982367187467326339911820900,22717170371062338806881139238250085,4017683700299802214,2139420337929748923379275769449,1911594632919551361721002010220,78433863750121253229365445259921335919,3733767407458171298334319978096,2139420337929586730020476233329,20528264790463526527589667382437492,115708175989,261158970269176840963729014,2476164204180790063686679864951,2060181287704392399250813888122,25962752021863252519130538699433595,25962752096817538833002884093716092,558584391509629,2535573240645719407059767666302,2505891693922288796991726495360,229723652836803212342011521,2228553230421985696149980948102,696981374102783336584288512231770889922184,2466248598445701970702373594761,1053661210185349227376045365359784155813661285697824396,4630261234711537293,3050432971794649077610860652174,15659604969511309263837104999999123,696978715159825763332973432498943389476500,3387150241382492785279350122133,4486062470865823382,551988664084120,2505862676308110854167966262938,19960119603223666601579153784284876,4630248025539618636,165504545317877232624631491974562490190,301054408372735060392060751,2047364698541441415170712255066095569479515,205376111140952779020607747143664019297,43391839319872263068084742380594958306214042983064997478967267,35274390528624593086436,2911991859395159091682731392477772303567382795744157297176574987249647,85080409565408419409273415886410098672,2139403410459967491113386289138,3723878398533872664343494797299,137391190420599654524171460926016194129685206804472,18256308061199202541369406252689406,30505942512520507732438192972638207]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 762851862266288911191725685081936569168074542489493341220216090817312167377474325597169121086984747178884081450159928162983434733422968427632894100026380406217875782566331915323485753305477410290249432288171074342806138116282298884428633494942202959631705539802980150043027363031290808874025077745950607883722968558191903508093265187520094071076998187073514114958957642178484743162312769715268846611180170070155274483890717416695546117077263883833344242432755569284636678547458631196011170512677533079432876506156710521833195694489383724745639531429437668228972340851053025816094155694080422671314390231345040740089397173672346740513092309882392459182336783682429193227764682075279753485938246689999209911391906417226851193581698321804064382693009842138746546335534703460656964765595152363589762181498356087079568784937418274105548492949963386395884632132274690052596423516812180401991054750397250378564565075123587373470513552529114708901526068144969350935488373750924368984142577363910059682260042423851799891944881054329538815543032099251630211560835944552538444687387651653971972718334440165647982524641297796571365654339180783140369231452256894609039544456951701921406901487014434445436119977897097641941946000223869079266399437450977297250851319353267811970861081382401136029308093240568041079739918200024272469850346424386260642308463851746462392171667462390239238082747489650303711048197886692211129905214720845318571730766356242218187289589717264858801211845050689117363897699969527302530801104308279108219769990207671652878110348546279735077210017334634223636669503685593480218653242581042975381102086428945222305903408354857375865805457866592403519100931731083530453642922781737647873165191626958968661583627175914576843733442838321764304244721771328608982979000368407597195632941949365168890017657312354752580984117477439821217090499091902527373495023617202783142659696676167349993038745471068300899943324729394761191843140875838954548278630834258200325824565730189688204169678456766707810491198785345204122137681056816540957116474709857646243139657209535545389296283428922796897561202334308200586750895406251049234959135368568228109398153878431742430435923921161078321260266890079378710858780870642972241257325803894307487776658626208716060983889774271785457351120526652319979208820999105176552839581598480835202530683528987435466676509009281109150053643471436366459439468362629405008686927508752024354501121470498215792408293857096072672455135518498956778976055331570879060873583050735507240640428941604963944201173472017867109163838206077635402180438564205622310751935714155477570925186387585883769051845799675981300467308693444661875125430742033024444928787632727124939567851927604695421876098953354549734482513256724624566932530265745986901192935015280597514319886051024032422805437843375514508604082223053713052404255246223624447361555824195593928654891305621216144137408946238537500200958999031858243939569454879835095923608471252546673377690347885760909087907448879795890623390906112948675643060926184672904704710547591845781501)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3723869935315049426208776005632,28558900489821458297999871284520961,85080409565408419114035370538346457090,82219102181609616216117009391727182674141669795862,3773395996563116707419159275544,19960169131705718057456368527976594,261158970233148043407829176,464033369696444,32470161110855148251349,3367343204000643734258934491351,43391839319870800496011641948206843827666849612923989259364580,3367337155829680722565669726440,301058541290275644221696237,33945288105427861022959,3525793482629348993020049107184,3783299521305050677263940036850,43392256251448656042355911224820089534636079915041732639762757,461828554846755164491032903,3060342538067312797524101572936,253902021222753659859347785,253902021312825652406757706,3763492480381300654490599139659,1355837164674893790112799636849257806342486,464033369762135,261150115777978264850508121,43391839319872628443494075106324509227422222053819911462103429,227301668694507496554768794,43392060092019425208582041356400614295060576716434093138684405,212875109302632498879211834798693693202030892137084800949344555189496430951144129667803647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 31899508601518126465776474011673151564001393605012090973538781468378244284927914247428581749359197053199080732368866396878967995976731559826314976562390995313547771837104354934156307832832271969358698558922988990456044610038115227237832791776326440433422083383943030225770375463387307403917410028750192279576103019534456620855590095633718235924390869462909430953329731758115779575459736630451739641203267065880825038675426617064630677156100644446447698188386776452247584284693289838109215933337612351399078042810728225667265747076833661858691622391339080605305344789113034645095851643747545274708312711998633246798627818251878109810822327329704557199159401382004915311050234764611149518801506988218646520448151127991489942596136931971824008814956682462055860619858588747080309584806540696348198327306061285103817200327856652708101216816647035250619661795986306928382445651358478138128092008091212359482708284797263307186976413784672256823309458562774810227743251058845493948641535570833676919191051334900932973362975638675293757473391390173586588173018518521911331037863700971862837723418346111774448721721067183415088940912805917892773135276533316583408440062975195399263048742487370921594412651558690572641860698868607843468540977783703226040387832773437992775239638628604968652468404299844595104298642241291499694169437141390453400535402369567512776061690166178865507638276759240182535837071175279197283267486407293825313328684338633983080150173364108020308803826763607720145477094388922089577737283480594462481851076930721092582649009097831118010074055230933657179749650037349042645133117118562754735712898482154854962491778367459521748388458177550346160322060008309974267015656426693112812326415923685005485421822865081764118881094986974845910375773147632853267420366095904189740116434209934599583152106293476899107888847667667487796575175736965779698900359071292266285510320960840431007029338377802034939255254456761030201021568937041932271066494976750136361251706707281042034196040880803881596851491254654959531684648251394717654248266801175273138331590321094000205735748773975414673114205747271191541580711582628543590135543978421635986999068922445383535272377580312037700322022322156766432667109844832753566099397731603432810899093400315021038142324344308213074550479103060832386948101624295526606425259483094796002314190267274499602514322527369915609191418590415351100889529077455853665118613796293356669428381331637346874894205604385738491916681532138870800169057057889133161698986269349346262676184821140128310912364296542074464197482016618078202091990745444107540641310262191309792947117494121738314212049857002286170013420617159051887836666831055605179366768954501259244552795226901127468928313624334257698522137802874918809321164320841409186407644430294070368024470343825859497915562845636047145732454378710289116309078632742012102192868901392)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5296855385726416048940734895215340740667580295650151148146,3763492480381300654490330507895,1911572871959650584529111263865,3773395991840173693419876526730,168831915574386437210405419417130969741,25962752021863695313052498836105870,305890112173789270858410661,253902021276796855387794086,2178967920740494672309856381607,6081588894948049763711530075854317962047906673520864832269,3367337155829698736959615806222,25962742186043669650287302456290063,2505885651211994240328923130645,212689218214041012613627259220384066327,4630248007016655640,5296855385726594454902323140200473026413761482542198991644,3060412656207626346980792216370,301058098586432271554456374,1355834505488527476441525590529696187165588,30992789678532008598214867998976918,370281917629002880948914649506974539450194663118216078471167388580,43392060092020887067031295435808788244464785361827533166914474,2911977043626350910246369136040433000511761036758030012376051217509363,5296855385725122524029518822532066908158824361328617106421,1355828522015276618891826768423376452758523,757359659109576150755985276785403684477466244809665535]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 172356353008494972760046234601792186836996087680087566040696246159475601403092428192440970514346210091122976113746681593973061810313934735591507687016221541580678988195925044572863381603785592989616942470333720555954189404600100549984932143295073022027758752280054030002986168120937080922427532627885338045743145831614295315189459111074498892130297276340620725873917918063544744758388488438177192183602419198443883358789497071209590471109995898831226501767425686892810186484659556374701466265762838908951750957949029090563807723046385637078524641254674825750014834205908594897859476663236844224483291703944775754662949204116926002197042215568618880347805839041582593556270472413976038016378324424289840776576557868479346703819891948792233824838287838509157637708754598627691597052989123101463546202847319727490692042649084250054518186068714132658777647943146596618496411364502790875448038900458758128454658121933677768083446147472736380201878819724491315998483168736246926649005793202069971282875068131395524001121171754363759947261758187374121275345392021817833766886664517644849799419538129137758826363210950203391600540381839448952567643126327921484022781982513843679828790276436252023831605419626475473979011107392070212227240421129536698522195557944513071362191694222322432473076250009442119856044728923647298139442889825824260920713676828311718846036895332247298408005706860280786884524162689280916371026277565194619677264343790442547428004475538810757367424484129816746462663036684049186916636259062319421245886373795862545602160376669552634740370654436829458861198215372566546840835299423898709467093218858070005276110160486738194597674509708002441144814922241661155879053975651020044730023730679649479565701549864228358729475093488256650292758844722090765673391117981033689571381195494244570153495046741365636806098378282527242509961655441440737301794582270938678707985059192867791451998454324092696743224512603895900460195991606334800502487315829793161071289901016295441435991343818113695463893148756222195669941446494170020095177378666050875470933409660350986259307013751397244915704781978572045349940705795827932581903548307854931140608784110031820671724357900965222095740824754137321180547588226852158317300633736848278089144723288864769926224370838757761720953360617949170367113625627378580098886664690363352400659600003218414618893732585052604717061820839507131309632998317510090157376765966663661244086923367250202995603005778159291334165348302713758973691854687979401559779701971109633932454812903078399955318396448249191663790932495554999806579812800839988892452802874192840158272367201671511951188003813365904430302562737666399461376505376607029164673309899514087156182739457026354054814593252623500467476205343984217864334000655645570728431518540415530753398362273908027465740524156343646581117917530590860028378724486291867206364975203469946784060)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [80427705743796209186721612236208450678,3179184782133857213492353772663,4630230441943575672,15745023091536398202709564798879574753651928192,252571250958863290673269667063943507075,2525669720921750189614031711364,3981527350535793799,146892432085930503468685570847589280914,268414002115584923433708691,696962762638974782829834699979537490390166,5709649634588562268607797672161985380414729371,3783299521305050677263940299932,4630261228268694685,43391839319860203716849818194182741642539058496506166692195486,102823144607,168167706273830821572112055185643941029,628619994813569410913279514215174440094128969337679016,90989360890887612697430911022711485025384006823090,696981374102783336587683127520880899271860,277818063068330149456789276096889236663,305894244658814945802497209,2535592586410618537690994748602,3733767402735228284338795326652,4238846938763663436497638010045,241813648884704646470446271,2846404714655755456,2069121502376488532259658396730630276263105,189425375231147869802389764286326648007,2900654636356611273,23762162853617411599563,22717170368644487167638683527589069,309522645521213707139394767,2535607095586705494855033203939,2525689062996543847984021941533,309521317409670403855232286,27586206572935639493398867787689252,3369037809536085285,2179001774795568617424693636390,80427705783404245519751944290551082281,295011108088938316237155627,309518217924320462598319405,208701534226686264848368706165713481009,3909592909584805170,3733781910583041524623104552243,696978715159895089185427939478009283620148,24989077512599129068293972283927861,10201053662684436758056521301881780821327232719390652542288,3783433712218764044866279124305,212686865177129278267533565890373922131,37783490024808610934101,33208156686498232380761,4053593749522492762,1742395269847870307938294691155754140347743,2535607091159018465829089357155,4486128434318421349,30830500685096632955806379701874023,295011108088938300935810413,25475914766627096899847910121713006,25477232093217512236695174521990516,16771385549389606205713556529441638531110546807,85080734113695608073625505294596222332,1137490388838973866107058302700786323071322379819298182,30992789678531565876357098164432263,30992789678531565876357094137900424,3783299521305122787643125902730,2387020436816935488611519835532,4323721752278642061,14571595335922249938208362917282947881207180737433199340834431880352663856382445268381,217135016478368251843263440127790260523809016246091887571700970678152595942818,291385068013400438760287651,16770857370669050256147540917086097514274008484,3119722547176363657377157426599,10304702164991478401066422056660394,11374420037250576941037591464803903777348169157,763324407358723901857627744488205190002624765473762793,763332083186034589522622657375078289502760652249673195,25558054640285237789668065663692271,25197033194732027869648592602445823296114882635622094402077117099672509617130798231039]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 221908282695129795995926905209821258252310456451512530082119070565958693000839317616340464797403768609114452533511794390478489952148138186692305874579885281601715896058202075473575697274472010666475017796921229360579315167375035532624378857101578191828376783021362148037584629893183648114671126349494370425078820192282145958232610018078015760672546398014004736650175935152971233947012212083684378499292332511052636354789560815841877784925021881183118145526091370881791701824983761884737493031188136340419312681962753403210509888544473274186366738922226271640864075613567503827325982802205104274398583148590254433635520517944553500856574382436291444139762532720235828054473146952806196919973610617746470743656926592712100117301539419852006967952017011187408052185902166800572611102953880819785608850010696509334820018086467276102455121027194179240676501712282149005741327544314058914230679459539596624376745104724262712504571651140743632987665474404249616981912398254483207301661047985315738923220557851030081787489813229444856563291768872556018990905736860234082921175895611660007597616854031058452536169883520398607800310903218426500813889544070777914218826012417528837694046892387710551770165618342843888062219510866930313780309963557152318327736740138718071941494738167392751927228371925616847250685025922487082687913058681403039867779628398097635811113907378700729805954061961544509545889842270706896913294138497802837539433588996537246296517571143009159958950421627906415263301507449962962647321592580587602924923542167235958914808054851880526436389474860085819543607584959114843109313414931775439289467196665825250071271066629344057766524831373892084059359614106849682113335944180733685789221602377371522620296787277067733270690383635558426218513918225228298644650484654996228940431705824148547813848729962968220478876256067032312290133252072035170513665490382256731369661521838513492414416106287088056314850662835461024991190174640693902199931309900632810957025257273763297547846902794664314084670831695706786805496519049134549077049252326439024081957873457839953785507082041470947177276010304839718317221570163498415532041077721054099485593876033668722898204106280354631674746917121590329652952282395388134703181210899908019564787447418000993434049429809961811968210845213086007815992106852627368237773399299443963438333724834355534634474621290964667239153261962280911991356167831553140694654702999015724229186178447126062854879572055583578271750914480347018892716598671730076868274157630220349627109002498039965926263322733201310142480951367459391008324743431546889081842440667123704354162705706204404421720189556081023518684624175939351994949856767858036402588859058437109977836666439710643698000208485231480857952062025817511460699242702764291350729395682785249525667683422221355029167797604502020062968210256163476768687232555536023281508457759176082909378874701270624260880696144882524559196473775352509965670400014380299729277321946768537274218778330740)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571759907122622465482727529496521689511229369373601300,2535609509748473419240485957142,3367337155829698741366789123607,37635573774458804383257,23041728506161468240077075444706843,169492229374503421885751605616643452456,251480184870609704674930218,37635663831053085716011,20771713134087215055784415351221806,27747901236672262112155390320619055,227318677565578017557153854616320650801,2476109802223597352983478251059,763347065630030307131322390836649216286736201791483557,2900667843649482406,4558172851124186791,11374757678450801153642927313953569185716809497,309522645665377276140498714,301058541002001273374519067,35274444571820121534236,37340191303813672120096,82955775777,631622563905409290578813469398817653272355,3367453216250228667713392881444,23041728506161468258095874416717605,763347065630019418095580920805818388299298385208717172,37634798873796911345530,50825546362252632117148218709092444605999419772669796146622337,6253339162372494312574658596921151335700064113197732114352,3367345621852282965716307161009,20771653708129331003255913363287986,17931512164243639475483996836507571,30505942510102213317329964324630453,696975387951878086046353748768245974446036,1889955792828784977570067155761456967778705368715970694467915369485661106933772254,1039014185220464414944658685560934929038964145303859523344098060557415129145942514642180288508,850149302338916929305700716679160040082293105577570303]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 495616949796365284040199135460020241043428548844676742994005207361922612447262513171840795031310360814631457925326944323436911033455905465220575012598510741182184732752716305365051780885489968936173979236903559329809853519870196614637854386281931593605613665090385810385079253180309578762274106676642906332342730418020802579088639538663266662983506556932155636193438175245867237412651252617395082297923361212611610186134672083066407454369738146798594635235374795530520958895008622490723091117442435113489804587786115434977598542694787339291648155747321331141228046710602764471124398019369431178772192332356677446245785846559879245216149523574927629245910594686578020440235536696575544276647908865938380445083867563779765684261196737942083595584404503886775698491662262317265350857962389001436819138450006897557709647689303509387430747235459835801452957408142275100228594579942293869118974236167032942806381643793303634987684056139835027504421865092035064763730894203295718972089473308646372455252063711767999896547843000745947765791486803315830019456547742961286051534163290438903735065665390199568478001447823578655517345024186458494749359447996877897220186908970829337519810391499427771949121752094965133001572304890999975971288990848986165114564643855176527644343284156982861962261250499816538790138601527476077440548596665314900054621156980946032579574822973496847958181880185527355064468699658266694438703912363440791083909723554159888134272066808390229603381870239903822144436327863761565788488433494646384753559663884974128138972549911225185051316535695587651984401383901042001541635791201448863743482182138212759010629851904729920962762979004032391653936235328932407606884279992723558938908974709072294705966579547542583646081331934443856087116794064984398340093101006468519839020645529860994389916287113505807606403162609020105503237742667112091285152611945816565748609107824094947872956855223038386872519052648287000610541018625318639965959176583887829618468237600758588075976997847224802442204321505344642306021912736454138930709622277727480563695946902905332336181332157649232485153628230273671513382393831640744396610096234846359821820678690547139051419507345014282662827531163035829755306436055601097993810917423641056372652527974097160405454482293588653769582973415333206235123396523716333499036808417338849566585688795517018749801922706841971810143443758928187829000469382821029983862815781369693480222651733626802126743817613142308668986426324370536286927661517584056286794323410793400843003994245793429371970949675133345599840864659479720658764575668037467144607371518268252620136615819231315088110713790748917182765883683197957704022544900372761018042032635489325104785727770714276948407266013543705725504428631928285231751380089320190711119018964797407217016306270900307716414577836181096957701520838875711243565868179615926393040000406052)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6253339161641029668589772994804993444683699312461013758070,1050918904524400044521392013726347172655231,102822359175,696982703330798934589699265315005591990409,128159419940173977735016590,114096779586,2436534410725430145578361467221,27586582918801562721498043783983448,228897801257041875158820580228540873903079796742047764645168986192362001052028,3486192702064917774345849057691,50825227534338658894315181517933680150971440348812323529863640,864220971413982,582745994703327,579273853212864988899820454736383118445364736881066920874638488042,22888943006463998646094385327207478080940039643559425035629003755112302568390422606335]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1386669418094135478360597012890175706657007764393666108779903469401903377956361731995144653466453300107602102163736601557845906235277442328795848729144418333841250477052885721490826887846203213021304703858299771204794484125042542566327822880499033279276361796014403882288576735577366315229741848865759497738865969835570774999164578540938880221407157750120110791872514446774831028632812132414669963169142346377185455814437547327366319475342193269164124041155302718126969154674964297323384384889845598100594236401100954816357200566738973541997058551628637815815703660923719817522070763520194411496966237631101475685473511107748167951100932643021688485856052219399739174228214585573990754675171026810048183856003469727051037903765361455664518377362025380473520615817901004236606000447097881076264157738931400857111875307170731665977299388312487364313118541903232963273738005929177743242312218455753332325078155509436795684103063825117465847048669537361964352156509381003985096363681357173780624896206188227159528380794510688224658724165340794619469193854366568948919241105790130585342612670565621822122960842039255607894341305248503839326298097630717773151348443940956406602468543629871483132150892378239679069049499135291485240140807755349705687585992183775597330410644937266060799396097232498623553054750347831157232772944738616549912810232759858245239956255945098201566257304397454950638441896801352531196857460187723637419543151480860584572009682137761143377898308805241136422886136825052189648798003345217959844961342308503034573296361294849165647233529746784945130858569020189307665899986965440027173908459562510216688426756618999919467466627011042144528829419855120603660264944939313130220787889807566636118201806441564299951659942708898015671690403373416917422847232691376027683820023740137743574568885775710280809718573294086934772425783639828473424784906163433154368604240584965890378427351387299420812028805928826191292973245886274451384489879814722195179147727421596611145494863992029589582292786009594582800176527681835172319860113521698263380151422570745615400022258532205819189213901046117871148695593440786927653070103922937949317256923894681089493341898239871695810931919834468538883751492684635424786335068905807444253607299436606832593022343558054054408755878127383206731024153371716313669883808663284546060080185877207514021500111117993011058585146271903635617714161862274883350829805452878002623769136224567442652936477975974130183314585341405516186834645217454000497898892263388008490141577188608157889647013081270939600436049245876614122135520544578078199033516221405265985186607165750737940110354322124654791280513678665987314518608541527574113593562017265674190409272920806157964224069066983505469750152951759248651023904869419037156830930245108801730404423677)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3729330174547210784,10299118392886800373084010324998935107471047885726455313067,472846642590381,1851340786573205404646491160354512563745455,1916598574063458259509621684160089956561589,4558164054496522934,4486062439458419383,15165900697084577683212991300057834766845227708,2505891693479566939222697259709,22717170354137377332263135310557909,22717170354137377278219939782111958,186110175490105579411574844420644287218,301058983327531287866422004,5709649635920062161694806778472223415649055484,115706868477,12489468230074614684549103394635011351605031678,3387157494051966750919270118143,128285999087451177309632143056010097408,3152895787706757890,302259497341747719458075534,127330109555258226289458636010877526180075061792561731123003345161845029847067347198063615]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1125439947738983703044892153300308443085513775825153460745780904970945101307324510633432964681489214524213626671711295832730638625000725681850470393635782997439755715542850059632682031550200052763393681796100267761522723730984139422698470614575804101709037030600727458934243986325546845450458296410190941685255688112030738788033626076542993847746968179828178756202916103495867474058240644614368833072439966034348948294597851699467415974295236446559778223779024335341622240706782412670885400626381667420516020837400054208297290357169568149468474124707152951852063119628937219146412922759396149465364984025435996965732933749324625403397748492799985409624374056689095019680258103864169073749541638989252751165934166747208325217782115823722611088519519416000144543605636502096712978909471192150462853500633541205652971950235081144963518492068766710225696982594995835260264463650999818944623137063227582892359925732243568242461996624320878684075033833144404303240692235757844340264261002811834768223069974676557073662312790392790884738901716933338160501869546328332299236989251153301292328914072261579836772220521972615070887611848759633794821450977977647139686861095802385692153891564705679232130311966925726777286669716515524901847846118786917535301426232876827637781247462813113741399500685330197661156370910614059013950783395933965511849344957178384084315633202301547988629029059440268974840280035224574747741771792466515893551455314286938621408802432366187940161172651489492296508152054314452167549313713258250918284273300315751945490539800595744695279217266985169250519442272622921101808471716528638695547451599851901254942788008939879716042812502876631770101550802273636038459989000829840565341435624603674279784758405807554902423515026841169158882742887106267917609306850002917808285638608978435084088376594187868779160604396841565285657961229475600958125638623057794205062582584924495622434091735462813004998858002123262448680456918778671750967244727459515794053151926683478163989327859242975576975412829021713155039161189057115367850800975704346504809907414992575319183784390069491358548224412069738921905959181985611630374630979389912255519959855283366482282515256795148170231295117023660599725189835207291814087755850671512038441782166794961550167003703952260417797076829410708659610796505845532053110952727601533857922010684620487172369563815528911489119874217718735909216951891846332904661693492334556452591464061070635325422542428719746104637371316332492833335476720882586582521912586573078065826001729275621149304806180020150238973921766844766097108355956754175206006221572043371648808259656496742964061546281814067860305037361634325520229818179928300650330705423132141538622996477280612659290363442859939989475247116066956156976040947781404806088790452805557308472597041333151134704163318459022837831080354318635043303511946924659140200013)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [416360263961281329881138357179456139855908375190921068446029886470,58441194949686898078727,512428528088074,696982702843813091484814840602585442432022,163513948826715592325604758328233833499,23041728512206245416510369722676254,2535609513438380744113234326560,33207039987321870988323,233954513109726622583165178580992701477,44215688136765848354544851253781921725171383284774,30992789678531565876357098969740327,696978715159895100070040429053114183595048,4594223630059451434,231612120114239079951443624554427202216424373697694022080305563079412759835691,265991427100954327112660013,19797890041791246993900453969015857,2228558057861086761056303723570,43391839209107973543408808466800576372464113503100221801018419,203564305562037504647551270217964975959710755379990267426672074612422723679297,1312278362846898468201512376664808138585168,960849642022646742059250885178453305957271776617116772,24849158393803406329046776780224492382944430828768706182641690925829895280,3723995678507222218809292895350,2079954478262363281442927654007,3723877190198438995841274098808,261155133526670056931210363,3733781919438559667073520120956,27057879023950307095505816721174989817200161566804979642366821389167932638,696978715159865368954259233132682360173791,4107742508908590306,2535609513438380717723344647395,22828686663135774653767825214074750289524238837073959749527220576446374976704181875952,25475964356764217491943253638821107,3477168185889273076,221658144964200915727168384087627432942792706903640150802345904312188926342557,221658144964200915726383671537435092391060749552983539429424010677430386079153,12549966920313083880645485017258199671939853375145173485033856027610760695684782306029672532981229,1128509094653095708157084194233759137496205241547666937,302939751911255084483394644424173172292458299420454216535691397821397387301982804145314621054310972118238365468767743]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1196729468943576230959264008792569599909626480415393134482858210142464970698613792485746638494222883731831691612780451220474099916640644640786811944712514510945963153644144338876842128769109045907366385191827861494796784783989132047735617859184396537951155356970256398108259492916618951208472258175438271788824294869885444001433389301950009326686397958422398548629443902357217414656724862608322834549853259427306225460208028951323347638369896475958865092159608899855181336759121818407985913019744274904930746453930612250154520809412581783618550259751734455605161254454283350311895093597783171989904819039010283505331547254425316863412366767038590175732939808176606228122372767497717636505902684369097487458563698827487196502205458993981007856848222806351239395098004438763775251077550689273925481706940468855893113588419433402308426877611727722189707213441207398934988630093738341955551430584036938938362137051235086111168043600982091766760800354670625072371666677962282580226050271095078897115324272412843230659289169855926370739121312955185767525604483853404726487066806517125833592114320613301504088013592054662419245955257450192112130814107864544950216623087674231169414172005035978045201140752399794587129378644004238252303460029369211166408379002422967606178533891821419830168219260693267862766508783220739388032784479902592511724224272349206336819487029528253553472797659336111435612331448950897825977541157567834097236400488916869398280076623731453198845897108737327769998647166857558135629957322461569238514807734249855327576363546655586516052206883520067483879942423276986818814671928395805959058271119524063572308207071770425844814965937070020408367711514445134069792372921807674705047926278298370970003841209013297721917418391124337463831511117729496387033603370385190321533442827316196379217125873485814624108803568905137974673220092744707072753888617242611130315907428358827565763995127046332476190603294930012633518212760695813853308618796024027461507381445962819942580214792889135490544959500478905754102780740276519453772797121385394215704236940556259709509997307905901459676659798713628581368868593107987170752780460849921331449592379984183847854136705155556913418390308085904340554601380892838843545596111829231465719464212147965374061039631664316914499642079602248479122107325240842073531802719874445884008820449285551193802611622157851793253833806426103867424605059703082940597359702659910826324471359112821538962558407430906996493959474747490439179736966440453263077949289104674782979815249490880553769899579191606960388206607943778518827173590281320607058901677066936507868687145237562884127322018415556098421018317433023073799413561130211240631365005186593670525749990282221725012622988976146172443393621922924192582843624993240547208797166004154770463389269762427341141522812724757976512697033027297510700924531435639262953469)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3302963748040808971619362392721556374169941597510373491499853442103047,370281314855596771556918333653439541868280539222831995708242310928,2179007819424666690570567661329,18256347675286510475810356862957330,5397411971243194900738650048891019547103508378,5397411969249352907061276239535308956682991515,571760640504945397914412367086399045806402579919714208,3302963749447370185877915393550424791480541602957764686802273710815231]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4124385129577210985134554466480238027346744538740721412886133997369130569212159847497585755136874825671618207191576381072249654872291673869820730622495480373792298530781055859430504544235586683143203884432183586946050190584499591081372739666978634467529011886173932000927322461724610018081598432963047819494385267995846640768280646331265635626906689806056104679559025589166970906160614161482451113849171968629354922060157501120879831983282290323970354958576940225303210925871933577430383052078890197891519780850409268995361005673870108059090426163018456291332520383534679954479682877857706647475022767797343776309217451736404540899215798002859520019493360842365817685514045783212440442941947890507124676429073932056149133929493921739155636385162150110712384963763466542302557283747280706266860384502042096810640625914480396039765512334147060705918154896203444024297564715710721648285250136738295192745622832647722353450244042117181470573903391584065133618972567719755052850069679447534473424801580010379995047520457575947644876977423482428869694392148395106734392633410524675255682217888838053259530103587238570283312736640896395125407608446283980145512999250607714850779695647433799690342673675430812180233762814318845930684915902709256188077218489942663725454051590335126128766424877411281594084733697689284167074144089342813382553764194859533789491587741053954520051380548192586235557653435837553204376793497731757423114357892594772236646083441234332419218983241230971643959888566492604387118809596577104227155399610481304346978191741087333653827808022157919205116739664948294602065143826086870618088805644150239682593459203067422064885217826671605469467448195494565748836199889676387771378920264790904203201262903216104638322792469764205173393402737945090941635990380623898048257195642810731526670388624941966532815709211347880911748904070991869291357448811319443597066041279300718729305602927499424040241081477755186926268845076998143329839757098605024445475831638038289947674820311942610712952505306799554787003771327494371236928441454112905086718908046281565225683862889239742025780348655063412742641043290904080183154763977438095635210903987659611036395242880378718829369754784565761687980532487692980116934286691798090359487103843567451990324442196730436727395997370771148213861310982230799622907778922407305129323601284378778293500847969014702432866426175059304378539306688665081804061075029341739723405093350326398219021638652285538537548357194660762480426128467192380939680428930563603427074969738860077116191747333994752061116045787544214659228485541858913745442846747653572732448305198341226956032054080208028450439946110648935607125329021725363748380670998348073508504262046847104492014844858776244192765)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [49217995226991310292705554047339121160304982631475287442241561,4110191854149645906175587268634,403193817095732106255742746409200122951206052172729293553785026712,376351347900306525964718347209976800856556777115123813910714071524684719372455,3050428136091370625695795001533,811318243473650799548487119374744941148361,85080409565396324542186084122766227660,696978715159895089184099233395771970304205,2525689064472805861821340203215,696982703249649497592664533680992438630610,1388512247267268692208607853587410241468631,2864621454982068440,27057879028890838431506775543014546092867781834646101677773764279734286716,1388501613037614603097899950137735268972936,696981374102832885625458337764288428259728,696981374021653717518251031100181190556052,2535609509748563508813944895893,1039987993719953361225076880866102844864918,105019397459191629877923973835258476951,1388501613280131897320932084925565281909146,85080734133502651802055275002784922012,4139817788514937198574881749405,5709649635920062280552764076766525960737667490,998259539246684051017761438977306002011998035579310184523941188668006234942429005356246120931,1137490389061926846988923864819706312865911079387642346,22718418255725416337082434013379052,189996904783651456277277308700647314093387752029914357169659605866063052364844459593873919]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1114184836175255954164020546077965909450013010020466269107893528980332940518874412164663173100538387925519915678582664400752029623449887792379228609266107245058262129553682916284257899207194310503931286798930774434971663604941196179636568035605455634835171625960263191244534688924426926492319482377946903558737072779602570281851002842145361171976852652914875567927415002849519428972755618275679422550427041951337175453358547612184618402069424680718303357797549549319917196671679631759227650606510839307182699993511940736552696999243689487694751325608112137709074400986878215305349678262914341176437697091861160073977209895717368692568314048842091343188939564325747482241155621640919923742673280566422170875628402856514336427248827653359778167186371787343834088137491524700834324524040439515132939880532969553836245385272023135570701692184180111555230760861702466637278749696316769349937162797727455849945181322164531914219477836145363586987968399594176951127183859207780379121846324539428144277099638746877508357662244474426075333261420617547724600745794780793168556747026743982299814516653506220504276007312927293226654546057659102379483282138836283032979254941041886908268756188077956305492905786226230537454055153807824343071716600679991702988580084855555651528651289494040345251082897372743310481719274123570967534399839700559966619163786733005348804804540272999739749307525273077146638747048640957628777129934681255523795234590017704512491194167413109743656077727730689893533910211202980968333634787464261170914059178812745509960650582647738794346720083782879620871134575878270395662124134139030136195312916414282470311746718882990017977043052704654553363272568335285016893690236084199004461663550635187260523052757294159935865652906675819902767044567484674380514932240388028285978093447860548152659411926318773028837916686652169661921004704260029803435622991017541952922289326406202635332064175353300365557127991100544053786240263644204956563049443694281960313225243953728064619343544528001096711033274465958027644967183409424084372580381668851844489447788118954145078369977219067166769707314673589804324276670419449608528187047173682225068374012368872825579907857703067000028136845836869596872202508600704475124520687227333554589520283991476153479124261809774729344978257306701215685956508315704854541142559644301224968290822332940690749950666830895306532740717972656271760595867986166690923783577862031836853451450946077018119986022673351522191548853997451924815599943193383121185046552660583572322222587975694064610990104738419321259380893393998411707693815126616918468784027281153958340290327781919777899427075313071111395321289753030847095685997029073591984026965990960730024502519002791159743431386999675654574276606223698849482239027970830465109937413358610556186153659661661302491868335607278729364050363191239735513085)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [49217995226988020665179828398058266943431147726372817259117418,3302990078524623575894041263396067759411633693618164345029451282037623,221658145058593639153268487710785655259488635998806703788137571998350942059519]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 55411694004592284339250279753619813347105120643112031628510118100229649821411611945988505084242080044712085809926845220272095257535678347310618459904263314954735507585407891123660470182076913225075996574663724209853194953822013433708495927114529663243323342253286805256492663874317327970277681538190608651894038599063526315235594691615074837584663404882257915803980935347933316753546095906948375330847904872807793082154988786532994810373518405291507652321852809092288765961253681544442924705385046084289018657066252759712731194953638048448077189321000405665692100184405133215958529470649259741660952284225974178385547846707287148145164530950494204639861987095990687206770860069795048046448004685920360125335417689649581864155019756114494830255301686366248796386739523695155712650373259272862204352605894515265969431098967137954604445557541460540567159798489986951895133508426957621725413944841011609526686915769012385205112028940910485178643150131749650572832357841842785120331174713485165523209998178025555271165162874732250954392882026723666129585292098136499247439822250533957021813374196078468857299488376607398571425158168555493199777222524237925720631703161648373887774636189427524430525344181311215411875101536713947709051106035015429212072372146078472642111797167644995211211684057465430132119573391313865201829925642066262724603526425026316277005259520654332979418291467699779343219362966565302183437601919770466882180887357720602265811516664234633240530258195444581046974139039095576288687893080901772836845695915609708552805130165718151048833948970178391707954828372994784927918677297350101130088588784924601971084379629117183294427881165721893369612230903752470170888952213596829896942041263849936578336537116804592266489986519011823961748060676906490177576252739604439525300375792018694156304980387005937296962929867425278523159830275375682407098072679670967602475929431472601004227087522640698808980134711957834323580506976316943728120679979390774086028440674029042898585186861002482354112432118974716904565858610306423991227715656520358616183740402987140886880173623118549108191121447347515602173414736000153400920367670465362093659111628892767046327132088098536327375066679865374363249778763354253209578204936107908882082483295887836491949948754181434841639293127180014904418865718501889125491971830551622828769550227298798845516001046148676095753201792360713697759796484982880715777556229225453307783272878495357574176334811199793437532919218699756527962558076818127694300392667186308668671863099841795698719152039414666872289535898366524930268167542942802509764888286291211464147242063495608362680843080651989232077098428059851640785166105697693783979760431382660736467200414039007397547102191613)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6008056057981935898564272804481430000226849558833452727486,696978715159776246944607985985818578271424,230707494349641414916213755245038055856613285277634948269146516352550625000696,308313424265465716647804159,77102688326059419759988004473973390595,2525703575124848464879375105285,51227354433116865670104214541691017299769893338673286196116843,51227354433116865446922492789552305671435655329632534115270099,265995560126508718927527382,1889955793601834529441557945785602319355395354889167809841700091336207355861188092,2416730997464636736420168089087]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 43795220229288221049000559928952530155185918906634434724849599834950690960676750337184663023284781848201606768334879439537842260971153127763715380901492949910014520897016546826454272980278175782210719492082151368289091708886228581567015274038396474284753927587240715013225010949322483037142943633814930035622263108990111614103340371274406576865592010282367656274097943792747502066747225355144559004754321460934097310882910037786193461896691094526929224519126893537140045725839384975492644227635979206835327096018597111791898061157929211622802116948838668185558470891440907448622353039899294380632341451762194321142677263708639678818665973178499561036769224482391334744972543424373160436362931462942442705564182531338010655115452910805894178936752525091591886245278241349381586623199922747947064466857411437565667903515118006373618095265975029771790169859688444146930234442282537414661095537195711847367876931599614554117195431008565106975058193000112867771188184848983780843510221910884568063395490191251640407619515410865499214266821089622395060961216982280929505905160539640362616987871258801558075487302828158783298964475440216950629584440107134030502108864135963402140093581301958935515246178864082231506453908928611299277409215680819980959927633061660168550869395225788492425293569241086188202119868126740333533981887717091957637821388260837072087659386616064684017694500831565710768871530304572309304292638659639485323020059931454467658090456094113437391597838689681197421336663780896797762440776838694600036595510380695665682302693141216911775782581688673974364333632009340750514842076195784422979634945075913976420703281049847981981857714691800021203776131621479711351798669562465283367379602329980494415136577648950732970751654909024367989867173498166186336723635569364145121407600894988584611792174017295734025765856888815799303045305438806413697762421024213514638725189024084099610628166922898785983824878700160128294571534112694699251714273245025329086443861982569752852579206954717198345939042547202142131001422016982992465317950376197152812084735869653867751318746198045037352694240045816853562352168665675401347887587678669675282127009720657289425755567060366754697870711753185524511514656974704500400635412272452997741329813682967192582163196121826882493580201611871570998041151003573565763314980276387959474404761733045712054732334916123859821570390801653223658542132114934307916143045996032852741236840817648805561064589271421308671091564907611640062134211538324887654785188430444534400241013985899732063633079774481457904651510798997164915907352226013927515994582580505623413881705879655741764150356682079895665657477261453761553928860035879377625501714889335996137032417235876194612170033632090463489092611231931209986978474863522313446130723603232)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [10036386238300503767513685159306616903476100663,308313424697795897380847189,419654487050187767224733483104560475247374235134015426020745068541,2535607095586705459666366152703]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 93114120663167651135727081791698033067954365963514247759338916608203418409180171923541062748399870782300669121290973158636880643005151780776943640663699674844371270596889743521814005077144379084396115880087612542328233118389640258080788246082142691117464929957550960529737582417909290548660239075131212298641124018147955913750001907070820104483478481962582690497339263030434667303903583033515921949318025491335384105093870476776057116328341440044846307539523575941359405616826902454209270533171797627420816147911264950112669572256032167182395593969633983002752268375748450737297280121883259612436188487139231602829142955977978801552973735523193329840718264106547812555073909801262194372655829822460833716320881955960720218019306019053507609842350921726877595922855890232616541635773229691258227722418329128805081904352072243415081284876101429175444447013732519494939895399822446520231465261132793288787620829377113683007936687318767718289893862705502106218267131831987439365789819969321826568115417762080380750552836577108305178601160839228860625162927374060398991151074032011206848854576975478742700362183587194850564526260523738839734805923004089299940041910238296762026901246933517961306944370927584754288308345230275766407749592185190782937721361222841092455497652789431956982215350438319554271994997347547039136298303529535931283051082033104202620619163333803585441607935139168596174233580461602057331769727871389724381636789930690497180785381577261827333274361435771199860100714225355519482888568783583622686412464113225883879050231968413201765576385577050203409258332560015746869536941760342387519924046546285796575287074681294425125616849461960607840245564802382254100579533239958695461741191697670059971583674711483112811756550678942760305381324593565144590048329650154692044783782523356181350024183080948171728504391874944302016996310734035621714831912961406811875594175403482865155721808874720440120191772028997949632044174267230225497700925311835377120336811132231953038459900577371884083799503010259095672641107835956730686453530672716744179539670794574075985250471890714771688548274708978090476545239028926470841764477766326556153463436395249262275001410762641655619968561048286697814173757514628622779708625695735074391109844296963447206299535208359735219887884056675463547299260025574156765787710857641904494834626296727614056645212299636477112130740444337280699300961698106815381724812497920298298876333015785610445275822740958601565114989958663342567416576000408321211899230481546111193028804293451174374738687227507866954123058468246011537957063108283729777374781267152470939411977827345062147531385244076345514448358972196023866962503614589032083929826799985630233245367367319186216235781333622246076391880950140574477831113309025032970352504197394061908903012598781)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3377255186353266526451082477569,309522645665377284733550594,35274444560822589341700,2476109802223597047312802496518,631625224633337783838457141342288332079112,3723878398533872664346716028937,37635916076618324099085,37635916048028336603152,2228553225847157128276899807251,25475914770253874358691797645836309,2228553225847193157073919131671,1245246174432929026061022747732959476967912064137609249,1388501613280131897320932553352704697352232,2535592584787088904004961878057,11374605215990840502853080362509074617657344046,1529994602086104729265390968916284338389059,3289483775310325816902824637140988467598597663166816098001020634185841,275160580959274943604685319674408878460,137392573279148135108542838493110195449309679075720,169494825839859850747184156176257073587,28272990831202523395654980738208632341419537282836896970424285689184436720,146889511369394916912506330647872029169,20771713129248412454085742837121523,2525686645587860679074663121399,6277865082086400150591879265659605865869690452021869462015]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3859065868324347663511728378000402344109280592038099506850031335895146565571371781392259821985123296529078487860030993509285749908691941321317242345630977546223422492291961840983953199831132057529105099374064454409829764945159408069167140084090757643373390918935123344198278388816676587165713978727600126707475732628578264606739155191038916611525877677807478532706789833472095024978821337432906220862878067187850015706504674434219301826144443444475917143215593028404929123762502282535072241679930947773617406529595196923335701138332445303379063127869311592826745489297817411043964595319901086644190025605323142167984338411686336075174217046194372770691175555620354633714493013386933414964196527964284043398178604472367550593828799461829413230802831465161387085548765151938727190226650313380727237770423336351756282247444929152345319335581510042835133881157637394854168180729752419209046366351572999389180448968549746966681554970177401210870267304694873099058637063821388016048396168199614610999852162403619684303970445635821214044976958583400926376507373382476507498062093787761928425873012661613085577325751151499023321096664841947311018300033965096055270352290826108017897567499762056513261461573926357046153448364508788474586841979906103385899509381407796665984846268599760904773618206706066856464709617846916122096168891388289384420188667487887721859469880195626893257410375173843547784081838557609452512261952617521673014378751745896876817775172844153057141276201382831683786360416119065683330684437785577397945443173774949098867882148227451632861148697228574944672163994388770028173214147776538400401015930007978477542140187733019086958906255523857448790283467969049019268771097112554390871408055227529995877050935035332703364032780406166725166664583059027804059987713968459024547419002148697640475126647063237553915890875622164218813965098860456085368626012755743103264738335781471270094142166304374957278774870204456853661494362883254690532413158636066631799126443211119265171426022312172039302796466003493310669230735089245839614888412349421445091634490475023419083510051801315540695480544056922554102385883933202948476593605525332896087853210638958446919592743677805432644314668675986622891958726005037566122128884056576191405576539163657579424318901689184115979512766716432172131343576593937537480001549866198836954224949248840071009204569917176894165579141201343735538896857921994673814185255761793616858050290637615602909088205274276327716576321639494493267752194128012445159718960989842307070679531260563381105512249690091862756336640825019954370659165995426636921953720732905702252500051070491740467285330423181119196388462278836313627997534279713262707658053152076539412385625748640219273132795344311398711638916804003395115974780932451375276043690167635581021114447478466462871660309537660254630547729437922246959274517039945278)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [170161873994446093104884662605880508940,35569538438201992593935,3763492480381300689676313412112,4594197233455874577,309522645683371894986719763,295011108016880720856891935,295010370147117771401085472,2535609512847940792173610353187,250569863037253999955964889059222503972,3773381483992360453135567307301,37635699906023689306663,22717160465124173262914251029004852,166173703189609294426126588039360660044,3367337155829680722567013483236,33207904783986798936807,1897368296674845040562870277793968545872427590966620607701497104851085036962104216,8544987156377316073220478596551518775426889237289208507278647147212823555788383596905086709056442,309521760077484977357636539,3451292827280318882990665670778970085751980334438176458345311284937684,315254382373661696976329008845787189479794424804248322244754946856303759295674632294362263933515597416215888014230519,231610794817149550569661462875557974451839553794870176643034283807840692749311]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 41095682760994830551072658538013067590547640351850569725479459631880776288052891366345129154152128541766554468985973097164654697408914157164130005005373572784396697806756804717698646980942866535491776735124998391773894756532409989626311525341583367753196590380695457729120570289522653828409985652333343809318996475138352278810016782766937443186494462447848707514769225548239824960522026273945274419415560571307535739219076572419535130689587967622652838977421750024606736213288605411975750875913428649640659705569903614049425158658251846133307978722555360746206852219518523261301622801144963590590313860638809460619931028995506313350349459702057884249055503700867794061596575622319638000081580462886647452432037776530830537387945512098445065741936425374421863291419078939938411882827881901818959633385077597531780133878568924652775339344824692330381333426448121874097559631736052269895475438935120013487065232864976432386905008294134655404726804002873250018716409256808035337114797253703138427819785032342401357962883563794953191341965679835247342074239934943698982885658968170122390352899166959478468901608572742025693394016047226304532887984419559385988507911493976391308526559057732365897011415945589169997321875072947415825236960277978436504248217507818355933460090957704599028348036804185109696447173890719277121675050465266456618452138542506915912590146985424195308818779861525443399022157705999672868150534750436062638076291265651148110872055694743584967124318657712286390696771570367339874270662038833989647127741795725146587148322448920650370401466087189691646584224363720076573711670030956007617530341850580095289598763178902351220548848084637206297840114576350331179400859288522039707175453601635122439459522135256087929532190371991774069449435540123003099341498582948735751714244545548108333498172729281076862791228590248157244855489667457617726749013468390335955735680993415080384129286379065016018272567590349308995337805276970684091023196609607809778063852198548841875398299747668833808484097963855125887978395029312254644282244548568572307091135527819995247114493449357761485097773299528764280222306382867995414993856083534669587784353096050117855139078945158537007217190376915305226813440248637538350217420729531705008472647180868173475731917340510479760397856473940407598889213112310263625709091903642793420894721003054219860919187591700030893616079680219509955065921774787342595535911456864298909241566897032005413539497280786083777629488513502358230919297125070119572194023080938685092909703580223878531398219391598126115700718501552476030636268067224059311984519209270134062742230831200396044174373144866939353719519693521810659691410647311644372023494239070473763746787924311469321580560030142145987523619365432144988959578108352277966450727627678565883151533034624579358551168075177983049695984930644333864256988333272880483169017233020634585334228254708)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3451292822257828175384523534140606125987306209299432734205517142344814,45200429436982660332930809962294697075674635688778963744113783,28883389355891336869634971273413755,308309292032646025866495101,3621195402294609022,261151591571659518334747775,3050424501049752422387882280069,265987294813891301225677958,419648862546281667145603002093399761751723214239456624255030445203,2047343430893508856515712272018072604034198,3405101791461590167,332092512814232,37192617700917553022112,85080409565402373451433240510618977442,3437763481979654335758510731805542576184657068968378432209078712714512,696981373615767782922593417164850371118399,28162158444377328318569645088839325036486456111307239192519225855221089687,28162158450959949860866614040367166874656450871052154747229466140609005003,127330230949832814331882139291149891699687575276344289224032256599590173091801035612538347,230704402070712057387044901039597055503256704171513059854882718194037361657343]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1519155836850277560566043451516888207044756011938204631245982824833363612357320606753997662060907875726358058838424417619363475384602283271503763635626916034736954261127798255672703318484932567580779269074047536241941921131652843665633090442756345738822187004938223272886806101686206486786372177523675681189583391649874086835884177618198732539492437547937217083274120065402825110184189661152706462715405639866558114015949651772725851813794177021833722965875847111482992394328184166137364946039587779515723754947578839825489989046091265279267926743773937052667649403062034953165864829278909570649521268056771787592036530828734564933259866859542349763070021273364558595055028103344544489190088340967128501031835823891165338304877504120695830438992873999841181208371921189362115086995359069840558207893395552694293087515504926847806431846699329587837459575071746578706248026236888079027164016412863822048863419049206082237006336513433051906807530787110868427584919741942361105231774056898033629645422108333628431933282607977748104719054648965260107664559053808084464746519018695776459233006345033817579322257479219432939780509318579960448741433704142886721257901976665762489952003405347145335027479158051273627097209487953194670163108094746317704111070308227600691471114079757935845669806349531705819860932257502883032554351404912763494931349687889004174138816108827164375560845474409475354655026101918666366012601469481753888800357436974778472041724662456888086858145602251459103025184654790639154979508176056135153753674842560548550043492803646380111550879166128050689790147034353688759712308548777426487307633969856959395385150440447749138185886348418863372500129629665825300541355144388734225951610688509545241149726001079769983160036667627086734328800369095374307934758670177552845648611317951547826823698491288722474970779459037972966888063653096848667245053753226326436868537273705268615505319745967312013202224838017652332895228634194904540821298569095041764088565740239530494144263722378158436738088340904912147287694574135378706574397384149924808979425495629035484086004502688143573851494903506512462531257740229741010367087320937471861035766707850099492022677922826732689077496981126205489976933972179824905158234258777108134920813397204088012794807584738637939799767441008483943500107360035039867183141334067444901891138478550812794215566939291590374039926542401477737480632608938457148345962880489167646642985786221966000004816249439587704437775752021200659052497038659153511563841083190411784279272012714566067504935412249610276044547588923896556046012072121505841082810899133795045873026792101206368466977532574881676737564643718855635638414551176184522074498754164538590297077731939271487026446002927848077509587340731130193506091014616167685073631275228669054672739928429185383617276830460845536250241026681059049373057200)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3437763481979654335760338278054235902783346676995038921483178404660752,3119749143249679667988829718033,1388480343036021192785715721248767862261270,30506893262560675186602127021327895,30506893262560675186564740404758041,464029343237658,464016995141147,3801475731665143324,36011575443127452583455,295006827147071980487460385,3909313615108523556,3909335605877949991,3909313611885725226,295010368921859365391844909,3909388382436476464,3909388382434510387,3909388385120896566,481642735683127,3909335605878343226,4017487970317321788,4017421996933465663,2720464469087766082,543190959212100,3909313615106950726,3909335605876377161,3549128999011894859,3693384937729836620,30108635386924524422735,3083048527890165201527744419711480750634755379593345754505550165972962142033725010,327677014591060,4512065004359212230178432891584114265858184089028339877463,538792912635481,464029343172186,538793987556955,4197618765567116894,3909388381899212383,3909388382436083297,3909388378676414051,295010370038993982719673956,295010370147111172987045477,261158675986180504375543398,309521317409705596817262183,253900693057180352771147368,3404994012745975403,3404994012746499694,551988125058672,309521021829217316309452403,309521021829358071515530868,20284846005062992234076530401068663,393660598142584,2792522055609632378,2792522055609697917,3404848873453012607,3404862071351166594,26861179837974454257285,26861179837989486839432,340889142707849,393665700841098,2792563859868567179,2720464469087962765,2720363298985625232,166173459523378544448469696753676830353,297428516934245598341318290,3188794843964262036,3404994014356588183,4629973125887444634,4629964329794422429,4629973128034928287,227298716170479831587112611,2900529283439937190,2900529283439543977,2900529283440002732,2900458905568954031,2900458905568560817,1584749446703605406305039697589,2900458905031952056,3404862067592545978,3188689285478368956,297431763849446150641567421,26612115992504192394536138495116991,3441027209422128832,4629977526081439427,3404862071350642374,3404994014357571273,2900529274313131724,2900384138241263311,2900458905568822993,2900529274313000660,2900659049165965013,4017487970315486936,2792522048093439707,3441091004450424540,2720464454055380703,3296967015181272801,2792359320372528868,1862040760768021310176846825192,3441027207811516137,3440890868369671916,4629977527156754159,4629977527157016305,4629977526083012340,4629977526082488055,4629977527155181306,4629977527156229885,4629977523933955839,4629977523935004417,4017487967631132419,543192569825028,543192570939141,551988661929735,3441027209423046410,222465965343991384744150795,261155133346521670568658700,261155133526670053709989645,37783111678449780803342,309521317409705588227327759,229723652944902799149254416,309517479982482315373725457,309521907705524752689809170,309521907705524744099874579,309517775202462693835425556,309517775202445088764479253,309517775130387494726551318,37783219778036588037911,309521907741557939702286104,20771663611648759644268030440982298,309521907741557948292220699,309513052187373504032687900,309513052259448690256660253,309513052259448694551627550,309513052259431098070615839,309512757039468324679862048,3404994008987879203,3404994008987879205,3404994008987879206,265987294922175630145373991,265991427100947726281361192,212794558642941571084338985,265991427100947728428844842,251482546378114711788472107,268409573888082164520535852,268409573888073368427513645,262354761052225871796815666,17525487604537522976166258582243124,30108635455098540705590,267204780931709796950394681,267204780931648221076178748,30108635455098540312382,552017923557183,552013628589888,552013628655425,4630252431102330690,552017923622723,552017921394500,285334240503034159461451589,4269929250501969734,4269929247278516040,4269929250499741514,4305958048057804620,4233759698275682125,4630221644776752974,4269863279804303184,4269685155697149778,4269863279802074964,4269863276580849494,4630252435397298007,4269788517574788952,4269828108046452569,4269801711714322266,3188794838594635613,2540322667446683486,2540322671741650784,3188794843963344738,2468265085219915620,3765255598414251879,3765220414042163049,1584734938414475596268090967916,2900529273775867758,2900529274312738673,3765255604856702836,2139341748600321390945778550648,2900384138241001339,2900458905031690110,24794892297939217598336,24795396701117885368194,280502669871779273676965763,309520136601859309996361604,20284846138062690803795623184713605,280502669871783671723476870,2540322671742044039,3693261792426215304,3693261768534935434,30107626648762680133516,3981522957050464141,3981509762910930830,2540126954376939409,26861179736819384502164,268413411711666180753934229,297427631382417280946882454,297428516826132819005360023,481642737190808,3981663682461058970,3981663689977644956,3981663682459223966,3981663689977251744,3981663679237998498,3981663689975416740,3945494130235164582,481642735617959,3945494137751357353,4017692487531317163,4017692479480088493,4017692479478253487,4017692487533152177,268409573888082166668019634,302259497161586142177216435,285334240503047360043435956,285332469507516692287604661,227304030166014491901708214,4143764709392566199,4215875087505737656,214005550966207424288573371,3711348761387059132,288967807336567059718850493,4215751927169664958,269622632606972250363512769,269622632606972247679158212,309520136673969689182357445,309520136673916904034289606,302267762383909433500452807,3711348761386600392,3441091002302941129,3729294959841920970,4017542958513342411,208706645443425197485101806759327975373,3188924607005870030,2416695927988831702742238644175,32173914188796843182034,32173914026069122271189,267204780931709796948559832,30506893262559937046592414670407642,262351219097215336421574623,538793986377696,3981454772028721122,3981632903649839076,4629973128036501479,4630239236962797544,3981454775249946601,3981454775251781612,262354761052221473750304753,262354760872077488655484918,327677014460408,327661982074874,393665163970555,340888605837308,464033908148221,3981632903651674111]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 251500144542680999501080350863088417193451545903308029528413516873822022620534649608688723079126848661360112098389500691231578053607170923888599018903962813109904506416684094660305247517312245105510317057305874525166860089650305957284616026537591620304612448556098706168084794383157221791280929810780273704348624949289347691190712313884166694700139063200245167061455208742776266694730734777550716643286984126753427710661045692148172410026491648714739782584306434735173307996887206604824912739851532389209698982758736382157185350026968507324851003228778027039380696912733494720537989841479404923560082534633832708276462489483972362023748170016766715393474161943642650010773458073052319314996450436564241842697135609291157803188063282539661627206371019024306953844706562460127167041290860633550586024690897031049107926187204673490388491922513737948638407829205241578049061567105354145192839775470592324631425317948290253144628559263136717448254425737787944243834937288460976728795898620114432925593691200870785280786907177168226720006690158643275913883999871059661087493070195323108035098697946329780613823771779831702390704502465749182045815222626234545458867088752975930214653124089343403657180100928317316291632384343602105000662990967349280237465864872662611477069492295744585909562390096221216060039444263672885675400336585705922150473836981321248951855894354778052458387340172175217886965390978404805007245490542768939947618417298667147347233857203147831262076460116673370038194720117929945330448184202119088296071776266852531273237017842972834814779616287500178699482620031889494740096885625689761955724852898127275962421240229662754858789274118441313076861385692325268866086494143391798637296054654233775926274447504011281570069652299082694174568930389044755694936089607424808500101535356406616517438925295417985885026556388715838147606289424236060547447430069055228424673349502273049487155215582494330196154772935487759134335787987864562839633279742728742625672831223536526397284417276871023622676384564662974873595285274001117909035118416210075453697372507563221208966260003092528381883358415134236744433766604021589512266467902653029368803937774926353196410536231602343497994078366888692287550193722770877135498775075455827793198204945091890046790269223396462268856909698305798164993371330701330134557543492108187346739666939424546583376147885721404826281358815161234585607261451232026523135825939601227448725889948343101746828969839653434248239034178122712650239057693662452474351010444779542392208478196794335092102677560232579663572561787226957029639534040005523044375713084523091171426638695919585673979916542531146131432970336143504335768824552422975443937257192394771056996056782327010798182360944736513731842050235410007230686685947516639037012569687133209450524565453972639393024677490407200190289959040440784945359077259021797767219240054503841292640566076023866011304900535008622221334985757805809325752430323307622951731103599982156552783246000548336102697555333446468755960992339230758481531374046615908837759589199088212057981807868046530897207770499302105531862567868740635334240282393142062914697639293335171149182467007777970196850393891302952211753812666774916256772570557606788068902559767804574655326601869007965286384402970110262099385630157572918917830640473523450853642296903515014174945446007821927985743593504227471112291934831948741900283911509842740755628469697818411805964262057957660942513792065015747749888583490963785826744201499597695611497555127376734982317753638515555015625916201334796115647913239353314721036790022642122041827377780661649090408995091452011675329402065177669984474003358248588578184978351543649170394140905451916018880545965147433895442647148130191001799078136389535144318652216067158286741053753262854828136237)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3981393199377565697,3981632892912420867,3981659301863245828,3981632903652067334,3981632896133646344,4017696910007617545,3981632896135481355,4630186444297619468,3909584125302163469,3909309213839214608,32025871844267962451985,4197832093639919634,3909335605341079573,3909557720916969494,3909388385120831513,3909388385120438300,3909388381897639967,464035518760992,233961733657485314798940380381366470690,2139414292856811978797349849123,3981659314748147748,4629946733313411111,4629973121592477737,4629977519638988844,4629964329795471407,4629964325499455538,4629973125888493621,4629973128035977270,3909335605339506744,3909335602118281274,3909388385118865469,4630177661089499198,3765255604858538049,3765464512067815491,3765460114021304389,3765460118317058119,3765460114019469385,32173914188804359440460,4197792511221319757,4197726519855433807,4197862859297278033,4197832094176790610,4197862859295967316,4269924875272472661,4305962474826909782,4197788097068681303,4197814501453875288,4305953663701502041,543207871760474,543220755548251,543220756662364,194651372802360576362465377,194651372802360576362203238,233956379140965237546609251377748920424,393666774583401,310712679785004512639502446,310712679712929322119514227,310712679785004508343486584,310712679784986916157442173,269622631183768794732415105,265991427100934532141828226,265991426992848141084936323,285334240503047353600985220,285334240394947768404560005,2476107382894164710101504379017,2900529273776130186,2900529283439806603,2900379739120748686,2900529272702126225,2900384137167259796,2900458903957948567,4630120473598904472,194651372802360575288461469,4017564951967123614,3441104198589958303,3044734649991186592,3296966987800660130,2468265085220178083,2468130931916425382,3693384924576106664,402469310056617,402469307631786,309520136673969680592423083,287759176700890805498824876,309519841453954130643536045,3765460118316271791,302267467199971058545215664,37783183744840985626801,3044796222642997426,2337513710559445538330243385524,288967807336567059718391989,252695900208876776013220024,3044734633616623802,3188920201174730940,3188920188289829054,3765464516362782912,3765464505623529666,3765464512065980612,4305953672291436741,4630190855229032646,4017666091199187144,4017666091201022154,4017666099254085836,4017666088514832590,4017666099252250832,4017630919443564753,4017630924275402962,4017630922664790227,3585298547746293972,4630120477893871829,3188924613448321238,3188933382429362392,3441152570391611610,3441152570391808220,3441152553748613342,3441152570390694112,3441152553747695842,3441152552137083108,3729418120178452710,4161763684406020328,4161781306925730025,35274102256442300451050,3441134978205763820,3441134978204649710,3441134961561651440,3441126189897173233,3441134961562568947,3441134959951038709,4305949251964782839,4305958061211142392,4305826106662471929,4305896475406649595,12982267467400806311717228552014077,2079920626715704056644019046655,2436561007091750084027724613891,297427630913880183925655813,1916636463795692325614072309806430837295366,309521021829217316309977353,309521021829217317921048844,2139411874859382312565744093454,2535586537648440792181857601809,261155132968157723046758674,279293744088092273029695764,20284826289905448847676945359849750,1881862307326966142293371603231,30993413601521029019040277572733217,628617437096413976125208966921281306320816194844510499,253896560878381844193495334,253896560878381844193560873,295012731402221048802199852,295011993460532464421456174,19960169120815644304629995424500018,214000090081355298722171189,261155133094135344491415864,261155133526670056931215673,280502669439266577239263548,89161457982718273548535276255307956977545302001983,166828499292906827820227497280958908736,261150115507762287208286529,1176138159764676351223178476968319419730248,212689055726960237283932125160844872010,2060181287704068120257170524492,261158971134057100184602957,261158970233207414619785552,252571250087309980358023597687160326482,2139414284445511014554293717334,2139414284445529079530338077015,1203318877138182205433531314993798633638233,309521021757291681923483995,6007933303167335759429029374928064263571575496645116610909,295009779653006064391702879,355465947046280665919298960314024524706104659545010793499612072290,390028976260636552558122402824476012399592830109494715868785330532,267204928253599367701547367,51427118040398589715041561140555049897755846350331437547932018,1214212565989171578701219768366209109215604,571738715348881167390413556215884902451212966296996213,295010370038774063212284280,19797810808792143845019493331159419,28041321078955369515391,20771623968550035493797628031814017,2535603468218824695829374126466,20771663611648611601989458031823236,166465154312414505398722907508705195892985173322667048335242148350547267602825,261155132914123325489301901,295010368723722972020099472,170161468177813165923924059079623657876,15165900695090572202071140444275536405828618647,2367204931050850553443844573592,25476598186909184560250470242634138,1822458109222024743806205708703,295010370146974803480037793,3723985993964836054261940636067,2139382852079269301783479732647,1891794841418180096408150821291,2079954477524385385892320922030,231611788749496740769393828677749520710054643447925562827257668891396668836272,34536322565486465272242,34536232504485276043700,11419342826653051267887532238575831983011678653,2347304792507642404501835008451,4269685155697150405,2178967919116730649118830905801,148219307371725046228176305033757542859,126955472542069346786373882226288511436,2179035627816958242905461049808,2139382852079341359376980789715,227316080436573298571631918611824429525,265991427100947724402313686,12982049528298380028404998834244062,19960030464274294592935722260122084,186104982232517322365671068917446625766,208701371739604289151116393565360376296,1916577303738237712725997696316850756930025,23761694406671751465451,1465838286044301806773513767414,2535567196014765604528758213114,2178953410826303723212551113214,21315113776707620718409404492969544414600095518709200530943806352625420799]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1854717153303082126011029766439272683194491751688200372939015861656881340331575719039825593795086268734087380131398239559535844335589798496437019479024278555202017411443273694319884916825206175060975267230528469334551550677961831837457099538423472897580861860397904743893346281730147775910541205264909103419393863106775411511584864055546525205111485668464904168024814103600925821147492450182967785424436767478451083779023933559523351689690151094557911129571142817383520548864640326177546292015941787180339166922951045499227150719374761538566749451038235897140764668395659541154862837644714085996023342620313648793385114123583505135045202132423038435448448759850996206566456457210603759729491561306161792109819544231755442269179864101311399084256420482375229604904201117664329197948182478716258809551607303490052134287816168908725588952982763439004515827507219857989502500184222800059508698501019228608546445132128588542976241366680210847652966898315641265805954574121098613336659565939791219743712593000662397899095736239663270629499858299637845668362207376773640885596111254614917100350646508396915120453449058527782509398597487341738142862500326673227933296607511958401785610859602310302059058016424388094990302659424425361955901350043355274023476615012531307928150420362991254744590685906256960745107002005284198756474577702271647723914189214700318403084492202016238964774465854394649453205182324293101589624257824095708855224865006166798981736386956503276058355760915547741161249440944549678202001433951939887295319597824083671589149163082878721566819547499631801753999800609548568474133960489595978352569114825046532183939768727421648547837306324995292070302928664264022280608576448792216662132219502230304309481195502075539120132802501280153252733271356625733618003726144827488787107832962599801112278003326097591468780515374744661526157327750071635021280097486939171631763523121121451101113751231807653760157482529244514446284835748322372345053250520240568778965632317685478455154854431114576749154713328869463686530839332313037016105316143831771113822717238155363240125829393244620031287642677009157485937153789178186753233478539619326141331876517613558506121189063128612970917164535375648183894935409814962889558872594183361093226036795948533150858220057651773994472590736879114250817204375625460537808964350369068487733189295608782045300123891513118949971639859447411082764737689351834770569521461730043633791791743558218760757838263983790781703840586349890804689821096850586023785653777169213296835461953492097019678917939072515591936972719524724799828013440062628761236497551441160408129159609695254961896779367574884550167567769693216003750154526795138563284060933551127862929064872513289252152480549449839705527688087959382120463293900511487470610008549046257761784494998164022477519196103453817388262261306165163318241707983096981981452939280021960545725427569521592525521599853212432930742403244234688161762245196290680553571665136998083122272356535609807458510130868547391885997997042998151922817981861305816096580092202720934047690201286806857530621702229408443551082135597643577576374817576051113646253714422091410178545060205849271058672640193430372936807384998777237207784220863887518938301623550380170759225136452132094331953097989370421187561179845074915925543703286287689914385076160268088473217457654348012789499933334650767745416077789336329584124395217345893993536547623397541759809945520484640948147365911678744266549261963837986220260285526383586001184842786443127175682498690255318244342133984674867841506860051683921601855158606533997668488445588575803502892328599725315052787867390)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20320898246396164584987169339605351507874078541597107140814066844124498434,4449939106989623811,298632867258570470497602054,12489457272583550074175723276909843560140524039,309521021757291681923484168,2535603467923100116571523140107,2535603467923172352289665993229,35124870803259837336081,2198842661361722366229431208469,163513948826649093879038051512514005528,1245246168678792310394186637842891698375806917010049562,9946829340583293572720397065254828850918607388,2535523666421370264075031693856,295012729672812405223934503,284125609867331494414273066,309517479982480116350470699,35273453658931121900077,30844685631846404901423,309516889110125431720790577,3451228639342328150432573549769421973429018949035887326684615553763892,43391839209107974792402996054673988013035360616076162669922871,32617572777710674954810,355465947046256715195618630909247203464462950694049103353441864253,1039986664816476081606465686439533661014591,355465947046256715195618718023526977218386971127304316476524513864,5174255728936292155137239345786455383510316412653904775753,332092513110602,340888606001739,2060145016977928338897092758092,13738544073474069125600190647202798552849467982,233958488471912458624851263858265606738,85080734083956028188793194526219586132,28558900509164714169729300489095765,28558890615315806407566541313329750,696981374021653712680776126593859327248989,285332469507463889959438942,15879981800516015475851547305495200095736580704,3723878399419406515654096603745,2297877871589615669211180845666,28558900509164714133691718383454819,3367337155829680722555200916069,355470166680874543420795207071933306521976572673781855349096499814,41182299398251863163532798177704889434567331499616026428361320,27747831922914379166236754385324651,28558900489821163078004112544549485,696978715159865389505998166581378330184302,28558900489821163078019504096725615,28558900489821163078004110933936752,4215789310565010033,3723878398829110705291095984754,2535530924107241687664913042036,10304702164991478653268008168606331,1862040760769246302469631134333,3783299521305050677263134083710,19148912316904749350100104012778111,1214212565583473854519653259819621440047744,295012730825764712262683266,253228318989209752806616308317693299336,229723652836768020453739145,227304325025605711818476170,139582773647307166123072249124260756808947792235151,215211524946524076824808080,2535528504486444589916928035473,2535528504485831964019036932754,2179001769039679858728206486164,267203747914057069894879894,18554916983892638279527097714563550649988631195,178940502614072778361293469,285334240286808576361908894,67265336472957658560341252756503251458379122461070913723518578005746653157311648552410091184412084907,215211524946524076824611501,3763492480381300654491941325487,309521022045592425207646896,2750217362619503157584349083971757006251422388854279349740191202331318,3783414369405650210799482784439,1556404910146114136254763546866380387133357034931113278268217772637449668489053977833902623417,2149291208982562845188321856188,128623563351684304423847698988058668094094846773952,2535586537500866839592181189313,2416686253778423729694073834179,5709649634590590866137211279969311724025727684,85080896402660028639841881043818793679,28883300220580992939543570423106256,1366659066207492733503746379583384257022674,297427631382437072156183252,2079918205322091903617055214294,1214212565989171578701367990889923564489432,696978715159895100069745281147934830775020,363693469783837859356305449243320506348487230310352349099526277991,2476107376105762890976389385064,2476175091301586310109243394921,166173459780890634394043350048433982318,3585247971820227439,303463109778391991545777050,15253649722360938671041627298876318,3370357026863809980603257631110325220716604430027142665520718983809958,3733781915305984538622388882344,2979376906277078618395438732125143567530247426121770669855869120302024,6459067777455857556135727104267979565028766168142778327049208459170190430623951958986771943302211466986834910,278081128271184132114959328,70711306478482685050734454645611561692865651216678671247952876,1862084285050123526472914127854,939944325412398989764697940730125517560931124528368628,797445375791902900274992678079420961777844399737186073709256125116555579802735863544038386838715994000383]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 46108375754218719768603297195203492030713465061122708689203871293783219599895008696084048889914544096296459745462690851032244795670193913681264225745035619375043669375378782259067803678100005507008838989591360913231695486988487738581784298927304693264646831467581814052353100850342984367853893285423061032624375554436178088535043308734693274494114057077078311092785611907277774926880974824433438263858538506610574325489654762797404338549167898322724900576484449910905962832513045087238985444947654537805214826326750937101846508085677422672227197270349247287463909262951377694789987797581067630225982802297575201858466953159658246577455609397053552829435739384541502705717324130426913200885126770203622275247781751332779619367322950789121905685104905261087781747945606983710204506215010072548456149943243973575042504293188378889800043214656792682309026669521740134347334138102050926726069412666470095970418969949464205313179638855646398135842548900418456676308842584951679797165163718392133065578911082497430170430000332963898894281286991457162779440937480078070681382392881016744781710131576703501017252153763208291492795515924780715229694223247524765336886852499348361955964661430080484873972200770796754724558904457860546464288003256246792712508760595556942725528567048091723918591974750552240981299457298573915645087356956777507955636728448199713010748787989496732552702748100100129082819527846466046776473808391229548675898407293326356757785142690665191367205899837394885352947851818311239876246375990530300347252901319682631732945732031898492974512477606440536870055460253678775900319131129996309676832057237628537625024240656845594127344457020010576978618696164159488631726211891343939245601680498262868943669141321069987457520427225677758764601152847298251299409116941210245745352618333857310996553719700205339886828773824319745896564304875175097044516353010864995885625218683912905870519541228645343828797357067151149298713097490616540467479855370598119732159500135893404656496326475962479066573398226154885984874731611760603743124011069356288846182151776424114167042705080337758023277659853767285854404000060678633509953495315769207250439445483377560424449125283109973069576117505214151310664684458358574647394743397485766373697172478699639621905062446953148058564452299889336472757896471131235285582436738953444356319929858801819214520662675069778327434006909599428007747394581660949888463928616106134016001100805051387088653041881569429642386910700453998185769009499734515297723886857757037134681255058840207607383743699017438844666817820951657656608467863509201665175272002509716141659777307712538628864295244196161434333042839705272644257080978527152155377008845756876489090815880615385070028645968382530936846851027641378176605496908247917250645918200442906097481191080974977468594372061106050484189273016763183792504102985677048405332253375076937011117348399819914872954391002945345851628582218104401079214259263486019044622363393743523687178107999426816253270256852130712160323454259458636031823965592397213878169080791067713575029579336786089533730449855016021166183996024944181796479999994869879634544410444189802237)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2535528505667036210634339339353,20365975771641299059039754670263416,2535598632218290407782499503231,5419455018398506762049140427727382651464979324454727929101,20771049518417275970855514650987807,261155131941134673973366130,5419455018398685249700429969253573652988409010575626554805,3496253383621626832231899876794,14280401093487353615476236424334780,696982703249649489134168797501668012838334,696982703249649489134168797521465664589247,11463280012754147950579254176819159246893469121,51628304126838461108547581356887575988677236118559079839321575,263574018381736817709796842,1897337533106195930884172600505870633395365892254481854714598377846542565267492351]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1484973875572982203636521964358868666543808352518497074048164277825695063838570452276443934278928425021204197361401906922483710128454724627940706403804861462345533736916998906052863819352849679715432199614445075570741708331200309527181809365395288554079846561882454543238612180000697926269327150135131307615732035657688039034768618467127032900052635418744293943685418529623889645734720160971413085209006605976990370979743727560307989257175657370139875784370439206719723055396002299593329881963030649027730473640891790950173999659945912335130683116324530325929927629429799235704748951489095100824537323946506322037571898605396505672539343225798175047412478202592802300285493401798185800638373413161642512660206283536150366524056844946037498136246146225940368058357360609253666545057594813121059096284139119103431867683405912585204972388685666791182030338831121897255232704544242617082356760569751872752321741728010915840964735408811095590184457258753315629865367257118187069219580960392121436862863907595083577613207990681150800687293871473155661472611401602871921095196519146878110902171224884882778570038935705488542683237243478631048809000298046673683861550253773154502760702918200487554978537657551326138806588313290690759946426899468351942349928316607084863426474925225016341084197027182104901867480408866823827420934991216718140518180749763543515499604775484597165483227475987899555379447320397150170775357098557386334346192933471457689302638783618186855244561378507556812078993317977456005462985271112328439498238125525592573194665669571163847892506014148372836735557912098384889307707240815670169703526221641393728307289536101398856673054079519564102956218845359797339456002983958818139023239436657502353678731751102239874367352349691824758855706780380220586044525548296329894884076688214652185808849248482060732623714228352787915931749016088428171963105898025649765862441872898537094674638671036805008246759074780815592898626408445000653100528521764840479636526727367666255604603452946115648114269761170646192524747033239477183424517807986052788099358772928417687218509709693782351394993946553248919847806102879202834816234050448205441767331345553854255341722387056583441803379121136341995558827130987356153132362534342883950809181970785268431494686455215516517982232728283390732188878878119157946852499476178518915913926154619466598648228294839252227577038084781095027944512343825885632409582686094064349199042595521719554439924970112015586833954563433829061858492145719650201346845846010790403549881382498280059240523663371220126182994460579419010432255031808541935138098196842078184628088646469052113678181982729976125575417967622356738765550690762640198105069787187233854575573785768009281635338616011789177745695163690916334224127782328800752314499720378613692589067468411938340726165015428536822407539510977365632783136169934628)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [250273620558495683493514763,26122913731888301887068,2179001770810855476200010042978,2416724941175538743136236752575,4512038065961032859855583018101789754096416863621952753363,19482031767178800025353,227297536119247087384547083,1408198270942591072026456040303546862244670227014113737555700155427407141406166883,48235263703332458374488178221816482599675437305713,14929101427913553304011927957819309,2480522451259863902475212788675413594510948595529270111187691259744222,2965896930532900048729664048454355272965706193815207163479630463553529,103025880053405860488183296983315664895]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 10435342830147822073351711085343930929806888509298191584791681867458174588357565796619900555767302706576465443675453728821160489005497414337112077885476913267787208748102407733465602638525683512843392778678235813123374357065681234559068345619939675901943901308710608660273362046806678991204064661262124512911806947810373288147573804615203429880237173859965376127712107402392085049809561253868733647585742704149650190079963843432100120126402584306203748279043456385555834703180391105290734959295627470000848342840560271673554973013509226383396438323922186319653267697127401768295631858693082383687965300907212748734109044630905238164205858093733217136349928102183404719753141410029851352508288194021190775287606076309345444820419807609057165160302684237439649113227170369057601281850443513754981876201447267631007620999862315726104629098053203812127830288471712227069490381865756937484987232102710184837239559293388020847680253618231136069965885526362382386744354045919833094586970104751067316254235196197161290523406821434993963693382204143721035122189814589184271245174514953917036116165330385316497159112931724660859863700154605813725760784281963511565275212075397831766443573509462557522785375029235281554091095909682760920127415452204312489896273186724985558616438622046738559079852721903955291560384971689294284442444368063966517149613826317211642575379234887644530058408138201597423558652139959214193120856621165373952211605377695948939016227959281384725573256431989617733684271993689618881506501059246238595097071978727486848188404402436530524109700922209161291323982748894743226990939044352708978636464098788615235242009703270235905539252383887060958251669695939518983389185698952100537984455769392742270924406749106834461688103561321257249430696721860685748353450373150970907828459021273935090911462930345567337115201294079917988583976816655147301425590370572384379573780116465198690517748689892232198187843509821808414458148526543088719073284433680197804229224978730829036559428505174015785454259078576698315854491187352801459686568021945752549934442746023373861450261057145314495308912979806398936275847894401528864924441782995222820978763297250139575061575116541263554002971025659755830858730231693691915303640064649525256928884917651261551985970737290866022514955468853781449725385760908499943209818637765890019683513365859969686542773264202068423213824130958455085062503556823138862101770608700333736574674662083657067558830279728857430268590869842611683488782625397788400463125004596645228670425001654739260639516413042973156322809875883143651768758771929555959668685167340998540164458469012787104708895932658184554546054451333900796328322355647025580181171435343020454327064694458815546450858311691221463743712701122139104545862388626385142199115510340120525545723894316243416292924328536226411855959124830344745556582281)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20320898259561205747645380513491978566980284870142869320642312086116290681,15416493375809273989673173392969983,101555229588330609163981227,696981374021653698172928871821921461391868,309391820274940520245074169229411204849163015665766025247108551167]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1459404737437334004785727595236419810704231135054687872432241652961276747871556231628691558816407545850534810130821776033868616970237650449914048890682582091657802882179266857742818332999324996933094483201447460857051550104823375564398204450218452438218943194534607792126870848324601612118179155563383528953051516984478705628789912696980371994556880148252369805942283820801503798914240579405549340244196432264717949212534859108673661697229830216713945233540600163865709770221360116959007978634468903226856776086408635694910837574909861661556255287867100232358201345884482044206546319406766582534200780133948004888104800265186649581415972585434622592815942094656022503485070024053122524471203467551603421675771959110536516842213128696344563097744156133996703565053963656597237986858923429644430675882434513076540262203283482875975118623673331242577056664532667802009159667980325982552950358283949051238199997602721845274352574557532021208200261244802743804332067083993642015951536596429934517088532590950778256370288076518617565170318117296886460358814013626342077591301769904023595219582693281123363484570939751037073547037900387369652633813703848820482920991826144427200287021071009583616692297337757799030354365321282077982709934281389281332629111722809237897713916748645624470626340960706559097520890763158969747915410696260505203753020204976666000877416546654761269729661977959997413880048662620774892675362420723990563622015295838719201901894899618833943962922640709045842261287416875940831856613554449275415538997337250960115369552586026184804930164218923188507735200974842617622857731946766424537517847185072948596864242056025587779701879734586607261798925930949062421772049561917673699554856560605478795559180799622857189306508595188786196372444375210494431419887258909525242147548579124558031955074876140327814318684234748548262278661482383728803541144502852273699780609019354043794858237343266039248546747930621189209327188473818709113120535372344806577838423986465758809387924047212191746907141624357206531413026018574070208156610042602767531305222781904812005467201054503485573567450393553301413918479924429426944163320993095455483312166269158539457052413670412235405422917908689562757981990761240775322365213869892862072572284938335026502235446868048535497843632166297778777020069921407907571875316148035460405152035564663889326136432467233918544639493018291228454226010269459337150917362959418199225696992613283896558416463298926464314560286199067734977802574519545952567562778438588670681902247378381835310367508721006150611048949268244325927620450699658294641981927965878138822709519335111955659454409941454344940804619879658440186187687507892442632216408304886881294241742733196817655731255900707820255412928876169979017102704827012119528742695934371499456887978001362629931400803286790066730854790890461770)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [4512014115236103819390110721598269388767391829620861358593,1881855053772030354344215728833,36962542276566819625271734883632558450718804206815037614379822,2480522451058996611023147888147179104417525230753142102017764468642607,28558900489821163023960917016105780,2188925842863928054217504740150,302796141625534849450753702238001422891462888527196084617838252885,1862077030608663110708699845463,295009779274655323624330072,6275211610921928158116263077948104784004761540273105651670755422894537751420107981129080797320036,309516889110017677432476517,261155132914114527249060710,138850862906761174697720184060935436273289209336680,302796141625546822072166716994707347477612498841953580120466183027,45719648326881958802301410749511795544172237910551590353136658526564176887,83364423095975164312975952847490960359582037884837595569509375]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 4302340848716230825720326025370205507239390055712312850105671076350739947483845202731311920505946296209561773479934236196343942061063232473922111577168535523194086480271296464271921896696217374754340662984507232712192086679646202015877889887163716802201489082827784474118876059351755391250457206999593560572238155614899509970683224028272826125185576256660355334674728141983802729725151879663408093573016432197050893206559289425898439769931749779484354351520463141947289774991697738222023864823291192823240460418464859429196225905773973906568133582876054749027987280209612141106834027395095971276963907386266557642864492694578638474895425880963445509691281883601297711074625037842482267837080991543059878071713832733234019106412328217395163687678894915684540212936548309820015259143120885775990606795812258137460692684889040176793097345209518712362588950172382098533692666042895031938518089316369061130934339122488069389542481600857845390011819785601246704057929158862393314768053202708015451185447509838574132710983438048505177680409586972542201263844020026059245336913922973183741432137143958719799212386764702945559540554710321420337865073521075117867726527658479108519150423708534597827109531072200298140613139410398717056493397033839299574133849319795525168883161369003241620119826168612645353111292712032725731235162661657061359454520082213064181813713313041607491568260225712834239937515314907359911824698992706767365218826954826415015477820440896695213167181724685916708618325166590744980469832373066400040787249747828012460740210681454842638483320640005067034805355492201032054084193041405122375600324498805127875421721838751247478490387554669636310120636710603425041770621433874332722071131491967262938791501901470625517643872776586100510335805595912992556592221027660676820291456296033099615108478761126292134776455492375109321441917238788807995889374049957779413339410920233751239562777605706458112975095854824192242258263569336918646193142238379269035042998151226737865913386261029096416443843994994837768389642300641984292994701479656541413264601795121136803710917693647611096341432115520241111755968042671263813317538069362754494611507992940122131159852579562544020060867004954913193930669154550345569861036242103816218170122360561167733052495750638848153058416532478975178276677035639987822962787937635180831973654578027672033479719006108279834552175520771974039926936994325413875840771720205980052830891221438543948003898086870760561891860638943454806891150865919528427060226335273414603266560189270385349605922633982788543141451035361851416421159388112327376725039566584280071917641763386077545819662434385794362165010602675872102128088813100401497868208131956486096203187459596284616416114076312002983738797560751733970047356632411402108909678699001324253726800869267281110626142856759906516604099296)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [696982703574168036743981425088598362346508,1862074615857860480610784924685,2480527388577102976916915868007389294256957092409977190780237422974002,3783299521305122719465619838015,28558900489821163060016111441401034,28558900489821163078034907997394125,696981373615817339210677008224256149935367,4512014115236103775831973589186104365223038845963473442095,696981373615767816776353793599939138966862,1862084287411306759111644632400,233957190397734095791747765663678092625,28558900526089675608296515554825557,1862084287410189730055487116631,2060145019929407421476946597208,20320466887249490174750454302746796974549623498922355145314326351261914609,1881862310573683169057360008691,282921554708838226303342068,309521907597407550073165301,3387273556539072474077889091064,309519841453954113463637497,30506011840789780536712614140761595,309521317247553995839919613,3060294170850303987673142154750,3377240671421038765167847560703]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1166087017046063911348928118213802763606679279725471972725139251454277654332184402604936635530045341485871808954867900578805161311365184241656199682990585475920257162822042359739746728630791062472430978537452582449524347082967165648615696767955251624115598555838707667304790927304314494165584342855467289858884541921616818615561394839625108220704122161380668723507487918161118162119985367416965680809574074039320712837514187734450152560359864788644919163053326347472386130406392313352369446023938849728784525386421211606787706294433980419760735133415191400627413809412852158448473254919783025969134905516173976348990106961894527400305352820998307932141124049564800998023143224484138663566016067838322507337585721829669876248178758414218686505235016221044548803820327024560941407065148471438435854631647160972904632526613362948365129086445769130904055161162110034570322902549495944171130380078568995815434454309056142465832771521034919530608921249909167234975933666527897795236434083335869074980576932876636587353616444089753383481179207334067895405612677212545192758266023395628996758956917473780201064358718757588145141887779805128287522876219902556811033723801550545982987582222865862193669330914554851638727940233905830655402025823577713363910219515788504058699985418916155020474414873160730001382678746968037440254569993476839440700615279599013305550443169560191227751425134895748885548827441858260810776713445522248071006338894198873905115994161840606855349719188804782335243076396565186080458580606049529408831503376994833617501664353218339856557922138056541726492167273258001414922663424076821896169755277731807775220202076102474995212859420466643799427786263372273260682328519138788374889977529016794107952971787168452110211823046656678185989254288145839062968729688288254179087464626283456987521595380641617502278906213675264930235042740859110914023180788876969279004465873401841091089140135894459193101793487265351412676888033780161317774226575943330708123628301956663573522646416664713021746307254293468451502073987037297257454635166322318523649681946013004579419728542186068893522342530175301449874140847315790248914880397898821110731147878508728645180912733711669841671686346834172973913301932387956801957234930633491893140390217727390394221039972589448403513328524485765435629441293107431210163274405648430742794988049276149893464459679952259366143792002033210675670058894940621459829922464972170602425788757625643481081285346258763401988872215188552950174674036889731605514958718409322100847661358560711869584869276381094140166353917392176119638632735045964883544096027038092076211327028172425955577971923976080365335665457770519769861379824769727588618115264469189356453753596494775932240153443538038406128167889702979361976145276730192915456561201094608170974363025901127848527828896075706493814482442726453661600273888883861087193940451990110291957898146741497128325816086384605)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [658863765047480833564429114803056401864192,2436547709794907636436384306689,27586226269962689858565979925829125,28558900489821163023976308568282630,28272842459339361043610798094049466796078018882121886697414546261874759176,28272923431328422645759519907093150215820505631799297983086258063743047177,2535603468218554270910697526794,2198774960039219646396269221388,20771663597138697861373962836727315,34536322565486463112725,170159196122080137613480484889288037912,103975590020780489202357789,28558900526089675536221329330591263,2535598632220308038011507201568,3387157494051966757516339893793,17606389428134830858890051387446829,36454765969963087648303,2476148492572930182280358286896,2179035620733156281831045223986,866419994678836,9679155044045136116434819746128889754409293374,83086567571731045599917705295989593663,28558900518836120690575755157493319,3486193907448872413047189722696,2139382849275256179978232550987,261155132914114519732606540,19482031696802539787853,2139382847946568092348486047312,17526081796417994928203347501471315,128621778704027924550415979180253996353027427849816,13175087106140159388277014793796385056622117065877267265173128714543449167948530767461,1366659066207492733503746379576787187258982,2965903525205766396169305467221110524378257510246602615978434658489960,696981373615817339214071695524770775619177,253901430926938898808395371,1285044473919315515213890987942162798761585,9367750238351931961673881515684724932446988650798666110581,10304702164991478365028828407682678,2535569614457565370476894115447,30992789678531565876379088396998264,189988890851992720568318513735253080496505157177813690978042497106739157465756133040248446,2060145019929353439854069307008,114737691882038942499511123993601401563862595950212,36962517756638167020044188737953535686342523052083875320092293,3783443383182509027734415431304,231611346660230401128322070428974014421902772891519535393816779214193619818125,17039163276476479889332722964336480395108308622,3367337155829680722554127013519,2535528504486714880661361874576,2535530923518963604298142340755,37782931523471180519061,28188894899585663489687,170159196122080137612975870623984703128,5709671415985387095433842538950714818587940505,28558900489821163078034898870523546,940938405446855746217008322203,684572081108208568359296079838994090105018299501123965063030167215,18824235340775347997534425465771702,265995558306801545015482041,571738715348875719547525443117660445912095893777471165,2139382853850444941256790136512,17525824338735171113240961443452619,17526081856871222749514195301324492,5709671415985387095433838554381930699774809807,19797771156017880778713777266513616,2139382852374705366970240095953,128621779008942860494481291656733814726598719198934,5296855388284177784091175671045342779914559754549798393568,128620530134518711471289370543784583762366868346594,20771366353693719840076122569889518,309521021180690184077530864,20771326816993160454655685795010295,2139382853850444818098602661626,295012141034357510748788476,261155132806010533268444925,3763491271455481050865130690302,8631661474948665881919332286806226122509584748165840262916,2535603468217977810164298766085,309519841453951931620284166,18596551996449538070283,1181545458359063772907501782150618164254478,2535603466890064579184571406099,5709649635920062250831325753470316844272998165,28272842452745290582789692879663532201103101303839251339348318921502938902,34536232504480978458395,2535567194687464722361937254173,696978715159984231752868976417513757759265,691534197289090749130765407477906252158756,9817835193146799265425077967017766,646588792515158416256539111412832336231870604663084844,1862084279737208899713297307437,2535528505666423584736448108334,20771534832029731627527569276622640,170161468306633891232992272972762732337,195419471027896738100446915218956398968165903397055050709585889233445633578813,2139382853850444941243904972608,102314928117172765154336683786472114406683960825666,170158709324407545182366215014141843270,20771534851374907582130056791611209,1128483881385618805554069287878209042692444519894800213,5709649635920062369679614744314776324318189399,3114393153225817835764952772313813405112000729413157574506,2535528504486444453575875581803,182568018140783022021826413,15254885853956009137859212679921256947897882479,17525824338742845138919611322619761,3109858921119466429900986963826,2139382853850480939254598358899,43391839233058698472579952337772655545738810397926286260885365,20284588605422479766244762825152375,309521022099644417903712121,170160981271278016495393566037111691135,94768060288,143572607906006375960495949711672104836,143573175942223457783169224452635383685,34536322565478410049414,1339498958115557432478834268451795490363273,5709682301696517112872505862560488812534617999,28558890605644399850649522949904274,11419342833299028947884925535744638070156744595,268409573888073338362648473,1747775317240073450997332621598355612424096,302267762383839047575394209,85080896155065975563353879781588359083,205712377447717164823907555115361720384980824399489377733867657139,3451236855214764910699055229704615604910846573932431293275273245513652,5709649634589292663162301654604304740514420661,85080896363042316620249683705732290486,1916614522040920727313632339872769125570491,2535603468218554270909085996988,2535603468216824822681478059965,30506011840789780536712618435172286,3367452007324336988888010217407,6866346351972768839476850896023021729844276401777173747652,79295563531119517451325235313857910713824437917653,2535569614163210270363828639702,93546720629981966760006938847089824081539987691486,85080409565402373894641550811883788256,139261677474722914305545022826149263395224131272743666329115091385786912336954396074498028,27586226269962689858550582198556654,15879981794533840368576797056352653936840824817,16714448743360997212434284463806450,2371653599369012140606870326904538065286120180161701017705218486235613260809787387,579262401008245372901741861241998505870294859588670574427145525247]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2138823834875682878201749128389008320995757492352787016378416792025148772868319646383041077834129402652500494619248314423434273813032735685670115430053072682728299961674497635517502656475550286703088203542355056468250804475549251509780477181733371349432527363638252394954607133905459565152599638446377266817441327564631267342885916673815334287406823400927291904426760836263457167037711708293035856749620162114413840074187718892334692478274055399808251748662403441391541130647528141436543160647168275936860956055085309882933662118364617853690272916486651496303706511614271345936293674341726241562676067098594695959561970228490385456359412275127203535184988889198189745351049170576158884998923141784198874965557373600570918816621520571134065932239672557110503717754703943152862536145193515944499916050241041829845301402664668742292447705098715829409195649995312552007354354590387933768200683273230940957253413700355907092072555664372418629818340984633748285865424765588839828082687725871140987412123483335713284142509425841723254595623070741365285163354911398190894353562316174210593609015066314094159841688764797514098655832574658254505139635491251231141428657590722505474464390209658138219032659444673232277176932612416142663475411058387140051221677084173232996851646591993311617996569319653522741303576988620473518805171153486520785639882039470298094991559875849609903825888330561907423442472147811167446632641467307973266974924008345400740949035987337501599410415338035045402566242686585406369655575630135145268890007326775392766717549023560718883226436450358140002004797246671240015407070996078051081674192576425531171079832372760212852835022985175756093374819544341376977574388415057602841549693159417653181639485592535116101044829205162126642230709905751318588129235496064257444564646292468409999151921100821665246821627801429876282165411187176029732348586609947494593084680855805937458231358092401239022984041426575181893028927435778733671507775196389379379442476905909758871556244917065371245279646810840525166348289717537518530705258851258680288363589409670167841360010866874325033401913747907647691897746893272755669287072944277229744434180253885751348003271767178443678368911399914793827028605472094892083976020320456052959383835135554367868858021335621576858291717164086329460841722633938223555167083680840245462772681029195285524161186042591156920424012762818001037220530258459210491991370216307825853112330665353151052050210551290935373937127119445087609419803218090497134640840969530155518824266511927151019205242371358703808584063541654330265045280989013726004468243393826854299392632134965406011122255659960877762660131664328584916667582001799881383205482099488214076235105529118110164451815743001887095736596092822779937656010252799556492333602796766797126885268684308350015936607586251304302093645596157800164321908400945986630773574169202485575175479195218321306047800985787897115030666125973989288920765114421985899800976057713748901496953973859515127012786020721466041122253151070453019972791973116610065919353436413020782445811566354568714338239882793113992271413506935981067514245891839518039114398155695672207787044615897908526200683179720105111917472238530498698253206097974363829851112352703212735524355801827661195516623255108267202722883021310836534040444326829264461375456442741243778285319791453)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [175077207980393006250886363751266095386622482710353938511221312014729069089738382547376134,3404994014357116937,4305962470803560458,302798753488403912633412186273640492867182004645365432360559368203,319167042423459687065507852,14168612792238378768400,31879288692395890235410,362053189246341243006178966687102529212263034147758300208644413459,28927161102461859158036,295012729708867590521509909,31878297830102413662232,362047965545260754556635033824825456016772330906736686249860847641,36012007788691680155674,215211524550057768519096347,362047965030297349282766662792985494331071314839917612664686565404,22286135026951052515357,222460061701173509232547870,30505942510100885079628685863868447,295006827147074182463674400,295010368921936332549576738,2535567196311606924750318098469,265981981647278481251653675,302267466641313578116732972,297431761831604795537119277,261158970269229623964293166,253896560373899528607062063,1465890275609551053671992547376,227304325025471571130570801,215211523379097668630272052,1822460527368811834259684087861,2535513989996182022297066821686,1822460518218109837004176775223,2476039666224727578467227293752,268403669200385184256383033,413471373767621662277949498,309521315283707463119886395,1822397661159147686981005760572,222465965307826231103477821,3723985993964836027870440347710,3486193907448782356449415977023,3387146615047755792576671963200,2436527156283483226676721899585,3109852877228238113106425731138,2812711000025158366473415710787,3723985993964836065257055868996,3783375683778881983151152420933,10385831797357913579243797868075078,3248549315490802066600730974279,2548017761209410206640110601015146906418604497499709719344728498427980,3367459261470054914375728945229,3486192700884326153643471722574,28272869465360155701164651346588297400906593622279812472770996992236509263,3367459261470054914369285412944,2139414281789306021509197715537,376348697252217431826896550395133677961384184456141077139563016097403899402322,28559781940611000341638938524407891,85080409565408418375607106258709665876,9817835173803248191738478056167509,28558890586300848794992708804335702,27748544975167638985794910595897432,22717893338930337202840706654820441,28559227342262408222011327688759386,30831451421837139861937808240171099,126951497169979990430404704166650468444,213351235726747031175855210111131637853,696981374021653698173075923343752974620766,17525953113526168670173089348999263,696978715322273223978433265445834385414240,146889511369403379688679748809947764833,84415389731118311823644582324145379427,148219307371725046228104183661603018852,696981373615767781712782153834683137939557,658863766751341904067402171331178494744678,696982702843813124129501373055510598441063,166828499292906827820281540474875926632,85080734083962077540762162490191435881,30505942510102213317329964324640875,101465111529820258217677277781657243192129295357090984606338656952252519211187372632234092,15700900757927595275205235797941139492991424621,36962419632024393892022033548695069817627455266987662293522542,302804980373325420241331279558705128676459078662946231143297898630,28272033614853568422397982836553295271564047554747099655631267172719188134,30830500677841897176270915826800808,34536322565486464948394,855424878401708,148219145062924567862622381752575645874,111947929799,4169529558678970041954773588169,873017064446154,881813157468364,31879288685806070028494,186196418318654434160695503,40981432142719489379090052916162244109252056125401973416974545,211586223082941356891855059,379621450313938518376634580,2912019832972044987088941345661250451775593982153457231474163647437016,303472260372298475667937498,2476146051696853665834601437406,222456519457936985014425824,222464193483615634893592802,286547592640418585009412324,10142403268035936211623144842877157,2535582907033158461037272193255,10385792183276656951541931841313000,9817835193146799301453874985982186,10142353727461674522191672728606956,80427868191265313289900691250754902254,85080409565408418080531313656492644592,138850862906761174697720184060935436273287330289905,696981374102783336584288512222973991606514,2535598632218290407786259175667,10304424831359697510227923646306548,27666464563740175296339029747751157,1053679842546887887496870159776635170196754702405654780,64284387733541290009522179305273311974866540075550400120510719,28558900509164714133658722028542208,297428516934245581159389441,294996496538027540818057479,20771049508738785756103596741286168,51427338767647690805914857017035160892226357274117577949108517,2535528504485291532071268735368,149923331644471053466884536,2535528504485832034396907985337,166464491623430640947979821175166757404476202696622472426916412923014250158531,170161143659307871615044882826491812292,1400787575354006484746328449128897409374896015078358286823763269509463035313838583,309516889110017677432478200,15542952017737400652782045205342070881968822155981584724974777009139078085576613091839]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 49487403025251455625987210510927918929485855563188878888949382306653061442101595255877833587707470588881449242333931119924430055171583606962214922827835417431684366106554128543721109230520603132240812319708646061185411627586970820192352306717648043073073580063673977337340535922138530222956925548604397542580170789153736478127263562661804959415872504668132169199677553101898247600791907648876851386867313895041134195448978928803614741516221051736358864974344998087577190924320818226897879040692506349274458444176398051896526381660445942828849248285035076320056564119353560830180483533396043325633717383800204707545490854414036891152155402397613775044783723351362597838098913877037109422700329607735897550124582318675340609623312166355052383738041134695862605698757875096200315679678942208297316709257060659334770690409911458465045799063551420925485842289524228006177877591862084430000445069956054154494634953418614644204815511391624944803601726847356213735154242623896789322594021211357418571144275344414611454379182474802171307643191071688197742439534482568038531753720892793130321435499228715395732351445452040082432414234898439340231880439032816721891008042014642961287929113178271329695815033081165641409340208235394574655754112857503733089430782220385266722925676704284376438647723614844594357107269203602637173518720567872930323942867477289265452770691220524430980770425181327479227806781434768695756632521332541186092620466143096431812572586226509692751269066671607885361992851094429973257757603570007005095555990172533958495765722378418607703505577391225644790011795672672771231784803825933342661786445843968773068498056268234917576969326850972710249110293400125756998554720779847473126304993949550039711535417582193899079682258626516357455093928848205519002368678064332510875450118027081337391177794950164355224766318844184124637043659910314520765425246162486745167946716170407883151875813758158518904408953259551491785052587288631693879403714758883603536684424902910093683559636379222270751752255609156335668546799737947899524427234883723817849900275745137345787791615444199864560721347467273278504704933107355702497253763432448260744165551675753460774828707402755862247009821850207998119498737371130625077077763459406395660512049481252928385868632993429789929447616474549496402452452161520402398362682006460709647664254621115718071078236028779013585739645201365139743829740861977598379708283069964983352015949860452807029345168770956234038010469115882599307750531086636865642155646428271081822684768070133522465277162207495894028213921169186029401128901486603048380538279555724518938750244458622137489975405587148471653862412319739132791513691657445538849794077580516275703696886462897342153489426052210579248591215018509690050302501277896228727010209986210082205348338345204254033492043017596528831716992006795707094739468040206048366983969748414559284373052699375414838645067096559767978063108449363286448671104624642119960249485771003075848640666172940449498186767608446217211138098326341880414134916188662153948817266047521107291300450524340090271627279507476541271960704351544527526745100373042291504560803140753348936142114198818277713061736724830887933465202502090243520073021520562538207655461615247329488500368350933960365764142590921668230718661102806889361120269)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [309517479477894426268162569,9946829341247988720058309941968798556655376927,309521021757291680311761672,261155132806010539711159051,2480505994406117540803766978357944189121305804716368759852546784680906,10142403268033574217700783422233549,1822400080192243272074814446542,84416120086069619604328332739973503969,277154422952952317414041030264829402083,231608143818469252435484131458340315097996082510575595692350670624898184305663]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1425996604663563351088792717618274188092469884068671321917597288807534134806148838290001455526793837657186392039785480340171302920415299849504806881839594035909493775854538291296106916355513243639692246027486778151173823097567247560931517777836250834059127989629019518355010656085542592581430624295041205680019642564053190601262256620900604112720802320190420980473026845934166089845594474365959050959965680031004157400786227973732113256182424003831384687913447085461769736412792386045750317480076389965474562285847603919586399410429646929341866189954310365405962520447773798441989782745035499343752478092619144502158747190958139700714918300452648579997255407534601573424104676315188784858972846687459676214083409135342601884130169226632310898755780132481475687321706581029298429110374128972803303593339783724630222142915988166901328565765510707076210171696192093752844054063173249089357083047553616641339241004939878918189869685524898038927849231012124372425709915248842753515683531042270398206544773494179207561621158662057254037316307589325193339376419900196018545237024465462946356364781113278846553656957598109520547860132928687448325156101617161877614515206972790505908585865093941219643279111740208067003008268039968664579380883146739981932121989678649247419221351318469220924566981911565334709458518281061408052867062091592196387721122490424709452877015166273361076873493907706163780521737494544838411187061411765343376691398888448950624098144188687218169450516039513507135766468316170883372851706187718051680925242782632164792142497424199062667852390132979087558337794122346673048679261110729061863573312033581971509547329832201872390267279555915523405017572520129527633524821748609061395287632585186339979730243876157709939310461399325940338946485109222661338237057626327513375260627781240478177580291149348745575616645224667196105467110840406477222880369700965761173039254484165415131294652615233980625914486216166101061651217832528531147222561236737133733476815981426643412529412459673152096493282090338237810582528471673408044541042888180909386857587599151736774331776754179806005963794106114158479983051805717926090887873264121090872645931337575574481017613614648463173787582671625626286139104986806164110975354479912929248211807384417215551709039659494532533459015860395901360382282035896880052607758688006194023474484276739208852289489592572765912208769927503514615197270601404308739842151673422264732159436260707965621899288947719613680555493781808122923160427489753816172550295426945440543001822905441656193674310060024909341434679406567028616156864000757968345205765355806439235059442765808131466525986529308256112496866250488892626058421417307807248774718702556015323765538282912677840557949476223549433276423106819655076944116425818431130821605926601596049502970757497188377315732693148)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3451274713469884104344444931566883833946634011727086384206010376444958,33945450215193973840960,2535378580268996095571789667518,36453955102086224305388,84416120086069619604310258960319700234,1119215073272769220422869867867,1624356272192570948028753010142,1339496299578436233903888876517266375564767,696982702843496172789981111226475985133026,85080896402647935396644543494500572644,525619979148774,50222135156630678163843812707303224682740164808571477627297266,473909547334132221427899891,36962419632020008673399072231250822704400856159038075025415669,87048562294651248668106231,285334240503034133690637816,18600106526753744732702789841948696146155593211,112540800397312404282661918259339563138748317621759]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1337162558081098846371150918954964179624102804522000027591904145272061907698267094291057975223947017326312915992573958135203917117413109408639820144493190399761181658701058451060063167268366427573954803021821006862779844714189740563284819629152275550318426807805568185439422929604282752911396612857369078054121022499628890479148747494144694635268599248436768432822256001632287583218809962783302816149018674428620650333968304660780675508119981041314569272206759925872740834863037692403342138738455464094315942921541422267769646295312171581867727505563939430448520156385579545644530306776604015025960690381845717282452816407729304199173828616119172391699504185305449187276639336433908073572423607126376245505388939943539327860030870170585076591937611167116576649105382121557378022925560613214396559889537431217864052729701784305479885913984868533789013771716464954361232487397301766110747850294074844596214539783140011980014717689447544353640911889980194288441168636132062687366194333869915454533008863520619289406309197438794149055112103582377991299273430044852225768007102007781254378737105217877965312447583614921412918739416298911163194545446251527636498596411452275820877405850737153744703505980374379824802280948077501050924130018970151358838492882262612038639763474115757991787793202574716100222146217714744790163563164378329256328476434098253762553001902209661699764068068000431465768097101272612256196339070024565801782901320495631742751769203462188854513572612363389407563506154987612754058916979795632912313826044827331529339275732078680156832999211583149995630606477772075651261864918542055141238979998535962297685339102011091731569759442511063597533612671554738626034702576741958841479334592560779280734504087327850456486772421284270844189903606051975458879945943428658682844516631002247370273132076685253752646657889329141575401814264423485650496925079906016972402645592867175818758424693948748410075291620033551970146863690116866841169037790017854237913516580872547310812077756097529354386828098466736309140659111303952838938135445776912296472507570373615554967923727108994478585603023006020342459004515125284993628487773241981069341356190828621859519448752487658848266638108119086563182833405881473075232679624547970790670147061371671302185703884071118834591776048479286772884198923631352607410903888403411205089644924136538816681513968839251643659609553627444552103614477959074439535273517439476271126184635937656517932252259498763272393946736827238947771377686518243579910077722149816062584165259267495352100159482655462730515719232095514471538141431818007050232542992928015338730520345550379753917859920529313036688982418529996736198616319476987594380178038536715630815482052652734756719608099475233945323461926044004336774963539193140654515776982445250021271711407632465430222375858539739602399481186)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [38874410229083011891181971106650873895893056060891238231608153120040214021,822207278890552744608516969918603631156743,261155132878085723250515466,2060145016977928413664420322827,46773226782769946902737407996117850486037537250833,234619127048220928224491502469831613977,4129916686052077215054167694875,295010369642523277441130018,2753332193642307786440767528484,309521022099574049157307942,36962713916067396604823871018499599285347369523613319710564208,412262447948007033103245169,2480520804750602453781795370497773448589878362055086190993920573759358,2416614926417142660428587229056,308497683847713647577968526863920724877412068370326349158332088143346988933038,307599683934871591682972156157536486730448987910360649436340938480550978969527,2480520804750602453781795325896283051528632078983649645697197561798636,127329927444870967439751565113178843040537757890645877426973700648619189147886077126270975]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1581550608446885556610783948792423115801906350205317614692394858703338311984749704149623304766338225180173931906658281244663834273465991000045852556138838729739955616386755287918245497300745277478340860021331472823720144159847177147750036376088570608762046292576831258224635065505822175429560352007413713849769280035722625067956547645014320592580097312141679930876439619674490441011516984942534254086865175965215898965359459654224687483227329984547460925922085570946388521692863437738957257578956023524764559475080884416595291578824057375287568849768791617388831822058340806991061103208685960390807783720083567130980380200540293928244701592665449451221588788015826485020392365920139058924427544544331640173379869446091330800679886545728534074728793700864872185443146464459649512153820267958844525788240210707631095230607740876798837867931696858265218554787222495850227478268756639911965873797356663948906410165945226696065618679325904615108251687430092714688340642929110313636424874001283719425612094407642333581743308800467711706791284184507604879604515835834713682545171736935112538233916670883186347920226787423945479352779221067359787667831656485891092121653944307498490418275515219577089069270996219916203800592213309455487561492314182289799049149307030539562416064204938006055115795274977469031543798525773995494505097431612470730084837525980343289936914725689243215193866616127282472025926585021377188935788117906695875808886106805237393852042846179535949305046034866281360275101426231407483326917054249796175572521858731198653539183131194982571911423720917445390501495069615616079467622439437705771685233479678675360084238372180427939108621124973077342182831713347784732553368128075963799022968447835907228168636472878510060733109198665620800094311219065266887916825566296551394873831270688797635321475008041378621679353225260340513875350170021038149150870843476927708482709708968752230410210915544621485119550430711118213309116405042828016003129190899241397557437856737787305019989174720021433700850871618317014159666183902626095518496794376193342470847368595223718512786308004202938054881563744791976427037456528066361447511577693150482653165037027732379164758218203211173462154096686672828347062337544008847984132289633074805568691034351436481894014431987928186442672734363704850823333288450011449212241128288915272028429910200709974206423864720448465274754512248408029893946561942058205053897627623459044803164037771149745518095018151023718154509751915336071004940588805000859470301717665724785219386453354211949554087828057586268132133469668261538668019538851374126305683145729047956202056435652886281949600333635009794991946270692647776582403164948451819990551047907097022126716311389213354535547817602795235533709564552132018203155248714968569942314123391836335830289298332497728515179727985367225924915393608716307060600745216675451812)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1017766366024558415000062848292608636744288310999539751,4512014115236103775831973589186104365223056862561006182737,15255103678543313638742456420062008920461074770,3496097431895658515112119689557,696981373615817341632513648576593222721878,28272842459339361092674606126686983396124644664544638386201545622589727063,91546837337,5709622410006097034021933951089678672754008410,302798150665913058470908650612884620214469840495132629694237040994,2480520805755306545349479517615297290738930557917137848952837049344432,2480520804750872187972995178514636048815966311553009378534771776741862,2480520804750602453787641510895126388578844115623805510113550425055742,2535528505667036210634340262399]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 891518793015295657786573427788020482874125510401627391975880273265059588567335509724004205042404413679671287998453670773188455176215297564560944419382506460014960662101894416607841546049121598246330934311780833984816500103395002839209191034906391040014313766593767005598244557709632987762917486503958012369484663424499575224422768860857208983428480572784544450280565067351979811309963025468893116912774821774401558211023036803381782729351070105425183562205295292260892772235963357294468363222961981221874827085698309903751981387171786938981017426235665329266584304407211875251439133499870283075426857488984091890887893003071694248678788777345932806647817133575045198209949253460311176871387532335094131650920280410915275282980902679562636986977135096900917387338383127225899658495227320647600523220213444091743805941302091891815842710942434025071469089483229567255855694650778474406359088031641987083120542399070634233178053953831450913111438768102683590872480618675142751094221640263297354233946420532611207287420243073630947640834294472791515570408823947004554364072252909506405917110015718415392279867026176450175146626906117025262638267978244795042168967287323208843119975408761360630322586047587413025564996186434739934089350305048553040381517787200954717584421248348497581018095386681879871010154609526623948789272623018169429541012307734210985264921669249123080497647847928423628630261710183751863257067716098871304908429641513995843327322369436779449437292415605199242373897700600051902969836600730548728058371169172690608364370592757482174816873585205043039060030592430583576258596186956423688143353256802465859567202921874579146827027435755150593944204945814948353085017096219621767651366533918128196058390110450303658674495245659679019821719221562120579604510013992268818646811835752157048243049946597809116733273774043067569222650660152439068311293961577800186510214313774500396925430284617483158184847218982557246807530218792946770505126077356861378250935819355667059554116362880246381594579363671977374139675686022921590542081710708830254952997446497379955729560188654994088121121933478717454128111572927244461959511041004087378976450687956549776926716212515443623918012968905439091964268690371623771136607828879178605457976581418015692149199694250095875652909506787170773448002845574116730153835196471781600760888134034793558793512348745314098775573427179361387553403433104388659360205493425906483984492718987165579260975072285825137651779515180009462412580899038483228411940008922125248772206305165102730454893874856950178664872730021658024074913865555303900230940013461286975104700713895083618304163629994467152687125087772831042721235526430055146576539684753127284196342989406528086270519650846537179461908314208434968249513070101392405025313771045300761924148)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [36962419632024393178354623077137845923922549559247879908287023,696982703330798934589404045295049543508528,2139382853850444941245515850289,1181540805655400603724419197400188193628776,83086567571731045304679659947925955217,2198811229291168968606778942119,295005056475738919154770786,175072593667424425993710479358512447087124328367919590443049925688852829727628740211958701,20320426432516935325972233153933126622383292601894385257744087031055049727]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1907721200475420828305972592795443352024803095215136263525158711000144752011325359651627114183365594324027355039592363598456459098608648824185645449291945040854852481926181993208042993941349371467733699474510309950172692096923410764196910923931663474085438088282251574995654679162793114717823244542535332690177784222103479285528193960846923202564553758319099611243876809925996328888807362622807555407592527602805009297205278603082467293392031639909335269028087346355377148661969879191752922202905489689335060612599853533373528469480895221836707607759801967645468990057854316373961387179486252335499882296671023467473757563458986864633967212118903590763613133282164615779038343703475998232395784370834581342355752200555918813389438101516236727429962908944640152536387370479861801924356710025734352393391421870014977214828586999080639943012925319697726893431805886201835697242743585627538652215307743669412764556603248226040290107099674029775637976532009915763646391028194817871139815754324825619805243624913922869672599194553461302285306855002782392528678604460683443209384275279328579240717690852918319420694183717240017489043069340930446552729652790706093655342652355352963481170803655075597239177847814210083461361280993159993661922486016269889941606679130713578763468390021221533759297885500730519290923841412326787999626532008440231389589396964196574522965862638187597550777191048646317244033060279133501599958789861557519891107085134193309176808303657096045295595180485241724118934060614565742821441351560604321627456554827030254962532816605129461976029831185746608428823981869109371347588103626582613583830297558435236424407999539932988599854507097001341726717617516556832789329648394919296442902813653824313187192118361257064287675526971934830798471735571033755155681971540033832053257257810092908204792911893844817664937708522824573022764046424876287305218165707725045906239006737161575306779503469684488247021509970817643693031664928791475461832310218034583997648878467309148897213629038645831720645393750011154144820788535326521534226116851896474551556270688482183657821932724690518757416181278355979631368766133094763147127624739618108840905856971074761334170814631044404506859136104858177266740359039498906068594748019446431980003197277028950946006711896291824496911727329175269312395500496518927649694321455148545535947863334338398473784888912136885659540145363979494857112498723299230972089565240798214635325974087250105633084459671191250741908565154832290750152835697016755233702121724110385606886163074888919210650931286100920922651875525204566428492836810522874984849826281635364778363793139257358395497094063508364345846530422142433584100713251080584111028905586291268388947981515495001654625693779926858822808137273925381144513810177556330228431531996401016784340655502070691434353933216069321148072594017825921544)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [36012007784290412422201,302267465182120897683023061,4512014115236103819390110721598269388767608013398091425179,2911977042622014632594731082099946189715930468582750014794911246116271,295010368435477202705606075,302797146329635396601986436886576906987843264118261526443831256536,261158969836807070031832538,2297877869817215028660267410907,1208826540965893476169986700489417403688413,2480520805755306545346557227986259909365403779056345982536726541166052,295012731402225464567686630,2198845085706867772596064839146,253896265442083553451730421,295010368489570968790263286,357111451480978277967967273532390287432460229831962436020237428215,194653733985641593872082424,679643605020096220116319473169732150157003384573368086852507821567]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 328592935272955056932819551022119220412279418580392390119102205342256100979558510026278473834800139435520198520214106920054614795043306006308243324921861583187449216781514627908767368979318107610710456676992320880577174991956344174269884552207312008526548155373531151478237421748952028714544549833567780700237089427516725046498369766429544465776220683856832764362152951667253887048550182809235607344959078472368269686630097367937856650506971444985542830809784808889056962384966485879859799094554312179897848963164898961797426150759646656305655974170076528531552076934968647926002131207137746915950824291082972498330229410593969503142427306859772563527273806877889765705822313413292658447169010558603552651544182619137049695572790537653629912742740382827213469619232886042881919207765616277747941524408805741276344379747829194024084067461600078948183013832581874225011559236273994209405694356520995466148930405219357808998982340012497730900388894190320308339120763015126060125710346906462295727930349872404785311065049935555010374216705720848252252994384560294614719693479354027648043100548524686982485266893263924015271235658292910780641646397813676168984085025888203086420029220539934802723093546537106702029695419630319291674675538678060036336545526493510822319621491161335252283958800143961481155527969627799492174464542664117684220535982755223530286312456092248626741321640938407869482891534712608517127233458241647760179655169523129906236374651459748383088414380567706840652450168243748155773619009426192276064940260835430206835263783892452104559756125554738861093840617887878773159444720751465326054777306178684193365463744461837081852072826886049541547959198071521118973809988519463043926337627781896076238724154793167491468378519894866371109561707917932314327256940959416386031865355842365184463718033816596579773151611958855241201171275812922686782732245971497340219095051130523324227992772948038385302939899784294754768104782622843977794997041736595147635354259622345127492642119880752500847989083946942326475493459784085876708855682129594534958933364378739855928608376384933981688069705510057378524410297287983837731263660470240085683621885553875100644873953405728918224380224032601570152018535234266143891640270724048570368588301665546985468941432798504718924409860865619621361430178162470385577418004320360410422351604822659285027780831400698926443353992381003473647395171044813990028778608224826709564932913759551784678456195760070224940376706500810953058726108407661110824595523632615880783048331037214918471637180455631099397483114666095725806478266506231139659530146543839756578062216731697696631942527469647662087626746654102849550954999507514004010542866266226240474100989044752134705112596393811142187430968853155740299766753233677140856703134966441193148315227838242396868142594812522706432032340608895473425060)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2198847497065253061516075755194,2139382852078620761446905833152,11171205862145795964041551618979724547478476729033451331855965897700038394090789201687,4512029086494973098788053574662177545253760281349638776604,3289416289534003601780583641473775119100230414940168117024819377530655,148226447592084869775325148184008681248,17039175239502735727575826860631841,3289416289534003601780583017052909560242782451940056482870697210079012,696982703574168036743981461117401287386917,1808375730573814172460698016401446985888154606588154640077412758972796336962201394,2198842668742113467924157359925,1214271058674002740981753396306890189203261,2480520804750602453788737860152354622556668356267181423737540599801767,302797748931401993723339765122361534923819209944384194991144495023,2480505992196455103365988122168663249981300006929504778483368626415544,2476175074771934464191617198029,1363683447758875688439287731461299841961544148111681377064555792448255933249153013,309521022099433293952215030,5709682301695705549059457107399422056659052539,412148032711284481494179612903420462847255199034454276913726154333043263152917393339194865730524086200319]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 52465830658152564113366943783490076296434264319273560380902940093359525618033566324527582738146060127568042093104412704202683410342470567539918934589952422753382023613373999890970285746332478732354960053217368207163019976442482003586980991737360599058861416342149770652744892953658888170605986211771423758362687855838291977731823340408426474381870688257849696789989466280816316299614027800914292092378578635755635496838510092217168387471505273635597936241251422488122491528166019476319101508803362592874147188308618754497357808526975769471541527547030586325096957721426754546596707763657017129394229120514155247692902130552920347959423533386338514769547652889411244372449539429953768068071621605562379370783778713025831585213544429768833514928313180385422059372381628585859212474470469822057225267543103049174619713915158747481284338509362332364050952111537455997870505777260626993007365259346332547977569842833650582432954850991142189054671317375665871996829932671526004159917740726954963520712062888125244365501069220663735383392424681369201954833364510376477547473375629540364887550551200047004072080775251966420258857176567737738951573143256943812304019632009352766867027850204395692185887262349794857179943433862615292825385421702732778911222583664697524001692147446759929557770820009304567873104083569839161136587090023609440753566199337291434176227458009359932925272931286429839023498662135229074113698208724428148715110345112648872442450778315602527235571862299699503664075223544741726178729734257912165914971185229394313618907537574045475353713283658191830427281057636009363408015589182194040724367581963082918142660044516012593479641863311236194390231308290994305776456354400228825075336468141455112153800226319377689284532684474529709624930904196303103829399584494663752752399377436295892149923957314750837167364634648226277109059485966304105046533899942541787161550122175835731209308987572611022865388029154112746435863000465848892236505497666614044183957538506690334409217776902381895964253286682249049231595928221436733858065210489306083274524644995754511082739964296416005507516941131932811842514743201545785461468207062475594267031200370971809535917538822291698588253110243852820608425970021083545718101102184251992184163753523162883455007563690675880830989720056908094815719480601568902998010113710770198681450020786635522727886019982075051176378890620753652962189040898650824576034410130708905049154370041227852789802507835146443749877438942899199878130390631672186330382156585526279127524138077444760233389004997888259240351257778972504300004247657565606733393880499267924407289755395349950732545170101414789894672396954853352227146644486291409571116485316790835976163673161102729918290443985054334545298911540648557373169168533707106319623170581072926412150747345593134211105659165067109914836613260290847229084339043616292902594021912)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [309521020099808671120648325,20284727295819214663316008589945080,4512014115237352682899299919434257050646851197275591862571,4248764971648702724182182488393,4512014115236103803056557109393223142525626856673217276282,4583493729557234284983279004686891409023102008644408230593440124430717,19797771187438735099141446534195638,3451274713469687900012768543246127128188245741661801260393930749831632,232515751070059244240074514673083582358035601085257074329513635895321007942110,2534623713386716473324166363024668335139942475328899013742434821515233823249852905,261155133310233358740515306,20320453407276156599415589731060550668743085236544439293714385039331355118,28382461500453053453682764912121402018795558992761992622750064385460726266,11171287393346998464946341857424640145281407389948843068872609014188702751305417288189,1399384664331763071894324996761040815155711]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1484800602297710564449668908743359199437676760177224235339144964454395704730222518808620124559944292037347928537373971118545306691141772629114904479953290972055660041454596489624149885405730267341395855394870626635678554333544325647208113642290327255294395410034072251493689017958500667929260609468161281271743962066532970498567870523197455429807423814951183058596493132698112544224805552264561574904653234222330679445474718014146401667206406727325231752081345405857031434966580887833989894280917177859558184010036992552601402838157677536781798331080055316875492573178816929456556445872309951928762147600746664392639294990698813448767238649327134022879307400823577529502255928677662731902339652069233428717772808517846226773179578653233976791254598421876177719827160447163178313128398253725938539694673521789176760875822894018844421933397488678636527598747711831900395887546726007587140092880107528723117162305844490632351870839525001714902557685693976697664843678656254081165862142262365878377707553594108838177152041567662118223650796739943825468621657958564666633296066438422541350410852780579288551002761763962419027301564396178939370697814794840373213443988147051178805792285832841717711351393139910366688619211483729187686259034418315339156628040019368313188341223965216505484652491590997833660648601986555186133550586059916899526750906201014921182542329289674300831516579317374644678328857688262850178853852086705239872786693147928813652542889446833167608071489920454463355479431904455492966365933745666287163708069056189406158645020023803629089516464036982006498474466322339945188898628660153586869368702762063031285806764422090058469093876331439178821973982827620881126623139314526321616727187242757743101723568094153718650131604930581140641237922483409318340143974028599400593693675895334372025319777720306682795547912229603927972187807156926702791051186681482467898273998352339253593978422529068104957278157709258172167154208334443670802936329128431756432787671568290685177949337487635276852785983611669314724702992488529578788847024643536288193817396735701153014652491932480341241272345738600795752559672622467518624945172532191482656050938364530033779774764440729260500799540842633008431775378123514593605403819765634443534224937405618538651630967597582031646037944956049095610049451791743291994903897686521755077263453418923535815562243160699072571159353626096776628476456226118107952134411954387255648684633897890757017259909031846769750241147924099709414225740517209589395246503360307681203269452818264145882279978789443085552838002496294670869020788639973459648837682422274298439615349673752694552576288854601423238029762497031309564736884740356690195864491901650181825585397402355762403492040249017662097989085014213741276201859559443272180192932605315368585735918131234381290975079894262527173964119883451232270120032771184)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [302798150665913049701185137444905515699605016012183733321884690971,36962419632021104799627070408439475468025393389326011577330284,3451175969536907410613743240955631444968427936643648583706317555165822,36962419632024393981290348557266382568755296282208007814048403,3289416289534003568852585574107036290523874890663074290075256314325842,212686865177167964631685059965526797139,344686797851388784640984547520998202961090433087233848182203157944454051457885,199944035858814570590514840171333563117527745409580334339341325741166332144479,80753541307695784339667995365531928641143439158115,2476109800747425235229465275283,1525301725203140587904637496214,109919606734053974024452630224306156169184305458836824842912048159600636627040490458901414,14929319348884749020521912286866345,994165073276919556770138127919306177078782291833823386164395827922100653638164021794065279999]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1451662540758135411300039803797429312908130458640415794382094465271565883065983796408929329300919142165556731955887690685921277246957006520198650095193527645971889785067990492405224690571103726702261217778687443988342281142571406961428568107875190751353018567529579923008072990725237625025669304603899857871091984746224389127521158070410630748041861158638668181214129562292158314310446398637398608022512446245293611648517639192815093510107000505327115153639226894242410337502813223460093304003280034371199588256560368162992126175609734679219624710205944186558798848106169450940041923126168534732681348771222761782367269129558166957322951429201013359196085752962312843917391874980640606447326316597895258882354659437083527554022863588748778938375755788055312583416799665088136225561228298722591955667465745831659200412601218150178724296485227885489554945514158587678130817064043173701267508613753201112144788640072363815490504349292977297921223251052459835894889185521181639031551762870272460294564330816753162634408819440260672033420704510238724697856620378131171001914015158781975012288640590164271275384281199288067360879741827204716202631958995078660536141475489248632281748730486441909284730101881128713430073936100920891641520682860203844553247294956685795524831628468817630367403948471979128745918284870582358829935254006376614406841951098546626124237068519073053130427603711662949849386563669040736374913716051947643955016166740374123333688703044654720916293200128368833194980452732729007622582227596579751279688808058279930664423816826780865898921161817285719305505518866622493835207012390341985753665122566693403547584921797984922247113531301132752702235302699241824967939237664275286949871588967730766012113042644553127461251287558254962954312612489408291015416715135677101719526299100371299122343396016857427493475972348060708415480841554500586324616887199507777191450211794517389903431795730144314335161124943452208355786143728990963338592247449115422594176018301399741617406711029426467561613415877044128485290001502511150041921800284754573475412745877098293967637541845934888362945467632979114995195239726760257223781269505981388665877806310857591243519151595376982810394825821596228832462903027368592891807886687397164258975741983412086220912492193883496978258126812789149406656302264646986634194741113285784663995425699998432750920256071751019653008482742799661675735987171716896507236013067614101106761149548405834594852116205364590706375646651070144948706643943670664742055858402481720380645111793140741138952094369089210483768968959736770929875971445356061719548540828921320431932834053672405320423365357207139479183729401968057546192280413179251189922165543737946150137791080688630002739037596463311419121272570806710558390363383446507145004726053998539324489114808198)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2911977038203033135500301018602786202057126787737362258600342189435915,18554916981897254793003240806308420325017873443,649561485373487827235755832063880149168137998030138407,696981374102783342632902305183213308931264,36962419632020008673399072231250822704400856177059070604668171,696981373615767816776353883671931686546704,294996496465969952686632210,2480520804750602456774950723751462625071024899458033833270266001026325,27585225980556892053241351174417735,19797810741079603956450006169185682,696975389574500567317724646947443633352085,26946898243862557505711704633702993338039772885404249201994250286033989069,2179001769923538232430102605263,411425557040086957762224813641727839363716780134501346983256321511,52912481434162874694939849538384858100614267181786168854962325389876904484025792755111310044585704272319601765887]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 79870836849143517580238647975709683719969788642495490168185496661093635708173591337985067867653783874830060642473511022485750158988553061164305697246499354326640845152136238554666331043791289986368020083334651687541741159888791186515771458019334507722372147308420698608688393914042397278140375007123157842456338545739950571041209751587535952280733807156221948577034935009371303516344615498875749077029004313413390926077016195556933901790616175966738985910407576711238035534319013939311022957178876625533633892863906528857470616530663740773819191299612280186044533214897842367316013814055613389419588341170207370783145945441732010973595555734886151429962107196288692066283524044885475358250325733450589868008211297057092359237974163587728230260551394139031864743363693095364404043621546648794554190669156371766991030713740944658322112965426333758874117426181802352391211327363484347104788584782120764149488992335726643885972291856317995509285961619916404892137187374024300833681951917205187960373014008796813950013580188035724831302708709314987915801345551141067530143239747699615304839879501283311813486598831493849721103753364442749803950073603884550296434967568392925894543689023549335795035765096119357368322432086025484216788571934324714602671789020158309864782043650358813018927316500334677370013889960758934207619897274238295785243882093133465610828003187595815104316869980923487424661771497718888523778163328808021340552184031368194030753752334790037493394782891878284692100686571686299627125139623421229085981770647580089153123313008458496534443525128476106112890467977410567863088914822935405419695105409593965069660375093817708507523263917868661403768502945957693506410591313847685966607470406106082729108582014130753100109800406871245163207118833523542487642159448413628250770267009371167742270479258493337110952855552028771973299345595259928718956493328200771573148482200637610364148704784863962365891068683925699377497801806194173678940909996980218089439642103621483740345183482288830812452340452299368360441341363392407925671869219957193481320765021850723360545035291089774555252975277521704776380275477793311491075645387924290957071229049957981907330345611282597599082069788333913093262390360658287827630906564560624358816161917035819446306623277696910592065400434895146283959876810143988755531086268882314400643676454826205442878429737759071889867277053488317041368144102418796588976266852018251437262193744984620658840033225488670916738821701410916777330886903673227190877634704762047267180181080839366293325330056483379837436836968958149191886430399260631820294405917231691071769554800127009062685773040985674049474649353397831029352265718185425269659137810798068105853390925219590501664256925092530499642349739854874486199978079511554886467631392630978896378586328642067947143135148692421003107846100477231168989977396153487853183044804)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [250568889115125292805129062564370378392,2047282951019700642847627868058064464408224,3050424501787622185336264355558,302796141625460019470706912693405852597089742103267571448200752929,2480525743072447531097467253950273556214704602470092562256462841573168,3050435389646270299072333770575,302797949798657515865363823147764089409589705458945657701138886550,2608764128937799933267835547698940572502971308415189668572867164586547674394062760,2535528504338870500982441078698,5040518369665387975192694248401049290629771183,749715781305820786113521499457336433391964502980046805584432444519364904432581890803191181258,2561497730324773160347362874876286370371711683270436460248298590498767,1897360154932589776496702049233054173712211422749125653909557425340287408142970839,6394091073171638664533737103602919956855162125154959464183163475261974241972745793392278302247430085236163812743954968276388196278527278645638230006,366991712155043040427148333358991440169293969356587500754753613823]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 38659134225431972583444002395138926117014379102777516767694765218933783488643032817955487432581729851870854287977545094397096553102533196321415036451397639369723373480491996836758296466283406851919027732220255587680516139857203679902828357825880392653036414338061159374657480874683570940990275357937128095951939770338159403576981649717626742106807168329182909618630378102536546972650656447294876588120263226443779369382965668552160275035968547139982177701530207574495939690852230378482580493855044069638326443614531094160312914146081815341322546196786718212589053105726593994272522480946186893499591271782243824778868431310601443068742702829225470116570530462762225221790578895703202378873480601251378436491186351211171306157578516142027030382334955043397304788964750958023003713307360048610684804433063626844202432474018553387279830995394446518512349277464057820085458177766451313519061515525265622569564782406051111013260588744652843927543161504308729256097778420010646917972877777208672805165653888939304981378518758448615164848026541594745053027407825292647232365402581551735921148551809931704780513190114551208548979817088614136436119764735668320717045134840495442191838075467668628339026944543272783940647103946893320677214353717309971745667655026420266037375361081266504201678569581529680265783111486481300438804189828979316481914725193911244125539790636948548542004561890336293226465999636585702000103028593811463935010367866098943192767655943543816488147463042846199191695431138700995530612310377876455856666275809165656109104409902167764896154126660830110763718703994270677102911909792832286615742221316881877788671854089591654093856762131712428863332588274395577257237062054685243710273923778092954393080049528119841527599019082133563329550083113083112176576781454879689713767060752167164683366072576099896209324434267047893005686359095098310842742528431095984461297738517165670385357310380838794533099285975602441309935085137927077639810741437096097130235334721439010399367947381480898890553829223534369672455451844127636682733062572662160317515010491631900417119792935622961070699984068646542129160117266946781190587670278763572461024883312686818651383553482071357658014012612787919007528088512955857809258221086444713890485784416014000661811918039330428376070309090527789315480939429851081747543956186850003859811801255092954347565700616148469238154485681617057560413419075556931879851481074523534856540189230533000680349601853620166765035356140800271286511102505834449210532812792333876044339390139167258903899911035667944403912546981375668245633294176330603666160899556044875654212771691346452006600389472968776202683054893060230041641805312017505218977143014515131419917581421872919686984256943285920574578978723170112127002825716443315559935458314869137511872125766573881260328533688869821783418078856)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1881896164924625716232035135582,3921930668718287733072125718839,1881862310573575060661037986104,4512014115236103775831973589186104365223074883556585435449,85080896432358496339421605901240365373,213351479155282403686107757792408138050,696982703249649478249851419846925911847247,3783299521305104727055732306257,696982703574168036743981353024407523553677,2480524095759717069261693016916063503546674000653642732628997986251163,461828554846790351815930269,2480525742068111253431213068582884236093475062934903590882233444397494,1099418914305411901283685790135,146230577040490960002082851671205900733,1822392823094685987030558077377,2535528504338870500986199634370,1881891319775190943382195040709,18012919110896533277025251658592716,46773717464511158395077826821642942658937300349396,302797949798690452633422263002274908302730262640748188761938391509,15178731270362227027401928516975716784639366598751936906815272044831750814618820080094,11171294813994242902690758479778267007886559175184381406256932409494653824356646842876,28272748175226469179434982362377289991049424041710372222654011013465797119]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1563393368536675129170028782422261168330117664827895112781217758668862543908403860803359232778466543587622707519277879363117877799097785378438959346441257733652470270030417762826042476882058969280711923225952046025179353203121795777500647101063876773564901983837408278629417431302506165981761505722038461349576197840678795145475688322558108471941232518892174098115846236622162440081932878422032890182721508572396494159565921470853893867919431537420445081904993957840947212847809238924129622779337544853629180359132463934356544547152480697913853360346189729523924707753887153566843439783389585550161484578935866731061830695430040082163415814729771622962127644300312352876281713826902225237501664786219130290160319299190817228569925237548664291288948930869914172127216184859645062413686090969450728638174419854837976435967347794652144800632437442098183301691429205355369267990125605301069182812573817028082335843178183753405570748835955792516254385701425162226245103986452086830163280989156412369474681805390598592056527145237180025462029236423601448492444721478381976411657433995455430513183639131199929467153479036526065375731544739178125311986372350793496663792801927408422262202900241439353629741161431812217816386885647174368750683463604629825193881975809541190201738240905534125340105206820242174553641600918715930606180645224215389128509413882421154870588079555023599980250298751053404373976570896816255536803668383113530321546880596317274344918971481462376968511341441663808605077392118795887265427688252512017358498120644836554701016908449793101265255312241682740863775357865244477148739679669274339294984005761297969804862489700707206947978267480616326550482474077279033093726672391554743791321713476947091031879729432952995883635955029156766644297543548445346693333493486240357842030134579480912586950093757641040851103371010196429170486838669382177340597214313121406451750134886173756344156990615626004465764444047513991954692270398917788887736925051655103253268416097204434835632460591887483539811503327771180952710267152422297339113559603032751968244160171925613202195766738033157177906646377491751438902503871934217546662942815884921086748340696303847352181637954469039501278398937309045572654079125241632817132381641976345726256634164634869038290879268007123960915997669880134734647671798612183381390793275641382724872914001748151266175839762522964464398803584937110028548524793050229253875613704674531377128518938297604737487847150132796129557958899344138826057664303737388026243716316529935696322469743536036370288137375440887654234964897685793818416428737514725713748850734149553672551063684533453415689054075169643920216304170029562856897439110863092627415642126233515830124837164200681863744047248591036070722807211566682211730643586313001081884012396976899126550976829483807860752609441894724013818231940)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [28272936899792465096494473698638448577264892920033845334600890126120415744,1822400080191955041698662216318,20642754316529943859655221038879340948524833660657128688937723750173748156364621279876,28272087574239012295602823673025532666893877920742072149636156710785053317,302798552498548736991114876530014841441690415343743289548937294507,44394802400705186160362691484779271205574912490157507592483644,302798552400424119198634393263518088299411791849396875841658876782,30992789678531565876414268742562672,302798552621148380260385985198682603613715150033242419323625468895,2480525742871580275564728094098195568942508355946638117278699754025983]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 927226148853716196060700193509675936781328364950745534180908479812508856178047661032254396571030941344469979057323715832149832048632446788882791724301141313752737626544959410016870963362342079095907472160109182893174312313773755707745964083482353984844487448050917519701122246189058350958832963169244501057511999971536522331022937348836704220594967752795030569474172484349566680357924796714228933675128283440302786919119926717054927343496671219854093396493049634615401626059538971978332696062547949617429856716060349772877445573654608559649433726198336809972458273668548671125790629801530316254909387004892857337824296714732951364848050884185005239294005022235419899114556153379151017089734299509308746217028798736314150387385807416609339847762014126007045259010052393854237010331024359929712998247883562529315166323099486653354698488701944548077041555875009351431486490802845029116084935260371346700975757670801297737094817892528993091281146937208952766658027524806960412442433985819230977249999803906523578418640076761505116578298676593640797923772884315055548261184789051323704947159261498356173204717883151206356966562696204982634606238521132657110237173390108015632976180405509508113891776824710990561093314104205461641705395303084426858967519935878704441730535368614300876302217800092370566706453703057818807166759212609990062885187792421347572248639152346743764978656834902359576314088069675149651769871702558990384783256490565111605519128889168723469824008252793116800479107875875327668571527374416680728377809656403089903228785306507501241236193796761299050880839961036995942362365505361907408629332044712532321999324120266773346551934944812227299923311171557159018557224303510901094118468993822245569520719003584085313421500456703469622990902551337410412282809124106510408527265459749888819791922834979517486783777605634056274965399881966293884283649730680862568402206034614542233536645200009366812250435861332192816011488172544454005772661206956320789834806836845255649983990256916982958993044177975298874865576391482858899643625744519081350869002818084275421071953371996417502267779213836839847009843777562283201908573598233194048508033001806562936208802532892626384049689550129748107421710805910675794285472171804357122356569390933664691517284008097066681709640258490223062896692721436829360005985498935855359934881204117292593140106399729164985971385906123082486416992008856419647073760980795469355631238508084391707149856887959987277380001406176646712325007160202989468220862027552225324765012898111108386412284558636339544434486394724006055205568839067429424372285702970740899051791476701872942063663457844445783894793950702483183306876876122721465623401478731469279141859678544559089852841382864272103840460511867319474774331160122961884421376)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [36962713916067397363114543977156138324246991319681882141422691,36962713916067396604872873673502746465786328068480866063938842,170157816987490069197901438281520674084,20320466887250294011583477456807559838951873980294373772304546053646382591]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1266852815586796156711083056800852641558088760595571938274117157492639361558019514436481706396502743331676404137605692078935100651206680114246944007020297204088252404863767263306957229216457893370362612589529490690535500675746783540725549945044379239629104788081066672289996836735837665506834197329008473722355636143203918047482249569361334036666423315087682498903943153191265116219229740054970712457926776480615131337287451419899077397241889693523903232418884993775386091132138935373490419445487969862103172296444105562731423571459727147843367531279951442096440559385025408577462715175035331267110813647131261282317388412407734784971868408747447246381628270687003266760054498130885491349455776812787462973593577687172631909522316835687978745537079019901952685830325482527640374256941082937279598272812557964971911956720634974473232414559318795942785121989288849127853086320824216674669204220768323843294696473409750280849296173369640360578630126816290374397336157166658833672229052102314491721144353494308343763299645911870985604509577477720110296165619002092807626782841469368230791445290543008528509894904994731817648448588851013100518335420134112272372546228397098799068177846589916800802876206973542307594593081972869672328329517907031235459465415062034491001461530702715910253826693691130766447283798473847881142704460281864966055809566501851969704222804641885058229074741336845137933667135911831477651383307073545868574193877585959272589991159553203135804860490106550948501786816422941322358149586737388754902442634118977598525189889946835580047624766817095475006777771908859823584957012160603393430169960231410866614526766673511097306759675955242343141054193190078010434498720593913459175465151544850043763035048223334404761941518085021718839513365820708647928562893055977365048541562548944280648728046364243262526350188455502638262239702182197905002368309214082442705781480483320985768275190836312010114581381712505373657931904514725163026264651622587123557974173382754975018363951523110825295995133287322993421174490692143746666191271767144239639531608111878611728186109129813159894027636346780397446375451408801310390460903466345009586286129034611659873657054357863797516221663062941034942076788716934097814559579139909680810801714836935503988053362318016970176834443312399669972353753624313714892498462953619008540256008841980710941805480736194344195123062379681661298908911010529850744737264047723852764667687402043726990541435170670611643731880441787847845872618019195038358115499167218835522359983924769759943759184165129526310867926449927346266873991854255769816698680003120945876620874641932080679786123629399135611352127190747443292082934549666719130448366101369276194029083118253347354763429548750781788765929395830230510162374093331756339068)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [4512050038582445874612288942687939365887130066599551629115,2480505992196234418015946364255433846047697144960084993614293020112756,36962640368259538558227936721346625606283638903296694658988028,302798753488418883892772256298498494563938478790348221273541638143]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 82269723706213622026575525489873185395626905455771977073411651816983583531721155613260010750989896863916051942245432813688246723429148339246079697000433694099555252220520394396892220918948152749431530731224767232430198160484173491218518339325127240726137548237739324790938469659909361946921008057750343735316860798785262391871208856885878750425365705727492554243919123370871541847418253600898770435793258755445140738075781395347843069945227026025492438458623724608112976730342313572744377226011551367284041297591813187418378933330785849688807923578725229646007506261328507678393408851727678561642456824511198009201526227781083870672433592864238463987358248296665650360019420990286748348209412779870097891903405858475126213831725893193535526002976244816183838429721417000435512204453438096828798042638073032123326708743344303667964971459490894725574414256022303320896981430513651231785681936518268902563694753918843514309647411468485290385892278037764261103213081679058328181862382049350379619666574227086997697994797142455053247514945599034659706040107427349260731212564832162778111190071240650632807553997407100505151034657854314877923896350280293708287337811189768103021517045473336749809614370324042406468169822900717602508583418860850897642571018212465558752655939817394372805557839086801600265450238586981205150027973961169974632142238174656330245124921432626015125781842964631934376251795688466594805391056259728697586121877936388325146857971549253655033107239613143255505444834428024162575419340972191005613419973836180317616057690397687122619393308650801266422390227060563954189221265445435331235085374864613172844374423298051685643545672669871727259172467685335344243393767979515763780475443278793368793319898357629536183640011292561087458193809420738672479240940815970135964339525183549407569821117900235172688924090584666136426593052671066220469587337342008418083856015857378434053137069110408495536257625368359290739618334137616451957487619698209046814761976498963141736484720019529933549508062007177300014448583794667345218155878138825794676541946943014388460583577936712509762023102928144281094917108578275947975359086629429252595314960270287771133242377608570330925246825617331787383114131952283481772558690361842089093495940920365613092024109068082968015682410138837888230464211926904520459573258423294784282360515079888985789938250591441446188295608840438180237839961641842168438548126166638959890665449765084989244502972659296721178578488625100736866268234493986614082778602882914590140527221738295182635516441295757551640133567770407805453232623859207903139117281036081356102872842828015491606503643520325898008791007019905332316143844228206479471062821514098823801770061890790238342859301150440586410642401118887591857449372325631111192401235606063130430804440339645)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [550782973051282199198238963523694380520390482515654865,550782973051282199198238963523694380520383885445888210,550782973051282204515394375195101243746045897120086227,550784800597530895848151071125754094879609406391515348,550782973051434653674230947196564581377789449839507669,550782973051282202521552381517727434390335306699569366,550782973051282199198238963523694380520401477631932633,2911977043023749143650709641161451295291999010217003011055288538560821,550786262099168226751069274810586811162629062324058581,733390295796793897334462717943449181416745328057973207,36962689396138743598188355817140094988743573436940349346347487,302798351533204510536166099668884229711648735004628002684323428854,166465154298932886560565746473387300474559218361539126160693466291920118938111]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 31748102407421350261141723749360454888596162129015969954324879259419070484224083074688687484730388514232647220891361449552882541918989171841159269379513848437050932461365218707823068115562819012737033448097146580420423316346073956845441798556401507333220168266513435669121676217989186748476165852457690278295742798426100547666889428942928072287863521062455416792554714331070163188699062957193932839848770159657592179725690548719601378945837399903459943311322130318792720760441436021207145419306534102691929448607518951481530596791901855609343598287909575826450538401465960840916232496435014258469823894262900355035737445229171588208317382942416397395334561209806167965375252538839690492249725934685594634313665519743852718954617775591969585199769129173419199001015720277775242518519007729026800593113899210540159936318857989786538584496399494593782138539031138866716204704278387900434405056978403472382250474294953398535373114115951967183892439480717944500315013480230929891501455319242682245577307003224564722551153359321739962422349093407046520496888916421927182203135104510774233971045192337844834687981055645864495896306405493988677049483822330861538362431146674566088328501613549904704717504956457039931303140062726716333087991355218584132103731332996171319456605401759387146320666532290207868573393600957687698382551332417655863227051936033219301510316557078239296612421806579902300873493655427618589091801814860968651819442954524468633697341259008163001200431065507438447696045750645426671372277374974835242354843121243479111823367437521299713681800287540667530379106755096107975895695030854318800459036490415533486233501848679490796353004889002689967108789275176734304339870916151389232063790402523881952262094680998048114697963029846070760636916954563982311430578193391428573696658245502010864319794128716994188562277900675598412349562197289910471577816138954796530474326858135105983334217860224298940614913319312620637355560052401843481614052755566960437458046390209090671546196374781651969344020928683990314867674125529727856542232698487298626758842423214730262276319845474669844454541958758358186391211706582023993346710982924953425136195486904113468660953352077763406769444319871076991439153064711406503521122440149094154895799160932575296012743959389017511296541435027145047904784393781735650462178816839858447310856115327072041434945983223545305870174862726288094216475896244828698873784988373530454348287369873779892326148167825337779597823391218588898272954795160473185034344941122934686379622790583926254856394929624147551408573752855487460803851096360301374791958228231994892940490756199423099674066421851845998014175952119565548194965861464191779441223755434845856435345832916737309467838535594831998540138283005834154808306859390157388745084815556787490821300923662471276)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [67234249640049096581816279727013474184615294335682]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 195 s53 31232 (Replay.Compact.unpack 195 31232 3925250975586789796948199227418581411627504985859987433575789715446069203589709391035258769140049426751631749869943922270060576063626962035526997078749470679359271378102159725632722096897239889327375650555116797673066718166402711448388475343045760458891894675015100892456431887010461729974439009762267557294831085413544873158331334851579739585873211949327078241281219572536748191103654837923562459082823573060082032071130097527745902175515017788038129018763339835549045087483375646589809548899731499441082953555616132135569605352040420228604899770513801383511763566580623549770829414198061166441638954337265030026658397519680271582761254076307410257130775581098461713248342224225496407600052925895211739070442727446954047907327765817300685951208544768102425337339657868974143483038577528526941831239560631687252018035257175123953230968294886961552273681743260678567798166466374960616147660029203412251259204337479030668037176645490718234473240723667569243968241824555095503020197095081199171724033804831592186848492773108327589499078004645581513287666362328)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 24519928653854221733816631719442704931644809241396781056 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31426
  rw [show get s54 31426 = 24519928653854221733816631719442704931644809241396781056 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have bit11 : assign z 92 = false := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (24519928653854221733816631719442704931644809241396781056 : Nat).testBit i → i=13 ∨ i=18 ∨ i=40 ∨ i=44 ∨ i=47 ∨ i=49 ∨ i=53 ∨ i=56 ∨ i=68 ∨ i=101 ∨ i=116 ∨ i=184 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (24519928653854221733816631719442704931644809241396781056 : Nat) < 2^k := lt_of_lt_of_le (show (24519928653854221733816631719442704931644809241396781056 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (24519928653854221733816631719442704931644809241396781056 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=40 ∨ i.val=44 ∨ i.val=47 ∨ i.val=49 ∨ i.val=53 ∨ i.val=56 ∨ i.val=68 ∨ i.val=101 ∨ i.val=116 ∨ i.val=184 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
