import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
def a0 : List Nat := [39464374272,28589718409218,46181904453635,81366276542468,151735020720133,46182978195462,81367350284295,151736094461960,81369497767945,151738241945610,151742536912907,310099059052556,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,332092513292310,340888606314519,393665164447768,464033908625433,340889143185434,393665701318683,464034445496348,464035519238173,46981746718,49129230367,62014132256,49129426977,62014328866,62014591011,389272487235621,406864673280038,371679226531879,512417789546536,406866820894761,389272486318122,512419937161259,512422084644908,512417788629037,389274098044974,420060960624687,389274097127472,525614076891185,420060423622706,525613539889203,420060422705204,525617834987573,525613538971702,261699070038071,420063108370488,406868430917689,420062570451002,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,459650896138306,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,459651433074764,490438295785549,525622667874382,490437758652495,525622130741328,455251237245009,525626425970770,490437756817491,490441517404244,486042933760085,552014168559702,486042931925079,490440978436184,512434434576473,525629111111770,512434433658971,525628573192284,543220759236701,525630184984670,521231601340511,521231599505504,525629647851617,525629646016610,33021399139,31409672292,31408623717,33021464678,31947067495,31946543208,31945494633,33020809322,33020285035,33019236460,26577834093,26576785518,22281818223,66311590000,67385331825,65774129266,65773604979,65772556404,67385397365,66311000182,66310475895,66309427320,67384742009,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,274910391472256,266113224183937,266113223659650,266113222611075,274909317206148,274909316681861,274909315633286,257312835670151,257312834621576,257308539654281,556419732115594,547622564827275,547622564302988,547622563254413,556418657849486,556418657325199,556418656276624,538822176313489,538822175264914,538817880297619,279308438048916,266113760596117,266113759547542,560817778692247,547623101763736,547623101239449,547623100190874,560817241297051,560817240772764,560817239724189,543220759761054,543216463745183,279309511921824,274910926442657,279308972953762,560818852565155,556420268658852,556420268134565,556420267085990,560818315169959,560818314645672,560818313597097,552017925607594,3723878398533908750322635641004,295011697808224143180173493,398064284766395,398065358508225,468440545136839,2416735833167861125340178550985,468433028944079,130083280804198016664320581103066182614669075943647,3763492480381300689685440237792,16950504684325989337030410764894259761806741731,27585315141255268490995351576252644,36011917996005155180776,28883389355891336869634975299932393,345287726633199,30830778016307463190435649757548789,111413072118,102286266615,36750057930947762262267,113023029500,102285611261,99063206144,468434102685958,111950074119,102285480200,102286004489,111412809994,3773395998924552176819246731531,696981374102783361978077160749058582122764,101212262670,3733781917667420008022474756367,696978715322273238487904338121409338806545,236619865813851644096680911161841193237,32470161148251430588695,295005647095979992025796888,39191744797,297431763849446150641553694,19797820673622551787526058064613663,2416739461273719718727813075232,101210689825,33207976841616005435684,2828570663971066149,3733781915305948501027127824680,3763492480381300689685441286441,3763492480381300689674971222314,409051883999531,30506011840789485334709264214954285,30506972598331164416485742591906098,3909597323735077171,111412285750,3773395996563080669823899799863,309521907741522755330183480,2466237714718169757560147808569,2972668251002507579,2468265072334999869,3855294611787321662,114097164607,2828570663970148672,3109858921857390249244942471492,295012731510465797989470533,295011255230437562432753990,2179001770368223919152820293960,295005647204097169408266569,33207976830610420044108,2416685052970198506357725466957,39195906385,29517817253581004345682,29517817271173190390099,30107896891158669955412,30108185121534821667157,30108185147923100733782,3134852824983638360,3711348765417247066,26861305980577678692699,31583672463447323906396,31584104822205959606621,31584104822205691007326,32173968282603196322143,32174472690159777059168,32174472690159508328801,26566410312165588341090,33649960036470056161635,33650104151658132017508,4143711926126645606,3351060798986621288,4215751927441756522,4215778316257694060,129756600832365,129757137703278,402469848453487,411265941475696,398071264022897,411266478346610,402469310534003,411265403556212,27452034198080779260277,31289353326164871090550,33650536567599693697399,33650680691583862575480,3855534333513404794,4143764709665116540,4143782301851160958,4143782303461773696,4215848693592887682,191337842971011,472847183614340,481643276636549,468448598135174,481643813507463,472846644646280,481642737668489,32174977212080062009738,508035851194763,516831944216972,516832481087885,4215875087778288015,4576127838426468753,2047375332365407694500056957029581749096851,4486062474086584724,2436561010782828160068721873306,3763488852275532137509664199067,295012731618618168333963676,2416739460830457272853517996446,2535609505025620501427032953247,2535609505025602480425011155360,2386981745581888718978416480677,111411237286,102284431783,2179007820014908451136674861481,37635699906033354150315,20203696715578226576055978371223982,32027385062549857800624,2416692306082340262381890441649,2466271564641497293737410826675,2466271564641623431916009689524,2466271564641497324523736404405,301058541002038669656854968,2466271562427293443953771581885,3763492480381030438512956445119,459410703171527897864081857,393640733708739,3224852227480261061,547623098323398,3981650504696467911,251482546378110312668205512,272039746142385536235868619,113023685068,2416716486811801317281138250192,2416686261453242209024809800145,36750256177291491480018,309522645467146318597034454,23762234893601007636954,27894593875670116110814,1388496958548881500465190639003944322732514,2535609513438380711120369193443,20284846161028591721209543445680615,3405101791461773800,4233764126655844841,4630230433353634282,297428516934245611226206699,295010370129103360006689261,20771713134087215127826616226353646,309521907705489559727772143,110874169840,2535609509748563508814213517809,102284235250,2337513710559841927693408276981,301054999245190919690523126,658572012045118344520625787555227675419727280361771519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6014140419918725407355432780736492329888851139086274685452373580172864166187642322181570858875919066320131606892835054324261365980472531331738398434192367411042617496806050119700819934466027893501380611932215761033311378181967376257027659532805645048826585847850961770295762656111521487193055474748950893147899505165363637669102220998080150182806170391476576936182759050749438606575089202145452513801101536587094735009305600555549111266051115338364240492610831728419643981266904922833017603292322170172798486896430072828750139304127821282966167362841740503350975970799429262554921199349570900118948457799016914663285597640252060948500943136426225765120036313788900390411231843019944828442002553520529801029372227678674702809355990282865183337124851037683183868948718433329891644465814723113241867819154502783927598839307588269237357513113698856734736906629479490123620286599528846723974589199369564776501881744107263887834311107278950973521871216534976399720264766856223901894990795563287704731325308157895866326194261139655018426230263946567642847220404979197124462632477443620450702220775941159359743782451907178808052636746851778632179896715185041824056550078587371499362943330810219457343075107596116303562835208393956056251889960717318366370037109300560885488914143323897215893655570239324081462520192836226144104795309707954179131587535111754808443939152623798908758235316969909403421244293396352689690570995465341177437363436362566380784558398418477604179159272503084305204701517992978171005291410982416323007486868107803788761618749884658552241296997575769849219110558011898176943553044305807428186375527373332918026295679285508565505228043197171642457182900090576774660767497719948624970235915117225052067310253463641900220980276364188702533240372725761958902423991653210345946614761394554877390089035129474126255002123570862439420327468449407728801740741824348107058941724546894389682877067609911564896465235361298757979688422598106120536920047639421701011719051352645966312079863976081617411637740987441786228057438106696896381245992429289207244273632387303352900495956277769888456624678077165108754164151368182668697972715648489007951980245984304136474469406908062533818570829007466163301724260169258748495107962671574001515511133049391837219262439380252336739583567335404782571350710006200493540778556597045162129898579210334782279979948516173411316833897921223490654556864395189228647208091664597954177093978588991916975578838569900433333465238056198238199661939874102825201710711356807714147715609440637097381162183395186193917139087155596428939107297333061328415403674618749246181707643212081127219684351259548913776228679279443511297980113071052366482887078344223525096365621848089706941786080696846075239171664050305350366831438166606927196776134075102951960624503857598289485098724876145115485362781801872363794823385528275987201233164466753715801597530165627700612939620380360693349104245464752817198859211847093917440450109383537522513916022423091075478825131488578203618355684439945538273641051253759716388412700046174215031659780339514134037035528160139271103891616533955776189663096084877545635126182392220351756699204662259268000170866673292288466460811342169577660265504510809703641969894252966684928560400092465096213540918326754615738681009475478198984914050940838992525270719188062527252813431727749725977757041732468287577945238673861061038542360367487000280584633029218044030169631983328230900165857742304239566074787643098175612135209014805660249353735579786914090469610043691108936067094000232969343521827055266057041182194495209763959466559341854441203043827707258242930102240068636719686359946654474875205057540967981424768334682272686119107168385101038170798336107288806971958891652431930993011940132492202575352210438650112572819765489527467825868461629667041096135676702738337068025204391302815085124813277245858309079499385793408109417731774051224057206061730564884120747159235876329271931539680287388584774854696897290327257044159960383931985117068581087080628519024657869346071918300426699300843490804876529539155213333433863899453126090646622210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [80392091314101360415056021782787264165755021496832,309522350427347328759075329,309517775202462680950510082,2535609512109710710468713058820,37783526058004213338630,114095854087,3763562598521722343123494769160,112486945289,3733781919438559667069225144843,115169595917,169494257635361510844028435956245074446,2069153403604909313643881680776333404279311,33588908374265346747397268000870930,3773381491076774974126438879763,26612432974071876165585884099514906,101211869723,3535711512562530955135843832348,2416692303573204730794384953886,20771693319789193640304440762831393,261155133526665655663464994,95841587751,113021456936,309522350427347328489656873,111949287978,2047375332365407694500056957029581750145579,275167477691614204853775309866681635379,2900663432448315960,3477194569871135300,2466273990020326953752115188294,298635670749404501880967751,20771653708129330552812377542398600,302259202013680962824376985,308312096280054001072411377,4575870552166601458,3350953018120901370,1911588588438081488895001105147,1911588588438081488895001268988,2139403405146746744934171710307,1245244711414775735298701984378889510288628913199551445,301051014243997462827766742,27585552831790244359244673040815069,3621230590160049118,36750112053307322602464,295011697808224134318658529,2179001774795568617424694121442,1862087911827564296596084659177,3477194559135060973,308312834257920928134239215,3763488853161065929439659824114,301051014243997454774670323,1393962083753917242428111509763975620498427,82955899900,631625222361371146222838969051248666743806,113022505983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16718802335103782968551135908144937325224746070505841051765807251445385070983405997365735000651427037222657179047499808438166800869703075158802371337015708083667744055538759014204707673899555774618389936048266422934423510229064132403935791064743519802818832595771388885749272505023430436099369878985859346480513502053591721986020755110007026315785393751048928932306569057042332693254926152988154513047554879963574407598055684651141336090567115097544289037015522791501349341308384369193672508277442853767727934975019868499285720874335444020140887219928210877561253937719792417300384772158722970013942271545940737719435642680351948263152357905810959847166181520534419167366157663183152308428492803786064580157391185184096566403264420288123063897122149893753719539358704551205894118675665212766047303838012185658115503835631078700436055377875289848883005963962649251745473579790942938877067567213521686933695841352313145469731699918987121210488095020015548933213829875500891409664812295383113036228909273729030257056379332482878193106985607289494176422292935227312368585169950457716826222974597055343742751783828925809911042470925980793246469232674157174264987631475598551062252010287011603680517783450655826164578827267206478317264892496177462317124789584743068296447816700160804743347949826407661622170726872204549717427557617971645550716539701295623592723014367405910058613552811947538508209058511809023599395702142465175685196820944028519192978345526195396405878522233733435305967536112240562839343346026608033953981110673337985009402400909623320698075796026608610518407519905165521161030189813027423344075348068398758182509132019188166484709128207696070806339971849507468524470366407771961108181865529775137038447109414653346790750832922693236855745336541780942855736048240893961377787841867447260595115072177265323630597727336642955960209659141565614891327484366939755397217230346450894477966499849620539365076080629965996943492091267891840258588423261853518632858562522400910875962824414831719861900897419006295593124474215540590009197927308157515336037936576258325464194218346431623904480307226026755063056143084586428406688735213077507005163697664410951003141723424948966829189002998742352192171322407203241413045107887660169707254990064698224851205788540416104973426407621701748681120969050761575073886414085982903830805036858989510351064661280103124205316062258455860610475161785534175742087728774462708790574895180578819511985363070556439374889231688955019655845835350624747390617203003024403733695626567480399309797652168093834079522456174491316287721926066137528317251592700864513837512250408042105167184453991193694035570626882400046876580816965499963311516166725999447136407740648399796594004875839509815927465665245191755776163217411148638408559454623666450120946855541890964349020238099961645036908737605318175926296184252264573062330291443775026968437220819719303493013359524994540516098272964656204426668988164384536889785166757510472690902689796209581721596439369728847023089402500)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [91545834496,309522645737434884141356033,3377211657200935615718815568898,3909566521305732099,79295429557859628966097119335723319337217660687371,86177125389,3909566521306518542,3458898668467164175,13738353512688271525866665707454544426954265621,94768894998,309522350517476503427224599,3333000191993844761,4558164037853516826,2535607095586705378292838962203,111948764198,101211345959,309521021829358088429114408,261157642067684695001961520,111946929201,32027168942536247972917,20528264756611389824956225522439228,1176144145753431295097907438469287382357058,2812787166335804414872466625603,279293744178296237845058629,2505885650621626557101383455815,2505882025614262411804075496520,111947715657,116243076170,50825521785464261701623622491387283374699805339326483597890649,680641835962463888170527536750125757371483,543216461878364,268413411801764561581708381,268413411711560621195203678,305890702523649436389348447,538817878430816,2139417920077911419181570364515,2139414284149948771611616121956,1377628527707426860614413902442561497011304,680629206267975747251247172039073990055018,309522645665377284733539435,538809288496239,1822466579672259847426824639602,680641836124752875560683749268301346641013,301056917436268435808064631,1377628528437742168822289988157660675052667,27499590795084832010215737145301557517028957751388251136435583768510993556,114634429589,102283252886,2822658050524519784743469716631,696981374102783336583550101968687838139544,3367343204000553657863777162394,2179007815440115920856705537180,4053725690921358493,2228519372382433058706796975262,18256308046692092417754682300011683,2139419128709628192471013135526,1355828522015276652745439192563917984011444,3367337156567550485514051785910,2505891693922505007149987009720,143573906237714960561152654918059431098,7707929736560467126558210807469541,658863766751302283940482779332308317640168,309522350517476507723240937,35445652309694657936499046179505020690411905488369,2828601454055200242,2079929089491877701312470160885,393664624465398,5174273838200919420800919818104598201996023293,5174301060790273145395598459488403739417908735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 34379568424698276920606445526751211580496359145533488396117090646187186446322461622957112465796251336124151680776788094443809984381591500208613517072332850167634372139278836284798574243389297797690554162225707263401497323274065963186942176340170283162790857050122209631426941047501612252502955136493416437061052818677988749285441244027355655303771463468771424410204900649240290081985754616190061655209005047015649050581336613228991049259499063988032324528124968466562217823970276273123320468512143617483138984732382238673812334855988761496203996849278254390338066055830049795863729706239022974205328238268966298391871148896212992671555986327811615300002909256232713411087603774489474202205282891557008413660453348126243190883396144803791638014281581639596842066191806138162994777990629645568843247879912878402647574895672278698956814481104458207954954056872182834797753810579501888432295712083569225389400508309964248355608993410251765693376685210527271833889924452450660900342105779698461284873563576629963313694011637732563194258462452674246394000344805918348541230911544737159722642314152273109640071273772762150416115029809188442763411325892122103434327828651246281321978395464132581594070780459611161595170173444587255934062251855948858305296459647543593008631267136840408493341944273891797329494487910784304044456685927724286848517693860769217892228646543470633084286481155249780039430310120616803483396288662227148792899132600454059891985006737601051262623768480829353498328727767043606587791878693939517318934488812323201717383659323425267096396684012807807659951283089952402967880117928470135443823298470580931857888988499631429586593542350332381926400248843653260402186693387594040600905333020068132249564979765893252109252007562864764557763902362454378102401220989198082234316795832988334953789056481716334267482075156389717039972531606588464305824721784529656685574779358947181069575900614858825862461232435680033450596318607990187407684394727859121591134643204610807941354336495482912175888344429761924813597071066388705715517757418610172681840394015486617944375888548123801418234952406786102747832752600433150791832406324375118820337420118983432719255097326006775222899732613803207053060987883929304456336454336221114099721412284114775935507367641518923383649082396376117458737691618446409681559500561293163290867122568849984944901881247326054087495129379710620698719021070320414799596814857813680718127945422922663967124163257814621862694486386663263507508621451267444004662297803444429256751584704083750006907747253970806967733652402113099715656869873037915512441661327188951705113875695273762186299271107025760987808341708291603719259094961879904654961487207970474620002391240898904576595140391021356401902665882160116527152602997424403928959989494435366579604992646274619326055625636736513870159524284960527149930897329692952217235539249798274404318051166952709398440870880448718566727890633383993464762187092689915737674471571223910029469)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [833110269578391778974583257748692143576580,528174731168527041710248818772874065483270,103776251332241759998686127121452082000767243130380,411048357058066173695497752,32616942341947599754783,3477168178373072416,3477168178370844193,4630195248981480997,18256080245173125262425025298732583,101698030954393527706858301231164954152,94767060549,27585225974511820179247453560247955,18255753396360871402765121683363477,187014301446562664078606790176477714764380693773885131481529379046783520262670556204406443,2535609505025620494823517394604,272039746142106232361490141,115170383582,3981650504697386719,116241897184,4053699299419363079,305885389230775280165590795,137396408299465830804906770114369660721789988542223,2440168105330947048079276409702761176785897235512280092720144687863588,143573906237711330241378371768687761192,309521760131528172884662057,11285532906956231637428958987756595660571416366,16876836768374066806367159872395055,101693649607282624744357870314801239947,673538885160910845210970912489533541127965465553016731,2386991418316611182935186610077,3060260317385525874907511396254,90989450110206613217050088868615731601390410078119,11106990824445363494671626174796391288413034410,3367337155239348846021986359211,547622561388460,2466273985887391398776219408303,305894982708713084797327280,17526131408319174023817046709278644,23855333899560094468676204621025359779178183106794552887907937165995546593,2466273985887697643546584586215,4053730104537192424,229723652836768019916855275,82219102192493999659364072259911539739536486701049,9635081746327066922024047902713458559727835135]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 272455346204226202421876356544881924959987227937955569628158534414817076286025851022076097127920272245626305542535275518449056797460245826549778078607760786047423560365462068206201645466289385096810618444706108975462751669804095101882541844083150254086482936453935119177630513247185957905472582602773515719483834124403562904044458638074390131411269479097748538622318471570660584199116703181751471518854413166175279157429864472736559458048438707354237080643066948017676955864522903026309206567238274164708435403768075717645719391965245712499967267144337550915525589525491389415820864643049895874159118867986828722674819511735663116263726036894373113540363578788124158489025386278387889253029475799079439002573516315255907088025111368597226403521481130069667038183562830677058867351994137011353893958089932773354251890825852039248912430092571761889777587992962602768521586473404775001923674239792433250253890018211901640697811927451935616960753337824345733285577557728292471286591320268016538403107728911788900507582390194865882981015841345336212892606369887501309346579407297609776151328833471046563178945506188575552745039165891269544875404378548736877131049364669708967364356659001134708139465134382888084072755203917145043618024341631178118485151653039249501982303404787098910809427522374466261603012165718181177296810229649744755120996118912464136445910287971854371838518256209450032181542475751903375569379884685134633928286412497204612787398800509966884658311341986215248014079502386154510482720857450921934907055607549566758331540864545121917696075977458220867340329034834929265582658837833399307642629373739043080611308308682745043339700461816882248858495018231199028581704688881636276296409979053809718735679900730671280668987344678877361157280441287041639585093910443184510577741482831460494907337724446434419710947873150437545994952053238796133717831439840903582048652407801807410488581591661994191731716788261859257306909406775660555079075384702495253765616309600117086762129133038362628859563456431005588012717220307011411179979668316573929597476974247804080271943027436058643317912007363802495472224440236964567665621077412842473033681364698308226587590959595957937125821209782025421444330812468507135254357212439089048525652290124377244097842434640905899930287621011238741826446015244548322933726637095250245140652523214133054796000347542085298894796004681799857334051216114904167209517745120149006325460939674107079366878645914957884896202371841143402623033055292961002913574907963561448355005775975135918708873539467708516865889612742646215736951426802997380398678911942672940478213422683135238472956652921039567333683593654733811464034913627564979560669396417816972413338711930941190041444088593653617594580055583807305522494118961539984944829831298070452086171322801870403799673134176139156734396833718542926637972877870159396045487414684434380673327834508049517600909631624682392901794375779383245945150483104674849899044)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [61151628056168053934245693527026964481,64474698045630343616505211177727825922,2525703575124884535462131931217,261159709220025824889739346,295009779743183624014010451,102285088852,3377255188124370147898277369941,85080734143383198393100473984323557465,309522645737434879845341274,309521021829358072054552668,1881896164038803480619021932638,116241766495,37340551996459176794209,4269795122970204258,4269795122701572195,308309292032646041167403131,393664624662652,253897151210256208181926013,2079920626715974224237244029055,149555675657152117511441879351979448461,89160878097989621955873722949993244981464033007911,327668424644916,2525699940082239386080355621173,7870416807654798029927691596470591,1170671042015641919564943651725007028132234,45200380361210776541299313262430305430322151450557527621933501,272040779574428810957789630,91545704898,83083808856980755362601536536185280963,83083808856980756100471299484567345604,45200429266361112827647064802823267942475293485794381139417555,309522350427347328490183124,1225160094902656701037130306925262658476506,305885979526554850129713627,11285532917590380122261943217014055613738293726,370281917972332765378280807628806360037819453705222001777401272812,41525516543451018953058961357320377112271802092231504508501226328856762875,5983509191296348701567401718414811332182004303269680257535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 514044949009671360001494601679845821204501337783390300065734176193621108376911604492301233253146884208120888542376219524054440566751170483306529382143619008661556928241354159944014567782009567652111015472454681116552162335465807374293931174268426374749112858944472670270726769895960903841604818169287859255481518586753160574692737014758766900881617391970211566626990105508054968878772363343482174892324253456923788356343582525416454899753830293030217959248162828847044622431166337058763603762769683414365060368945470061322633495874139203537893406910475664262964261526877120051411487224011518030247833332572855420092815512355819187151837324846032235714416326008987179566146346687009559824361133529491079177402078824860805073257606364082563745207725299497900779139330784264998625794645368636460151933309292428847081228966039916948868359699133342637630916222698384087351631012610296718250346933254304040903492131290906590355452114901746784389351288975850635737398855103996433978681846221223579042498404146877525346694526429434074724707746876084260227149195805952732146404044285164499330508277539584279860810521101752739858618825261823288489732071601784820885436516793557230760996077400244993632759278195875179700481972191568193592735477520316376549309227462362961603581773804874958620830847730696478772971058986967249777893456445693964572744588234492208042863867329311199303901286845128894998492498034126360003800147074685410597115852231322598161908488411151027382210578154325819013346400260201724049514804356991577994480945597684281647639162331797877425679375341874337761384451645248459165418934716837362374192331977566962810687369277356351146751282954765350652437496530498078234753872579881750974976286626239788751236917197480963141523428828796669764726752997699409240394051436039176344176604380256454394186817066674641395197332519470131329878601502082064930947379970798641012654977574984847994754271423873413498641700745814938980771505791683717982723991685205766498192860345146780789555565158062450987053369606984513480087450164276937684081390567816312181092611238758346311024030630832406218384217042894944294275442432339655556892828649550856269438544615259491105497573477540200639107391323693302746221533149589042922163830494586223379700309731804772335739730245586869331978080832092476293116847795742266235388970717065581489713044948080827454836248084480022015038442959305669425544139553234403197600051333614202913302182488155138442504152831803221308637411424251937689079042933489899977567608590938673581220620338321286522294427675323180648837498333659245308215003238458761223363837596924377590378366809363189864287928093781124593454821453415284255911754864624467689078469811773505866761184588997601363888425917719350136637590229575337569216400279876620129768441111153427725153029721672764686141331388301043706179713615724045839210545721158967316866204068726062526833604303299257832594)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535602258555117275268959967745,3763488851832684163550658042371,276871759909884336913652288,24849198853464037762976280355316317930958475269021797975102287093833276081,2228519375481486008107172141752,9220166707252735801035119442904544923966622921579581708993,301054408372735064688073450,309522350427347330101254891,4486097655238761196,2466271568036058535243105213167,116242684657,301054408678979835053251315,2822658046391908618701372398324,99699807613605250935002159724380723971,19797543371422103634332423969348372,4035695882603043606,233350430457794278639737625,2069153413666262040848830257955353543187235,15659604967093457588579049094683429,301058836167914263832042278,301051014117890070554483495,301051014117843888650165032,301051013685478532941749033,2178993308330280545306609064747,20284875799048671740443613452081978,1225159429233894267728608712877960985713478,745377902017732390609997131144540583820864823575223140,165506411576917374084186690055894604648,2505891698054791874441326795625,115168156522,3763492480381408725489834433391,2466273990020489103136084237187,167501226145666956591578086739691314054,45200061467431305103594845578803645989449136972102274539461575,308313423688925805147921354,528181378687789020903040015663630402329547,59062779095587394122607829424180769657923332941863907317130552459518774299904157234529455545308814322,127330231038763851749219226897272401243604294347258329659433679023708873707026343623269375]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 819016264487501902852235325462606859681439836638149062907635650267683761412130507590811942918456713084164471350234092509333990481949897055586097763818752882216578068263162957655766753243476832084284046576948642548709287985222933434902006967381322395023228525946866707029270192053810790795128242236939075287212582699456910435998819558259930947113450231699968616365594724043203132596364866490176100720608128491488547441659761663801225162136115036866238836825426333479757490259473587689373193834217139806139535746914668481118634110411038631399042746856816109298023546828750770020526324792778971865959499544753418021337287319544071506287524184395481877162550017791310372195756593273949330717571247880696821901805090653448764530238426931205341180599137355223389018325762246946954949161220676117324296071522577003810056293914773970863602336516611484986426225140648827200510724214350109280706088101731951418045909628920438197726969984418854864690247113616977357200922040640316537376199076415767259900160734133697473321111294761467692137102194664621198458947367728817409870223943172089251964493826399496141905430717869451222143821799606817002538888404224173922907070123084547430567104996475656028575654685749548748633838389489701193971908994096890966467295910759361729532362704495914915230049665930682501119018116480053914947813333540006120882991787543021673722961977623383612976385146937323606515110758362732905582123789160644980569409814777457307030979586258437290138758514091480737579414451593914378143158676261552536682395806509309167184003448986685822241250173979648322183929034832580709324608479970204901279458545831066919729235901034283887411481585552913149156088293402782827384978636183825495921846972615757455691676741504386446192732110325225197629317034216808229864517699643675987931584876711866174045638470685502993184207037517694667491640823099619165359239258037962882896512927634143084786345656158464797276529377345161713464051609757384893341591726511305398848563986665774528679235591639218207239476598636243282234676357811250980084484490788704751335351698974321779521302611882079527880392365799886881111244364531975353953311461067890964867784096009613378058175016447407937373212410088211195282775301274808266167410000669626410603762365185898927727161917309215857127899390341979254011705712638837994521260059834608753255987576032966692354610519262627885051795860267435212370462676420796075251732294717774114099685289614465770993669136826101761047927981785456531813468151494567793176939556242197056772937272536967000634457778210304829255609619126934901446258316822584615083627729405080346855256159812018409564923847473659914231885346989539558189661829769723827721801610387352020747057296527357272295126030036570922820635889052521356234591961619042893649308810693088349198084827361131311405648696691948889894890614461082947319127726128709325244297374123862334857568631060285388244293)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466273985887697764501454625810,11107099720120176975757126215014334220005678106,742384746039769238539968084660934438083442932709989517,17282524576943847496705151156919456,23855145166766374873241207626127957218940512882407584427373567851098676391,93547211785441432194737451414709401635160091401409,295010370147111160102132930,409774027372537691974106437821995702823391574289539292587138620663,1355848462382493110697730643467762588065060,11107110603837383503385668898249786633925467431,90988111940226920554666521228037585231289181314349,6179683585938082478562044472495961191066606296566014844214,35569466286038946716984,114094939449,7707929736560467216630203354881394,2456345078130338049196224716161,1050894312021843893385176721890033802321290,745374613014534937157863426956999710262793690883169694,4323598591941189023,153468778915926693040931471309852608379039347252662,3098619493296414135,2525631025554398333770639777212,15254194488525728526929091183091134,133603073112015613494777429815270022595,37783417958417406107077,309521760077484981921521094,370274283398067776974452485628336341042141520293148462311182573013,23192577492786890487695853916587753642991986788503911352301959864906030591]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 710353736223437668464967534152707587612583138818440012817756690085790644347427010830686529302988993799901137651019210209500827574062476157246604001654653997025835873586566082134570885788112736922734124210255002096358977380129059160373594485705927423485691022258840078419202406703151102891069077519950098064452943275623604778026053769733638897433543634706513844941993517572864448272742129982406859013143223492429493914246856074884743604699245769686155146918918553924861152683536790314888889374399183760616562060566577195432504266880885625905578091657597123498730110147147464685904159058383913761563221175168847986724729651813047901703182377040158887036646827284871030987977678788788244840144666520257493668876733760360125658567487447157672559216296001560171565016226945656702032051129594325697217991526886074652433675105223361042525460770265716776549804526825284384893162340827741417686505610781899325927841229540284712794702012383558516896690999291035597493453009318276605652935054094685459935430791293143066039297507523530121598832042963379943311476648455698622525555411086090551208199252116548976182574703382039736434450653015070967411140734588778043565068994947760235310197454185236042391642335484644980299447133700686143062839065653700228733472169301145007309491151894130349410818866874307337693884675563780949734477416189993954376706563781414742092268770442597320072875787929567707324236338135821560958299573084683150278986947258247077664251472617556831597629423297070180785877057626185983678470899296394294681786321203829931268464926054308140296869619811734751611710556729790199685678312966322200966687671732977714429832158548761935562984468405053144881614373086714761462166804913105332495897153685536742141159822282936399071931713607173465250378757090843084831417301380614822211800426364718092632392427975995626076695568503270711455827256620105747653134380143726161021407437820669807984007833155875931050553923595231029702520995071023845722046860786956171913175658650406588476047051039314910927609252510208011576184955000411609468405863748772066255967951938638357000818765312109575757247626582123962865857471680434572612436230103408086592993525569077015584314806491562624960557155593385505626425899622290209322802263392314975170400862805910167255466712798913969781414150041621009541197848786808476335452531900422894236296207926961921001859797554195706838136919244333677412205090537160200381723346732169842083825223380179849697544861987641343622223162984186095395775951209776877716502443505805174134445628908387345420506958721076406341812028884684052935956279904277132049650077950610128285202100978805547628076620225214471528629229826405288440467881022730658183175145648461810621540392411861195916954124278939178535352927670560345235142988152201854211005904676454165959467555005966682317687343975526862396946576007671908167368580685254975752477216870433)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [23192577515828976167803343211942262224489841636953955338352479332127350274,261151148903849342881537541,272040188215647987469950472,301054408534926234663263754,1426221782360233415902503280323,229722176664692030702526148,2505862676308218940559023152838,2228553221272238479611954765512,2228553221272238479611954765514,1911565616928488776386426609355,4630248034129551052,3855518929074495183,18824215531317459691448955432083152,2228553221272202450814935801555,17525913461963341441844470649495254,78927913255230380716032310205893644699322022239966,5517516782851036925631941360497252756359489596547051953888,4125695326173929185,19797899898157845330518907764514532,261150558553991390600928997,3367302095947641991225313730278,3242734684593888999,222468621638926662837903080,2466248598445702087253022088938,4100212171067032228439365918443,15659842680596105442085650321678066,18256308055159443653868521228508917,1911606725867474842851360612087,3724034349964639044084047814394,9220166712734303719355570171628838591084468483827780329220,3260977809439727423,455778612383807453159628608,309521760131561166825889647,2505891698054629703074910248820,115708174197,2822658050524411645567264464758,261158970269176840963727223,2060181287704392399250813886341,5296906269002224516197221066009885183316497092315386781632,5517630544680196787009038300557633375609466371738486316994,3033349471225881102599052535025487064955043983768980858701726334984149,3763492480381354750471275683798,2535573240645719407059767664599,673538885160959845872619061727133154476644928345055198,4107557767329783775,2822658049934151910196073209824,2535607091896852215377641349089,305894982168248144163708898,3451282949230655974462780052916308992751872238804850822471547753734138,1393934831334342679594178916790825886982143]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1204799815151163203921543753953219431249861969161302352225346956166396552172005374224543655456402382601411924293724224687940777235509265330576718694734009136543094104664770282609344087598568784314438981728845569683760345725855203851782068971349313500300442941632772321730131146281110147841392121952019509999577721617169573325047053846431171259856158215332602978611849550112321335125710778579523429011543511559534178510624718360479202636088018579249393195234690054900896055883380611480258983085913841505667669559125111237592070801141131387966076131715730048505184962545181281237677329940953551865347297378019906173546116527521352748361707215181166859268948291507206876064468242685555556667658802545410557315635360577160731120414549248254621910033158461965243766427990351322019832216610713044571212142963079644284075798504372750822548606680940169487459145109054778770306776785066273335859578609908601828585327654116114091518850561620162082716688988653608616757106943689073233124824483389914617487650167701525997669378270375754914133797014990293065062636473110258717798294668319134146616808584535200543246898652482980848474162768426780431160458725509773331901500157670620690530799562632475065837414534031616144753807197995275695142726266721160999781617594994135434272150976780866927186405225867892555415815121467722771114527148509460432658270877250552347579897435882831499460919149798450853645755851550247300704866710918495837241544057937532686550058136704173381303332989820608335168110618946220651424081854139182934799059698889511039297905289862764745813318762550211605573157401208610176229562954006563552457166374958734394853235275566816538926643879192019236851765981426683790198956193522431726651421404425483766528801697701173493154358871104358453560564299230492103741511925432634933137858052115413833783417585323259399601877812071113080486375720139332033249691207668091167821215940262795443774372611657739203861526792570150029721591043064458102929029089983752748972805898999752220162768801298755447426649123200063853131726030014514163171410791549924677945697802856625799492166066052525545973237680073346214012154344212784570344005058404995265460158251761669609357855562858184774823804860991227861788293028180406471748780688663697155560681385861399673602550597740735721466081933144135466965650226833829254972296010209985760217789342811822112353214208551346916766934852981428528581479001830536316256383076035215114227016760275254824057610559582248737706689745242483584892400030134869952928510213209857104432537139190588451590350694386044717572838959764783568185014975230472769956901965842879958145991697314067986776629702069704927560454285331996081373649513969475624078913142888120298750503044910951219618361026065850686810774664796387333098635721153751223435008463442387564544426363896027639073240131917944858368377840902450614819302853606630166824067583595113767517038612328359378085060297853583290905734253639596966130497053236511461649761943781493620879409586875670565224863461547843325)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2466248598445701970702373593160,128285755728279132626363191233797267727,128284944194141589949274791971480510736,296213539789848903067771153,76513321234,538817876074772,25070296340731645169339422460748099,6179740458813511414964546282912144771305837330633981075780,4630261234711535949,3405119383649788238,14686049306118177408229581032956240,3050432971794649077610860650833,355459519760018198091404837607451751798348725869283860539295048185,261150558463892988567101949,194659638384998232057946623]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1086352700241231492882359371336506511142204756465547418823645879482668663642641998131316006034780229619623132327809716655613525093290615321536273398467896191590756254539023865006587801524351472647360660110497116133590668298707014390958598508300709420427726336470531224130281067435988241581448302089629647090849840765444469477479589474307315910383802217986452080162130539403465047433902232464405774718026130740311849930457070028957224015388504978141786318033751709887555187498082744533612330739263758501691809807631027527860549294353916846718091464721439660153179887777484718624446360572036190091317316733477069833234635923028671621117733253219607287542886534117570799673207629208092699852566829139602937788137630011725987975221291540977942913070643996915510472295843382335958312219146753806793433075025250599310031846533430688131641983929009857008994659972664897027074682963429914906712145897836206258959215990872496282931696623384772877143851447109418147622952223886632130460930618030938897850368624413552883943037586658875421406446397290326279924285066028185876100673057689337471561562193627104249043545572057358937186250364583884112318575773456732245551722277432894134433967213953193081271671416262251403405156323310467179904390268253517722338309917597575962609582100171805487182955675613548402949149396287921539466479684981755591941267005073566474121700780963811758041272073300389813472411352199610734221693330200099609310012356645997812221396681024839688115598364654395015605458387071687172494350184381777410228669081004372075510817932770504003820474530381424821662909058583952476222909253999784931702396423268649794409072661048973175608146847599236515073465257889842147262791951714578660184088287274730847643081526710268229060395617123148461276426764599493151670883758156612950084190030522616466718729766411609493576683906627241629079735264429765894810399197104592304080027893659617691111871374078030882754453890378846524815451240571259894320332596629141363441405066082132695922685847879569312336463166333380265668676093446548727404885708469531879688733283189683255140975520929424479807658481152173388123646723732352882082568956168466569036277802902490396501104014336316847892638505994942050555068127867232084633587216002219158203604767931082434600011403098686596457345293351571366129377417368399668636186977551167426377925462257435722429199544156432955426091384262438333085994191673316363699234721753627311453379476711342786092724210097012152774655913946775544731669526967809232358321119092291305975473439007927850648886485862931453935397080868867630369747378057654563376235934826142724580819495768263496878034738522323757338832395498972496529038425669884312044779545915962342026297536379941077665911855255568709215273671688381061967065336568273754462643861404272572092694208884697007714013418937926172851907643007802589911576111303615230811507019233470384740255065)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [17524942806946713225198703554503191,4486062470865822394,551988664083132,16307998230727612999761868477342614,305886717450398385488667558,463024981836416707673561390707022413449618861229834811730159058556931330185834691237250998514052715887329288254694372,3833490189872908595559095548350029512231925278537182046721317345386428445638211827497767199194909398208481650821965423615]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 69424138558311938420793040204099195728547185294263018804758202443368093017649532487407975015309334938475831151373457489185661603145296188719757912723249620300582315719277098684507611543232357907155125969950807852205453978521864654722043332907083381366185882579187229481432506052009566881196627508109773536267250376629217660902406087481635464240368403345599090733091983742835183649567410590786489992785759157692195245792347343913323440224659930431864980294852606752653476355203465876930237509414288315324291506566742708314558044055356708383892585756272501667803158475131926519527910426691576167800653538597397956318144380988639506782522121801725264218093111552477739529343389561294173183906229782813294140490395240287485856717469797344591759383832991210646434098743159501187583579084755397770170156328596723320465378985807305823632908643824119824670974822433359595087257575292489571977846530148244813211970909809894456621160287574604672529590127971464676453487623509198156181412235599801172901135055226461630306249429535729106749013896536112012876484557163354157503276241686003461294844667745934823071913186722784469582756119537375511318090970850587285066508690303947009067906075850317796926151454222927989645528170063658482538006185814995703950096966619434565645675700657290816192462387415897103700119436250942905841272654694085068805756671188164992770991556706003580853953348875303677335577663757695532453114881366079040127586390620394507587908807837100616862272788093526132060563099388215884843427816311293380329816884354128413373863551519460881294003514951115568218720015893562904186736051936274128838215285640109357248314964945563784464434078299046651298287527411817868528789043452408643761695246793447078205294342645188115863357231904056931663136706431727819710762130850376838940003045691739496377454919920461413763591125165326919929629852785560958305851840485219695579396883512255058649560827767775309283366832196051201975458495991532510139322665120359056798065662633633115437164132637918110328659873295800673366819844722847431290354748301318152718338461143012723765978253211782818161732324755899629463321417876256149120821648279490792212055737225556025965826246982035392162136629116788249178636922998901256962630881003066254631697975517739679583390171998716125139823471703582437215217263046023644429555341165551731866688234214111524618194036647397510243773875487006526459406680848956553583198711708252776043950639186121890638142229293564266284110065983478606808229184076262980150540741928119720687190532678455560906687045924679003250125478366650533058537338499183842397190424922119456740463789158922636293108205607048696515358398337207558438470593811310868172091786528715777350733540712742587319100338763169770957209495467936627605739294106338575340937383376474090784646152259177871408302792907745)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [70525393905026970064341384231878509212588499674168,3405132584231773316,940909391669978908278443386163,34399838300349620723728113476445495,2505862676308110854167966262585,2535534550739288597093896168762,3525928884092087371734522668424,4630248025539618276,309522350157060982103778791,78927913255229047430821730755146552127381366285805,35274390528624593085934,2387037363992253617830959130095,43392575037462111954414200032731479800922812299098312182867455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 40387872300280666859598062897557011668046941717231830272944862972417617782413720777699139814829452942492809228262227633930800656941702975703638104906597575395246108229479451625553865394359934115076166563082906585744952307928157642235724914465837936577649062138406458684305048032099261121276142310175008539315368819391277849460650299244186719979905251874175399707821339413645954036885935941681565476158063905322826318082731581360786621102397452382004949108197347965417078224773268394088516594214559617781160571666491934858916495323224288507909700314011265118222759156280540100164614250076111192805791926598350958237222660431607406992443350031299122715398825810882436310828270720383199572038255765878459751618735914276841277939621475306797350448087776557667295188635339195769987651193094151252605301281199824238727371703182011226147140537762509812759539768771065521809821899129878840338437743197686788668643711497440824933022132457319102690709182058880929213889056959610502868423569835524749537764425235675072740303478608247010289418269507353949647457584695903112095709729071528018840917549200824985564207769418863020385659112511563471756490053317027578332946276216830087296341357317232924635396792655895193770239945560467529797336439016232886333469760349529208081622836994922030590136244408089472619586769617681735419689018833631525976856690933886411381814498220168072793612535016979814974827801936168311100323661943843237097446723463574580098572438343012775819402815950521202189273168798729449005336980474578799748139066514079968924600968617355474006139236030628120039015453651767260512169489173058006273372347432618654224776550869760304935006143629772251982100725753525713815328364545735858740738895410430213548857715561749486978837680229378404210140290096319847486135132620931871839237155642540255629492605471026299561630110826402160676129965889079729700571286953342866611690225679712110291417016175461693674617777379977665471697847825085513063366320960708245983459120383927436134437194909772458788849897741572490790603266065740422575462964085284885276277893738153572245164117119276118713816037542953736241346178645419609012339378077694779041192333362613749896421252564541046083578264857903065701751274904529904001253441805597281874722350012114493435863921999918748138546245062554322584284741556017493731439631405770659280859085542669668082590022037874182177655616650862681795185912467221374261799673185854955677484632699642472900983504584845637129489241624106651306720021111242552104713117493780235707341783375758384133693583329332262257882291095925316166738286056644639660270484641197469235959839411096011169025875341072374182379418555715550531525315879189104757344503024528516586633801921312969534296383763114000523280428627613074530753867546860252646104224640759201779891560268524)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [111411504663,10036511496778679863754281144069436757753767463,276875892503038181134444095,31878640050896728401479,272040188053505202720515821,76512667375,261158970233148043407828779,464033369696044,3405119387944757044,2139420329075095478661362460469,32470161110855148250934,3367343204000643734258934490936,78927913233435025211932250103015731567024836618063,3367308140872104142332653872979,2466237714718043645774659856213,2329668617256943857847849316446831699619963762732448261974,301058541290275644221695832,78930054148546177853583379845756701245719105939298,253902021222753659859347299,3763492480380868238557358761829,464033369761638,261150115777978264850507624,78927913260673565301556746170560545846289657669487,6277847113288742956127421769932883151098824467804774999929,227301668694507496554768250,301058098532389076026009468,646592080581615627171205467700250855788081483612333991,6106108823601904143332295737367171357072546794104630290349,16949922188047217948074878024024643529871337394,252578308395567444243251493329087113140,8311204665621590036958668730131933818908791446380412167248465843983870254528442902376318893205472,4035434196688152545,1014551349508890460984372101674002448560062959986972830587188259120683856777182128092473370613,2548012815455255971330058114962577519443044484489459455021337385543679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 750780047475937869543856482229182873950531190200093937264693926171035776353704811892823246539625672066930262347000448803727375819854037969153947229378819611107916242865291849278168978907235805550022706456582961848590647866744175346029792950629344947681064158657434553256122105655351079280283634329754967657200914787536091451679680308513225637983326058983626872081451500183375985644614026081722959591533470563485390670392773916930814512566156419680775750733570593220145558320431343087894937305375833805735091049661657432109294793599510617776712497371126575258113286353205487210730228646318812900782920794970042064380229169994691096737717610743635778595353136114480355591663521825185252487327079825327252446449740358336332239650630027233830355742461309122208860422090203213098750562404246242557224479596536971351533727295275442874854043184522277134714867029493335517367518153281823205045427253757466837413228427172603981897276899114058961181981860472046137863511552067774212999046572932975801342162577796739810889114008902245691055478956882060551593889481245138718366238801642388832859748319718992621501582846380784505478702770911194599354935683963715195724732542632434483166524171578096945399256614900158343246146781515042030151724773456991307937069308601289914911158733334576715443627423609935181680838948034023847754762501416250510212013588414501383043788928136703899093984515335274756419497649524549831743548574472930293875748895570230363733752561386773250155948278501712597945089435653819337591443673765309578811558792738419359393732498167883751191832495794259035150777054019041565074638255097326844981179962293964744744280040380997672055792320999263540316789782385620431951773495473864112939135000332456650619781927848776092520018706711315088213947606361893762180134169314503511927252386960779342246496005301513688372724317146565145752045200391242658739093239065368820436160142868548596916431559854295538604352774828349248567673971934941851837173227050020368417543711770998990831731304190995605321851134105697707333241492140091593645121959782811289965226173788084515728022991765097390119628830454884365710867622945139072074262000377660591415656089042622534504427145974736672398202965522643591995317349372556553462934071483050412236952193106533437483051108823299059986120355833524045003821602080531217980273887232695939462106659668808284270992474020616608509853693821093202322507815180000113403048253390006556371363601022552362574246103754863326623731436091607801935214597836214357577808045291342023982792081801275118109923595283682371320520041499382190599367962508045704165914579370777571310796868864088485542483120972569631216554964505473793868164984434368398810607190416364457071322970183855965258618649547753331527434613067411018975276045651876347316216303288582792462044693216971028091045674637850590160647347874504961946599475888496851327706741116353519650977302353828885503327600113457540762720)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9634755033376189278644950625597635143928031322,742381455520170111581864768146594954366491333526464718,459410703171492704633399503,2228553227175250637392877234385,15659604967093457588403105756784893,742381457304251505535797559531114072153235887170431363,114093631876,2378717461339246126875960604069795009952250152885059496331,305890112173789270858410395,253902021276796855387793820,253438438146873830963598186224474412224337795203988174470593554860,742381455520175556099735503162010368360210241817848306,9635081747652643697769260739453370170407266809,8144306231024431379268442103856651023989765156069378953218993030852417405853364115459998791117311]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 24949779842837790262360246245227419704347797608472721262446490440092095944723956991107732374998436893030279656112737778131679526705198125703249507355850780920733758259393792662707465650780933487997946771602939471677562729849933476012213025647065770827135299108561892192078179647571966991414708238438884783802524037998388823929045100992767933758626602106343138064104456298714399386013758269235055300751634868002966819293310068223392360732007818888711497991834071194789600743150775557658422197767130527918228851716095185542812416352544503588420266135121547839806244609986710661946358047354186136969560232163604755720117866212627926531920527925989126193135018698677452065653358467432574105028269608041333277841899101877453206876017905073603342110522646356516133463687340783616218538049573615806373961100631412519507122256112794885933456509884601540865125144126806243694575088134863507761640580880881572941733875753918702169958940279408601562695208652848047897703778717592480697931716166573931692768189226137110593605302640956706034463023296522615365622361422259232728242254259888781279714428036050070228597347874736972959503277896620170783895097033508679751880953439115519148544887342656685943839731911903777844509677344650386933618001431634287666656472262780263470429123347669150680768102539069280640027717605172507685689111119089178002355115406701336200324984151794210889065606298913118961465630827056750964686763496493882319023546649437628967988956536629623871372855029377982205652054437547320511047103802832086687980308515349044052243813702075924335016568193785368031599878273741437691526980515689427949684544620789611298598096777232259524672982259530347969870764967390712104006214983750864481340176129802062913361387352325971082345525372234824258360780341442115778094399794394823522016461955815908376137117722617166058733514505412866795690574469609791019608793405031317513603228362967452798216587994134823571833356439616710630264750412601165252928031672298084022236875257578401361905733960140902717903493435273758426923567789538238939467545758995735958388050078291576846703932796482238802493341780571692353195053988627440827341120494437550692444392154313680312480060699865401653289723585067335104732438904868673812559152767738099349268166072654003011664736202051038349067568232915269589090988328676437479257548969342704948122502747658103503088972282965845338154591600614767611450502607708273331731850164642671632970153714931642627965696547613322768902436518473526489072493965392399891061950523390490375013656696424293674911903851978681275336807163628036901288679441854937785457003026197393936533618314752803335047041249671378398802520645626991275449150208099235878945341332682017911523790903412330137956558100073424516233615571254727895388896244275509085215585322678316055578290161512)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [90622736269516124227512244487832143891001598192171,276877220307995825177274931,1851340786573205404646491160347910930573877,5174273840196140618331341941049137205503994426,2228553227175755047148752349837,261159413819881673613486766,168165922382542031209002784850960853891,90622736269552680187896566868717404371462446558092,4540037459091303310,631625224633317973171051116414000811092880,23041728506157336133355975471410065,23855266499694029022191840779073175925479355602517072805118593807902190520,62617261772143908761782143426258460291830428959363032730067732277802302237857295696230865213149555683,46003334395981352420620057250149351900042752783720031887698925,4035434196688153582,45200429401056025656842094281806335728537599155952258191600632,82219280603908746406420771999609536494612030565375]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 289132244987239002996834205738228564267613282831792100807400298203074746365844367039463205150317990532795851172867740611638443851416374719888937324065407160526141900237959687019425536994418907572577082704841849760939069653390239653166397329529426253334186864301590976010657666509389880719124011981782436326497922327899744202933562947844258479535955923935802296540209461569314779747344929631174024749289601072611437405770853049010388338045241811008728909465493072195206175447557411535942795883377180485385820601692088063755892120040093444619630503719844575486085823761138233112809803157109096307555933367188789483065659129938469125612666608396866635992820554125121011599083820440935229937631845903366142194857064636840439377833491116650723620381917978696533618792586473351084343297815794340139564240719901275019007908851417685935363750517386960506092486255908688128110561436685019121182238125332149709244537484248279411084290459324468041184429540353359173909959468140948473391611666757461899590303974463836675324683618477585002861804053922522832619107655525854183894891797577723544778185636890512966871600832932227799830755914050466952401988417197498822245096664521222240255147921258937922425177359143132777348731669764634988437751951183224488842520669769727537999015699742370002252884932810438484565855084452434113043430589835066392399297532413872327022156146054359882532823581003809129397531103178446016369143682518280336593215776994787660406409619404941222360487171843510659895012296654904179116881156631002586904552151880749348567023326553821114849665462198649596432329034966971941516925890563394620008509259671423628760940900674787778430573765468315595918621467760307393693683170518757188012686237173319586206962104802481219161803060087647737666232360112383387412757874883382386757248986059112286190055444449888546650259106954757042327853815375504609429507730231367462505350722912836137320114830734835035296826413244951866710788585348316803666566008119813435211048646659400757760818972663445307365645129970769964648655540320600236659684809894335042445425948230005807738903904167402249033260167522551539904427499064892778114330514102642279217243823436600597335849228193527721777530818384051526760552132170408590918451615567513143266251937534867209395594718162948372195901363119590421774471005004336604060730948884609492538182689946382302623656150028878987978974005442073441471933530982242404954828444591291354575863378722052220472262564407149339297463290119039399340592457762470828356724455224110732361424582718198875446594670494066100723566406640461860597224847315249120799321912605506894371973533279364621461430687301581941757047809222558664660151046422604784044954056449998877888044475673498739537941464476184136962594656237572503272448637329223022175162218043255091642579582686857365148333225407530207285905)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11062345736024917448814071168266649743789304964,409769404482945717806455858315873333953024087247301368344326876311,4630248007016656052,9634755036034645270214782371405249264488721717,355459719401124623464097980843240153365058160307313941522973633856,43392256158639645641366793622829756283901100683962684090264937,43392256278387051991395787985500363730155705986767475292941709,46824804085456607538441137555356551083663276015839749131486464246737939889,3377240671420984715371491241395,646599388089530033859348718252225229617941588004220353,4485992089236024770,301058098586432271553441228,3356868829422706389073025924911312444521098438729702799187649144991199,39315704060151086490922878158324980429544388335292786649485289459123105261,3356868832236024950041140579486211601308230873569994684904574886227455]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 273192401683118054719516004050835523030711223068883885088889568197506426240464062762801213867088028775434397933467822839356083336791861780344616166051534461312626629243417001997223414650216286988500514388024797586708609908794444196619448291869094966853109008383538694951365680859269721585704418517544055708791646998141062509477030418427804924093662606335109914223870344101444250095083525716429606469532775392816218644957503319770278130879124197064522721862076743307722370336192425979650557623996973048632220979553861455416937505505342214615480172744075925370330468444135848795644652529784408237521952090697544312890013735658358959877706012632445954088937113571079355339129592465964246817868240903285526021591426229265671230331042826704379495920314334184333850141895537374721280218379637338157480632222316012866804222888497154220868359229313161809212643713322242554279437811023558580938313301131356894709848141859776956793069166077535085446303335652666196267851549053138302504775565921655122319727996598400661862712228629578966755772805597383909500046087942733710251432363082351001481394710872045071335676621721455990590432903438165797645150730185593802161886237388846550288243432267210222864397349606136883801272075829662184222430936184549138492318081384943125810001328259583417132171273438607723528311189594884198137131514023338219451150840901806305018318048112780454492151671848343186097262930240857004697166931386167247637308471844555215225876498786594627711119072431898356103161623541982921812906757647050369354092005970609040954135488151957087621626257718524357967695606219415961998072218258645961555544973308525497924193246457999876172338889317648552376262786994873394449497031659297096399326960967067293912199819944837674279903335936949160456590843301506315547114919502689391638354720675055904784448567195755289898401529453478763255496254690941683255566104257637719738378321007766254744620367297780900052387412422390483579787939107915881413934466853827194235069225564843112996874999191161935010363845931657249478392912144047784379783074008629206688323929245161589782195982565276579202730545514762265136948701507438303739270310414585609381616433748244923633364833977045384218240901761362852578964549025628141196525657312296418200189417871113557319209510331459030617087032697751501235471755903673428164150796873198988644466788854367173825585732236477331752266088061654875491656064709083071085064506787594013905943470798632412866412318870369235338932808130500866667294115860671341294445683241709847632873154685122651616387264473742410428131858633488540933977240076232089646053330334853330144620178910517914673972332060676988182610722347528386620505670168045345288780128022724212051148722616132348139555696520532659954396466178343594319310389121000)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [165507141783267514213567019254441717371,29517763210385475907347,9634755000142812086147331153940413201363677001,36749247195020614610764,301050276302176912354684750,9634755000142812056411382030973587645714837378,4179382293777139200836807962499,9635016375550896542524553988911370983035809769,225275653726145228133630277255882483864901358804703118525799176558176807071732,646594639636772205099751257956839999041513197632925695]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2967061956901179438071763327258424169088276212909671826306846874104020315600713325965165225261875276546884703797625080437602298991063299164771835306431257659284263544724450044315722471521891872997332922074083804828620781150036571188958930905179387093061213541726612059221482163993736064930955303100839680878901031482737704831753588817222479722415797066353064792463189194688319761760673894749717642645679777043916107463496937736129518978662087500570639601722086358603739465775548038970755283237922834690968130237019526747425038240622974328018956053252232274171653707186669864528635268712039865800681603486473684183842807668602708774876181901535433686092721203913989859245440883986015461788560971698275847427390628517909524139387331340843099186724210081982811407399692411783737807244574454010171920986218897704211671517051349268460051933436308854908071103319951986369289499416473772402683126058049062047718505907326790890833494551986345101638987189026780337415290673122905789515763455078013982679587465266150409291454135957039531682951871235046351971279343733010284963508543407231188137127882729745620426545108443499143406328771454609876566630836266468348451386077039003416792688339521644268344507700747357352383839443437453992879646672602261472839833121340996300120360808245226328586950333633120751519296468319720628915967563836128539394630399160078594313625953278853351319769520645112611865104776351104570754613570142308686042126795220495234215900414331620492499356254843066519098795873289377499894203028166984255595518000576467084226231716026173668861396636519063924710307874591010491679807325697190681582818492106265228435875636973739010840717925533744349343004681560979078246304878541002623937806465161321721501050174906562886735838230884702186862415729108162245864970223485002762105923534376094938980838414713517415311898476337880409012281589878817932232822138810102920061556230231585228365333736441634254892572359441071028046136638165254711435040484774090365610767411344549361254089097946629281346235622145660580387476804477451045462682107788761252168283113812371912864708134172154620592484411918040155613462212302619291720273857989522977445404534519031797450788511531987990969233002907658664388621498441344389910719943258763681387069513299478217966419681834560169440204238543345078742801825627371981657321666919343094105948503727649782117578763092579602065335064216282353037749106563012324807923888850567938803610037385517402794993276604279154622858275718769657049235984632168020365818238802687559156804132252933362758736013693996478579603574605457982486044411190276175507935636341993675895419614989171007318843375208679835531982908985552800877935505375271750455086890547582374674049454181864930998064545956374773576600570186569653273555470823454790125552835803920309)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1176117553728370612354905033062436823019531,45803153812212018874504323989431710922491909462046297550893079,3073789389418605591108068645082763334076352565537865020444795487006763,696981373615767782922593417164850370850864,5419550830796021552959839837841738820487604361680977539181,4630230441943576731,3763492480381300654496773189789,78928047081462359361551226270513919148515225940251,2525669720921750189614031712540,3981527350535794973,122303661839781743994079363098100937018,11062345736024917448817701044868589798811677183]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 50165093487705576707887493494094545256383570975522399112657331919752703121855454986838499531568469468213765663460230630272467004815035972423564159892282436769908710297500748412756814512765409722036382108989131489828362838701745595664078068295170964257058664675300640416240030625173289340837439454070590450510911317642302004972176568278649289728088496560467234692747411607736029062309179758662023750239529105627305494575510305139822902071965704569696946016050121427585637199130284840333937125587570354580382694512285259533538682995133429023490032747873303012555470815751092544073883235309908710132541066634617136631131760806318497235839531417651970446532515889824091661254017542919611698574172161556525622076171322671783408041437055854311736355812432385957169192373890283809873751124429253813148966825033539884201713101871099617075257808964906354397788772804061497249052455115942205628984050830743387459255089596017538524767171244914121256591056148965204533493010555964315313348106128786342321591254965417114782391812207656026018994620314589401366992123618364823450696688720713970146329654892621182245194753277425699458574525406204845759969057266179551330640636304928471388043769953118141655205751759050028411524276713728965796361420855012029667710095785679692357499203030959515752962535345025651639433448940878925923882778078897178883768651737468120307277160293590585550066272797974390250805734056078785092251115659204863941708314997691779520198957126793830738770281707917102471897043758768175164132855068333481689887765377016126416283343267762172624038141318976168047334079362745736129380194037616117748434305533216123331345221902760839556755689050033756497138459690013701270890462101150192227165459044228756061062026719489948846438272274626705027225704642507292417594204782995949453452027322813758889526058200871426356784449944948123637552211908753611812510883441441913676049914465433073046036174515932264882726391674495640394468317997230875928343244093353837264007501172242424025670336499899052010362906157058093961863081631605059141748292634371976363156490497664680387761748019971614863333009626950409915280867570903691520577595519952205484115148700363200099924625671032279614294132259487708056174259797456010435468698251011078537728721728153805235499202456658332779093846370344654940067762186099177154366015218697778996158948049178790957839924139652436382467182029202685985711027097928847849371450515263735551039937064569125801633484832816952965866007376876913961907957193908248089071963740165897413146993818639057126534158577476190634942828814402933552920426067209953626918846126175160288305684806667552517469712602524959355445065254903367534836364949899181936321011525527852416900021691147938676565476202159913494477226605510516889579677344775090287205715989597885349384)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [90989360890887612697430911022711485025384006824693,85080734143377154207030551772196123416,143569037320357740765979618293754016640,3410821631241829127565256510879324638146395490119620468584199313830791,295012731600610368238531465,20771455583313855962950521874854801,2416744296976547823874281354131,2416744296976998188235064914837,2069045075823688235250570858543370926175140,241813648884704646470448038,276875892503018377040212904,2900654636356613034,23762162853617411601324,308313424697861878548542381,309522645521213707139396527,2535607095586705494855033205681,309521317409670403855233970,2069142770024421090913625362110526580732851,275160580959274943605189786606227829685,27585275527173273435013798521615286,85080734133502650473727616095751123897,27666474501114692461457323891504065,3369037809536086978,295011108088938316237157316,20528235079903912113953252200723400,309518217924320462598321098,3109892780192054758674024444875,3909592909584806860,4125765703511389133,32470161148255189775311,37783490024808610935761,4053593749522494418,2535607091159018465829089358806,4486128434318423000,30830500685096632955806379701875674,295011108088938300935812064,1393966071924207005490235333394304406008803,25475914766627096899847910121714660,1709748103640169351111007550510499468588007,3723878398533872721521858098152,16771407327461332594139393022149968706108175341,16771407327461332594139391546356399613815600116,33798488866542830007290,18600150110149941800712342677810591413890331647]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 15504978504787545810910827618131144194532202324209027869867882003734901074070298749504868173728019337344440970089454703963842985397659918704115354394177937917381046560480135874225605869904459082619280741734920762411146029613584638987163164259578981973577122850258540921401032855060848978706648026038057277207495254535627423745621425546619974083075451762193826336310136680741042189879585981680977298560330641811229458797113080764890729139693483061162801692303711361784228745200815992192266829930310366837664239758121905545208943309790501892722215260370854488195672181354675300964384824518426248814628886301693605505187528713416484827220690375626706950166883581979850013581700361574464808505092163668400499587375568876772742548363304867877689935364713761916014975920385517588011281448986308902203950364995826586887949720067114966338552396228160470006847227332072974897481481081414374417685218390199291451336004790842697386466864467677836825649267160879608649104219488961592123508841223578955370360511649432174378270093529181669952547988508655826691472836928393674643427483335965681398798416171898690427902194653650324184371307764596401463946128569765798121366267218538939235771401908180145848641823057872568784915608192879135215985016030410966741351379074420404401053806985842865628590807470514482231089765289868234830295561403085336596762252601049555958625316527929713465464710248554931272536140727164164896715516232496408439859424092698958386167979584733642339222157497184331339279147871104352588510332552465679795769279536918623798296440483566318251128620225456563267642969253328758364344562194168729000396174807118246883179784634383537266673741269215876264725509797446252903796194769723345566324553600246886206139275377807231859046981755830323782896780640084938000983254689762670888632618304411823866184861683038222528835813653306341722516069417369281746900918473730294979721505510840951806886151937939887136341317104541356808190591988189711366075827560901334525982182577160786395839646510536847526984081625812396939817222828587941869173903120071321865160395469060230989071395605240130850364245088930163118898466153258027326831778260261688866273740166729366027905597690603702573404413217146563254483126918665771972981597863405768665626952257961459434893440871497284732213883311441170536351830276099720233847255553638135130373698883729678587937676465452097081473948634862740315835283230109135897967197450431098686211743302453608297965226392761302988931959165112156437884694780835559714641239880236750141069205165867141388691977580944378461817630975511510693246030345419869573451808110631190529511639580198685839416979388204325072885219024113259262590294362253673965825158179949554008150772184530454455871689269781295812809587325959579306775339452597504284103971446444169258019260597268683675858495607930112777659184884611576227785073866892991634539823445517340943631792358976140056886263754)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10214966459026624975600966478395274782433784850,2387020436816935488611519837204,257530865419563517665391649,1393964077190173596047091837218573157544996,291385068013400438760289317,199393368086580535796344335724540638248,93179248945156726300742228523175552580088782009421,2535609509748473419240485958735,3367337155829698741366789125200,2535609509748473419229479875666,37635573774458804384852,23041728506161468240077075444708438,11374420034589686723558148967209359306843010145,11419310163534727928392218196675337698314859623,162184477164676966329528653120705016937,7700179592930818284975712998420560121403154125110058300524,6253339164198835988907020181909733256934710342706004800641,251480184870609704674931842,37635663831053085717635,20771713134087215055784415351223430,302259497341747723753043079,37340551996411657499804,301058541002001273374520479,35274444571820121535648,23041728506161468258095874416719013,3367345621852282965716307162282,170161873984538946456008863840242545836,3367308141019678125708655867106,114096780515,2436534410725430145578361468132,472846642590949,4269801720039978215,4558164054496523496,20771653705711036570010122649646316,23041728506159402222755218484409581,4486062439458419950,23041728497696921485452814261466351,305894982114204948635268336,3477168185886127345,20771653708129330787032541903140086,124604433789145928289377679669876065947540523726085,301058983327531287866422593,1393964741804221002479084519859043618010450,3050424506805154581182138692947,3152895787706758485,302259497341747719458076067,168166571379957879907669758861290485158,3603101826064496039,512428528088490,2535609513438380744113234326961,35274372424054317790642,35274372443847674574259,5040556489931438519799631004106924892566894004,4594223630059451830,4269832506096924087,93547390327539894691097195175187858157867132499384,27747218134252147848634,265991427100954327112660412,308311653612226236653712829,19797890041791246993900453969016256,143564331474507475478859705043298465217,261155133526670056931210690,2139353838155034741221621413316,4107742508908590535,2535609513438380717723344647624,25475914766627096899854507191481802,3477168185889273291,4413996042079155663,2179007819424666690570567661008,2525689064472805861821340202450,2535609509748563508813944894931,93182014836526773397137352901617002403489719825919]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 20920986012842085152464294894207240957290216161081701918807342802658508888918640787097290538055640057830469107458047000642978833185656060290777091879973292995562192561180839935609380015481731754991438720468343796402912797766917443291906449683431760244989949198261297359693267314593204704062534741226765386147787271927234765472029878244008434698736264231733576287198586722813352603948403995423402949322727289166440446880904964633843467840788263949010891663775606171678349272406956750023655968491251433046043365809157838710220686172565528974136017189227196153826770037717084082916253148756009780758786248776152998429759841701423653349780346217838124631324171392494100793187095603210995556642634375592788395025537745380374129372952587605494538263521165412512070989573472949799612617919722848274316320033124025228699866039359181667162927312980780366442500832694913954782236244698577240464441618736393529007299272678875817057474912764824200240769860461927239637780835618359623227872731667568285235898433128989806469704079712772600378398366573783899124959904916053983421545169217930296161067987754470405046483750117820431173625347923705942783103675002813340480148936921222724081214900318797298256075466987986380875345477708334491230751086927713999543933231183224699704385296218247264597985957899840736817759392321802940222653816068726786018254010567499224929265293344310326917471187846796589217787627820716328077775923837382792450304990288002979777247626450276687054036265046543177843246937582064535588392961548654713543530493773480956319175169667674164372131769238178174120407570033558876766293193068958036663690851210580450788901336342162658277070574979765468249958634091520527398891586815902009569264724149065488243679628409991542825822026732872006986981932334418285802819985965669415991399364023028445743342308077290528946217691628029495570195751626124267235831924350868428952515182992636811812142778709093202972115254292762898350576124257656336196199105880806389074741015972156089003623344421772752208676721377628637217867050795318419590627517580736775518016870046964898726340889146907031252862361145602133591693722960380312885477936649407572113383823523537183058020357334751389978704879871058081604131490849503170059753006390029486213658093148618506973625870037073473876332235267190102873052423076003996222385034486256869557771580064897782004355531432035786459863017504447150202061682903349283199363369361153630983510824868458340744516169951297055544924605945964155131925118506619554017207934941529865758916013217544547281627329611828983502729563937842368172304730063039128703717514719146661174265740569562203843304432125026006468723748249465679169194029020580455401480042442615536300172437004147477908364970568581146542060269952328126636036889443523725677540372903965730009217153507869026679456031617974419700999812268709090262787808555366745851468574135349866811656002982944153744586792091794724182498705493263702951656364067470419608308892430734945509455504566605563524958795161735714064523352212817266747811268073217263241102747412120193535269083649409684861)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2535609513880561791650951247365,2535609513438380735317409576457,265995560126508718927525388,20690563683795981453724519863498259,169497097697633707674127224990917899799,272036794086725628999677554,15209739850620408682285936955627833637412157165,308313424697795897379829487,5397281291516832871669747691206351211614615283,295012731618618159744038644,19797969284462345950088678071252725,1388520224176756049165232427456062582404930,11374757663827589150760582993073458327785027582,2535609513880562070926904702975]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 34042490744933058606024962093187516873677368049735282561889405494453767176456250788382507685694508700044949925705300303290414705819847292577563441276666756105330835023133016253513790708458314745465561830334472012178726738304756403870785178017334776490671270987812397526114417491831697457920585630746511558323678109397955048134942978505358606782170079509366955284740391582173604963279246865281058834536139713420475558605056766598383007478871250028451635506586441468412573362496607508341660136087366653820825281144721075981491678542113066867230526373830507478487372464961647253755193257595479472253517776985772088162470792047867623196968499550899261535602906120019554851692956341411471301254660340707101587738679013447370996859022597818713397700804468769802891061987058169009524414262273604177402033998743190838068968045508464610591148397599223672319355672703720892880784746150071295344168158771038811063708633207299162003033865677450016574674982986824247824827692331339867744403509321441693179547176769801708338473476688375299003708879076811170093267316967551419107677400360252952411186508159402176150063416653835228245771344949924827292018713980775697032354308183713647019077583845712148940086517506273767080117359746228192262148909653615029061864022353157992668938953974358801966864522714099676848952231307384513874475674812167936142646533665305725341887804963796827589736704389231395859984438485034902032349218438286802919258559325210213324835708585157461406561569293848555182781968004995876360341066585111477548180861720935353194722704635199699079561106017260301756003420559140062653225307736729408601747722253417673328448553237995412488085467653240800261643044478771848915615662180883478102892960141556262036767248207214038445219029812145064883357604275296871318138281939780308342888922281071546400729552395149462168676910920715990454163454981608651929683048716112044360928701518446370931909108588938745442978005795177235175615667366594971891633191590756648312789123370410490235542228635298844679534443384528763297435973995575635032911918600302064779204881669855925677241088377136456783676485676256112039820493034843114411310038131031794699437470927456901085085061342450556737294752587179520391007153609523917641426403218148550480404657572731213412867123863582932404190863377589272398648314235363232200798186553406389488368961415256232447644944355620571341660980072649581959817744897979730359598211647380908535609756273898839312491664979878092941809373497235413169544280479068721761920677999570106082703448740949843014047538094372829770873284214452043862825756364651423152991665379596875648174744664360140967485710492691622791541852820538459731146890999719655454713463214064505811704966049075590255567708445495920830176913593227136471813650608487436531912033021136532042337380786424684925068272338543089728554739934326080629507233700)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1388520222635203641319982723974298692728896,3377255186353266526451082475592,2535609513881156660471224088655,11374757663827588863558493878919282145300035964,2476109802223597047312802494846,631625224633337783838457141342288332077440,763347065094763401103040839622569689610846359599102366,127330231038771996472880516233645646869771712658126526186184349170695934711403842344499711]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 893037713177438281608471586617350684616585842341023252272988492069363948185332505766023549405138408174599833878361328769902352974376360930576573492563294269529740637996550216696077092222782543621573058469830791871363130099625904627764157508169991769616065551462413997949301665480858699883730822830254002242903425797957107939395897272386568606509848546731848963668765508560578512662095568186046925472802560610407947342957757307343168609824000568016838686423002184770675745513091751568040187166091607424735972495939758941937729313824388413049943676409088613347050992227477379705745580048099637214587350322284485614042153693134466163413032833633068830184549909847586729216443528890012400848468435764257238366113431991311946118106096327572195406272547176656778477727355625740469042889600938448191972846328289131263005747680315032884533694394382017914869170778835073044507795839426994044150055274214190134906118616306421978395621118113070721737132438990956255377657222254254129088203611490063648724368500752751213405174989409926651582842427490401663969606822346729628211151292453381072707884999744492263694786453410607747320446855620816780377042004504292108956144063581228442699464359248929550396349932935734611906112855208381112506659810260470096237509605911088242737135869493881970417509759973680190695588049593926049565855280346002677838563362274521566472541460679116160376855296213703436574272027298466383004137272170486135100457833904750536101416803872762612333885439444636194065027777608566458346083764543182886700157509142334944363353175335736190765683660718937085566864315865844717801015061048004876650732736716528129182283382946892839562772553747056926541057607823427362068579352989614401047453637603133342133645850248655407735065190044206476560893562915441758162982401480856785512605992787959991677947401095452602659625906448683017037528715328378798558218207823031787704475984840961339108316368722837205627340675004737211404768567575103203249704543695983829628427818476726792989747741062540789250479366811905922275118920254571852388090640560937539798045457810110931774877739122584775290063757034092030658400915679014928100995440794357446207254943929455584275267160798752068471200427209987245971070004241966550568457069586865052770160120983823085790779731347726846144409184496060279624369960492479008747500059838814027213251849004964016217977160041641110126354275837104755744698269220548872160790654767015985146536629899827163592213611878918402089450018622046067727072925750077775470674776005663721777738250720346522802896293277081283742749360075205191154451079143986596889080829922489551076748982071626177985175402257056004283449571348530813735443277394352032807547249648623158325702052755140741612023932602281096104511739515196138856406588180250349465051878111098779809785582030079284863319874346984)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [37635916076618324097624,37635916048028336601691,143573987109859426783292477270082632296,3260969004756777578,295005056854177621121874546,37635663806857926163087,1393966071762452872272037522319671197088471,20771713134083672740419935598295769,1393966071762383533127007692584784856627933,1388520222635203641319982723974292786297604,2228553225847157128276899805966,6423311598550435232545209456174082344277162768,261158970827684766871894833,25475914766627096899847910121716530,573444380124579863559104017330552167529682421194271831816437759690877925331931137308977604929111980161862,261154690570570116933532514,16772022499487229543104469770582475816322153325,25962752021863695313028309580299119,2416730996874286759706403978102,20771713129248412454085742837119911,2525686645587860679074663119787,3693384937730358188,3377386961038708142478320352176,308311358410295443220347825,27585225991437814761618774327344051,5174273840196303125204644886426800130582428598,35569538438201992592311,37635880019229707385785,3333000207026240443,295011697790203145453452222,3763492480381300689676313410495,4594197233455872960,295011108016880720856890309,295010370147117771401083846,2535609512847940792173610351561,766340952046313091216269846277049347399055043905895370,3405132584229157840,37635699906023689305042,1393966071762264641311226637231107669408744,1938372659728917572804487136335666273663980,68333409204993591865947891653189388019452130245631]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 79958756109544905676370820715437534317240293755604466972653173159593267533531916263642232811084785667566007403701461642212781132828649029972373626809564008901839345371641680899309109299830310127429617378499035504298433013571281408562176200286343827541378920137796926169307204082535599870596582566691101322990207222017329469303659288362345393817548067837832777754795780796856253649688483733363536813486132107537219626247659614024036551243502574445364519652457361862799859052633223301084643055125765024427341760830677309028302247878389794592430443081426080646537179101903942409963576767995686608164586418709781015860329459166215282980104195642098406040437315928280416072928980925100158221398497839103442106718223065970546319439863420696119788303545854767627146613564166587489294894810891555452978296479056267528142412061214330935033035364495670409473141623295536270326947569215895275727610906723384674563347474230141117348369087894448988303666531913733646332378027342533188103566758156386560987449840336352193302112242293896028111374837810254901886574726059799059100041247084016442226277243703933384299461473536276194605623006407629714213363689357553059361370790975633737056130668422755901362990750696769169994455898232313769304765833667579806726739581425891679564956804803067716910215549158591851597117567757726258989895247243540590944193111126975236326660523456989575914779591629920862535444587421149161902045638963323618595843478779643274099628725733357709475808028303896601360041163648450691987026311374623940404334950407361380186584709334741018792479182377238901459943332650895297419115421644584454455019582781603115651166521743385065769429346233142798085570051742925575258683903443091607674327469908532374957409405631149655361958386688414176197673694036325194570083248218913223304284465019687186085069235155900009430497772850446051495121971834981841333041297045836487304006747761314995328920746017343508032998930271555929831796680478336614915863671594479407674101992652083154820340800578273801468058319337574567638818690924782123536781867219972872833467686211608310096534225135640729972663748366509695531535222169288927451519677933383009141686413001715249789477070265262064970620285306494063026744883081054519780539888097751373739940349718036596766027398530448687578738887303494740867332910592142834440621653084525489020606796488774270789808665370729772147398830938322273319773231367443066297156742510006213707080297816033510381069876327310109278677737431072204947216288006143676490222590825464839903513315589076837039547179768903031489173503162431197573421582474051990843740280832860058562715717118535910053900315350541380875487326014412907348793127231170871474320155481142995900606244015998212458913115818263349734884581915075079824592801528265831378641226215329505320862346295745230736123102617621311230404772909121164162550792173110629749693933233588160440292759456090305305270911898359145326904210890493)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766340951198835757059641176318402178750608729635470747,3242857830970867100,28883300214535773545686455465164189,3367337157157936372267916508574,25962752079892577412450061363232171,1897368297227267875473989065261270229240648777102023659292480853798462007569202687]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 40520603475421312232467266073191713945566343722062280574341517148870512279706653756709648452162225157887899449071852934314226179928728858985448032311586645712654597564211765383212732277469825461123515909400006883193106094001460711926663533140927832464915185656013611288075827927867840233785305649024793744294439284062085902791019799814806379516634008727684429351605181387553703889622995173991319692212574147928703655345188593114100465453526895839334645431002541706011015832023949115262085491212386924517981154488750292605750255241733706766942614550887427050031823531028263284111831878108412750603216274036244987643968086464539321330569375272263262398392786876524684523893227945549637988775665192199172855132969297465180856583040695880296176056003597250509526329814042839633754819416677370931777180141159335714106360672343724151532118742874413447494264708928515779629435850462977227330148192020104311524078386446839310895172638087876181820425746393680491149694722633129632554920571418107112532440738884152666724530524724975779069521656548657928423864211063944061312537165797938592177519421179775215773792508896974100524937371624799299668902629926480255260373242541282606399852785190910257696867963388048796877441823863996561715382517237995598498524592305799001423309547886141993183341926082162102862016967896780283369392039711233123124164468537632613950396754665821660731212572968593132270087474944037089035945610985313686711286834628604574830985621226938075359516832586151598013237921547393741721089395202751132304988344467055808665724896770994808536993728945699922250165604552100029028439375407309963464717109579965232820999455245302544198794135598299561180319437078164367477794205147589518357220050467341941792810893443163337554006362798639561232412741119648951412003615335680681282938357292203596927105032005763438649391478987853602790909541861920162683028653995730767357971324767003672087004947153297291805034097709868408212572418852027194984748918096038594432359738656110097159682140250407713100018938035758765976923166286695939406539322026834963674403822483435355683870587486447487530079817576011939184855671178982452979294527604391951751579985351175807020495017901598382021463723896689855302682738918683600285202396293085851031395498003913459986777829812004625310151133991062951588636434756447804292889756138682476711145872323206479732949752458601849326217589330088611050966501932352005504105636225975849929182451201024616106276743692432842931999146740920299905852625742009957322942294808901310703370388341593888319445220425492289678010240868094616916791919056793273740329250404506373844637415541029417428931741098298243397526481758354185001210708115684226960703182228519348392483535395387339531295465692214644910931149729589695918498816592518)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3763488852275532122107911192072,1290433822012900027748731151259301368970787,93547479394389130499592736888736658704349928799815,1225162753521036317641282079793841608310351,2228553230126801542246314458705,295012141214655439283830354,26713858069393739005525,308309292032646025866493532,3621195402294607454,327668424523361,261151591571659518334746210,11374605211343734556907594894545446370246049382,29856974738309073029393002677157482,538787542875756,20690543876752105810274801710055022,36602664210315654479472,265987294813891301225676402,2069037098021378679838680594260784024796793,85080734133488141592878647091749600891,15254164748946138554231537517641349,34831632655246777532039,332092512812680,433248119996041,20690286353790977679462890070589070,37192617700917553020560,272040188702045547884986001,3723878398533872701730648801024,1709748103640169351111007550503902398824234,51226667791301819207424497038282450051181949093437743940419472,93180765891341830384142763828780645368244501397420,51227060137101971358322531678863680826814695353040266913300409,33208084960996975361979,51227060137101971358371529678567026328039654992935283805306842,35569466310229545762779,1889947651639276206006447325428942362900378424084143733426238986266571808455180287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1527925229048808052496744108649142703554969243872527264293893391367947531236748758404871947883736945391736479884490747442393687324618294180805502548551527613760133289696059237550539451325952987477119586185197266672851406774750239435335383653076560927501220495672059303414151421410372463115679884355805712085624949674358195688915628252812426650031655612769358035192773614979343077576501531123715644509932891600078130269515444146533395280719851015763830483048162562181166958193867775631983971255896579970542883596094275242679794627527379280023084547994971365578454022228808648629886144268725560848265857489323227182434395381183204505196347414832681595934389095929908824107288887511547051679214086852400018631445614843256143246741703827305950136808463609658662413194940913279614391179248473055255709325794468248661210292987339611971528105729770433075101045196408568214003971846202515090542765018322217524275956691968125704975359086482244637282070999466181827349258008001032904872929461805833719889799364807401351833379213789784570015223099687290677242268662723862599434380834906633853972712137306865451965377663744375802738711740339650620371930647654956266714408303533035118296884478432005773537902305401820180005080784129562137863454145525835629785503100147903237142472809611166280009894095705825574160349089451747538201869365136450718507269609025439519897033575019046340123157382621538028007798273371341030278006802218647023359355378635862134274844956469951543360756072322920339183446329420391655702274992997390887057882630062411000920227303907965309580574415644791248453059513860700516284767512269704959417607469041828623246604783638540871664712025261405464167255386946417635960701822955502531389373105143410616688164539871700858933427575581262170905748620089392454761912460838511289748347329901932905806231807427110217244243932994944295038371633888820212288737838562742058192232448333674385948392364335973731726398445677902674470474260291821756530881363440587027535918874295114085733937572167280775339121164073924990680942736122947391807877348133840665049319474442603134813459879953179968833861522281234515353345658327090170043263660771699585650068742064531574168930954729143859532527050130788138608281752842267702025529437691685991682928999106792858038192509332986290164689640062342081876435624817616426140822522519535440862693452373127137878141363338608235556353069799848678119794829240049817583738192320919655373182858076628506234408636115469418403883374772181803583841409488697318114103027769358214418615190977369055338639004826811203134740755446784655614169056390795921752483465137793776149979317557636332591452419490480977831681490467797623658519394065763251502438185064943259815478468597789731132397571418933784561477977491568749207642105550213592530950429338827474706805766512008122185133795558822570243222516910957365903571651122416007440560784389683168736880)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3773352469772257303688146206777,696981371668339547112164735785372838674491,93180765891341832493840179987851529465961178644608,464029343236225,464016995139714,36011575443127452582021,295006827147071980487458951,3909313615108522122,3909335605877948557,3909313611885723792,295010368921859365391843475,3909388382436475030,3909388382434508953,3909388385120895132,481642735681693,3909335605878341792,4017487970317320354,2720464469087764645,543190959210663,3909313615106949289,3909335605876375724,3549128999011893422,3549129003306860720,30108635455094245343410,3549129003307253940,1245233383706187819396825768278026681136955356340207799,327677014589625,35702096058,538792912634044,538787543924926,464029343170751,309521022117658833593450688,538793987555521,4197618765568032964,4197618765567115463,3332927621004280008,3333035391398330570,3909388381899210955,3909388382436081869,3909388378676412623,295010370038993982719672528,295010370147111172987044049,261158675986180504375541970,2436561007091605847881825435859,309521317409705596817260756,538793986900182,3549056431244460249,4269685152475922652,538792913158366,4269863279803908320,4269929250501574882,4269685155698983141,2416724942208124122881864777961,4197601170159845612,4197618762345890031,253900693057180352771145968,3404994012745974003,3404994012746498294,551988125057272,309521021829217316309451003,309521021829358071515529468,20284846005062992234076530401067263,393660598141184,2792522055609630978,3404862071351165189,3404848875600494856,3404994012746760458,26861179837974454255885,26861179837989486838032,340889142706449,393665700839698,464034445017363,297428516934245598341316884,3188794843964260630,1822441184408178196353467171097,3404994014356586780,4629973125887443231,3404994014357373218,4629964329794421029,4629973128034926887,227298716170479831587111211,2900529283439935790,2900529283439542577,1584749446703605406305039696181,2900458905031950648,3332927624225505594,3332804475701969211,3404862067592544573,3188689285478367551,2436561009454662877050690355521,3404862069740028228,3333066162691522886,2416674169685748197033971171657,3333066162690605387,3332927624226423118,26612115992504192394536138495115600,4629977526081438035,3404862071350640982,3404994014357569881,3404862071351427420,4629977527156752735,4629977527157014881,4629977526083010916,4629977526082486631,4629977527155179882,4629977527156228461,4629977523933954415,4629977523935002993,543192569823602,543192570937715,551988661928309,543220756857206,3441027209423044985,222465965343991384744149370,261155133346521670568657275,261155133526670053709988220,295005647204031185825710461,295005647204097173703246206,27747218096864454394239,295005056800169633320157568,130083280787847178787715108692435880935307416846723,37783111678449780801924,309521317409705588227326341,229723652944902799149252998,20771604159083880686265386021044617,309517479982482315373724042,309521907705524752689807755,309521907705524744099873164,309517775202462693835424141,309517775202445088764477838,309517775130387494726549903,37783219778036588036496,309521317301597208548688273,309521907741557939702284690,309521907741557948292219283,309513052187373504032686484,309513052259448690256658837,309513052259448694551626134,309513052259431098070614423,309512757039468324679860632,3404994008987877787,4269898481625088412,3404994011135361438,3405128180814594463,3441165773926580640,3404835679313478051,3404848875601019301,265987294922175630145372582,265991427100947726281359783,212794558642941571084337576,265991427100947728428843433,251482546378114711788470698,262354761052225871796814255,34831632582670418067888,267204780931709796950393267,267204780931648221076177334,30108635455098540310968,552017923555769,552013628588474,552013628654011,552017923621308,552017921393085,4522104459341283774,4522139643713372607,285334240503034159461450176,4269929250501968321,4269929250499740099,516831403196868,4305958048057803206,4233759698275680711,295012584026615990945006024,4269658764196856267,4630221644776751564,4269863279804301774,4269685155697148368,4269924872050852305,4269863276582683091,4269863279802073557,286545526587043738820198873,4269924866682536410,286549955228785302863790557,286549955228785299640730080,4269775323435254241,286549955228785302861955556,286549955228758911361663463,4269801711714320872,4305962459794522601,2540322667446682090,3188794843963343340,2179001769039697793960267760111,2468265085219914225,3765255598414250484,3765220414042161654,2900529273775866360,3765255604856701435,2139341748600321390945778549247]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 150488750071173295824511757922697027678818639461479922896772268201944776094888374240916050048033996139064800988353101769248176732214772791866905561103802443200976027914519440681849062904094365485361220855140894511505261822188806708204659488096277670359724813625253788244549895257159651433922931987868139391706493508403773766591280992037723792258955832707139855299658928014394250403446355747111047872413282217649349631421261365889934603666104600296714655901896067277846302312340782344547156037999412038782330827151838699106554279775509944781062012601751671151925162283956200798826354026808194958439446863765166053877035341674236903164273096716652614337258270990043508323453418119296913874465910048681523382588034966512281469696108911462362551331461690078579918613961052698631797800071611206388840884734955302862306490482643662796844098935270385386521079399097164367558427304077221682733056154992370213332500479066051206961705375203436413678770821884011210440425883511359277167471357930951320667091764851454077391320392026539574323163421688117441847858417872878722775369545924758410181881202710576067190401633527946072561971898463070916028305114745724853196381010672046233719058535786571353156015981247796556697709711911983332693917198661531725442809897802415042200518762022215044940494787121865236229452118725534719657906872253814624215841419298205449831476508025150516085533302492180069412051515132311137468174684488760696790211394707857270709554310129020336360113505594729177154863584487063210549323327399237907868587895835765208892076883996935057244273428716949215448020081407984915606244465804657158987681917803188861936269007994721852689236316847847546147560889732570299578746062405685709182648083689040933563691783213383828377116458306014136769706987697576942141569560265616901864860946174744918000455966880173399836229727185744028053778920590721416167309952048484860410762612784050711587802960881492253820345876492232895134119901579699563035239995512761592845055326442751710454605579440199608029842242566088747663704390677915897972915850218268762564848926612397888212484692140044611605968030876094414005712808302227487586565123954970329185545814799578218225431874909283486640005120027702635670052063815012588124054707259046369919120429776166154435868753794346126593024109764891941871911350650676196210671242587901789155897803474489641032230638601917099873318058237965434730472577458215139027449818004062025102978597392624289890621675651764883641017337350649240753417573290418332444865131860961534864589845027594643007340100589329938547140835737660669053483787496190640029915043768550453144212262760286593708309478027624612215220753789155581977324084447082595428635903188189002912943882875820279839445847004904784478026437546975208793082243742669098504776007891141222864211177812667850562623473302188107317650995150629634214690184200148804748764785528297108705979514329313084749107173015433152976764171391971893259870294985653910608442296066136730817293405880130157006660410417148832576420389025776294981827592553585519117332336241424002504307410393969834378428889193367036956850631370664463783503111461546487827305601815149398422322237103380493780158802172920099718610739757751067541393530473284689002917740769779070436430443003604243369538781403965636442504740671928178148572837291409407218753825685759820752632961141799795087487816466504000841626299396580713104272585870703707824208506016049786904208442358075823161585880202583630003789046986554321032978333551777739828402006186976878021141025322265018664472755762202072892)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2900458905031688706,24794892297952102760964,24794892297952102498822,24795396701117885104648,24795396701105000202762,280502669871779273676964363,309520136601859309996360204,251482546378114710714728973,280502669871783671723475470,2540322671742042639,3693261792425689616,3693261768534934034,20810305314711457546774,30107626648766975492632,3981522957050462745,2540126954376938012,30107626648766975099422,223678138114762764062605857,26861179736819384500772,280501489100014571170841125,297427631382417280946881062,297428516826132819005358631,481642737189416,3981663682461057578,3981663689977643564,3981663682459222574,3981663689977250352,3981663689975415346,3945494157615579700,3945494137751355958,4017692479480087096,4017692487533478458,4017692487533150780,227304030166014491901706813,4143749286165004863,4143764709392564800,34386910944130993799748,214005550966207418919862855,214005550966101865803596362,33945342142012089975372,3134881389465748046,230931693140413786476233297,230931693140550125918077524,3711348761387057749,4215751927169663574,269622632606906276981490265,269622632606972250363511388,269622632606972247679156831,309520136673969689182356064,309520136673916904034288225,302267762383909433500451426,3134819809297482340,2416686261009979831313793172070,2416695927988831702742238642791,23761586234516103381608,32173914188796843180651,267204780931709796948558446,228505427714204695943627379,22286062947366245024375,19797870205722967851824703669191289,262354761052225875018039934,262351219097215336421573251,538793986376324,3981454772028719750,3981632903649837704,4630239236962796169,3981454775249945226,3981454775251780237,538793985327758,262354761052225875019612819,262354761052221473750303384,262354760872077488655483549,538792911585951,538783247909536,4413934498418934433,327677015376547,327677014459045,327661982073511,340888605835944,3981659298641625769,3981632903651672747,3981393199377564333,3981632892912419503,3981659301863244464,4630186459330003633,3981632903652065971,3981632896133644981,4017696910007616182,4017696907860132535,3981659311526527672,4630186444297618105,3909584125302162106,3909309213839213245,32025871844267962450622,30506893262559937262784987995095744,3909584115639272129,3909335605341078212,3909388385120830151,3909388385120436938,3909388381897638605,464035518759630,3981659314748146383,4629946733313409746,4629973121592476372,4629977519638987479,4629964329795470042,4629964325499454173,4629973128035975902,3909335605339505376,3909335602118279906,3909388385118864101,3765255604858536680,3765464512067814122,3765460114021303020,4017688098882208493,3765460118317056751,3765460114019468017,32173914188804359439092,4197792511221318389,4197726519855432439,4197862859297276665,4269924863460918010,4197862857149399804,4197862859296883454,4197862853927256832,4197726517707555586,4197726519855039236,4197832090420265733,4197832094176789254,4197814485347746567,4197862857148482313,4197862859295965963,4197726517706638093,4197726519854121743,4269924875272471312,4197788097068679953,4197788104585790226,4197814501453873939,4305953663701500692,4450068862515036949,543207871759126,543207871955735,543220755546904,543220756661017,194651372802360576362201886,3981536154948092703,310712679784986916157440804,269622631183768794732413736,3909531339078779689,3441165780369031978,3333066177723908908,3333035376365028142,3333035391398724400,3333035376365945650,4630107283754337075,4630120480041354036,4630120481115095861,265991427100934532141826870,265991426992848141084934967,285334240503047353600983864,2900529273776128825,2900529283439805242,2900379739120747325,2900529272702124864,2900458903957947203,4630120473598903108,3441156977833558853,3441139385647514438,3296967015181075272,2468265085220176713,2468130931916424012,3693384924576105294,393660597945167,3224940212033045328,3333057393710482257,402469307433810,402469307630419,309520136673969680592421716,309519841453954130643534677,508035310175062,302267467199971058545214295,37783183744840985625432,3188911412866335577,2972668238117618522,3080825021809443675,3044796222642996060,3044796200899724125,2972668251002782559,3044796222643258208,3044796213784888162,2972595670350185316,2337513710559445538330243384166,4215751927169205095,288967807336567059718390632,252695900208876776013218667,252695900208841591641129838,3044734633616622448,3188920201175384946,3044734620731458420,3188920201173812086,3188920201174729592,3188920188288910202,3188920188289827708,3765464516362781566,3765464516363568000,3765464512065979266,4197814496086475651,4305900887143367556,4269872090124403589,4017688111767110534,3765398553447908231,4017666091201020809,4017688109082428298,4017648513778926475,4017666099254084493,4017666099254412175,3585298547746292624,3188858635233543057,144901349133823219849134191889670357909,2179005396702870815664835019671,3188933395314918297,3188933395314262939,4630120477893870492,3441156982128526237,3188933382428443551,3188924613448319904,3188933382429361058,3441152570391806884,3441152553748612006,4161781306925269927,4161763684406018985,4161781306925728682,35274102256442300449707,3441134978205762477,4305931677227500462,4450082049675445167,3441134961562567601,4305949251964781491,4305958076243985332,4305826106662470581,4305896475406648247,2436561007091750084027724612539,34979170574622059414461,297427630913880183925654463,288960574339203587943449539,261158970269240612908385222,1862017788374426322114429469641,309521021829217317921047500,2535586537648440792181857600463,227302258882196275537265618,34388009956585591948244,222468621639056402794038231,227299897410698060177753051,227304324917506126621852638,78926485713477210649837878527110541560024983061472,253896560878381844193493987,261153657138559822728283111,178940503226575527728792555,215210638998255837792584687,222468621639056406016050162,2139341748600753815682359772150,261155132806010540784632826,2139339328978659500904604517374,233348806892024047205663743]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 6926037500260160575163394012716113020837360252652915048441256999853372961432368910621579028333675891408589159657689418642819536344137492395148567514671243584258193661760435050022131183775600682927814609654196116789267752455261742340834240659419760681872706083572562510834353915705614780765624877361531410810230995500660017195259636318046175947638326405584439460983963221554486724494201324701661426054175018166255386383568648880592798978666330726261073710643816545914595767728699218887573509553234008945954476244385213077258344632066463678532336094996278226637700497015590577591846943743919735457113259715683829185710324420667173891334349670354731714488631403960080086315299383521595333155426751223367846349812218018321148508409541046206973261314369100347406170896072202871149495150624197869122368824684054433956935929930247975843298388800163052334602387169439704250679003361070596374137279702546727182930288070616966219170182513654098713377045753247067781145793099177149880986826908028497196034217496818173048048651552407975825998990253168308100841429282945573186004721453454982097411931705241126867463483819416924284792888841282480921140128274616937058130038281786445715252924082333429948070054635381791159408417513321307329734564728659553563569212407290793760629058716452511879821941035372269297342506984511843048391811161747370340013077763414253290828983483823019559819575780812741474566484990047367921219124536350644960647547604692641805562184054241926501666244456146021981920760301660851529145389876420931433671801801922469167413886369851551806848691092530770350279141355498110454410490994762958870189783088397533165520990885207416591366232162745346243898228329811753874199940668372867911688983570494910279487627186194368270034288545650902849579859855503339518332106389077139440789743152657688089430447748041392311659616030587532953316993621175748844933344056418036484211194635849932920101106931318087520596771180057897070203131766478774818908577996192402263880558249003138652011113945601801252866340320369656575797054663422359484908025760980919836668973678585350805223927245373943820819268436223600468864246568307686077822515695515470350767903721947796948013813561438569445380264206327889682494805114628977699921633253165329606215320902860775115875253548373807610872102182408823859694669801839122260401167404287987082082651615219008817370593663566151283868705972261835558902227880637828967987204445202675650540078674857546129977599434493197326725019612893421689539457398823328945568073164559067447040046980894743382460709129502729571790820638854827167941353093813932591067460243236541324775461024671918361335973633588270529578384734782519523273748548822902466896064209098779108745142038923532963364174083811457593681474709241376242210184894005642509004423160900737915511414228925241673272629073756934733088443604156886895897147044842865774976099981908715123397115864754015980082723309937104264813324635513670936885151792179027029331933368375272177354182217201018991371687374885760183385163595742470354804551687767636589617941423817573667193461698700341045868832796167293030935566043500860107950338108805247819595019507663823894483608102408504674698482913895776389038474110118382642902923681797750148550829999418969352998335453404881915762110790934817397088184069279527198679965861362586838794487839651282775770969399414611317501655827124903340830594267382588654171309997636278105926321081845871182217587504400487293730518914433846787246459481553557918101521518699442056172881977318315871407952745031947973567043909889272201550669711293354662113512877137118344615268627305007697704448283180047836655198338435646293029142660109697152996054558978048548205606203387996762764470791733389764555371162197570371306388577200298574181280194743292297623119947235093716569568731536457873690736913187589894638285624830)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [214000090081355298722169857,261148049256180663871882245,27303343091059478250503,280502668286327467560158219,1176114897382076463521032441013331426460853,89161457982718273548535276255307956977545302000824,261150115507762287208285370,143567333845580147722294597092966450369,24352170440183073260739,17931472532025100451799034669974729,2060181287704068120257170523339,17526062023222714032383129681839309,261158970233207414619784400,227305210361248067991782611,261149820359863701973779671,2179035627817570763241108292826,2535596211121753634608466642141,1393962747637560196879402538445858148467936,4413712368079193313,4413712368079193314,295009779653006064391701732,1176099611503523795647918760849948941665511,19960307770096206695849335431415017,157531448378753535090328526316418942187,267204928253599367701546222,69792323650986470628474871556339579978598083871983,32470161141624292918513,295010370038774063212283124,19797810808792143845019493331158263,261158969818808070590874872,28041321078955369514236,287757109908769475543450879,20771623968550035493797628031812865,2535598631334360073257549317379,2535603468218824695829374125316,227305209208150616826889483,261146573588835516111668496,20771623995127216659456479262950678,193440528647535644902180123,295010368723722972020098334,32468071220708540957986,288967954964510066754929955,1393954106114065040293544507804626042176807,170161143768267149908631502665356952875,2367204931050850553443844572460,35273904049691459274029,295005056259511152869819694,1709705562907935047005043887506470703383856,210371393944979154694849845,295010370146974803480036663,93547256490386307483084765040079506961152776914233,2535603468218752640433017275706,34536322565486465271100,34536232504485276042558,34977260795473318561088,2178967919116730649118830904644,261147459050506075830666566,204716446090546360969355296932366566736,4522067079435601233,34684058707055683257685,2535552680641041085551484880217,2179035627816958242905461048669,2535552680641041085551486453089,1393950783449644545547652123200559959688549,2139382852079341359376980788584,265991427100947724402312553,12981980203655884484860065272218989,1393962748205616195613820747478534190679409,4449939106989622642,298632867258570470497600885,20771623995146403237001125813044600,20771663582629964478425108410549626,309521021757291681923483003,295005055701117575633978755,35124870803259837334919,2198842661361722366229431207307,20771604179638571621174652308571534,309517479477901026290976147,2535523666421370264075031692695,295012729672812405223933342,37044827386399963760033,309517479982480116350469538,3765442532842063267,4269801719767418276,35273453658931121898918,2535588959633141468272687072683,93545739397176614358602044198075169779105505920430,2139276457161059078628113040817,24351954225629182444978,20365975776477002337445484609947061,2069015164136825738992925721650736446195126,15253837913429559394656975781250488,32617572777710674953659,261155133094205713235592638,9634607998827593566214904233056521125823169985,1709705562907935047005043887499873633617347,33945288105411483813317,9634607998827593754381790204434322910490052047,464016455681488,332092513109457,340888606000594,233958488471912458624851263858265605591,29856974723800044570442618959873496,281706577618392367849555417,2337443590943013993482053633498,2535598631332954807236491757021,35274372424055123101151,2297877871589615669211180844512,28558900509164714133691718383453665,3367337155829680722555200914915,17850550866327872476104103329416680,2535530923371389792445954541033,17850550828847777651038640166159854,2060145021258005555851467179503,696981374021505145368362236227499430135282,309517479838261557001700851,1808422781491412321993773776957160290387247816992977806591456893373629749160101370,93546631873480881865137857586103281141027896346111]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2417642477825676297435830814499112521741510214442650119191121382145000817324003509894878070525269233962065231956315670984136494079373004572684335201503262616912900591988810252655555042393766712794299821998126877978404443451662306204052278841055806345208540914881745105678629379719274709498106216112409512678417160126734395439718320704193642688160035384185989666948611627288273848745606930439662962786616458887931131840916341902013368440514245041626764032758209883271512864131540703208143900490630682860923584947739378060108590963657560503114685188024158492700536444182110624362789787898392734963366476960506325445026759097307839782303118392439106759022017748916433926045729553706053215971542076441477406577276828402481540050826624222762221228742750798317111136095081975606155703216209776234423159717671648713440475246310966591941868270707979259286347867149342637249744111011563582514321214146333197218807165495264781870348476960622996430881231324676210126065908466831119511385387010686340155427163237032419629870466898628978775141484504001645409251122305201025940569628310315830272426859920179001773872355991568691558959214212899211848490252037161142462759689696365027102245346202375547220551374160338283258893801741568983594224914764141115627520063264124525551187390313213646302106750832004265737017687315955131195392293720015672074052134348089205030832735559692084523409755623020842259677405317758521143846454940309186122518065896497441019040066666248690097997106718122413121689775958825847194625843073419689006828414723218232397875210191058874717334417358778469468014817802559325039117955498386661562910059653143864263465701042172514844004893340688969806815574637795034818810039362006963402901265829002719707953792519006875588671981601245833181032074637877424970304065190898216972535671526278754530109356731575105708931164548640041792252062294113717181549061323209561843665425386838320673131793637155843285141990461541355811926477563072685121865057600486703480572636419884070308399880645484384087326515758885608555066404454481207775266068052403670251618821159012157222045227580308100594949317561538032799936563647519010217316868071724401849520942790586382006454075420138726718485877876038599651843204709307686897215643450604921408788724989584843926294196774085132712388659721776378729179930001116044316714634770947051279922306911055282107762212915483102878798228694006556912015478413083637744556631333543679331185841335404608893436856686220335923181301673488286909589012521574371332766752301766675304408864087325401271956187005524038410627431433868481540572490846614336891537962809897048263805234732295498157635528182893742358184171407485142151337102939627700811055503047251636353388058871748413211563330080037106144928764768550151050639531113313169920417650903036093160420829438055745799371209409914064412109401051762919596538764679947207055730350969083736283899916328375420009311174220901363555577257965049434258350383996028414687209052802640412451517895433312545712331503086224648082656933921412822508856917083310386931321655832886517338542360360602981490467262286327242901589278785195146081990463586428096994206973686687585724465293300676425717618221344264627510043507582850021590131010439043059057038845)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3451235226183308672337691137426719931859109622165062282164746892527140,247843961633782423637214759,3783433712218764044866278082088,17039163282459628463094450752145826432954615337,28558900489821163078004112544548399,696981374021534855929304634939154931467842,4683689542814250244431910305819559162874424820661474019035,28558900489821163078019504096724700,227302996751809671010338526,309517479045548845933938400,24203155159782993577700,1393880988675282488115675223072883993659143,29731590826555418071549614058571167792407410750112310910699273,1393962748367885433997987246779476648937265,28272869498274265933829886854173981019454828033510459762171345881785059127,3733781919438559667073521174329,6277748292023260346717654625989538323510262652983167862691,6277652511051956228664007229300341429186286481788031387576,6277631558964483452839771861274579608552916694339095283659,6277520812216413066340242058852695699490819246394718734323,3451278015328528081912989554723944515861904111639746685742339181266943]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 30569963431545749854914878835039593559271939716585690207444139232660400423517896630271137771059802361323187731500866564018996841964944008673304490766295567683829032686711136027669014143931728958452303934983784037233789017122645443395896498693764550277227921362662119275750380714774433843699222383531521112895883441407867571424284160217114608263097499444107513547970217992519107813932462442659031834369289265150641711885030473330453264101404104961437539135483852817867875257842549475748253256094846913379425568294750163044338771357249241510231498323844788473288494127340727216572434281735476486209695978416737820722582616656139105702437422281832699005473406507234804432544101814176853697109350107807680727279803685238863359203670838050720624802637534139494723878931752839689154347261474970555103570191904965879344262867879244006109435623760817833274121416833322223550499728260143266874871063830003284759816338427030357621168084526167912349146386621197105019798836955632524275427970455897503517749322618997528381448137103399521334960141609449940023045727349597806330319105653778891136163090097239927166471647800052765207871107359777304682556747880173738663050243523062525958049554710004715637907498588402169281205647283904133639257249352381868839858586704296445660161034526732170216528652516285611702969087533466076465060806104828701281771814675570557279701136616641230080411543610721154608872619636685575980856105487394671695611709227328199955014171924849074000685992113551000589644982251256383720062835176213378974403842402696443480789248812552171103852621840050639734996870964628855337969104194022396216984352133165150558120108990883060759400962240721078680058364245547607959561569168756585926258530459846006785290767971762114436961573426325350285257768968174301516683721284301778048657863554744226467049508391159601297196281460913609275825538597994748892513367813170637284105876088641766627241613795435604965190244696174593247086143972214728774124429539795059226145441278668639494459114846211989375289538796373707918235612121433376191441902830365391038099754828781726245442372603463100303016016235109119052039551511677886629083429582644026526079131645547118030127980298703884689612676255798625549601424711564458249716145338027420769806238474149190993236454331536137470697392734498035304789488928152592832118517081216784331697340985637026985364422645189682455761420939894044594645718610363009980531828200576612319729045668192689314904340726790095125387081703119878467798872148810387363068366382601130139843619668672340926760178063441892056512266187080938281570770415726706027025828126658046905515251454780386669804026342041097182740571295805607151105731179255433860198482424217521601051095929327769571376557341478495934464730983898140845843479871794977888537103347567396334013866514399299221)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [10304702164991035805320445764061336,295012730825764712262682787,20771663611646397596335467165927594,15543204033792645131185799019680184986982729835816088520147368044188187868870711232699,253228318989209752806616308317693298881,4237490078075238241356885530275581209581111578,1862077027363117149589393525021,227304325025605711818475807,562767287681946225236836034878582276557763715895281958,267203747914057069894879528,2436553755900015486608018262337,122302606976210525231227183333777131875,215211524946524076824611203,3763492480381300654491941325189,5575703570041068415326906460439769056972818941,2535586537500866839592181189118,295005647095944783226096127]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14142332519447954172593595957179733301948067843923827743827620592805429416503322498769537828446728270536193290785157031574468861295725718078925009195329030982593921361770482929225062259064117918085626224413041844303085958591992978857845057585665591125091514418224906135501868385042927807491008913482213998380972865030386100319939131508555405081542438972205338573474852150098131007430190466250023189738616286351807681385711314791721081574855789303492003426504101810721318926556331144377712226323536262293773032595454590881189548835651189294683075339111005269323283638858454356326438617008246064783395204692814335395308985830656368234147644613331792578824549865428864663758045551545255771900731981330202974988706696814505643451683328630499725886314727602969196873837751110642770017246945614793312971745406390122081110320577074603458437131505061709697161283903529800379602726692389855740617497588740540369656152503698722124526686861856280645644959818956359487536111451198471869339717358241570608450135903188457025157095462583493833528841545941250743645282134746401509913623411732237651898226538938488246262161888183217620894300519951470964684341707782399203535157362814887514654446752354252007563357634877726822541964203690872749617628880214779760432011823321044487920553997818879596804073391186524788627417361625383753321667931792033077116440154273486464217627214837876469900339797961051200709492129708188189081483538401815111311428704315843770937722563680734997339506112794745503852030695905214943837396859870962336841461212184748715026016399794989864771348432318801717844559275122003205529348582655472033740331896929401620871640931137569873024599416943897259036604983545971398274369428174437153507458320479020641388311376840796656828886370475138877571011284177860960172965353869649277074782642067382769264870940967957709870004465380403373556639844291927215325974055126268761727322512530434973580975728774795550655778555307430314858999590817384722804612578112602575032810333880469745925296850770447090255817651004760819356891177373968795234311587100176747670999738768235123014986698823401250725978517135469255367480937944567930821758804115265910151815314536435998941892567044813949348230569507106056342566603209269849303920148114424378547789513854179815298365857262078700413017038434368540977922573090096455834020028549236802097312992250773584467354191114531297461487855042154730974785534267720001189149518184579481287135518086420470490132077478439436404759004900718142426181837113151512554745663727637039779286823994466890725513083355699865120586297506836639241577906426996465580736183344143129017422407862003107690162446650680120218751004053004577108302819667047725492684655317109900480167276110826109702145917527400424112054534507863824221827522021844396229555502431079860566145826512368838218920406132915941886654432777)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [517270408412629942976892277678680477714949,4209121874843481996410426247686,3525789856442185996880531573256,114633656841,2476175091301586310109243394570,1290435816017202520108163290028941621217807,37782823236946188094010,261155131941134673973365309,2535528504485741876639500749398,309521906696472113339320926,26122913731888301886048,288967364488604090190809873,19482031767178800024356,227297536119247087384546086,253228318989209753544558128860113292139,4237490078075238241347212205203228518768626658,950839508352725831081873558499,46042654277507948467371888312463381344549318347748,28558900489821163023960917016103909,295009779274655323624328166,309516889110017677432474599,261155132914114527249058792,1862074615857860480610784922601,47139003643626539859896437264119169346705320758253,170158709047117440191325819968521391088,27155877354625513442292,517270408412629933303567205325989665229814,517272402660291623091141066796501834058744,1862084287411306759111644630010,691188248242306214026395898931627426694211062373328694460497579007]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 9901694462998509473550334588314566246528387596533773635797706221773793441094073120110727726785372754458895026804314873919346585941251415882338812597787748045207204076450105629756863941463698676798941519214271288551277942594787394657485681531106339010611924441850370817906264735138117093697029295798125703364420168970590921973579419538279538561340530648239285748221062848261524991431362250456540926321008510886849972316721905878756216908392669074723681855376591982739594141172641087286688421401473424683788773048887300116819141357776785258395174153779265763352727285057689815377821193852761187601279738441408603972022031373782197356331392571047713936248360397446199956663961596584594912391868775292525879403620180188211629647819735524838974236927747367294927140671558154871177644750845650215945472825698025359375990576372928521089695026199868517127976714750177915189287800798626214303854762251620321765829919206861637100480443147354423068624762535048607427644257950380360436598656780495727542424059568764643226702892651164335258691254040254360374630729749772610581647726295190558772784436282910636907044484964511008634734286490204788438019540787485752232290462168636114969333491547030533442036762042469627647551826372468302772299702820564620456679746097844647818980564480266924155051665979764191846470586183533467636080515355865599430109725856623690079058314797933194153208282599325049604974593830286015732910198371784498844231311591515584643250327667122110901366888291978105561659240033135708742457146174817926111453933300451637971281568384817709644474199855961068175770283573074145630391986668251939447055687904453354944528301927538826059227082185067258272355301321586784310274301099221503437087292654461646266118525175096297855319637314376746368442456092407885161573917085600158236163550027041189992944461233493597063911395381136202812449049514167834545143578060350188300870075950346693124020694842334809655748428365181518969619711842741620980698519685814921105981477014175207650149512425576151575474781415371093382658235189029626939859059033174865453930825834315897961496698346810475709325670842263172882641055695355384710675087291471752841861729084517363022404204089675562399969272608316768947348921247615685827128284462202265510504714565074402200253416848960641705185796598044736544435643152578315705882129684555512695890906705711830652991654585300511895735443213310126386549559230679664667688692800760198065903626699449468662462664004566917259169727371373826150306140352514397354877952139155228508514494109793818503294512652681248849096208164297753284076559784561352096876270205092692863719787111396905480192947994919986956663078275225362185854343300879254756187205949776121154401715928695864579646808942618889703588009843393620008401874738978913210044265105365091352594414875521124514973951721278339156649657376190177828603848828813359472845159627266456558534705207772049197947699063463205968653526692780928547629164261346970940)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3138925047558149440879212767801683559973999766685282913388,17850540996659252407963183596751982,146231631844632595875175642670782008446,11419250258548051806451735543653071702133886083,41985057381369819755645999975498360217953636525478911634754722,1181540140797964283257385003646131569839273,19229903306032594525466783772101808,135591316833763334302910348138618866892,3040758530706603535695935972872937931657647603820288724259,1023675710514405512932405553099498145336618,3195089382272630541431992623058987060547405628875517602988700924562814,27747218061667197406602,1399324177317992033442748783523064127049115,22529012231663101289879666942403041831913825134282700654579878410907209146,20770772142470139824442782507388363,170156112898653103745347337465875025367,288959394504172196780887512,2367161405736433252528250473945,766334008129285576809480287614196562318130034286054883,170161143778169461150926210684360347109,170151406745724802009860505818658393580,15543174381972979279888527165928180161665065967838189916357490816525719239660759731711]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 35788147762859904159687481224291239589407302318414370995704713968039845726599130714191051495525912818251464403892861261043143759508799194778200541824923114617698749910618267315912178288225188906068587331482700128164744881267050257123818982839587650746542402468244073620162768460755645070659195237561434131748347236519360184268664125856462147422214806497081213422912437866558881933557571353942669950455152330031523196942235918220992053868501406920843776634934335654469584862402591176953565634536582665004899420417836851460477602465229447117221213289195737351885344381344339849736966607433038579802504650403518716611002976697398945685569438690579908259153147950532666538354155403929716693041418693377350360228538520110464267820969203404250888111862048544977004100278989307292988897069724851332397930387784568533592438399571201312944940082605448077830004128491120569811683742293817351567809159454050393613255940854756672807001876116720553091258715524784970712028830080751213315028985596951921645939642293383118597177487735862549300592507845026621082519925552727670167914157056438298901078216878322367436611744924171497658314350946678395261546467335633478000374243282237760738812736298812068962570539610468995747413297381221644468826520605521549208384740566433522587105598684812598032958924700184747493115275060573550789547958916701600053816714784297995645349962684422785504376624514058047624219126060808128856554730605378174220691704054322144582790717969314876004989836583803975422948331301626534874456886549642506870579830836978380126245323708171475222169972856896141091413058663751186082027111564356114352928651499639736459211667183304046057100913525098107320576220229854444211461223210586305815041733092999724811003402443532613137920271818506950334048426285069389692860182552758095423803319351393804763914682550643068206100322557644876618187890996880103036547972714141578887049142926503018703386640010234355898782030970519024845231542435542670274908810333372645034175271070940216792540988671760917821547620701923650890887156643149894331868835416623194473347471866675365309711884469384600808254208987235964246785245372255050033752125305600535597580566714059619101378134047614864464351833031710548826216965032202191979389235155263830964557341968203525754997008955151857405392562251293696703561825276100742301989538618979045144704752587507646811900930552707101041760912370943025384601187938364576395998366104720146464782408637235997373186670007644965563186637106827674080456500434617235773446590726576289511088141797347916826937161817931364871695078999262019491050845223650271901928826700542780444116894975974829783597942457304850629883178705025112959190566869840433495903531932977043635106042172186924102942692569241320212010537967958198837731775519272126897886871221415244755872754185664320219453368770861269956246650748)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [30506011840789780536712614140759636,1125484878598530002393701526003538914682619600655240797,309521317247553995839917664,309521907597321788165475941,29856974733472189069180194777517670,134469569977220532463045815274796621343597138562668,1279545450722970522794575584202046189522558,27586226269962689858565979925827202,29075095441968912060096,162184964378315542895138662998074642113,2354197534146893520695058487087197045302766873514457878267,227305210901653616742780669,309521317193286483294441285,28558900489821163023976308568280902,18823264670040915058189967370768246,84775302320069925134352934378095560781051101761411,18823898505014206671286427134742406,25111349617368562450185462356576178580181234140552571012698016,11419310128965631012082543869572819622143250338,11419342833296431888253199879021578154138193827,24106400332508322548159805403241806002686875245218612635684816,34643504541972847946087474830397393,24106400332508322548159805403241875344254479495034178499694579,697449047353162724011767324687747542651612336870707194,605613977944623922023097558649672506202201597640530714448733294591]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 16053061688588741307419831775430427948406213244152406909109512462859925512981146110387305490477664550491414204727369996928476283907616452908236853530943855435121650416255903679013830971901901792901024473145554536653257397667956083456571362606503429577693636077236981476448463738911339329584210679123278858373121751165870992919967813068513529137203819601960130530702248792979976255249007140470593993187751368482573005586018312802481546357756281581489684592684021428706624698286596288503174678528950250117135487381764020257072569584005319764642999900743303524234355539279179761140781055788344924799791262716799421717810190011923968891120896425422344124463270584350063128392077279211118270182718258250352500332005154730700269876876019423727437986074518251138866031763483620959803556409150663853508028321012449260926068677177117367322478670676559388010743049215113850989882302207863683103377643206075713682325690073920596155661916812955787247800525685052633490772775342371568935800020848944748454213011955940223273291271654032265830969799875231916684664160877139142808194399053209663401629690604720472679091301932529232909427976153797156318225179198287197841891768523801877258080438732412222313371938145789920536793534214665897537748783980736923784089146659558675526053259308547816712232149319600293233840582044190791710140682430926367813493174019716178171080753169312913277826484845456433153427165897781352273593989741330018343611650163058546792063181081748271259469555749176865346580847518608750198184552818653204128441684298427903775061044588625651395546758596975501636153483072377809616615009112769532119605157542628122155028236959950659256926403659683423632505779678046212505904148170059038337201574389628624530264780344213414817710571944860951395371921297862597455422584897257186104093095754748153482167986575534136288844611678165486170083175420171110163198605173084278975291078333693363854782155877120823837534911000641289095282605195749055645084723480142768154645983316927862957391712998907937007539681050334093699344262268464789278766300742138319645291663514967147747226444226690065738285275642186087682131806842914494043835133870768758238822680611127378809374099410697677488148118329597541750412245936156091547006510276266711928797262726173629467254113199561045743519453904822761008910682944202551731049593913478296124560429063775214505240440674273868388796660065391920626180794512702181340237098436841821447920904308776546357371181852427853046245957398261960383221634295468405323111914950597249934677095342137288892815960486900313560537135091036436197682978967855432492596829789153495142109342394591428217538717390105518361012560367157202344832285237278314738517090249021785409301994571601944714769033663343593082441339780929632384180637909095271798223289662059649284600276581720036594352829477529797049670033611456783268786317883198511681338150226)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771663597138697861373962836725803,3644784427818549212905823817772,30830530401702795198805484865245231,284383376888234256637453384322139264383581840444936457,2535598632220308038011507200269,696978715322273232442685178436080498790728,25513108648359405308785167500623413642138728047256705882575332,421293362816436912029868492717416059031586406676651075184802451953,262355646910292372688458226,2178967919115505656817992782323,6277760288031108382293425181462701953922173863817933672959]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 35712948817470359926422127187844478628924641561993812631330114279596690957892670102970684101839647816449122941063372556123688225838062250852463181565978701670805025369637015481277713792504622846485911644399447446953717348871640783372564308964885398395751712517056059422611942767710611243973111282766713966017916063841885883116365259574027494367777052706233700622192647396994682040084321903571817207437990079137733306301792078842127002121511615485516116765045714096341404003936903291042551556176603485977256033298661346467726812852499421890147888738580090413724714717014715533777476161515402572890753940738927724287220400681538331275993917159373208566727355652270227790347076842559344950222778409946597736255864909164704285195319834746649257716398613237558889476073083402215538449158876285483929263753837700923434325829061048967193576672275799520079095815678956291873471343411348237287493861147678484910309339314533148678534865652147059073568309852377228873990884370298777324502352044527104698922297944577002775787433500972080620480295405220623019245279683055528784019038775200310773743209353988581214803937950677017922267776853568110162661298344342459602121909206831813834685247207448157030154785622056063243454081093465753558065348911202172698941569576723222945242508600092228326458072583205031205642353058062908912316337010105312352834045465953207117757710347424914060469762551288807615576498396434578641285824668175859957588147554737024256183158339202515511020770756860857393582544125832423193237638013412947637229170563740955135930810312319684739124448885696226038701504054664011173970354414975271150718437880806411937755319616104725022435544196917835710466803623295545360112637745593293236394226364144244732911112704257185266303471989965457929514718201169587495971835836439875715167067759978895354525083604665756938504002805229055624652583304574326446886070999412872524456259204206502519262737606313651615760198919251356198860172148300890659093722002206265641078030476755875351119592559334117465724263694465030725709598098373787528917510327456934996092795899262832151811414113066055035052549139175763808990822810021779918601276247266511449699662928447156383536968030243978048552782863957921800452435951276016870451431824806076910025091596824225203700771994851766599122692867023583727420968581095646222575588786335615800991316744419317632007561606558100815330011245109667165120403618633070887410558840268428622981845935856743401737969952939960311224611310645263703411155875676359765047406266735986740434453512236113227230174318408393799076869677344494667994293698737261029177173475818653023504269736823277167774875994700745466838666827647619337854216253725600299004276341671996993674757662368970383637801899739005518733663496670967817274193663403667908112250224899680582255249091900230722213421925342525473634652617)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [93545918293216596827508197420268712624887538700812,680631866995914133150873128832839021384217,355470970689502723289734115204068647963029114651162502398546072094,265987294922151439010517597,691536856232048346562072438830242864878176,30830520495764186554722439661015654,170160332115212391907878313500628931194,28964152526570973050110250131804795,10304662541237633958188501883736705,2179035620733156281831045223044,3763491271455481086040643916422,24989077542822864854470064651555477,29074789135630457393814,29074608980639240213179,380165444318580308462038726282658125572017777530819283,1393962748367875472442148667154574142264024,371185978258819240932595286670449282699251727986774803,7553036052384052405337149813215043434320528370988997301015,309521317301526822622417730,5811785838884317606243079315619036662212910345438479176559,4659349192153169184757602351202004156131618525556410340214,5860825696192026049710546420487846556088709997348354446276,284380818323726736860086607448671176977592616438911945,4610249471738395667506605623402446203303333766649574773745,17850590534816694935412564659426294,20771544757308350255089959535924217,1230266877081571574457194923498501231890063531182707711]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 11800860636317470794256295150605895107725263504643720140081172055706099834741689835753514585585240150792983181422799653919936201933897601281341700719514194191932285475366311416614801001962123128494035632140391885383398482446197266769388037318919120305761461679600112168369127198260121586857947106019282974233292548382135327136800855074754466057903106321996490616969218779300431368220837215953506135487251969625831107949202809016368161460572800137612138474259334691192152786768663593949319249922930686623795751081074389091461913369788092520621866112276230527926574531550376891979675998921643152688516147581706341547712867417467154452314187236213518803186664136980364846900621860364352718990375683310161554824134465894005007647266643858947974969179631123166369557907547298142391038407507624995010281296303574711770727763130384405434132566267404240084347589885868608351549650090251528040054411287278234815489263489205568598275011817676816919221792488659203393007795171638461625638140707115942524528111783351531887681576106473930036175626943235224888981806430382476903448237050323339812073031414221269505014250647181022528595920625292438952066019266414995867014399901225169619699747866972076760510723084190356270090405244157227977929819209502689898440003541863628701599587422063170123995854619643922157489240962348449684687595529981838988532374296880989441661808524050289768203282142811037954620086124779077799277246290808515789993054532730095911372412315547424539985334684852727474171644993220164447542310593749964369138538600973930716154893520089033590075714319004252842933204843503210746228920531431341739843567533762523914243476344914625862882953822952886206088939932228744685499968209475248847253262023917608718184482176603382810726548709491516829078919344099572293223056226746228374474683704414190159296678328702884702634657825477016772719205744785969023958808515398727762924658758834458434203043521421498711079708657755676523571659342812456274820749014949515200889039146063942636224040968341984007136630743828561015490714074626537962360995254689592960784891716729131298773307408623339592841759823141747590938815376840520166714976917356069102768657666092407361063273976495110208863739823730943874928697914327340567888158999960355319682689781625640217990184376687375692300746835131908485561145556681419870656728013413084466376626705556908151554190001764844603434289276393393009405462158431678413109780586028815128315774454309012471620944852332611215024099473349948934873427986225626360869921217207639232949262074673310060723425749357490970062404370299136465479699073585100857887684678614830264025843704721340410826625044560818168177038470211183785459921594859505137569045475600205445148006693176908792316500855736583237267751369834502050498251006753650448072894188635418909031101711321011141763145175914137949898221465523649577273268125071418206195878772)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [34388009956583444468955,20771623995141681014752196869379293,170161143490926251438615075308177642864,49418764411785609129883101153823882844779444206952462852216192,1307417024586530142936145745282,28558900518836120690575755157493123,20771544740387521481586836091721093,2139382849275256179978232550792,261155132914114519732606345,19482031696802539787658,222454748174145162297136523,2535586541190810320817108833701,4237490078075238241348421131022838748554646963,1285044473919315515213890987942162798761400,1197932184255255158832721918733616949155258,455783925712684010339980731,658850472523906254343990252286992424555980,1238071821645478170294787921360,1393934830117289168279579051821067371828697,40926283335343356947944532201733774084165368731103,51425082769576663990951246474194915638913443526951525165487596,766315005084106812116947409249102969773665736681084415]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 97745080859574736910056378599727896609670091654070034557243357258617119105140340082520382988064212193126917444834013910649676249467323438679418526624699599527110824327266344735577448242343809138214894985866621218962827433859275921440749802280448775121204263226307813762240982138530791681957056424010923918983186777675624425280435926010923516711432321362033390482413346715914949878483949590971938132012786122009270044503094995385965015406815830368298695217742242381022605505681701988234708501084723407768227221584237784162632919166776622355720146802970414543649060070763020619994426693655360784495754321647314278634684766684863317552656887071706338591422776128560284382437323503535755844082401766605666489102770745009181170495359365165438049489145416823291748120818981297450667926740732784532340743180239930912107120744435970835155857648450421439430020581049372697750077006615832618158079073024732102592488539915037859980598734185052788908314594654738140494633697493799780287176241049967326642465557192365062225635201451102283439472391120417112925768944652673214563037518219291912679831716972293645737526054918496414605971620538408835677514239694672625848049383942640484032075493553609851036942310734946776093730605207356360169658570053959614944453868039743402579683974580092003479100971356832828172978812427195322372993641079028718643617543050715253415432606477088932196889361964616204747115011307851481209635825207110870371646611712770087484007604528414144609218757979371520392926912460253796398447989664791040250276649992089304940621782150010487127551060577697372511757537083415752991531497714464410859949979281509242207050363477514651892343821589328021578411916160516427799659354009036455851160160840995756693288823835174761545106491129401326693659220002441412688838923878482179994819443222942202790223910182703118953302970254828969164008914931411034767529988607734475858438144686147714035933535407879322657182715914388884129036894450279153602782140894720598160830035580937208157882696904163775637788119866073284870783833934365219503187576869780056851824183807651989272286205850699383108686063696575307119346187516250325535179472689523779394605810479405630774159393816742665480099040968188818116912451304673637012834799601559517954780060530949853538269696871926464009752967545821052941394126888067224430421401061386582915502358908472946097419950127749096144948948973624662495622580820833452991204252888562479847609223059309822301223112799454765067751272012751129456887698526135732422293837581988011914362600783318084962499343765299140911132394792376033922239426526559890933660827008384019090134454936972194314093867588631985100635444805193428530743960324839578581572258591854583397586844614854643162477441458543523914028751829591078606009803290784851875653978334965350996269249486197546754617068806520168268849574954264167110381106235099873804780841340765)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [45676163656668791432106507908061693898047149495871,1938453072505124126963317885601132298524224,1938453072505124126963317885601134714443329,83968790560857883665128205353010952274606923972343530946844235,124961793134527297363079825343017145937,1188538506989887027505585641042,170161143490858551592716656074394097305,3367337155829680722554127013602,2535598632220019807639113586403,3773392368014031749746109109993,1871978128940227150820040267535,76533489714124946034071637722334763124478523768018491721045782,2307751163739633055309863344023,2535598623364970281461831849880,374188268443435488427846768188615625577353573570893804,3763488853161065920631754119152,34388009956585592346610,170161143768209113647870513212121176053,30830520495764186554687263879354358,217231712916022553533694251446060013685314221053221892377280698367]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2367355985352627832368486870078182482374522033750459070318751058235201083408828808980668746381700068214233170804430601895216976379233298515447991122383625118568207072046875986511582260553050730185458496913017546138783310660461619217528593430030286275530020724500287101349631132775712717353087843721205187957997743533611387008134148533403416732854721282121449846278530385350200669742054570494962503783324697732394111182546805763739140197391364821350078888300673109376525036990619585021416739877630855238001935182627626076524690335757419808922484458491067580098208374948689568479654698845844426157396228659762218852453433454579615338950458439093650781197029334210876456633735468829819349389896727689420963007630752002157617594615575135469050751869441439060974191143144334968241414243605934141043344343992870718421472725745559896585528124677389349210965467692771651882389847262160320346717804449469520981230397335089351696185416058585943318822981948979606880589274321451490579946084844547684210073876884114357841570912993494216549875649273798968789993525779254176805583652899835791520247274745816729832720925684048412187820588198075213318530989073583155883196232496720844551105449671646578215778394221273937940874324096434732638546623314107081416489922017055184699428297239624805096679155511084304570782478821605755437104551996387223426737805576325817825025297684180961490263715908662676333251783882566331857750709196560083755189854721228892133032871986300656526329368577968567261086961784834808293872240712128685853562743983329964340768065508363352952006560675523048416210447494339119904652835661772931312304695485664747780007405579325021251164800576329874958524976271216333613047478825363986007245113101113935956889203487341768331285823648651145120051980585595579177077532722173029604825018500710165044679891779036475119544970979025963365087957056589396953458902147662240201720481230310151430061138017656289185329644290054627981603390502528333416237901973061693307002634037791128426515839938999736014392429438384056397427130492629416502957493462873949077655209102674788405219296627816677658755523658448927459957730997891599153267513845802558107801432030931413598962051134408204222752670318943332976051793529285829124306041233425252189367604645780303182700779950400042169663882360975093238009212179252325728068204710204908023497289048873373541373463929378486406706574397361269474350433657286105545931977695963097033183577188471218318447004120672863239585529247796405172961889642709486320167870064085517030554465092972883072314491059009923907224858204444434867846806298453433766981524295318798600196228870487373506958248543628456090351180867957955973705705327385605116332321273921470546011857637376876225817838278648729700741150250524383399289135306035468910880083620570864451089255825096595586545717790483094503595727003889159525918710394821848265062657193089893248884619241150333)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [5575703571370702079114562920350935937865406508,16770982599232943103752733316568403291256150068,421286130565233097545750470762960413411880319625413557290516273208,680645826161727565198400144518654738716734,500954136062493824407581913666524193282163,1709705562907935069974929644133794557384824,69792323650982480267140126903090026393982020147334,20771326824241697713866615808121028,2170481418078247493514008472992717083863548290380561226752610325944528,47139003649071057649501814264926733586796902537528,2535523666421370264075032484154,23041728506159402168703226862950735,230923427017410153710213500,253228318989209752806562236530836003244,17670155843575877232873832258619423995190835495783000965835539830305642951,5321198706520229616992196507441743917556196173613461854710,1548300534813573741801901014722088260952452468808024604074806026414347584757967459046431840767]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 10420824252547356206793390888294156685708597301519096316570963927487004574125357509961209677056911039066629769823731067257595230795471966551936830831211295536068842425161919424141312798309556266161169031061850889054440388426675033784826723625830704286637499963046087783878999466518409971521884097626934037434867909841688435849695006316078992737104553253692940977467788703952597360546046996204610932727776105642926077477173740544986190898515808450067412446130357045889523968466588051975971757651631051231172762881943801382445801053719142281826161286173654858197164660743040527367192609206597416606030040155742129373367610579410432853101239367543615137928661685905752400871117550795009895625135264155542564547315896210913988993761996776451277335683838048787548223562186797133869043468912508623216099238489090628758247740532631823700205794693270747737302406314475163023920433423269889729177856820255232838558360148078661165664430826657298911284198667974739322402272827535346892401333427546245072880391563993336655809034540138850430523774649757313502671060162309957213960409730176393721330113018465837737922456948494487193251640582126248842665724996965015900073116114471045404505935059633963032460259340651858702776911444428721947757537234019877570311717100532227435300442469500127610568083795589936954571110830892929401729735598064698797460493479816526774047849909408590659693946341730645914821365207257347072971434684093126352887894172087814044103225057116516339273661547443113850075101136086263170786188348444487454567744038738950550818276829058320906827123739854476497212811752047802955655413010729397119495583314634620338302880857544483516170693507210688204129766039631157369881699508157769420363308342101269191146343574145661101418730804352145673914762325116606323235137531800650710754175067529212699428323559936276006544993296831669992499442569207061699304327759749487860335861126441036252482928010033955439769131582287746464285570702364759327473129622373122492515646903402617626879199547220336204485756574040532480159438800881394281208675509103328594781076238445123522966980224826269876408338512636062409318760585733603158402148147963188835779346989208596544328968729128910537944530385174885473164352497522988368575459520815222388938817997695240830964139021817324228585797485618100709237084122839336069276946050916485573674546247734685300072491310345033485653889618983636433344908614209822854685436550719379185322811600877842820252420684790665399958592789939166763631813794174272218755527282816473991356115115267507788746704044706190107517715813162240496819241122917590092970806321717533873920564789118828412054558666423680437646267651105267703434202062847933131406004910856511545745092322610864393767784373646580135828699796021379122783888631270838676281035393017242590144635708787921680191016839316043361693697443101868776)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [23041778062447780691442246074554888,625328694986399882199558673339609205087059908269737360958882503186,231604498901076429327353512736552250659467951126270857866268997265519307577878,2535530924109403565029295938131,1363680734654982005611184586629563689819313189776187144263137475369723591875811933,85080734054251509660946404087125170789,233957190397697824917944151030761282192,79292039670350921849982880584684960019227418483345,3289468959339473378465757799806017493158035815692318352920406145784480,130084529455329796669145105623753493970733078567588,265995558306801545015483047,19797771156016109621097509833824960,137396409470041825716845828321281601306563267222262,696981374021534855929305049270319038749435,2139398573428091102713608952746,2139382853850444941256790137783,143571552982918521759669971539892657089,45677323469665619717937611761114426407541637569475,3065353288243932222401690615180328395825866806242106858467,19797771156017880778713777266514916,10151801248957969940774661889765663475392248871903538895859,1363712399315202707544139428064609363818556203829044070324491128582656429410933759]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 49503946980553486704725222049915145907609864789125386225491238456192640817161358330221124726333570567417921357646194679260772035330306919760273131961785336843421550630410210897654579139146683757894634923532519889810941872822872425034868726880101857262551660557749190310808378689914931672613256199411856576975599003639187198242839553682113109702308117828658838935132621702426908161888415785519363774330687162558261904490055497425634212328957654623214249673005879679574645351229030830092787950516237928868812443867662816793539099969600385048655334681247288847877150752427472955205165120969657901453581134060528186163480029553906759197890870932854843444589130392527023278316531725267401172906930112298606803139353973937884358845146494893645270047682601095052042870717817856462562332296966354671560913106531567108871081077398854056146128177041463988316022323721519106041198962735784102564451787067519500729759230206212042802576783342854353581605476011130366630803935452214514092867550807752532766204578394768820865433896110029807906134753050250103080236131234899854868405254301412684258335441070726985776095718179758728937178943694516321703140784986783489211701780219741607715398409207105932207693448328515754889131199707440133029281444363276724672332330528862207374921652587014532889668429268498828816620440287107375827182195284786464223608370717877719657067009615500636948827493973761578265002472164867525153550918478220453063934226656343929751762112504279694921532214729954502198893914826462758339775825378308367595629997021838011610681722436788280919998368142258717223102125898784686128995163284454635931417909821938982672372988345077406284693276109425011086156563322227915021301264370089056043738081348360329118105287807032787888835823043732104100330375092424621305242530329613234151206899465895434073497265775930675303022429000748576698699450663086794533140588665850453485182329822522558913735973532098992780509668232823520420092618735275424424928121648911841099945994380186227917591859548372340982947952106923101090003880076409317897439427774205426314225751317657626422568888064246110358472767341299717942609398812924766586634015977157893223815530667734490749391089884418887970756559455953414815633499316063951351942338518998766287278499010186048390669364457364341501443507034565817064148119678238081677598260744659911746789268207167913946375489776910832939836808811205619908399511255809415945992270007978098641363892064192660257002072833896404566265771392318860851755095010164842762397292840811392404762391619535409249267360336556992333625930682462056753922255371650844852056583850807829383007606533743075309653618822281010156036032083956199050643400863854543722269580918098286452691940384704423423515452014331482522093388271150619407738705866966778081254021402012263929693402345475969384416714641738381359589099676)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1053669613641259913170790741251963410240296709375417386,295005647204031174551428214,295005056259517751550958711,143571552982981387526017832070968794247,261158970233154638063099017,5575845149438537432978409826606202893078027525,5575703590644670326792693189865704217221717389,15497632914109742028543227503500692,138852290470237246793935557524841239830184676744599,84367312679878754617520162022859443718193379658303982419500492,309521021757291680311762381,309521021180690184077532622,302797949308240991164961556112400892466008485831667093306354097626,43591259728984471369508382439931519844622215551007637912083944,401546503825610318831862409694265800983535335516487130076883901933,42388365009856058952984241292279078079973869379054,5174360963117194696409209141979780315047681520,36962640296416136438345300402433256751332804117426731118419451,949366197962207605695536536152021599033150565178529169964391502749692053568694295985874198015]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2425282175580351693447088310766975602978051197764172171191263075752275492331105907165073176588678036171352181611226333795886371928684090613324438787058486103973986557134912276771370362197830499708966162638100062309649536402406177286605529901704951789587145232393790234864037558912395361111270921623550563848051709778375750575731799955738332587298843332510211595980541995559864411925588947311509817891972696485801925671017118856271673364124058733919492419390394500761236271268091798566558354658179860555203677367184245579750264078537517389332535997539242408264414504929180674826014216666883642330629335035793022398528274040611796302336289493296843176780199895997019111616322393501654317100495991950239162738551354799391459496302566941558884643365668190011711886180120239496131842898273018296179673505441743269055195399408663528876266085759663542086959971421537501157789956710076420754466109666725409089777785424829488649105383979521062214940977790472591955703142722723478524603755685294945974691442916743046815821006218655592688929140968435500681454978075345069195938724345501971801085504119682955150552863319688267541982406022773050978942404317711741800789550951507559030200644890337027305178892258143799095249390568602151150148838729110707371872643281998053067730693172128767796690921805209232152008363619846965970665814908600456046592145006951504947945254035691503533712490184121959156729011571990575485588416596163770413234971666987739526379132883902092864818511235579022432928933041229782882541003577998056153594121392425391842243134040256246185389309972983689368022662076573917270210508750077883407292063675495403364966333212886023848732877051324683855301726334266001788186024909532004648184760640676302223941885649840251199116907564817343513490676766699545390076439130999519095502381279881367393661364643731369906959273872949607555551562059486330056773768945055113477638999559379051800435385490134495313326809704424054778684096956328783613051127043516115998687359358156048353921609198161463568594329679364498679687364576109068645912981932647765394078139456220197844132492854692332714051189781831171294030282901665273629178613436781328639739178682220189011590319488694050453859180275838053019612139682184735186735728646923581302401631689096182067086642032169632906461373635301361157729375901357748965171092373729504560768226119507641950005432575812035739796092035103293782301160030470313296404223021621814931707799523414439136821932890815093345502035321483548700197892349641631349836006349670683141065617444964349289819820853285585037771042293133691676460928198393970496467031009066044675938378103708349362279832650238787032104558171013992142749493356407992548013441112263128087778869417751400624790510829832467626287912832345347660732980811245904093216725431662811812)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [170161468306616958448945057085981220516,277818063226809448945831058095985024678,5575709036491769057593024476763230185793445624,36962640374247311435569253757591121410421740622072079107251966,83085918346450797260202215567088705282,295012141034357510748790694,261145687928841642823147432,5575703584663144345760571761798572445960167342,4512041051442922725410264378381502162698634745874867216338,309521316328595364503642081,3763491271455481050865130692578,196317581395618891725738657878902160456422547938535298976212578725639909203967]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 54719137451527883620844212955941457656430419811823999048275481675656360077220237162254526662799904248261319683934252286397901554762874310759491188893317882162437413130106257729337843856921663485483708436839484032382229213619278650754262441375242353348167317680017715417978894223504664525193724117204912638973249577849294461928195653390380170591241021062465720851659025236666971949148068758551830336370558444994329074554828420405701647179559499500494816252642790719428409733574861636969693270461438140899838558281771296648624603906512490878733505402252942926064601266889391887128984238309897046191120610655351075753632908838190372437509020004304041512956363888851985328693348730583235381796119116734630358285311640335914812238310597585645657733701416216843752249815297612799012269257431760809250498589553181940032906497536481888211034315920926573490182307960924177079519211258544755742057836880117020230816661942907676388986063769974520594759808406075808757816342547208467751956090788490973638350022536173257264478776225792674230065064979640450814106053735702766546845125918419532566631057778492706303727834750694910296942726482889158948278578820598192675454485547479121912887131441030956116494254731446512780463511915100144700869901397841386773486866696854785404367225744881706337279173582076750713758129979659156933417203522235389567985650467218565073106498591392935350960748501614091517072252257369276770799552936114506612452787604066345742907573176476969460282267770304374347811101881000705983163167317990691832092259878921667939330652652262528603590867933387713455711125226594609512213196291688568082799315356959197367523464228421719306004100149316159144129219615821524307751908158345098710118655100893313614553296560691289825387175099014498122071779979739645360951121991280696110171542143771623875844381386231577071080956447775955839763956131299110598269884717090640043072029487464171009452004459188169932273364001438505181601691172485219322705873886919292549739596991227061419997703743805409456012820617983060959276651222483600031252678566826527939583843599496371178466293373285000890503319437515378070622805905274903803418388120811670712526905780618788058273448887447451631932215584646555420248507282157603233741295553212578689632566584267698429238644338911525224467140354341552312631959567422169962778868096175126069381428638289187869824290642897562182685881777789096870367078876913433379584350211863168103221642525663969774508474456277326764478781486335415590691159137912515779896875510547557133020393799094558052147942263891328331135619103853631175324026235853095460814279431839038421736494384982823816333575558383073074376909783524767170027896538078518969382511369091418211194457288841911796585928095884636665054332689112040274167563964234143561646142404270156205582140656817323181585)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [680645826161658229675129880873460645158919,3763488851832612105955277463561,680627877364587656141914418988149748457661,34977260815278487691455,309521021829358086281650368,2535567191292615268062612578500,309519841453951931620286708,5321375302686026923264210659785503639365224385118315143415,18596551996449538072828,2535528505667036179848013308157,550786627831498386305336411756399471985832076629532989,2282694514357884394455662273413513260291924639284291503531481861493088223406252369,5174322843515676861567346148466867138154094932,2535603466890064579184571408728,69792323601969191764565031463571370686732030632294,5321375304514063668567859478028639107164686782477747020188,26173956684822514923368800325068635913064619121139681768031365103179981220,166172729059495779901203433767468196263,357111451480918412668159105584055139112345047054726013635138871806,5983425371981626779789167165770717226987627711870849016319]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 34097924055149480420781645260235175334521992864985052370218951253996423843536570470673335168852913973772525882916602491235839613785657992350478688590212103434267436625958603205563906602034287965016945779917432437333005057451515963699423540090079101444898203067366946450017020396691006608197574451513280318476221779856621039994315089089560905420100774242387594638466703327926026958092929840401328893888730072754724516555046649336186716512798972963833824056230962297536643527931176814774114284231403790467851973347459803413324852855935403663977457128248155411740766507894652948870624837376505365405336509076298298121844507457364187233180007714175786947484760524110820485850246314351150837155418596090933912318338788985014553967992362878386422763948551148122217136779765544956016319650304379751761666355646485853090202237401981086907075300100641744562203806728019445662705883620654422208997612862077080388609580939605743259082249579589751907463099483132856637319315871422484424717697032859789347112603555935553086701682836348627071483807298669356425451766870856201910229083593137019697553935909618925780170751048777111292462994736305754629625260974722062343224585998779339275216878055545502696906621585310541019622256031933794156580156264466545626386362699840734560906739966335587254269692371070719645489724124799372270543296902320933742792722934473432565805394689026995346439284381655834992353869770635180339469789455355549718636757831875573292602751322840965545614574331103001206334133085678576776698038804783024686727774892374835978520314673005702096234237094109553432210572088089261057163279641068937459943412529047144305826898450382889412913138711382189122867404180239967610382217472681069633359886142142587159415830635044249685614817770973053060923170902646557862555093405571374967548301774688703294584376863232337983758086363268117317615138098797977688672388957152288558217699552280358064602825809740280108272905856995245748608477668402461224390292704142447410581799575164412615422929191412317104598148461595527601774170240291224509076542486318121204188391349298884800957229331797359419644670940953508397030479978990080991027311366908452351699737277394471509312283559884884846324285058388132027846817365147768129316389778173929925567118946958233596690304760169699546775509174806859919622311960585706257149603894731111792852160264797957231452686448135394878185635796592725856155050980902474540000076707558588347456825321456461095493868776074034400296517590006252966789463456939741903138719704802228930114876188925600328906332847177713932455696605205444745444961572997315783395682487840142013199746282968608201717991945685118557207218176784858108218283379359021195691973688158360568810091191318171154728398157033827729748987337185797429808673880840364935134950980536322894133101893029198086968736183320075977380470504)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [691494980519578966802224576124482423775760,5174322840856977451371709639765039052998992403,85080409585220295445897991634620670487,302798150592341299522691452911047066502403270698654221291051213382,34014771798475166453964729774275138533089380579935636614885105073949696707,188763438184444053616819042146467865285,362047965300049493569758044682413442826557660876739271341459563251,13418165327559220615773912286743088192415483529233421171722314854059878107698308506366,5321375293551641581048398765507997581801743722513992704778,11419310086427982080442082600107507637040243467,24795396738501280457486,20284756968898734161355306426000143,170156112542091316681658199807118730015,295012730663685696769385253,278081128415299336834933543,34536232504480978461481,32468539656637070861100,15254035992299359008612283017782061,9679182265968172091020981988773501410178425646,261155132878006552507343670,46042698873533224380510054508770354744511630074831,46042698873533224380510054507737084861610622903248,1862084279737208899713297310673,20771534832029731627527569276625877,5296681772118969914207074006572083077576295215375247926249,46042698873548510664770377890387888215306207945708,1043086765506847584782247177071423350201133072172911952226996360011284025211644046553211757567]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 12695994956323727924425958414045875847750995259860817850664497738882775551692092486557541921024894177987032391208848237305997210188844055883782135013173579512472778097940140568967496563145976220574423267732600224115555764353825252475706478061141547815745294708126783526651132013273009699113139771651184337990270670172517085353206138645912205066442937086071847071726895184867657349253917642243342476043579610362115330079897284049214695965822205957139006638322843617837934024380477901825194277946576409381892004723419349463172054009436362644023452021241973711243418646919708816083541053055408646023522513138073096238978786809098646780394301562324178945888572514692862712141641494839671423034905927609580202592050493698026121181387517887985696984592083127632679280169362656039027774007835826404550030713139775962709810984302701594094553890756758311304546815359878569536424137343416625787179665074802092419893876080494143902928956349003260122228370088477649680123534311326039546592583538060987963329539188208951882348637077026325673839948551506229693497907274900411683056763393187804659671898361566251152049976198991856219332014776486606592971432484385497551049470752836648325532148552342983192554071167954667225544176028724184863351075980549421607387728286788579906118470110065303765005262181015258330640168223523384501578250726241482607819112631519667038434370763460624922859576557929963827108025672522876021588684384063585328782518019604352344306659993128489931477810375403025570344912360430845573799848239579545185654972664457512217064482433989121787263463041983040444093871246461390283599025952050633733073647491163635816618398532254465074664938327610696353682259811637496479609386493480455074324380384626706292686483048340537572569751147543956081716047588511041668749788546706585239791451163293031213453762806092926309468325961002826086745780291269818007906138842928372645001717214803156366562236898391146139633728293619226340258105353177851724356092761642998645763288120618039699261565482060573082608906911047058420196030774775724141566669745822578337213249412880827332478814133795555916673375623924525535975017152625362596700799181465762182820903597042004983971967074784330649605662655450536813470417505284373152087414403880686466698535227734820132029006818761553071362753916954698041981262800390877862865249705692575327318134236045509439822295511284239225344949661720517110996851430744044073719935717245980021372699543794202367271574162357481954489661509069106144638008879932254935408650500362157867599670933416987652330524590220460322869452615731133525201251609740570532499520086253159665193232204602561528793360524854713544915057879116404054629161564902486154949004014772033902239149097069463525518286250505851554407405763942167943908416886944270479080423077471478700367773197144307368314952306240542848822866905904857549028121388660120201515291090819749804)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2139382853850444941243904975943,20771534851374907582130056791614553,17526081815759922472238680201913586,30108635492477640697082,309521022099644417903322369,25475964284228668315065503156462850,658849805881647594480258444112516582925583,31878207729510750807312,2965949587883839729916806861052171429461044928199686743434374328542489,1393962748367845812662584252497439267775854,766339125258518418349693129643087976816876020432397681,146230008974524626888741065815195411839,143572607906006375960495949702813738404,17526022453877025374696974108616103,517285030488560376642193636482069465064885,10884032354509186571883305230816346892091712952,80387585937395869407080100434674098035918937187780,80387585964639061956998640556853215329496093353418,44196117376908232026652957837821775897881727230893150177519098,57051621754933071591010875994223709669128328827820816126764543]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 86251451342413835204421951869910013326428881096837958231529489479211349199431398333906166393082786452542880979654694674604016593607431512274696366108196813960812021062608524909250618739344457939702828334927804182081251804353889549795561127490701402531200878756500473123722547624519750283296048560990175883285630170669359441980559908099290547688340720951505575094928621837543848080476633441399450633624321084957893339002599075281412971303330015851773348344670676638209307424585514691702929658416501182639889307726013374620632329599401390327767527919537400548406829033743615227996757270488225515253161818415843564543278945824068930789957494570235581643375521536267754022369987406364045238179516781889695469580452101086447330822812430836073831585156117395521613369179065046222290347282746279714711789891811972228748774591361685795496600842862174305046834495876209647959007416894966786254514275783775196996567153162886274204022460787953994493551061582951887014681954757312738010280932075609086738867424694625944146438062819568284707302702576933260587747647452320205912345430618045323749823781262501963122466487620514404413400116913782942496501777669634922974049722220689104575651750367359090886466072727382281394577886180864368591751525734308863627919804513806740203965972793618631676743412465479062289983745836163842438828332106663106406068707087182241409484941477613400568081634887225398701078606730018263244168254928363632659123976166173832591878388796124455005295760009268379592039856185256832366266796176871614499045649915263033491194970516967651833589969381637245916635008305255801205787988848659111719830290482693749183562785012907173692460819342947572274995106315488928213479888714072326090165555274905929773258135704762894379394120766134363840714690247927414730686326127298280469235271451168140448078939126723956742025918410138117891683515695622840829789201085930550247412090419344322970452416811271178067457983474877949824291991805815622361550400144672336855608804370247147782862030206589271299304277585289098035229677573947808285046608308159070712326361611128408902920834847441909386744179054835091658220996474543871170089764925977767796473595639728523509285802334331013150202415951230114272880980865204989492605950542552720638115204586717546105404422369864110091459800062961792445883662920530308832496224055497000772160526478617039096288824393454689980595628112587320515520683699562892833067590725261620794555200468237655400529880991354997315636127880892895509350678238875079827751257674119959304595680973496481232934254417610317689248310993725034252800386431581915686244456301462043831797663115375711491008484891765778903526245729646347759699941558040572360682854042588807245686982591160440269368708735137461135980946116091858319014742934726526121075902791798775048593305431415313902612426832589714003174963233821647770407655523441530000158078335831683107940331163001817203667016876)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [9812845159091520476006350425424000927939094240,79290701315279558550791250595989394676079816533986,9634439197503275490874064679242814035891251181,35080276786019745275129784406321833331487857108983,231611125804241980891961130286080359509847703312634556007164147142335544879103]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 39819573913011655541389027616347510572715499353532255520659879978727811583292060542092814736798719379820147160335879577519652746180147544441282534128257719508654599460277211383182225456438605603159437820681447851320488408675945010174805219563311813266069063153329506523597411480210145215828859761891827154022547754207852804591827026683960806627215357215152193412524508340756974465276155399259313660558250986933288928481180332174199692751146795976276453958699075578691111809382869739247270221983546958579983890826288004906699970512459285327850824838138518244574687867980861289641661320237314996642081253914034937585699594337106738027405461441758083541502396056311736231912085776697996160900083370881930599890907032706337209769996861474529156623747660134852369682481385509867995726673268179577812162840068643745560936458740019041004690425733421418471583475799210721250770039247936153980869814665730720289129937408097350826348730213104251273409340894953643263712288687041634412018422060807271034576576129932439523242272296598438741122677622854857606490049485744267095440808148943888254454217224860997893504356077167602157982114706793049829879196009331222383296206642485860082897990822126984726927621000558476656982819092530394111137060639519190229007510103356470954632273992785025228992904912342409417724098919845390603803652111124139349405477060765412257142089711407243884430008688278199012236762393521291529136432539684101236764477574897980369561723425418840301656262478985429317261859707207245490860526174454695289271722634085453866614741608242482213770448886703383341673742329003307043788321329161121977907519803696771598240053348841216997664418634851675426288912614275600236065462979829207275077349959912514765689089277631312392285544972412153392072497151534533604537419926437824111890172908394823521217072403039952304720503729937132485679007123164204940854139475020243703099608711254712720813700953806121800718906626786253170999239247295806148861636560564798668968315321776505659055673372573583550331469314250231672494659739884296118913375497063490623796653277002520207725255655657834001169812452830132756888544032797926456889296026497040988649262563243637639611029911190995131364852811700921805838346592076059069844978943092188296931984772583933294716013285311158436121060266977611434701777658249348244654307891811397850867896964106870305947309783837258565376635459586138747080546330765131233433889248864808475185122833675922434224799191917143437439645455480908514683549239498155848278897798854826223565540864785843687130311830148883116283116951095908527216906063649531033650886486695650808158997626360199652094693454777054204648011081370599535455954853303884024607565939786996433500026113704690294361850137663800575617696293172881506129985132574088325668552184048392348)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [63143522710729215165204124613325547758,302267762383839047575398639,85080896432359708217188662077546981621,18596480000437815929078,63143360401932365052794552110964467964,3525793483219698919150641637635,236630168396481928782963299904695986439,517270408737168307302872603344911108073736,517270408737188116762828800390441786861833,517270408412629939350262392774187148306699,615293662753458674307424632813879868713228,963791990593691103569099658008779139770637,963795978277678458316718369429959980804366,1029077021091628642728409764790104194476303,517271738046293730634385206513689105197328,517271738046293730631286099457314279057681,1029077021091628642728410143099069963364629,963754107595811233466721899507561149950230,1029096297412606127946927246976822328617242,963742806642808457743441840150008947730715,1029077021091628643937631164662074019342620,5754272889098346487810771835191744235001014558,28927161102461859162399,89162126515010456020847736430563596911242679347488,27156814112127991048481,14759124775379198208293,2178940106148169271462215837990,36012007788691680160039,90256245953608518404911978194824142873651390376232,65043692176818722527314240823652130440884502325545,37783183533699854133546,17710892081741086615851,1137445807864532735039612564673477552092968751481415980,411052636684676875802011949,411052636774753270959335726,766328162747244188500241507340536119390334517271259442,297431761831604795537123635,309521317301383885305702708,550804896691162563518659869262056949621293734487583029,1137444711203065074026206016451334120362267700222945590,1137445442489205082045239389962987259107348371407563063,222465965307826231103482168,3525804364289945213765622589753,2139411868069124898237791004986,116925840494513465951857688649446361186747732388155,3763488853161210035821708503356,2535598632217677814875058530621,3723878398533908750318340204863,3525783811222792113375952398656,3248549315490802066600730978625,3367459261470054914375728949570,20771623961282312071371008231270723,3367459261469784698387616655684,2070083603224962338983527737669,152006028284446754323858888747240253374661090535750,30911660032861337989466492813601095,70709614357926635189913233743295984123369774777461723640293704,17525953113526168670173080490633545,10385792185695836846416494389258570,249923746626636680276862799100389779787,85080733846231645060448787113307695436,8519570758174300638623321105017343086571612493,68697178655777028787448356584016933888964033145166,10883967038906039251530185089471015302858565967,128621779008942860494481291656733814726587444914512,680627877445717299392519707191619900074323,67236212165534209081807249476328514814020568672601,766306236118748192186516816889680503183773093016562043,111947934076,7538457728891742114849769212555770019038030206,63948012039947766141414523729276283208088751892865,86236402625638403317729831214001597521794854742403,37780733498543997512069,21842746636452204702087,3109858921414614335080339794312,1822363807399419796633300789642,286547592640418585009416588,2476158156303965974915583076750,76333186425929616257739240412139242729261298296449333001906576,10385792185696870026214208710011282,25513206790940515439700191055462382818063105543620107304102292,2535598632218290407786259179925,3109921794411725509774216620438,295005056259649692946295192,28558900509164714133658722028546457,730375949026670740883962742755149447332846121724864923,295005647204031172940556702,5664890217281822131377335323658647695065246113,294999743326995349807458723,730383987107177521854769139164336493666346860653242789,766293813087309049413491516072908293808401619985033641,11419310086427982060630206120616934747031792042,766326699416477506830193045305058426444638381425224114,11017531887498635626291775040203026386225654196,35274372417458049739190,63145145303497507298585825620156148151,288967807390610255246846400,3763491271455138766296455211457,10571250204810975675878742802990241647868668359,20320466890542106693315770895752054276090616282772685072181335746274322917,377181423796574841399489965063721612954783538426866158,5738273954736784321755190054771769968387166518238624541173,23123214749892438353622262155471354,295010369642523277441133052,309521022099574049157310974,5174273840196303125204644886426800130582276607]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1515861415550210711852142491500792473498634798200384589906572414892130327535554005582132637400933583280378937207199210471189853604790640675450426438359808101023736354780735410661105847341860670584270379083069503261744280360189501009837782744874365782175888217712360991207856361589216481032684178879821279298714634955481076457368839902183426027743591757331574370174286638487433913570579151895728193870984943046057423079713796939594664599026818692551805773809006141871267032749476116763305333623794864227323526426640086198479840821466681561080768650453569426810238420884257041852387396716321425500246507015777185679728874861656338816077154233826958842160867438766622063798875299092933310197341683968782864981541600237656118566297015604224894076106749998558408319177925046652374337978528286861984609469767826876607766166258551284361024437071554466773792976849620455097292803059525126449508269493138337229676188328234798190012211573526722597091456525475395082190214689007724619018185689003584082779338064140078409082787060617007960436240590375759490209386759112381298373458063921413483961299499912522924692713374425026605823982419666058576271593329555382926596416965482833599199845594583389656738628409070294558328671996185832977133476046070509764143659407637145238683820287703137164041328808832317230350211391420008001825271579768990701648084941384119034264472969150876345531591304296586986109416488064790675472389348750121647127585008988705112569451645601356279590378625390668107859042218952623708837115723496950642197166678968888914962602923240657232718312837348420045981709574017637989318215815865058124028331147321916291088540454164806020378340404388664521877052299105998480871764698909152649438011216665047389873235118421793977724164694175499698931337543434969785223564587891676363621616154379537149936726442561953131142739127136968802042641334852066309672832181215267190368477698997470668701182646092930598693323210990131515317815725486967679900122321268255929029410507743838000049375416196739554375059780078448289509270304638962910515800155114528337473856733758843045263837360264326918509774562473665066789459753250058409912604011017956165781951077751405596249731676562814633546905033284017851074911880280141709283166259292414292456871026820465140471881536942950149553524004662515208021587946364862541123115999823167219055075967382433407501076519835130991333118819309252020513192066663534606531901496352845135940142742259434275219071591503724948872909348456883631439194617179678087482122224744695756113584432839237711772743526347804186448986848683752757966308394939608754505459192598192238399101699991774580431333856954689668517126434188955617526091587607069271818752618715763166566425540029207795028043777128660477327219852586330109465980525469195042068078003481253971643165349246504292366584685809316381910023851881578329429897517537740461472589351915904083730833456710563264300462643603808073363409176152982570974412368287811152567036701655418189224359150557898799962147217204510503748985553127517304685397295194950567782394986964314934398965186609263756081355967949399530354250638827215540395430501446977002421682215691763527978048211906511859755081607515978397189788149300821170643418648201156935289808)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5983248753892947894712164721019838001440417830272613149202,164170043321144034932062507691821132373,5575703571370702079114560854279564288306899932,11419310128965793558601357339487528098221321181,4282260349855925936905489194465959320960035817,5620305061767763325397632290824861011318860784,4237490078075238241356883611778162149699021815,91546840057,697451605337883529088260042064228655426577315518016511]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 50957960204840160338130333305867454991713837342538325585987254565451004025295155343841848102086457496297370181457530636288679149969850333401727854923435057684494742167533354177859236757223004517674629130195001697968342670599189746094837272171240707438353472364332789049324327108093471397610890930810047518930775707112429506453102887030234922069497449743812385620265698456287689819107834427005200971486234342765181295866184048696810057472790701437134699981775962350256138507866567965574033073210254882996966274914644569259989523269096951658844022026074764092983871844059944183844226235953291982283619487000991933822473030569189597376689875856508983364415973385583681836844849830584702383615403641783779360757268962605752810558531036972256061481359962056558124422117865340446735587885539549113063562148601811686788713398820061364339339161536545159217265853423872599912044746177214551837181375225039130260437791352379720024396409012559014610384788534469597661977826746785992456102580282318273337868156225807797929556114475741587114679548463434040339361585332837376361749586924500115294213787391548003869396753251303437372670334373522432483357133922926687926583970126208507872894965758380871295112625519997534410168686865499681897290837389731469661884742862559498385798180089802459251320928212635446132973073509046094575298283114862875952835667744754551669453351680975143784486038045548312255641144776060105915399075196373864006406069230014904059812654759789803648156687507267484457659853471733432773648478846845982480868206862826084880198751695441740992538812799998942401153674620355789293574198736782733788216389125406681444000038202055427711447528603924632351475505909901680265565766802936362843129560077947866074682237467811444529661895603187331481791476463641115573487304365428626964913956372754223980023076959466497240974991612910104250849247759018693799982483132487482791391596898894022869142162644912378278844128874879826812539383267015963186455205451328766354640494802536518776438899320163949190249018731508147057565574513240084837735037793311086810272751835780349246722893322327629303203485408607874378331680953029345647947845370398766411776246560343960323936628884574772690128777531064287146986824969427194457517710503667168539360860864767992764448406462689529671442649393268753548331899946341305249432178505573512303523898800738042754363309714613210846878391056859025907794226580337120624799257523190806173407028509563943456141399740825382494425370008131150487532813838093042490429444950892324202391268697073305107425117671669659016889199865044379642452697253187968334061123842777512465807250239199841746000466866749168488013130587848046276492978908036458677438191012872176172868445839232635147196536418040637192760391895615949395161018651497852792481473575122931376074783785585)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [63143360401932362986723187058475723829,227305209928726561501768986,522736859113272209094908348933832119086546,6277475915251489822783150585449775152540279126705674841599]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1063704123379913163348796741019435561806053891049736870178221077028885182234021203675422366934781390417009524985035198437901208926232727172982815958855324385740145501825545605209445085562997066700673818273107913274308223080172782420877499636543327963132889779713122924972889708914866813610194504999404933509173481408763851978106946134440060618572036085278819237389963621872703580399111723810484010624798456362818590705541606009858033993932982491651369451173197080441555860356665010573950149838917157478534155187657004352098554059209276842777815280330295643577044454304682188244579974180474785078612564218148045312746910963640924256077585268359196972775251380488266593325354755717484502528210361401172761041497201248903044657660503939027398633267235643077432138805449437465684229133630197280430335397531100797687722577317110252449862942986113107789756913906101262492529493223607506037093945085798921655040957256466456852808340535578827174005796286167143813832195041283923070364692260610031132660449335079662627404660322784979034791813640072025049062512330230559912372087779305187118515243486184046320361325656933356179559456954883526551181219114712596291533999375706419682896605914754793768549251958140254549104123962612662248774308535639474833817472321333881487683044760909725791388802800820478613952090125833352882555969834594067444359476148064013815179604202219227567569716822701104471076191457787051304491774549911665818406325367945099785888845614491189992134717101107408317986914185546410196336551523418772930194602190014858174424725164275709563415152459013051183728317541382127986890205802158452066050701195927011989169940582268023318691000882461864975246677955184608123009390160942385369110226967027845415930118019334272157515988439364649642489011333403292060865477104792602485139742956813051700410300220750274910457838010329044844921147041293556182256003924227853674195780550581339057407781732498321170140607760808329022824014632936355868485772166503849408607719526027245321724317750528777844335805374948993450141457260242762682686349765196523768678977765153400682061778656149258383413740277577696696667047228295900951687544991936619592515171725662186616107714245401538749790590162318491370761696594504536847519061914949537537204679826810157484043943179116839153719673633608007992298749225425039567822938305154274628792218562307655843364271754589208007091133383966522309294160591608560323267563698151572063792682947942349605158541975148374853677124300896121682556764811282532467546197944447758885739902908367051346896785517158113115414748269745664707804564952673483168159293992041053680053375082250564235549574249268629746218608251689277933064012545024592616800695715052670075810798594997698445852960674273385672426225635952467234071117786777284)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [295005056475738919154773695,63143522710729215164951918636146290622,2436534405707068896059181264832,295012731402225464567689154,2139382852078620761445294960579,80426001674723974319833979878950236100,22728766788543378649030,8207191503468006484392448229955610073043759051,230931693194456982004690892,49014700235089453844994587791041330169809982281151806825492439,138848231397029735341240459640027550194706889764826,522736860979253892630862027936979237400542,93540387049542264198926368860737610136940043235298,51425131806440450970780694694173363809047101292807318606639103]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 75696140786300058226093404055300182332603348091879513218288400566082763957326806715196031998121041235861937093897667634308473167357259684524038799982311440202179617105611295250577016133539033191711185848905413479542035942488348648265873523465993065461490073984679915092036026509014480832820785449837989761765295757136775585567793017760686273546659236977489731655562349624963267978710448502654086501299765399492572630005055034325484541759403506832688794889773010765060012407036875526769473925667514722638395020163433468770784836640679323954970980965687036448343260077984753726595512798341394254380288152914248939808816472336301478184954119880022384639558668365262987661152731538357412060484975052733413852883273985433574275197508698967086308094674390654286073245571418349120396778731304318725921390584119539441882044458295590515191555959317461460111522929253925664742521820192115515813113719326845452919558944095374954480379823179944666089123234618691693260934623909204343217880378617811674123996694698441775489920993615972872473996982848240831143178614057054899591921452243860432831169668422191161048036650755316932234340602019409985094382013585404184699559451993925130462588371074997260771825463607114207769833050999831115483599883235125695379982776969430712211317495667428678099262135406342712175145356701592799392495975875789840953615238522389772247361685398457771824526261982923814854434821163350441171029595272551810202876325218521478144003111913747475776561108038783444060011425546073013864851023441713280651948952559996503597537747181769002013849007300387164412573847357424114270212249655948645374050725625671062323958461380861673841123556058128188590769867856153808016269951843723843655231549266450252364756712930663355355696287983878344778086668918774065310501119552186578998360514411283498074648447897155752536359357498204968293369730472343047223857732921127814753420351264111263620112645942127593888165874908500876735861438991582272069537932308993610414577817189262489996842221848823224228359035368923140179546967575572430677392254907693073953695443029786644221029242880365886472848430947403138368753769146880106531685760812664163130907976367311116035870101434085776392180403624882478194593490734027188236511299655229268257565024912048338234698992572574863070752911550899174847549399829680547937097617323361529839442569579757285188599634573364818839923430679871207022515055533130529252835301588471929004282327785266726655892252334072310984071830965912966365925966803627939705479793398554456056066196879252363931358975628971288324071448775803052814681824711804256232409642369229336205088613723029768124375337928568121238270022579136047658205218989199323309997309087262329688387529324622345255456424885788439245666210619609005204723528677161174653540666319007034200801518685729850761944354295531161086701636054708791739122441592754214082)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [63810651727412525908536391625445929059,63143360441548865637305484858943008872,2139312730249300666421401022570,1393960089749099711392450242079882007212141,294996496465969952686633076,383169561469500659515661760868778894747698265235583104,128620351630573748646313157450943194881916740071553,2159119771468162565584593776931,63143360401932362986705170460942987628,46773405090722235915759790734043010108963684544979,93547301053773722027663536850296922486203489448406,696973397598874857924070202857415923790301,46773717437274609875430850490946823109813557457407]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 180883447757618392765680884396259870964365781950442989389645307606815396410553667454547285908802687527275473928852104548708521712445483804517832603008538886859757209269481456603178577045112281458355955687857624985254694808707089316734921380491220278403235296372998416714227505128744598151703647421933200495096563570006153760238475582897799093403633969602615934904046118143104086647838490616961810455990362021686443158097842540224300486544046993614157312548950632018729952058566885878118546533999765784665879612496753931059817177395116974124199254658885896106323359099814151161846279337700746029103496836328438076537236098055352261642587760517961094219807902099332804546978992943294360854300028825329534339868180776614772786383109330661771846279130582211049769880303672517930910881140192975704226193343978828515731064500225795766541415619590190874862782742851341655709111295460233489193910283460308126978038710125446796597861942903102099962977344084708419719599699368916791260498222236487262176242617306073776076567770132205732750346507974626408500824340281251169013951286129371454928565932357178178866813094965421810459836547003158227850803138795645344625653098190020948643471878227992828834258464864897450508906141138446186231635029067596541793368366793489776194670696716855599054367749507572025924902145354587684821738372539060966326932616341980368792790455469812919721243846690987286710567569776101274636839244687741909655561072584667599833524869077336777211621229596032402210616354883423909830042266961056920434628828162588922496289611650268339569099845773287066375359392366251186687640591103381808438236105860847103124399231361040194231512899717478572108360418865185861484604974888315618254209220968379037878901791221038995552411119746635982384173147953898381326193805911023441120431621342249367289171011985948476238861559618459534259107864292315521140894012743697548965146276807079951477768327180478092240642368506720878038147591246231858952502692432802038726278776155588333603281058525965844602137689009125012592720553011152087669736079272762253632440391341481930136477105550452723135541914436502829491881670182129405178495581327644555958209082042328396476288027045245404011178794438079881256277623057930975623066952678537240102467873833535411143861358166067786604145682594242187798288365750917587532534562277663843836898367023708740204278850506208445245705475732193723116555036043704532055324317953335935388438366117643518593353292828644960684200326364395176718011238546139410650281018724372072359050588455628839149015059627776799413760023183475329607742605747550745664014352798560764418358537437615031610540814938427578419288115844374248226340990506135167542987238036591540029185011743549650277230319354203408923972819253573784302114733070524823977965600909083672834607507490712202660791218055733556944158897033240415678953090890114923650211365728145)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [85078299659971179874997302390908187295,83084457666293806065641591800487670603,653405955139929262375587782658421388669824,653405289714634985771584513797001197057019,421293360633887852080899880045891090500835906171361083711312557055]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1632128186758924611665199201791789114832279016428981236561100369812763654165608450495383433554306791151577870634887102319473209044774246970746043700743082840865342686212033820798134289856900070309236375359721988384713180583292634007463357035170575258518133611849477813242418910896559242679289774167157046556884166943322712946333641250180868624471259046891572491575741663793202214283093570898284383531549980956252747808304145495919275395878839914785519651629601207579909460332645640103768802724465200559026386792925947800085427686362902069590556026609953893902296552757129635984014322421396539594805940665126381459509607887643033677322870917407992175783761132804231782878563391037370455602361764152010957903333409331759042230644263789638701495270212803283870150675235277117430638476466794661672435164977083653758324595590108116871490287996450116116139237661771866117228843164262532448327095309099207320622930776275763642248314501773901396962107766281840325364846546254440624415707333829356616860881568721343123368252429352957324940981740812752739238237710261610266348090145189353530957915263430353518056041656017121354573475350696500194987122313263475000179117566415309276679189522241958222316729868501689772187564306885148157074628935665442635832910593276523720066159178956166673069256241525791160015384293779916243262140115600314788543479396072755512180156379712376459214509516861553846478163908350587699146404243640677003792539085095217867273596914242689457632895238900338888021035245182796284332146028183704763033353481565183320074886803115922538695315947024846428924372895337954606621769548500700485010367663580161470968886636296181806348064888879798095983974667020455388300136914756594734427384694866560189635232517867493992603172531745524059311782927529397149894086538126750308599210675641324726507742830186693855321705603489319567340662694361733375052349762299668485434714841352841650230179730880709626712405919663405762755445766464678696739493314221705487231150809764195961815725074385576157308332743176624902565955655034292288169459602496255680113536930194120699576979350606598084906708371036471529129661378071780720196896068785658583260264031369828435354034003497621450155451676690227987583238937204664056892452152825277421795494582776972254525355734549999987127807848670299679447776403919369246931426328867915364093948619288596640710087001312619139543600344141230134727645638517579341786813106136927189994983410489513733237408821419412885819238266985157858106077268098679582427181070615406724911442244795447104612617807269530951442874155954934189936863018413692541460042270058929341790160945352579651107129435207973525218852209128626666834595129265420646038294685280411064910112731748513343630961471404298765845043804571830385489271314583906590398874470920921234489177505971745336738738495116842)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [940909391670411273637369935009]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 162 s50 29696 (Replay.Compact.unpack 162 29696 879482080625176001003775027095488655461620786181119896200658951860400239800693850393570193017171401671299667587841160513322253172439034308125230846395424089673376169046780727744710165190956540816975509927880902528480511207696365489105825053975139912090907840444226535892720724071850201476046854306749330233358190834089128668667348803893061170661643189221325853780271840048158955429175878756869663567917928595734295428620249538928047126389312701846361043737546794565439132788955206583041274280391627866869241818412953994477263872170045239223466027291832493345424983996669571792873884556359857084851333397899308886041985174674626534032676070054772058254764635422269425993646235518776133347925550444101800733870798607162624746941158454136433863397799281559587918575739068480381211228731173180251287516227433963431541549559964780152241568699373404393143742584687192501065580416239367788494464798839586737933208762640285912271344109831421683996422780641642757333944)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 39614081261923998802445860896 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29857
  rw [show get s51 29857 = 39614081261923998802445860896 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have choices : ∀ i : Nat, (39614081261923998802445860896 : Nat).testBit i → i=5 ∨ i=22 ∨ i=31 ∨ i=55 ∨ i=57 ∨ i=62 ∨ i=95 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (39614081261923998802445860896 : Nat) < 2^k := lt_of_lt_of_le (show (39614081261923998802445860896 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (39614081261923998802445860896 : Nat).testBit i.val → i.val=5 ∨ i.val=22 ∨ i.val=31 ∨ i.val=55 ∨ i.val=57 ∨ i.val=62 ∨ i.val=95 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
