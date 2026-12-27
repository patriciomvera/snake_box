import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,464034445496338,464035519238163,46981746708,49129230357,62014132246,49129426967,62014328856,62014591001,278079800105610851337310234,107763146592283,90169885888540,230908448903197,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,138553229807666,406868431835187,420063108370484,406868430917685,543208410681398,402469310664759,420062570451000,28725121081,28725579834,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,282920816622902522117689409,204529834561602,239714206650435,169343313154116,239718501879877,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,208928418009168,244112790098001,244117085327442,459651433074771,490438295785556,525622667874389,459651431239766,490437758652503,525622130741336,455251237245017,525626425970778,490437756817499,525622128906332,208932176760925,204533591281758,490441517404255,486042933760096,486042931925089,490440980271202,552014705430627,490440978436196,226525972762725,512434434576486,525629111111783,512434433658984,525628573192297,239722258862186,244120305373291,525630184984684,521231599505517,525629647851630,525629646016623,33021399153,31409672306,31408623731,33021464692,31947067509,31946543222,31945494647,33020809336,33020285049,33019236474,26577834107,26576785532,22281818237,3664450022650534889795930886270,66311590015,67385331840,65774129281,65773604994,65772556419,67385397380,66311000197,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,302267762492004626020765838,274910391472271,266113224183952,266113223659665,266113222611090,274909317206163,274909316681876,274909315633301,257312835670166,257312834621591,257308539654296,556419732115609,547622564827290,547622564303003,547622563254428,556418657849501,556418657325214,556418656276639,538822176313504,538822175264929,538817880297634,279308438048931,266113760596132,279307900129445,560817778692262,547623101763751,547623101239464,547623100190889,560817241297066,560817240772779,560817239724204,543220759761069,279309511921838,274910926442671,279308972953776,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818314645686,560818313597111,552017925607608,3723878398533908750322635641018,295011697808224143180173507,398064284766409,398065358508239,468440545136853,30506893365331175986269552153202905,2416735833167861125340178551003,454574999821002989960433885,468433028944099,3763492480381300689685440237796,16950504684325989337030410764894259761806741735,36011917996005155180779,28883389355891336869634975299932396,345287726633202,111413072115,102286266612,36750057930947762262264,113023029497,102285611258,468434102685953,111950074114,3773395998924552176819246731525,696981374102783361978077160749058582122758,101212262664,3733781917667420008022474756361,696978715322273238487904338121409338806539,236619865813851644096680911161841193231,32470161148251430588689,295005647095979992025796882,1938453072505124126963317885607733932200212,250568889313218673551303019961871634712,297431763849446150641553689,236971304111765484544889114,3723878398533872666546276143387,2416739461273719718727813075228,101210689821,33207976841616005435680,2828570663971066145,3477198968457204002,3763492480381300689685441286435,2069153403848387370242970064074012760346916,110875087141,3763492480381300689674971222310,32470107067667943395638,30506011840789485334709264214954296,3909597323735077182,249912470448704741061580556596462391621,3050483746679072898637832458566,1911606726309908463647973577042,162183665868291610893845926274540933513,2228558062140731386156382589365,309521907741522755330183613,3763492480381354750475570647486,2466237714718169757560147808703,2972668251002507713,538817877643714,2468265072335000006,141578684515252014334893252142269764067,301055737060873274921718245,114097164774,2828570663970148839,379621450422038109478523372,4486062474087371245,2179001770811017834512662401518,2416686261009979831332317598195,295012731510465797989470708,2179001770368223919152820294134,93912765666081252321475827880852023559934892872191]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 268962491477747508874957482622674042245170655282285270863794645338052033389624294215203267323381567903515177253055766134754658763201522776464756857820644405774890665311198881493027627996977124443044255831279727613918359644148283822973167380972095130262615967725103505552240900886703001767916805093522637553800029994484318288182842981618355571572907944198757718334326366834673164244622278105320251981738004931586193504443705940948334810204637965374087510292953610002243165698044117344956537884112596785591270005176481946086844020147400854696532621351692207752831747243064327679120325106965063961054670926816675066201287357185201612961247626420261603336110489183826516189925194890524010055785458535974211319793278732249164841924268604964786369619715459414510699645472238708057308428458675215120866148968274281837322716326351475530759309060765136629091366820844579502221856859262922073361162415284220083586437266353178089365855104967031001186892946077769740740133286245680487423694987289230965325054547968109904657475865595722442995747469389813117928129213111463142372224348790025789390145034355097876497759068663412203637498051973002476327972831446503880545320738220226727439399128792740653580635354418623403487499387898123981613332369558909610683208660778328452981850734879252998364657184991328408473894552131593624669691007128888620509244087077973918046401194974162133302333136856696647005912096363001296867090588745385642286940340754634834710444892915571190626695317747499604062049865612202311152062265234443681427493711482106102735606181345193042487214830989898945384663569557487670913502577904668988269722178129424252621890059677714502831627752006050886754496318391150146025301848540816983551413439187165241285592087429095625794544129781227427630726590220693658552111889565456456214573908583700102943129217247466675347621759614083689974427314449385184931417006699337238266697501937889632126876700147520818066450664444378817057582821125773912562673110728249101265264006722558127801770321502855372432894872134582426840828877122090226835313293444566627848339055838581308725392150582507305321765670460810761568637907980641213993926910250183662514990399321532272383035008927355053701706157597294948068133213255415541789129062000041503121774023439416483618752459278169099516999286765577063727853099997783139224032250131108219065710954309635469464380210385181922342140316437475037460930593484178847128098312316165766315366671503826988768392262863243517091062261604921613012654490406033988597847309047919566126508141875896857406246629563683639023887645374817154013234413404287284834401224610978155497396339734608082137130678416900195537248865484099625197409727740734184721576229465363915461096456937822387954042855181396793915672381224099102199285444815474488136421798489115795791330529949715378739276445820463798317477210500761927292969179346643147032698269170487945076232127659092161785266827921093279564891476194904867249284827333832927850991653266939323469843174050801950393031794604335022981512499326577383978617596496052628477897701194926604375417365327404324000566516036406131193461622562328709294628700953512069102439837978771978692086995359101587625123272823913762665722829698426030817455938294418121530118426285587770347484186947737544241039818819555283312767477556818023400657463765939942127963262036948830433485627647395821049815654763900847475079668966802304543970403972139127094263883749619033544317554767940427553719727091149155701766083650282497517003137560863502955825376249621270260212865373556026629307341443186351019258834943341814061899191377295636998613879515093513632317965664357661635399937885243055520965087277892595057670371982342018339486680826456621807561230758912936241973811752161083796239559720844023354699366668865186616482966407907826858153732524833065482059778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [17282554262115724189887132387545673,3603145811899355726,4107722697297138255,295005647204097169408266832,2505882022072919871008289559175,33207976830610420044426,567352831906482,39195906742,29517817253581004346039,29517817271173190390456,29517817271175069602489,324003335781555780356018874,30108185121534821667515,3134852824983638717,3711313577287062207,3711348761659151041,3711348765417247427,336089347386791491111817924,336094070185633119124132549,26861305980577678693062,31584104822205959606983,31584104822205691007688,340930363327552033328272073,32174472690159508329162,26566410312165588341451,33650104160455031427788,33649960036470056161997,33650104151658132017870,4143711926126645968,43978947499132458472146,43978947525521274409684,3351060798986621654,4215751927441756888,4215778315720823514,4215778316257694428,120960507810525,129756600832734,402469848453855,411265941476064,398071264023265,411266478346978,402469310534371,411265403556580,391706724319651455163306725,33650680691584670012134,31289353326164871090919,33650536567599693697768,33650680691583862575849,3855534333513405163,4143764709665116909,4143782301851161327,4143782303461774065,4215848693592888051,191337842971380,200134472864501,472847183614710,481643276636919,468448598135544,481643813507833,472846644646650,481642737668859,32174977212080062010108,52243088967314674127614,508035851195135,516831944217344,516832481088257,20771713134087215073809799312282386,2047375332365407694500056957029581749097236,3109936301521524854325854933781,3109936306392582184694204404502,2069153403604909313644324564816465576989541,295012731618618168333964136,2416739460830457272853517996906,2535609505025602480425011155821,2386981745581888718978416481138,89161101061869510963493249537314768142188336419708,2416732202847744546635873948542,27747505066844585657975389919941503,19797870205724148533510801257304964,31436783068996659319685,101211411334,1328608592821256100855182736106912069620622,102284432272,104429884305,609134273762195,49017520311276793692214158542545866655751602694735549227373504,4060585995976298829747195679681,19798018802064361204413032713819076,31436783068996659319749,37635699906033354150867,421299389569790550675817358636909278876860643477588378284796449759,20203696715578226576073568141579234,2265081617323806434661783564310920648463341,23071475815027171548777066812553411528047106290429348061654782098885360552397034132479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 112936460658186383265270844904515152368021987172271390391718235573157427968327015451938923973982682192576425369959178901101258893666287518055441259552507508937625140424785960571759004985628153686720579953072789456368117198782935732943798781465766088549960420293707425557312425966835496436119165503633962674975098237922734109210308201782987229897304589601097382878091995377731072407611065488612270279158790977356883767488447566430571818521957736762825969950195422498594309257757149141939427522596041644291296522033499992410112802901390660420478273413177707387024432050132130638842087416738289596658095725477072507906426556354245457254872692613847949515668419835265851679959877066747803886746302957421286826273333513416844867562301248638692728940003457163454161411333951438554712540380701853943171047160802634506672090567682495030037087342357816721852137411603287531877926867859035980154239908596542122573718944811047314936328172496363264607064576779028799179576383403084175978660362712491061447376370233412584066479035200627058307472405330191302669563083288632318516389584191613413513061095834041745168183254944905569944553536136013092763965742122206611952380537004674643544350395896295004632560669278336299183660190969293170989007785129105507239340045448915415613630312041156402445832342826781938943365648798683346464229216732641840119072080524034079085285135577772258870796752438587938739743462374042829846047822468665838681122158228742174622224406194404710980645416637624249926651527042201646223743555365798483403207794167345380782541536980754254697189644871376607307240232584279384328440870517082602072816274386886773018431350043689918715388049582670762097015141859291434889425298032357188927085083716646268511999307721698331354848844135759439367860210287525912722469683980439344988503600687991991756532055224390473366584109819860476854374888257031036174781277254536604916053645629020682698377653315478526985114225051766159371481078542078969347233347933212976930637400719691467631587435864826826177425323173603330768921236180214949282514130987455330764230428901273682052748193887670093950509725854210691882813281705949474562994384842621619193870121671356023103199303147574910085627821073752614943761059661839163500474766184335343570579400231225143448233499382764709866877285219917820372086846745934841103554365693307958221977289770469556897565489848365558135498725170255309343192331826706620600601304841213924644848070394246893424049835868632493642420168681450294138797672643103822257226713069997873087730274236062414199119305154794042552854517028842692923699884616459739983740173455381464997563758652462301377802560767079402938876818924698439827809393647677867888801312995949770915464380441318471758963790393845922914341618328787382682681307121903869076405015232410601861703487107987252026134890726071299572551321358737403378632847953042363051116025005682256136020008578349251910273334752962215407647546626112708173231548270174907383794237307181845121201752885864256418027546950423799180622743564742006207828182936302750307911471800994373480075243104946286561139745415521005839984183625105915323097758301489575190444623508745761647691831037)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20203696715578226576055978371224693,2416692306082340262381890442363,2466271571725911845520245134460,2466271564641497293737410827430,3050424501049752422387882792103,2466271564641623431916009690280,3763492480381030438512956445868,459410703171527897864082606,3763492480381300654490598872239,10385851615283155049269660640613557,393640733709495,3224852227480261817,30506893365320402961618717065876672,547623098324166,3981650504696468687,275160580959274943604685319674409391313,295005647150023187554440434,2476113429001218344078231377147,251482546378110312668206332,2535609513437948295185249834237,272039746142385536235869440,113023685889,468448596137218,2416686261453242209024809800999,2846466286233031977,36750256177291491480877,110337496366,25476885445823421776092824539731255,138859159774919820159443671214320273509940840895810,23762234893601007637830,27894593875670116111696,696982703574227489305465317472948042208600,4467905097188939098,17282326481147610524495171724252510,1388496958548881500465190639003944322733410,730407739898835033812936700209680219221364043644278222,9501184684431898710045929967033930244150695398,2069121502376488532262019579972065099388403,1181601951116881242091386101238852461434363,101553901350693110162789884,13737890662200313272906749523541115590641063421,77833704934862790513580541282328341666145171314175]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 321400325736645560224647008593523490910973467817499484310806746788737037903819906241497077968953506301947736754756534216520795854198273042276944051750449363747038116740793563636792670421835898676815069914741961961927710193318968780628017689363119015866096261165017959840009709530310680947261127495115894975629424840906995056156565497026521770466463179551101295450920244421158196481868328549970670937971902489853979592947791266573966001135511964209735254332260796704391383007385420912365833967541160646244501923372809676914627129624692542661122989353937955433958570210558032920942060060581229978815529280330704086090975857180446950030066757637581061850258792543061599545891768145295652047865142829086547139461161245130069948104884981902215708747449048989392310932172947592798171279036729882634490100227832599026748192815672220853061537773750688635831340642851387080055887760426026662236507458426031680848763075072198676703371896923216802137386087112067821887502476825043068079628719227800776602889156460245289110099548770756109900751903457033997161888284411503959736318031701957033657662881004540646305342444275923175307637568162211830070876837722227895258211482410727345402896396240458960334450498633759157697919062605981689121321349453623604833043557485166564149533783991680057426895222453034835598613447524060960942009581782280906926243710176085333925527780688017302001182379704056609503745810020233546772069245606338372095956413165035257995663979835637738768551107443563939630686528643361375268615874503354915790052666149089064254641255617208088550884803091526490498936745084058357476514709357772027303252116506820135837061449128687654533372452719999888574125808125370828369321555206418977813844017962855919120718821785487315784325965597077882967097576627616702452713507453835487273224006671071297027122522168869229006358909353969921909310435661290964265598373309856350164497418030236506464709046379824221371065815310660957212876067619481396461625434654551246436599793700972655014807023029612314908517055621689609604333238294091058161574162213489224170701931734352543320374351938525602728516146622073568192074076611689202654121623641031518584460828825029156431510257296743045505192016667099887314052896186630333480803993486282554761878672130979091288405368530158597107125851179257062310543024023413513901019141263721537961531880719583402819377307602301239675376736187541411309675829940835988621808388688503618222638670126697998827880772508752426673497768872501974044851161486335329414517951825546657418167944473553263786666841091269475083118515061754570256092305830143842312665825615410594769508202291407938186706621968881088357585043569053283373938397201594087787704937311597903619794904325840279165820192728991174320521495969373665055870744670092168720820678041772927930988935183699824568680773908056283392650104397311939317841551058829328938762359777520006809269824633841475640427439951692778334283828558232158473686867383587074184669898067576619814392)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [31436783068981358269970,3405101791461774867,138856662036971860673801454674907067695233898452540,4233764126655845965,77833704934874751536945083360998903058680728655444,297428516934245611226207829,295010370129103360006690391,5395021914635752038869023446408506863022820837604425078365,309521907705489559727773279,110339331698,3119755196439147967406891865716,110874170997,2535609509748563508814213519000,86178109081,657512785385116,102284236445,309522350427347328759076522,115168024235,309517775202462680950511276,2535609512109710710468713060014,37783526058004213339824,114095855281,85080409446555293239122726224929232564,85080409416844732296273599627350251189,112486946486,3733781919438559667069225146040,115169597114,721428272813239687151084596086828335806773364825134780,169494257635361510844028435956245075645,170161711675713076072135289223885756100,152738340438469467284614626496440655161901146314444,3773381491076774974126438881026,51428221616809125222383443929888552195080951060361448207292191,3535711512562530955135843833633,2416692303573204730794384955171,721428273705269495092309521748257066712707825064351546,20771693319789193640304440762832701,721428272099555931827720631506835640045915431363549004,2535592584787088904005767173970,261155133526665655663466329,95841589102,237277583079404843588110059891242178421,113021458294,102284040055,309522350427347328489658232,745383747934790132765811045502738392593822675615487928,2047375331797450693488095628601432407676858,2416724951801295813707712206781,111949289406,757356369347804889471735631652350183090844075007547372,2047375332365407694500056957029581750147053,65773283351306616706419726984679508579826070362101,8144432535213107271461956123330477245081381036302602414072540562241167442954241947590196392499199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1052246751184397862065335971342058011484052327941201730256495807735153069915102317808491980712610330511585184623849928158576291004954327163288656367035505687388686360064356202710239494283065043742320594945113609036948540344366010185569759143637031933092316103570145199332782081353941458224512402868812221563269303340921484178816011119467312334268114808683371043964082305697089063211803145458874823003455715071940865987307153270324644821560964648971102331006462708297930704193853701301746248721874432276472489091539222135696539899338065422474548814136783296737082348250988488263556976030215564297973980882616754927541257182026021114802436357519880125566483898890748646369968911033568136732995018221590350463878756323604153826971784346203775508297279303196315665686479336982569649581957244228374788726663310788904733086794638280656267958748576305043155058204070503812512196418057593722171679513281187334683277641426458917938843058970991468809508532094643933785268143574874546237189708198076905474722397858203121199312052571455552257438292885275532728534120101299329399059412080830718862460482942782659161177394387201675827945196299672851698937580504828244612451528746543418926189952819209511151784501915897401287995603243170450963490188833845282358450231788551506834753616849698403757747025932157026768655561241936101567460033851222828030544619517418462594168457223292716057163401603409203476589134447157790489081986029394114464701967337424952483811302653289632180976154538394378325539675992201689236654308899694790594597088063864405652279024294936061647717212289669568907972638175822663240469473788791851730272542603253402737526585798201596512951508810825567793088359775027051593441649272631503202833627869372866207350990083295368710129862771399208516106095013294366630282503584507328637973540514568925516875920947204580206027615450305804248039016956672274148460955297766553723379544758078562756647390873164915488761842973077583773770656088828716060598015200114088411453974664852807644517748722089924295965367279131775437901053149633234282002204614096675138049805693124624116276774731640093335778247526138388501850617505814645961542152986850001478421729579512533747817417908609934999686519314353543013408194258454105178544298447604639302321539154766795600052145733710316366552873226183848907847222370082262366102070039191992874273197151735935805768145959695315081847194805039826448759346993143501408543757550019968269111051707637166551839968809258521548036654494655434136068090769873196078861172242806539746185430491994953862225407794468720868720338797597380679184762373450060590376658624394893077028392752120985342399190537937572724583729865095640137532450874056276240953184706528609159169255250560627708158001220597032254188016872332085986455595112020949106052637470926145004721072094242318249713201581464887592962611632575942644716221774219446702157538864537840922460808431643211068709268985130276335016530966136781346216106002727079253736)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696978713942792046971073328147257774086186,167502200840368185860295686196086315336,2900663432448317770,167502200840368185860079440819627006286,37339615071783410506124,9500972340921183785678233278102306293524077019,2466273990020326953752115190237,30992789678531565876407676505528798,298635670749404501880969695,302259202013680962824378848,308312096280054001072413155,1911588588438081488895001270757,3289488711220905627332144425474009940661595719676058735068292529134059,2828579462211574252,2060145019929785945975986461165,2139403405146746744934171711983,301051014243997462827768304,27585552831790244359244673040816631,3621230590160050680,31732021037371931007481,2139420336602033732033748539899,36750112053307322604029,295011697808224134318660094,2179001774795568617424694123007]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3561553965666302445144814276458162873970229184177195794054101459467005103823364924852271130437676940658736315306300294962594931939802075470258676689752992936104561133838274691282625289985142295267251463050580402828465388438860326739145085843854010820647539474372311859959906842031170208475412770419863825056055281209603901343035336086922871122167605911508989815567960886461453011286799835249742740783278372882897245427382054943517937414456799584401548055262642317888502842731452709208651893134275351155858994175259275466239144251588071473985463202388519240168854925059711746281542194273224267248584770690346636576590961001942264278668058960305173719212675657024261217437430645488566671367531288725309477825719673307883003853047555391428674747412375738628991080743711906021332468587619845099088396229273705025750436815354634120467023254475939169623108573697648657994485601340338618245427333527757625577969839759531224455309181489790112129864806652746824180135107762087219625706771986297225491427724747142399118300524823910535859376408386892445825983514595087643690291463736020445966161483980493895675755784705410987618568428627991002347853558543784499731195047333845934458498413050380138513282497931477515983331526254886592799144457984166966395889914419917759331644867646258188220672095436716933722997995756601482473823168804234726127702419201709217986847545658856941154157402710275663516598948732730351767806547537617751527166733164779844967478531413351307101969761369969865464291281428355175115200755931266345240886889627187361512336109123383776849686949924654851932417082914754421222041608450746733343133746587562349369587657056577858810750480368647728343666578910718191195494655216011385035338339772985585742073913904371900227606814974314727271490535854678316738684484621833471321836864547026802115931730427046454905908924990204638080421349578263799917123174152175978310782343129930363066376039183528033074309801079286231521607701572709020197383529270944577626427785879937631787965465043581594808574859325126348038409500370658646455226606801180889276574977945002815416499499137224581593486528589188585948369683750813876897642643778844240663949150831182962230263408730896889327422036909189819829873424980330124845171307731751017824581024175268400898817837901720265519248300957486396203165284767399184950150527231994817959437385112993957058493660771880015176363962175255298983703921924917529151981015593839387588081046301101249432879862878208360272974332936369918336309504619434164684552625335730523990580079412648260990515595459243240477350527470309701868578821060987414570239680270617376758582437885132463752250484666022117529130158651078619928722230249248849073810143168716779153114536705540192844345545067038669503490736094308483870315142894053951785993680661741903509511276990215591821290040345178772638531196756)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [308312834257920928134240769,30506001942105612290022095569295874,301051014243997454774671875,110876400132,92084541958,113022507527,3909566521305733641,3441099793833662986,309522350517476503427226123,3333000191993846285,4558164037853518350,115169991183,91546622480,111948765713,101211347474,309521021829358088429115923,111947717147,116243077660,3441099793833466398,543216461879839,413470488450011326327757347,538817878432292,309522645665377284733540901,538809288497702,3367343204000553657863777163816,525612734585387,101210298924,2139419128709628192471013136944,3733769825604958437173826886193,2466237717226872897385677888055,2828601454055201336,2079929089491877701312470161979,393664624466492,372358007887384040822151743,411048357058066173695498817,3477168178373073474,3477168178370845251,4630195248981482052,3981650504697387590,3060335275214119078536250464840,4053699299419363913,305885389230775280165591627,309521760131528172884662860,2386991418316611182935186610766,547622561389140,4053730104537193046,36601799413621196593753,102285089370,308309292032646041167403613,393664624663134,20771713123204816301605542233119328,268405146561409287078222433,327668424645219,2337496786336146917072230193768,249915715753162148540145622156718152300,3377255187534002279944459917933,111409928814,3387273555357886358417650162287,305885979526554850129713776,2535602258555117275268959967857,3763488851832684163550658042483,3723874771756413820453822175863,2228519375481486008107172141695,309522350427347330101254784,116242684546,301058836167914263832042115,301051014117890070554483332,301051013685478532941748870,229719520333741153487624839,2466273990020489103136084236951,35569466286038946716314,2188929472002876404135522212508,114094938781,658849143133859179823835915022408790710945,18256347678913287934654244387068580,37783417958417406106278,301054408534926234663262888,2466248598445738116050577988266,3855518929074494126,4125695326173928116,3367302095947641991225313729205,3723878398533872664338930375351,4017683700299799224,3260977809439726265,309521760131561166825888443,2476177510334736138526879455933,2476164204180790063686679861950,2060181287704392399250813885121,3763492480381354750471275682498,2535573240645719407059767663299,4107557767329782468,229723652836803212342008517,2228553230421985696149980945098,111947455179,2505848169197843091267099695821,3405119383649786574,3050435380791725033106872867535,85080409288097756185361073678207032020,1677039787589145493184710281564888775662301,3387150241382492785279350119134,551988664081120,3387186512698874105117072890593,305886717450398385488665315,3405132584231770852,34399838300349620723728113476442856,4630248025539615466,205376111140952779020607747143664016114,35274390528624593083123,3723878398533872664343494793972,137391190420599654524171460926016194129685206801145,3723869935315049426208776002299,2525669720331436369244125240060,16815404409903687393688016553646282997443992324,11062394778565036960462012813493161023825812236,464033369692941,10385792148216774912810595511835408,4129922732009881355036944898833,3367343204000643734258934487827,2466237714718043645774659853076,3525793482629348993020049103637,305894982708768070848748310,3763492480380868238557358758681,464033369758490,227301668694507496554765083,301058098532389076026006301,459410703171492704633395998,305890112173789270858406688,253902021276796855387790113,2178967920740494672309856377634,2228553227175755047148752345892,2505885651211994240328923126570,261159413819881673613482796,2047288275071379202564536148503400390859579,189824230290407706537270077,168165922382542031209002784850960849726,110337104703,92083493696,4630248007016651585,3109856503562993133419739552578,3377240671420984715371491236676,4485992089236020037,301058098586432271553436487,165507141783267514213567019254441712460,165506411458017094789034281427580099407,30992789678532008598214867998972753,29517763210385475902290,301050276302176912354679636,4120019211105230444888230468437,4630230441943571286,2525669720921750189614031706967,1377625204962054981138424988636404317821790,8609116764865172951459555762766826943852714854,17850659854619059009275737274325864,3981527350535789417,1203342803647942695296100027071667369679730,1630548038142009856012484069193449057625477319651920730642803403787518850798427011,268414002115584923433704324,33650464503393553619845,102823140230,168167706273830821572112055185643936652,541818489569212424795082836076984332547641930162117533,508976661703661302822214559,85080734143377154207030551772196117410,295012731600610368238525348,277818063068330149456789276096889232295,305894244658814945802492841,3733767402735228284338795322283,2047282288190812301547500559860902143990700,276875892503018377040206766,2069121502376488532259658396730630276258735,194659638096833835732835250,3723878398533908695342758239155,308313424697861878548536244,309522645521213707139390390,2525689066391177048127171468231,2535607095586705494855033199561,2525689062996543793000386403324,309521317409670403855227901,696981374102832883205835522838399612230655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 87411403889393106350072338616036438753143890077606602026949674498815195726218313145603337735244158564467368475785248430713502097588305063563723164238988873688378379513173606082146750546619804049824229349118109053665186022116857622764486015723137193329506144611627450071919070405965759436000982304042887291864931528959786953242488401680644449313515586790263364906226443696815812986500982058425520181661792281393932009192290530074302679591757744627614793698746924550123336600003721412942381055668837805713720120251488520996159588096204865944055339700313797130914546804115380619643833053099769515194669217147168839189100803881142736769743191006694439403522910463059811386894202198719774547245119507529438416394031506579322781268386237270550151971265338702374269947305046830633198481527223406036924680513341202950636141137324095406118108163790839269968491783567997043448066208002415803036712860236811482533614298506253459583639365125841804766078798325406106166215115748052344777355558441749962265776624476743604498005582367990372639194345897350386343289033979315508775220835153037842096986525103427216141828356695501656815566732495066483322275081440966160480910791767863668062509731217986247101935555730954066238670271479831581149796737239341547680120686620468971953448756601498644897281945058782520662410618705265158185309110432502946804198156195645906510443105178872021092532837398570037768845480624293116344941210895179573261649041524156235432767286659382654798597350625062366100265550962027634717977830810951673463374255745808879946052672512467630337315988083036507440899864552173830306501299388285591120018660834517530400473706696602541361390412819243075042220224965309085130959659976729747677224237290615779931608131159656369732309235903319310378711235104137678231566593998565152523846841980133863478462186745395825219727591734686236121609465156534092392398907295003056369001954697176147663694678074648193478986801921750817099318004935611523256325679373802559334954563556156954205914784392588469972929723092718881835276981342147673830312210351586837778222655657487811973743806795298724689691107814726127434290438772812030515444965942612588083758549541981324979603137635809292270463142111787801663658544341531921163907809745936640189356173278437121485850142799148966329987891465274197220160980405450479288375445669174485404346650125518724227275996846881921202243285591716448313427123402284841101786234591558494340721468986926958866035739169537856587979959941165275898707042009657504844074279269175243590267849427758578821270453701365662437067662904712725215156803942590055880064861366373496156984399771923993675035761549580844100444887599715643866089929997854216905400716199714667719774667922233601467873839029742674185542827522068756473543142569200511107484568739203784417528473315174852998834387551404209582675278139284050421121404581589972909307326361739412816965373774013935297758112124440352652499857803590540699867868825253775567904297922132952770740862967655078442749692113018303936218666687781245041287657340965254335762277758155014693420047167630690955529007316475174295011286538354206494397206808864010667557905854937612392140145743123465818538047089465658930512842682007906359421207310020374215511994501724139649605360325736852296033618081094661156900271992683698493405008960900375574409293534374785833571758523633094221608380755512103097366912296543541306077537426642583003284000655115563892023154715367831090718887450269161314962740153638159026114626899156196577236010254501600440726911647464515061474266729696724134681534394942434)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080734133502650473727616095751117824,27666474501114692461457323891497992,3369037809536080905,2179001774795568617424693632010,9817686608908242480069699531578383,295011108088938316237151249,309518217924320462598315027,208701534226686264848368706165713476631,170161711527160271948743985524848073754,3909592909584800795,32470161148255189769246,37783490024808610929696,4594166460012502049,33208156686498232376356,2535607091159018465829089352744,4486128434318416938,295011108088938300935806001,16771407327461332594139393022149968706108169271,33798488866542830001214,16771385549389606205713556529441638531110542401,4053725705950600258,9318321265368873911149021615724841558600435135439221464141,2387020436816935488611519831120,19473341769107181990339800780905558,291385068013400438760283244,10304702164991478401066422056655983,2535609509748473419240485952625,3367337155829698741366789119090,2535609509748473419229479869556,37635573774458804378742,1393966072005891313583303992896390014180475,251480184870609704674925692,37635663831053085711485,20771713134087215055784415351217280,227318677565578017557153854616320646275,302259497341747723753036932,37340551996411657493641,3050424500902124420003460684938,35274444571820121529483,82955771020,170161143768255052534732516515558235280,3367308141019678125708655860881,1862074615562820714625625529490,114096774291,2436534410725430145578361461910,864220971408536,3729330174547205273,225993748123297664182642430146966592668,4269801720039971998,4558164054496517279,20771653705711036570010122649640099,2476109802223759482598521216164,20771653708129330787032541903133863,302259497341730100159814824,301058983327531287866416298,27747594227541633876106269963263147,1393964741804221002479084519859043618004143,696978715322035523773821349377396588551347,115706862772,3050424506805154581182138686645,3387157494051966750919270112438,3152895787706752184,302259497341747719458069689,4558128832809147579,3603101826064489660,512428528082111,163513948826715592325604758328233827524,2535609513438380744113234320584,35274372424054317784265,35274372443847674567882,1377623212498373719080254356883194757389521,30992789678531565876357098969734354,4594223630059445460,27747218134252147842262,3387150244924393752633693904088,265991427100954327112654042,308311653612226236653706459,19797890041791246993900453969009886,2047288275395967057894539212131096501951723,2228558057861086761056303717612,1137481253383184953175525144040494519763598490136321276,370281314757508078571969299848114103223197877721668746114509184337,45200355805356951162810518167736986209417214494161824028695903,1312278362846898468201512376664808138579310,370281314757508089167989974968351443938762129224356528789056003439,45200355805356951162565504229648656134403411418295717532409207,3723995678507222218809292889469,2079954478262363281442927648126,3723877190198438995841274092927,162847712008242432180998734267338071449,261155133526670056931204506,2139353838155034741221621407132,3733781919438559667073520115101,1815823523546733809481677176440673660964209822243116915456094727648108975900204543]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 66859222283060391904543095453346059418582338053942965890957009133451816914109003847980264823645095042203209545825965434910333724159741712112893057908921991457356324444046217208130677007763996887203413674112241527467866050988469164515294903436970064263458250719044977633722371142545115151093936185930200677174560733609642315717390659627347304289353740916349852390625561463209644552512416493952464553308682687627894236659901279871546469257307212734043368983346654886382018213973533127585316965931366480856253719295927286407018329460201527069633335224530373571098234512931082133931815413551025187287872281857332074654111282511259927745456885103418285690533898772529980472122355224585024588837853883558286305461008527112490345638734322214382958279231707811318851124471826456915830061536115096351345129646640156068424554184290858014377101173832704503802421815034727882972203475994791902583412572478278736325559547742200322965371156391535800520646375483945179225884281488569217183207799485096660286561185907070021179489564534173678247427509306108329579600972609993715410065449901349648338481034944979932389775805776217140522394299156942697584835573710481196873079636850132692056074945364980852085867972085425854082720767100634819158681456201953076977054803642985561882580496638946695128307829394682287335789399486601963855881303080021759238216444607990514540321783712346067735193339989168254201417791490949494851239376673196012928536916171987750898441672232135873391710865976215865793444445925670323809280917482520759963760050813827430106981625592028094148266279288248589132982618738441659585539109945726030021947338395155213263549127693367362885879392720985778029090533902338796550786160626657969895501214571945560576368582614215129333989639916003648124652785997249029751430834528861026266257222787709124071191924919810666223276805847887591156684405495567071203692823389997591930290681984929564120591237481857139203151795225143717460571122182132822506126554949007841087805542666450134706316918065322413614321791793396247797305676573068668185501723074894875262659958456091640669374618057123129146683920637878991335994102278091905516499720042128911441765537738080403189670249455853362836810972313404892912849995299878563026606272648570458513204266758502126801969728592402796831930410715722921377303975455513610373155205623963808151465959876323374310484733145201737119280102597779991501711771851283207819783118480741588309457298323734819890113835276706086093339843915827046538194785175883505290713536097053946396899228391700159682784508552841865316425389511813638711836108104766802867445770881734522493521967141891221732124117711139706811772457917011722576993177539406579290661634319219785842159149242257769637319098729190001490488338166183311078196849730310316029833956750629575716093024955000997282418602658457342825619380273790498311368736131400852062989168619203166035002923623274759503245356586372681486225940295531654316639180170534903996526253736096925736490239408992263948467373942226695278879418034787012791329350497267397991383072590178508937230645813933109187689857508)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [85080409416835059856608916077070032401,2535609513438380717723344641554,3477168185889267219,696981374102783347463882910898697907346970,2179007819424666690570567654947,89527011781667727277778579880585868545676441427598,3050428136091370625695794994831,502932032605588156948684432,2525689064472805861821340196498,2864621454982061715,696981374021653717518251031100181190549152,2535609509748563508813944888993,85080734133502651802055275002784915107,5709649635920062280552764076766525960737660584,379625583609616523757002467,89527011781608576631966151124241649131493966094134,30830530399284500837738250574929719,149555675082735849729717307971782876988,17082085417440522279530105221525531905794941831017043814119719847249431747563148599518184598784486753394474263616672722885020404345348090,188998433681440360607573067506986008693192018127041598318035836921548889139709924648034303]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1116833285527311870492916067686655673495678685086625408609666986976895683093095440263247359833621734928274588621947994902833616846146002076742293423601105325375297113178690214804839762738502811250317616406225586104559953917879347421422363918032664090266234908894189984421300649449163309931531321978749277726890174648448757739408360334766908127987637212208207540568375927670072192063577120230517707879402778258109566762814396462047438983805669995346807979801431833158202185579551487063027320669725084510703966967866799434327490668122069266569445789662883271882474855485033556259319164077547076358564588623034033351722237312645633988561079291312681226923323136341727041332464801377489305138964551545091436427788641912825243025846709997440156019077435631143671622866963651845822056075088385950692803574075257028828593597438406598669370489827516431030412668706863248233308511384779366093683142087768526000416337871516310263537398800249157817274604378092019482159342239779815180396707686652138383535026009695145683287093664915421055461184424628145026209251411741053269616413264695647278630591866998143646093726963892715049422603779686692227605614002550572682098159688535018981831319716788548675688634294075467839045780163004079518840224990500695170654613756287019974781016478918983044987807962514668108956050766993922603333044077800365371951948686087712757208351149031420036312403674038552851852249565625851113530189888169673910808759708065828841217518991351453576228140482605797483875287481809757839749467341193192096866956140010462006298496026513976707780642674115749690816369923355290088968224725329614711099450703078312040108497954313789081798771281055149319960009187449454349581558707700193119795680058347025547275660307258104299129800138375650133005116404319566854776253505085160783343869870497845890854530411183861833625556709489844746299726783900369121503189170178801178491201693029323259581590648301298444656465846828909897216122307015160370171552889572238725118614204323117066238173266573601004612055195204015375064227693367859065152501513784013152330414905691836635154162743966456710562636743303160442330702296973036724655030778610437182770262025135092004241594425325983464949761617175347798049147421623509993172841919575848984066473989398754289768579664522207451558696039616271233182473400316155732657705114319730168760769883579970125926093456911586266535981540593527220808860973511436367105665365677617190660088329438044210061218262227513192203498306487815668738946238740447665232100241165309140505890508205381699211430024395670646449443815501797838519894832723512399443979712637772311849176652153097185099999135302104887076945131223081804717776990408025525620720631482592024480927637482033642001424935599581343874965008140283275065663236206971031420515520025274849605332786938844160374867453)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [10928590305371491506579449141402223713112432722,120903798879048162997313622,10151633632257964753967335595082892006427267026009473556574,151279871043618473493724145106590477321612292137061,85080409327713050205361769213288128616,20771415989786255937234159414190191,419654487540613290395801731262289602252539621681161190401554653367,3733781910583041524623105073336,4165731414562314461569007929563442380408778031371308484443640116158671,3437809557915309924418721894114656377629417515388163843516931462275390,2535609513880561791650951242050,2535609513438380735317409571154,4053699314449916282,265995560126508718927520188,51227354433116865446443351289038650052728449472222437977498108,2535609513881066535694327751167]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5953377102120332180258961517608868019578193263255239114151292106779560656027665440876001340701833155102163371831374460099729598697525307725318222234736536468325420559720442726528756390353620218797393761806855668481297699344903770796705877885144433038070657926642382888590794898612137598041455183604974623859986238160012314734078859814147303271688297777169172645495985470798668130198687028984560697509034698377445991662884852974453268056977126442429609958174800575135331476694766285623607720424526767940283155120035661442971121664496044286807390332681898597692760404877865278446466055662874561835687886978151208863041455244990617257248376253348937885511071162336789166929921511738474469007055805729424429871848305795038955229536206051342378645864578370333693121057580624296534055104673396639208057759136716749697418629754967458266347902502662994005713762774766890721090405667701947978253457394890240005379344556655559508245197687941591254732999645865547543682375611164266192968400156540417698296484878350306057921176752080783883676530487539579456160565115510704452024769800473251022846045177358242449789072511915135773342454276502979420986871942326348253695485909961581733703022240830838660341190960238390089238247847046156508456692262532917213898835177028775784362675006139824898733910354115143180940905951309934871731362786151690774339989363480110976004794205946929952032731401226642308953719261927341491609675687996111782657352232531504489203891944221790755765991754569999886385559271114926524243753320767421468875424796767895057775398317023226279983389336912297249535124073562270345787241359128259542247605018256147142918583785035571155422607817250590660491594098257278318086325102325164320813700085177038357582118263911953574974473594737634314174380758820917190027543027198038752476612635321153154926846035537474596186407563573006403848796574442543163481464156391959925163387572958849675378087001031963809979382058775859170842438058501947481900955751936944649497793531264961528775840670045832356345597762723743467807556485441834395553300837720282428003466766005617176861066206364128206627859625475598216570625969652027327973521267557243121841496751990257511723955008239068959497022628776329147377778227466771470525933905289029119204340540105189976699619547964593376044639037031659715887837085033342566374857626985005048837196914495050808910631166891599045014321177651839905901679031182083853119739705578881388946208508215824412936007628649066705727840305717362340652254264853073598842480077765232857153759296921265960552366514484340223813551447653189836144379905207628529652259412892186461508863745564576072175813174773558440227002302501306852413424708605596305011797470484633614557930728134909708067568575747984542343458365305417096648184055565963579327908753)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [295012731618618159744033283,2535607095586705459666366145151,20771713134086034446171294494171777,2864625854103822978,35274444560822589334148,3603145814046974597,3723878398533872664346716021384,309520579431803472500269706,37635916076618324091541,37635916048028336595608,93182014782075602858955429480106162811153328251548,3260969004756771485,37635663806857926156959,37635807867068273140384,6277865081356184566142751337950961747344009166211897369258,20771713134083672740419935598289583,1393966071762383533127007692584784856621747,295005055845188785660633787,2228553225847157128276899799740,2228553225847193157073919124200,1388501613280131897320932553352704697344751,1897341155363966024771412013282794038167934972902800677780674037420379552226616074,5069032781183353484035836360945258661306461251789031625713718275220248,2535592584787088904004961870617,20771713135295107641551540827726621,85080409327709419738482046385229800222,5983536130425501571306703046746166831893304161494747980577,10142403232972954975803022483596132,275160580959274943604685319674408870793,1125519960302781522809183180532030387459963552176939926,169494825839859850747184156176257065884,231612340889211071657009430809938266446545378282534108163763537363656905991095,127330230972053134337019910064531308867526938193579168085247437362199708533457764556612607]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 31389716138925117916013541190979311782727333191666190933151968280218686132657257619695981146531459185246345703974276902257274404321885105157305270190105630517073673136898574261026972245581263325460104464581376151628965550123570410349209203760194320180106753363914312131442232031331038449755901252901974006446760114987659936030543057000163826586779633783461620053791892868959013149344424986489028113255458956855888542384508058595284217038771369254385140290388474454061349543754207068086247614909750135833116577599697385550503192125122129984763896987326581630603663758225283278597946710135380282729688738345581688018682388115162029439451126451323660026275795407834511902747897661689282714014219323793334135054040701386175012985962300456553241090257057926220812806974038710057569755630249564155576120916948487961937646885117242790628020498385147536351395413119105135952752786059927982093810601322433527500394224401819602572668605625745047469059727130619790705940487962605868810138779586086213377106401936527044683435336759391868387063603981330901605095295749469157731220803288992394822911945583165787520413193422056693479053543563793596984611928433706521772499117420111592639654489694419099384389396414401500382602417712713580098819270902264004519130980043726342333111290188058133426567272648531909975252207286959790110281687134700446959305275605695206792153451748427109567177922199937604243661486955836933803283487555446779190453432973889619191202699815908773760085545954989003610327863945163543248276816038692062667349752781841477963272547588121740739640816344710997285505550837809804304839450304544848610171974445780703992678519675556938328594432569548753182032290709380394777829558786847960396700947809828926231819520548371233708352079840269450288706427699690675305716000772892604546840331688308836263196880441559496757643789558276578634654064028180094637318162308629032991226304140750937434283995614231808963350818183431435944388715948249463616069016189381994786017934610063563113850393599751262219387913838616141257058568915079537177223844971061186787354380131830000693563957143255383142391682055661175465519959521868256201031760348935699820013798134567046571255943648828109597581814099304823845719063132867665480017193706364791742850319143595081295954851299673889809601802702660311952490550518129758933901823770589301851195347728485989468394593626363383362578608134781148720912180072921835019126125270851950697677438309060671710311836136020646293191136063835023978291985527879445424840373033176553209703775373352346286351509205159920553310122948231249584097757801890406617812350987759649071277494058796019340751422936738440578819855530948794340377337472436366432407170226410340540558828803024605946710377082761206442229905072490445070929860194656865965001702345264674646667269316900525358876947368738783652058170472194924513064773931552144996645309075210256530253636349882013181)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428270728506546939852306854511858920727834185521287032611857,1203318877138172293450440858533437364905010,20771713129248412454085742837113913,6253336164101260907315237711882897885348300424221089211588,230706942196453698337878743523864156543281130140490565133298939049777922450645,2525686645587860659281306330328,2525686645587860679074663113945,3451292826074526796670710773826182184182741854057963638519420938233120,3773395991840173693419877049644,3377386961038708142478320346434,957895584603745436556448337924702371460187154923103613,308311358410295443220342142,27585225991437814761618774327338368,170161873994446093104884662605880501637,1897368297116812941067778278501449379675261247217002264724190327882798513015367156,291385658885750723197674997,308309292158416929728275959,1393966071843394325670918106801585743767039]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 181854006039310187345321813420179042846870124612074001271565510347970564985904427186333787223889396050309793426553900077709155902262703165223063222056294459235766537867530365530354404078300652485371286205926921269674126329459030707827185053345513487061496995197264149195600003993038503957750961955291416423534665879676205461185962075013252312819902830679088373048833755126877624557922748804387945697761223798912545585680773823508260553256164003784449847314152524301485352049974036077600295418221309069572159761685928049262507774464404546142382909186380268797683408675196534857772130563306762009840392064153455052057822410700786816775483837859926458101845077989990249675810399724578226049851476874263866068979402172792531071861375704910514572833981804129585930819275279638105408694392965128667705897747856935808997516820462561207798232937530200285137897297271037961534651553652345694304215963751852314273406259392460165703514083822524433411710491414642728078738201397187723008081776298382894199222942138395130993836476871998983781550407176311781192628094698827388622114393319505876741833829544934783633634272845011224895695300920384693194565367495392387027920680139744267082651079980090350506841563843324516631878185804050877243148336774580755777526087495119349751092863017240554705734214279538727558517613947849548133166666055155874129465157544827175089957077958949508560755294465578054273242220691917779615897266011532784317200999745016984083982433561853697790264212615834472584998969455856226785391401970058840727257734398159025292662251112430312375749448665979839097002427711588061148317903365545624096593710171593327829403349475407150153199971172560429072871556078135080630233911022566739771721164828418199273431344056812719254519588419947349012255222366535021659107443453816309853371556368086693947376785937656971977246314901503845262861601207622460445527062116531523839042219424251253593751723074227283879869758904870815299584013636437770251199118053951778080605050351623637175840310778195746024243983054378705482655508502038092329875236285882083856587902608516134485749191441676936666479189525378553324360815908401035808520396782095265981106090329042453868188266916236314480175264461904361100860141453844322027045091818737384870878056341307595067771437710526844612257382042822622642663260757577811535343125973082377193795223511208930262336532992296902758351700505157372301823392024397515281653070226352514184088299214392173211499734935434060710176694599197969763343327759489150506202185383001445248331565160615583103242704756429152497908048013782357190934500538349364089015749170562450593603796208828386304126375148571732858311823802636415877762518112358947704632973616649581593779576776450907174864592531737619254022148127606078206349484493055056167484)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [35569538438201992586764,37635880019229707380240,5709671415985387214280922161650049456648627740,3333000207026234910,295011697790203145453446689,3763492480381300689676313404970,4100212171066924124448875193899,4594197233455867440,309522645683371894986712727,3763624253738522689202814822040,58441194852920746944153,162181069709958823165982806009686140570,19797810766472360037661335134021283,10299028608455465273122836698618619646478303205906263484084,295011108016880720856885025,295010370147117771401078563,2535609512847940792173610346278,3773381483992360453135567300417,308311358410288846150575962,170161873717110042143486514976281896803,51428270728506546939852248367181960226380853180553048656848744,37635699906023689299818,421300393342020040940538550856884771554941102513358828206903404513,11419370059876471941621568612197234027671726070,1938372659728917572804487136335666273658874,2052707535014352855424703137535348450404351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 110935603045105981504337321677813938702802330334861087494052154161894151481332163228124855948903332099308106226664153389297884753301619337371206379194622613299807859079626801924107462616697113658812056767738654131904470463726970367459360306780018968455599979291009435649173237164209980774741785465353346823373236839826673575249129069076204653607489394818979850970562818026675244760896439047532526785801186400114177937563302757928964838788591928708892259854897530189878975689929824559943607303466451130518314193766662460732185027462504410338989708686323140319743692896177981728779308310344377768169706357211704812940259864446142265923811026712657706234479602622812143607761204122757542359438755686830296925464240434838634847403411490935409890919327317426492142266260698107756402150350846037160190638090364333844905377219826562521536511541279845426675369882056057977269177492390115111082789746696737680682372858150987044003028589108699989761567737660420964080617534842707003111455333635098170833280161237660027667732448938089797004084669544471010984766329084595047824095266106347980501708626630543078804093503828879312220023691621701645358183693751125358078323138001436028135087675404662187940476939638474407028997238332290478884831505997010535547078959969861880108058346515497121567206578506528586222460027536340797514708184412096162700368605262521148327516191110039920785210591018772166372220681586817628077732579698981381037141009731165770539838592815507334392818153891134712112205137784125315379250953326521166929990652037307744529564605511250429407018841044025110591353502825243099211448575611825408885211576963351243606251691092399452234020638754864618054358853867969917400661228393341357018932903738282320671843949768022314395593988630048311027851537209876355242070543541481408370054247512064245062861787792544641811353448887763883716137141934536404683116824882549734228588874533869572192770941685102187240953192276214703703750024349094112575482080967826976958548699738973053399589803236464039764526884251218651514973297106696560849556459405640732279052872685528935352984738542218806728360758130092972407341097321996145652824365481959852131725426324809614228359352611907674980707379568022703787127794110905727968930239865766590619350619282029830217005300901308604199536549357965541407800790500529927132426399778972702679885423011794374446058593831647458346603085952532282825750283423939192143980883700398391273450740751346923858494102492378048887992031704190021802608846237132343556108039765070490653673665574389988948915145549729883316111403370210391035930679485847050263806629585921431408428738308202318337358088479823187022994944430846569132269643823296345223595327325510917052273309706735648534367468351028593784766673344189743187046235621203181619276425638737218892789277838137283894306617211823637017689763107631650586403065595209)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428270671633305778852500256426221761567205664877832204069332,11419370059878176228582131612032702509451454943,38483200973346554499612531505474573521804299704413474475854670100295077096844816875860358727469244169375965129215]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 61404151412555109509303481075137326472640688718698442191225044726348796745245709752478675138785343499231787734708635683104406176485240275899380550880330655172703681756950627829679816448637571716090111578779831323735742663010698157373914936878018419506165306860519699033378398667631444390337569360768383432307004019894817733761054324115210707213506575318935442673645176706282132889821951276334712456087636313488983415459741385035293344928571327952897820649265234959517697202163507584260831360640453038647594678405244590167467059468895833920311282769112565581128372116961633512835510992180502889108964361447079811113956843797507234275422469385775602253927456679783222805376456805450033811913487985820360477719860850198039693231184806223445779756582499209164770099486541128313886138406992002244623600683842743502763945107666567674563269655731557920768173610793562339820747520305466835911520724016314728828940137233652022828382574784838401451521355984107333955701972369624824917063410297189726364428603850759092045215004486544839823680540019463434048082145701553765683766873986447321498288549473004500208340195909042609516302435785341614978526114762140816010693227897306006255756900322527308887255829636559746978433917899474403716052989683616746732620659669498041347294352783484907892510319752833824653723589298147618327998348567615896741701138734407976385340676654189456490902047327722722559471723107477305032695498111236820964865527659431937521644624556614261542329439943493848259459232450285025695112217955107748248907723893514268449158036086197703533190454700197059611204639646112412948366473546071249382225192245220922344074687028664529175931591423949994225212222564855743639550883704023499232204226881010337292266608594355817155887766706172099294266877492251671196667708886785754101319017697996711915747620188474397598145243826935159414129592129881368352696766017156913029726941575962371017097925963317675647240634709855653904650233707472458039923267126855564692719436583167618848455297293983139037477162545307046562968593989772756261682599175035152763486190821116082567713891269012379188382266219259004593690034959020747930366951963443078494760273118199025627943018063019193244642825434179274387507950610929904588204254643402852075128425193659784655613136651536854580649168803990820505838020367050890949434307987545002573600786401597496835923065211155458336274374370657086189325757745737187981166321822345456463157877585832505244712258934208486376584453876753630568995150957919321782284331930108949110504331550145747091799670015285048684164674063951781929315483292454514168059575768400279170277864020484133986891558232278368663627618467791650959229825258373122467523554727253027352652886311478206330218764591130830064155639877228460916685)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3711386148812597771,212686864563104973562446920061964495374,28883300214535773545686455465159286,3367337157157936372267916503761,272039155990419852456078035,29858074159640933743553715330624235,421300393832445561184588796708129204596776259563850855589699791795,421300393342020044229229292837695385656781844588988570061676620762,1043089252487465340969296703680605317598562672683398686799845964566646738035458699402993085427,309521760077484973330574325,11419370059878419667034321145006927511662144508,1290433822012900027748731151259301368966141,291384330431610542149839871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3230305586780856363248963180429123298795360115552081662703692282621295255846947483287556527779010429383455467966592571129616439156490116416881176888299390918517336360533429359456967984673886625606283371321572853220702959115137818071187877101433961427800009438522016890371570051542035613989588312176126793983244687989782753876618978163721407827554694885615762520171266862197187336860063231520625224077149181962333496596289727029416581203489494389505274933381425924636562312947339403546680824570051643470777995054943753346978892540492108126420461540758515766453443224698686240303560239994304470533822435154405792724297853299618826074683313268348282161051858765829401788872444490997736304099307627347622736270356814752270744401034414899516908717804072101485741884669346292249356235050342266383185673469817424513006281597886468298535847277277347160633303553335568702202661749938797742917690945708561844125305864246210679167179577276521633694288142386336634836126129489120381732926996172030891092524417531928371883629816816084736706133990935223369484142905729141411189756749502651800429345528895563575056874633206180287305850382784812732649983856457527012331831882864597676105893132619650961272797732796834123622286096782955096306805046860306312933066684809923881073833297017444078043635451784105138241681759223040195822929251401008214065114077200902428501537028500718507142271481874132258643297093274177335186707326374196424383343218149535750171449548215203161931113984311186247057797035399739961811145049932136838545133676276493728089460778071596896453213079809877930604652842117567090208692913769343568059577452447494513217883753617883508633152154753756457431103138831937131174519511151199891120725105229241693776648178891181668492480094257590150133143061292635791259114919681466472909128747365858320658323129215005831798494159340011536016321954376939647469486972186995705532485641129730563424420205468338496675009774269365935467297593306883016809737007898035728308699151048206456962001004199760918038897048263511856399049448017549590611349342183974411769691406019936356488487337897304367423268855154438237875507591578717773687537618699090660647778851213814644751971030560522065353269124166030015495570781968454244712519054404491850914426503121251061929967470318287735055669576535774836687709033648008821284739051357388231443098954782476808491149326182366602151754158259196095350595437152360401835005309736927801287116630393208951204995623806505853954944835274630059358462511177063328642555528145794230734355592725035458609076923688699265497402225974742613734808523092267231605360479154143047885464804625841446926827340175286644894776503434479621743433337563756444493068658251130988565453822835825547870629179653374925730607171433258229055888682519500870150733279620093893187681387620646840850640244525084449493029543529021970429)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6277865072220862521776087109803262049719146138481193004180,46382768811424355523375555630470929047952501057785633139413437163076562087,370282721490433684027652940672785037582313109980266967461982776495,51226667812255005660787569982430619563864232970852964101139691,294999742732520198994537711,82219102181575713031619479588363277249804624866545,10036511496769429965779281684552819078250769650,422939871660986935495230789535918900452403017778055817736671603963,10036511496769429965779281684552819078250769660,696981374021653712680776631060793294466301,18256308026141091786465079693552895,227992623137063475559389378759294464800193862870852302702564984128612593708316,401548312415724454345087260062239223844749944267595992132453707050,295012141214655439283825963,295012731618552189046369582,2416677796463207175065404615987,16949894967452760922329291900006122343737732407,252568654493521373645191966818897374524,26713858069393739001151,1101611251716848259702272992475291923304487683134369094,696981374021653712680776631060791145672008,28162414590201150358682649315550809325787157094792696076967333801528274381,76337894800025359273888873720061593059943321926679964513086934,1239249994932720803746507193856525703910140692605349344,736397339876344762125140036589028993940995701561241070,2519932603329730189122823105267831692518631595630747173281280351010241345188703736,30912818753202508304087669387865599]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 60154007685119509680151329196173160333821436723236043783443759714874016351784536195011034009613936256141409626428197088652812094059337288944696719375926622633111939621107582506137982788005069498946763863339778421338378034428473217931007109240153402104641379607689644408350209737069950284529880864605102182069055893013645505840393435554252423710699019731143785894396548643578539165904121725484175852224264464972773842417094324823871820892572862573324580852380667134452802703804106612612170932706395262785037890252117358764705533477251640698896127005347310397088567621935492248249569967611968543726431121500943320951716880597664859025973433073882092071527010227869344463521387146185001692895906267846575138629434453302369357562442701061211138359396182660175381691898190075740087382297042178230302482904372833062951724995162092068950730526488836866608341673423630228349419857430482041846864687362814393460833045662378869948195745174423687537041278312101697578707578287314352716159346831200732588094412502684256956713974728755784007938146391107606145543192309161330722866943106440005855066077081248533210935288892101147809465774641958119056713341108026770104457270156422824459611412985550396876329509708339704198741013596891121895370847338913248829189804106470763301284709455968787100618087254555581980659806483931205084051727856959509805235134787194349408654677230770188691722638230028454976894897776258651473084647570594835177227321171558975255025714112898698832545413798934771796870378188069116587708008247644995149098579216686278893974944836490775717961376311169862202153393239992296298415003745246248541255163387114483857150328152693318578487739011356153475702883503736816241243440772507203101730592425904135698616663103403886551521288474837645825510064736287848608637640354198027461410735706804191676684904875670128862547243786429099621162377873668857611652778558925503668418032496448343993731783245592756026950190186463001198197904346534762283561430235456653127775184395888445548747002816688643091716173524671365564995599387801500970269753048596940947953110478834793163742453563301628847904274918556829416209881667503579125398651288703537873525392524145027536313105916973298271387718553987358871142061032495895998910734373031831417893999872050587242971311748972486074924048584671174590687527010067872791292992467678284687208266476754911504675470033522904019480411453290725617480758057627261888680436236537864745251402348965988524970143278048732029829751922900359683292509802110771967248147690059027406444300579938228804478299081981785805410107481661678380165355418155422820141126790391591488636887321526933427059373286190508288406416830044082691238710493359777714899490746597478435272768636621865709200591459372664936210284196400715486160466541794376311441101990830802641513711780747195269019282707445)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2179001774795802811204803112472,2254113484646190218856530814700524784463388,419651474213021232288528461967148413753540584748719222067480899357,2047282292328552606456527005912323101601575,152006206793912006289231765706030704313099193724717,1694929325205031355774613277988947465726139189949511690763070236056405412609244659535437508408,308309292032646025866489658,2816385685383139911374885890660706354522616380702064949002910335371241495839518544,16950417572040057576789806998971249504626454367,2069068997870655035339776343743965546033002,3621195402294603627,33797804233620110847852,10151935942045171105114812780525994519420824185627960553341,10036511419008618656700727839499756583788883839,1694941759864456428867433089086157990896780544905620225861169930970394769232687400824133005311]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11496479271999448124516568454025684242800310173026280066467854152919025757433038143803942946995088920975484848499855728435566209933099333017318715151128599054930252469358365785638521587277045682400329107497149890844440919391269797183804544368950530373084190840301423980357635772677981276873758303460881398566922304966743821882423858498260130772881661164674120618480078196851348046838776904187733938966546806050440518597561753633145688422604717935983496681929918049203922799091259211995430229737109884012414669936922836533513410029672924044826334525878698014016967076377416176045460964961802758883834402647652201981582737593891756912590891735193805086817434232331542083598514639737195235249883768185556042397257886975531041346281030456040846387385536510242377631238460765565367688347956830351267941111139620106354446790358750265758647959408403201032889437224058167072184543642810299110099775648429377026887962631692229157169489344752354635592784542561557027386675184787393778643579265869048655349599035594377573994191514680400866679559718617416308370017379071625037049627750765621586482783030320847292386570636776078024949023382020917108173571600979620204964454985288941960779458506409175236558350835346215841263971400876666773093383335213668646759390515217689012948372564424900999980042219493859832672410512881313572253922423907064351490611150582020583098225830007774646391363279048651522563846057903804184196888500344061863632251236736754553324961252016203049631677213265021640839301372080570834138853788013147367308345187378866347468646829424106182179757222782440777500135863129868493498537838526869781983389769030187459170617746488250410813278309179591892889158497603583333748850823084374064781113354803745168926265232744805258951262212916972440897814128164800051149379622936375218272525826685464396295231148408503515168274293637731920214036683134256506687287899127601499295973733334310685550109694387314695411606261396399937070342628665702594709099849478098527251966018586547564821114684283318650798839913435631785666080153333510675282001608069806955361390146202464444883429537138666479935793408644832198582304268770038372219902161321393175465519633360988718829567061815614254068047036501015372771260600277464946834913348697979137976530060027543559355029853094085508298734495786453707632936021597269922003583538432221242264654923872948734666367369036710472702387567662099332304237370822948078026052970321521040570199030505741085565236637069011403033574329537768442905727703426607499490096228997189480925465055735868784498926514030589059456216169597971181613174657823866078390725092742461840316402550231799885621406062851827417089569141901720955337662353913950783403150731382254637796073822475903442490628544907724231678750207971220051134929293351717080)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2684411477176922170,261151591571659518334742587,265991279761195515935076418,265991279527001735822716995,17850105204286952136353837123186757,16949764251165813772858667514796628730787541064,15482310340050304408905889028452128006047185988708826840246528993670708142128129781859,29856974738309073029393002677153958,376352452179728595076172367685393025828146306764504777640889044372040982868171,280501931785687406357164240,2416724943979461872136324264167,152214131589349191340581872536205799658,538787542872300,89522684957933788883632693373209438943553709945077,51226986598269193394595759517474171568132262018224767436468645,1904772657454121258200738213922574536942886349749744822839138394163250675706900907,8511543087283318383452326831795246215878904883919878486677736713402657573551647414849790047039945,10036511496769429965779281684552819078250770891,9318336232972651068844007160698746324367480808822454235606,20690415101969076453852086119838173,20690543876752105810274801710051807,27389419012526250218593454179708014379215245410284034116685403541476356607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2513038965140842911970788417772054991406882603192554913028444355998653246715538258211731414355826005707196007258194100019075310221584332992770366586627773059241832076682996392599757936484065852301605724570666643161783576371331764434071592599934587515636673941761430319964684427757036376495888967779610091809952835127874579191532198978708473534409345226168799003315374644385699848140611928109226936168071772243994824024099977952560087164231137522447201842779392950291513401373947564932003530198354665523645486774527839122844730289725505774446279219384012856841242557491564329968481256120470207776354815618757597275078542316595297424419523456259055691831984613808379853642063871968717593618396392590075873000939325100343227296861762129095109672976963159410780834502348565440270563553698398481909493210507352565943083432435379141367966224292272799669164924967724511748904039266980603835934581767458440848247923032522334822488298660322851366093903521389527166790196907433582025610404305214783078686731820715458743108481863591001777769058012218395304982479247401343949603383910689333087179148825648640335599236151910880503285459351439517377044770239784025064036651893027301383504505452211276075690733720816519219975751869397551966116590296899523665277352727871940519671330427639199751883853832620008489814101845324414501582468223761141468291263945750200795209171014020599228039101882219080308190023560249372970250553161807882160562005937748541159933889740634783992374297145851039496859264840434789378687551770343757411699699807289093817080746319496643970228750486705561402248976233197958390779215590435761473561198327346301069304574987728837365681190588882859841828498855001275604750874181909774057578695918769789644564971338741014108969561087800180285632458255422404749944849564085463852269412844249665285526985250068558267354614046750282762295998889499075334551724306274702197025131322112617595886457351705725313890850941267614330923804807991151424810239208189087101020759848024082340853114193717339734726557069449610152652045370202149778809851601801886681433244285153801565042641877334606595787296517922252598993671067694667222828493949273147151739294477320209091833924377381908759980708486462445846032794092673945679754354334291449195636729978032654175727493542428455423126143389017687339580724696278477034626173232581404489849303613964742708081044683326044497644162891867851519982278886672922370853479244775320893429833700575066738355901161571903736080772059264029557917749978307413895848214938807371117294627635926278397092476054598931235659615545576625157080560106455803099491665441612126621449928145034785496991413784481606579588995798013182630350495545754029067266600958972135630910959744237816688422703756627773004092307366719006249477816261054178291482024562708098820328623398950798333)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [36602664210315654476437,28162333698842014526419739974888917363733598612695253335619819571784069912,265991279526981916695606041,28162333698842014403748256958010217494847263863639557933360257346929046525,3050424501049752422387882275838,299847991454552811915326463]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3758400597512719253087074202973492807037574048047248496731005883780349338232051573174833111191646652281703205817545983536912660216598884675469193103962212005300824068141808206502891184847665201812758213579398614858742040840813949221351369580805992176335732399814541317688738946247552585867963672805212587445032595393961694582146365641911078004120010210056969172772278118689288426583489753112302927463339177554331545734393843188222214517109375855160227691763459755603414357523564965052743219432171438930884491390028942257090911285567059801965809133906769725183176588925921413582383068761255547496919090488632674782235196696261564297483596737663119754744438023547431364362614944399283744056035561290533596978582025312445722784674162089193482934398141783538027583230956073517789517725021036074171632816783399924580874337140588106176279861223676763465319785222327568970831597866451098281758550266896702060470621133872809865003752294414264502711074932331191617809583435834442359393707512584529295404567534287232911180849967577761302461177167913927524813223115147661630421660019572408956347829472956896122329618140977219065934795394617401114505732406047558239864337119265760095667765330449147994103083941519853825551251768225211006326044849398106400139880600137806190487990185261673056184033329919260536147094727760576910128440897830798353656788486911603704235439905164305454114113390833749239247680715992250117111283479002830761887526199347360554064416533527282926412799502080731636211092758570016652466012619714496676705839481073376851698117487572585816106386749345955351084735797395495308456794853850913945252368395186091764599108194207825594202026146091478792343214314994236057726833915114890215568321427920975445665126092893212159770446789930480852342772106712267770625086090300130475069480645823917480686488509756093260214339074456708016836453532669283312403471473784278196316205254327682723765206740274350143132623381820862475877898908674868943193805140348296042180086441443184706103082414369815819510679529595031776112049183199122626763256374153764510421069876076252058776493166605287139481096248215922285529773486534626435611477620081960675217893236684550774128088468380792624313613751141464713156709305280297090687815968346647234604462671678712497274362242651137769188726578444308685424814813389840984239108985727285481242876347807956723245785035768412710337821467996851441540585439691734142267474549359212542338096956954282811004604252070330483705538076451516059952415325321854228542475239536978864337087098140395891382907001443027567567216213232801381597722484024380764710469952817760869890770650260742183134679131397273720670289947758861091601506145543136963410206416176600830410080235357670453648557053)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [265987294813891301225673728,2069037098021378679838680594260784024794360,151273627123537619163955136656000814951566762980611,51226986577313816472487835024111611120522394169484317001135465,15254164748946138554231537517639070,28383418762878145072326677559532317556088664140357723553260567910850639359]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 437365854858435081028596512242240793400706901311787652059882186848851682297019416372958450633655836057199856466310087103483975967667806949570488558298138389800491693425163570282429864389919199888089101210318263674477805266905253716011468953282147567095001989315611221935884584905448122359985687483866901832042737659857519175390404419407980561839618000472864660236103613850302079118294237731890683051078557254619546777173849798387093894101332426205723123017757307950288103262872007048597887184081232718948216500173875102981796886151611786079679687269387085694213313839374934022984310171952798331601916388729799279267684704765101439909427856349762240402767631326995169738650750227172651718761959326451875893497178540808475016432633168849580550444261302850417897375506913650564259526441294876145445165142512552642523104761878987477174907704142822720847886819701237042042131292549516182742473819921607386546413751989845385479816972404893241769201738117352524868960925149825320544544476823498571948701844413402872631170965042414912279092967716141308120711503722180194050486822103833495502579805732651062159483212931246082180372093246009454298815432676119930073729770647663814514067937673969319313118088011647872830355774350230264948646465924600738020861632469345644911556071091764136081083556177364563651511994586863956201713599341733312047289074955879398255993558430965065735178941881580005760283983759989636782445814629554743941689746137762095474502852397882783417840776396514067871235737641744036144325249319007303786720682893957843672763939314243490230696543054713734952139118254650201336672426143220748581893472617207059729466364475793054866845227103334467251982664104790224617295041839637626635349954935698320565110688886733691418860689960350719247758405640782935182561515644139604265408281101951975687056206272388276517904448727294109024051046009644419772601388899011252553816119983008097851170398918294224787568483222405375479002169717122520161662225866648660177633714474866402805140639646021669413130781952125993650927377995881283720061606411652695272687503506164965879332486663406878502906577610177865515173576359199609333225297832561507379509578907680856673281015085161174897781954315946763485336870011719108586611126714441560158112237920867299901078323514137869779623873215512747314894050874891180187829781393261860415566828321718467677467217678472749043344540957692008171913119139814044252282973980728864091323662927053638898811847533002591436325113013795174752763124708747578061110409275270284728155278041988230015300608031240291310138788064515336581612376452741254376961236668632556185831220468205631729125402067878184556787344137258312591211800276503706510931957034827445422710607010916560605903920638991728248318)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6253294259926002987326353377877721252671633971578839119401,15300370424079754899125556792084586190832191303624273703515916988687899707280317363807,2047343430893508856515712272018072604030715,34831632655246777530109,3405101791461586687,13738544065498457930364320006780606677332408068,3723965442225992714942181816071,332092512810760,6253255347079533642703430475218128973457164877460899248000,51226667791294148687571369285030841101087674544150261302179833,272040188702045547884984314,10385792154261403776670171677898748,1252382684337293033714464012758993709742079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 371397169506687771565239948417863463816053762034348807881601567893715413918013967481755237245160191305929494241375323909215092708131539646762649149240820238560510396415419115208674554880694640920172551193151730752114166884641403983344111528337932244155319021114697566796478813476318512527991078668195746942142027807340502801794622439889688167179792575850981167601523636923803426772734449703142059972563738693727760433548887110004475992430076514274545191318265699274076179530106997976423601755183569518075525288555926213567971269589671764717850223282226329934690730961909894392896302974027392302903159250140901117954564539281234492402689514705014686228603739448813040448121924341932070017700218242744600160312378319215707972998598031609311089937543924198058508401159146853566879713274867707094070376468726783468157518233441006811512129140147515088171810638001144743569014543037467407114240946205647764302760667188050116593651150895833975710745306997729212111010747827163377898932179167138946157902685195540356279856849403332548409024145084382068983879017877677698880849974574973776073190109996951339848215898501122627644172960493770293977190297612515744532402886706662180749878985479233389011733413263593377773339960512722436601156449572681624399434209627729647482261922886451442890711484120842731061604984545609783172871984397752004959517687310692768040952903994266069184459506206898560639418447006713459431106375893800332077659867700282234136787099213976650460799131679123875574654777284438782950124582261219734669492908475894579439382818051521267816230543591675610551802338565572830231593031913354499673352440662352526274031994852040129774378752127658850833941584008864511403383949795757982273036656519952895925161068491556526404430759000873081740671022209350854071384444218819421736400787244707410372056735832492009598263031561010984142885788129941321132918563606584042689209322807528756303415506279061109055078541778092318885662854594999288908847672582755349974978606416612629637095996073771031222593793483237383670122443461060957878335894719906719946967935629816144726178111865667058298668098292265434484034769773511962028699000770363174383718091600316951100439342987186287291306807772042552372604007874388762415729060312923758652689623238506308164333300571585951690351131520638969515355064489736825213571026642168979946054068812237884038566302429705283251736459565840990083840802616759634520945045607836018907506690400436604564575414218738185235041586255098451981683249095364952684115218102683765048791165217246315653721673049296872711232894281279615377312943989803094324152172629029389312230459635280887408322552385198028610831102647206970986829579013822457718963762580705806914491867893566029769497019343877649217425210386986090167400910765598072619594791920473597)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [763336834181757940297686595595633616790694017158494340,3723878398533872701730648799366,3437789811860597550017562046572555097220664194137525769366596833392787,35569466310229545760916,464029343234197,3801475731665139862,3909335605877946521,3909313611885721756,3909388382434506911,3909388385120893090,481642735679651,3909335605878339750,4017487970317318312,4017421996933462187,2720464469087762606,543190959208624,3909313615106947250,3909335605876373685,4017688096197523638,3549129003306858680,30108635455094245341370,30108635386924524419261,327677014587583,724184686567236730175255329324517912885442,464029343168707,538793987553476,4197618765568030919,2416732202847744535641564788938,4197618765567113421,3332927621004277966,3333035391398328528,295010370038993982719670481,309521317409705596817258706,538793986898132,4269685152475920599,538792913156313,4269863279803906267,4269929250501572829,4269685155698981088,4197601170159843555,4197618762345887974,253900693057180352771143911,3404994012745971946,551988125055212,309521021829217316309448943,309521021829358071515527408,393660598139121,2792522055609628915,3404848873453009141,3404862071351163128,3404848875600492795,3404994012746758397,26861179837974454253824,26861179837989486639364,26861179837989486835975,340889142704392,464034445015305,2720464469087959307,2720363298985621774,297428516934245598341314831,3188794843964258577,1822441184408178196353467169044,3404994014356584727,4629973125887441178,3404994014357371165,4629964329794418976,4629973128034924834,227298716170479831587109158,2900529283439933737,2900529283439540524,2900529283439999279,2900458905568950578,1584749446703605406305039694134,2900458905031948601,3332927624225503547,3332804475701967164,3404862067592542526,3188689285478365504,2436561009454662877050690353474,3404862069740026181,3333066162691520839,2416674169685748197033971169610,3333066177724299596,3333066162690603342,3332927624226421073,401540879395264004713804064613523008684152470484317456694264346967,3441027209422125400,4629977526081435995,3404862071350638942,3404994014357567841,2900529274313128292,2900384138241259879,2900529274312997226,4017487970315483501,2792522048093436272,3441091004450421105,4017551756753844594,2720464454055377269,2792359320372525432,1862040760768021310176846821756,3441027207811512701,3440890868369668480,4629977526083008899,4629977526082484614,4629977527155177865,4629977527156226444,4629977523935000974,4017487967631128976,543192569821585,543192570935698,551988661926292,543220756855189,3441027209423042968,222465965343991384744147353,261155133526670053709986202,295005647204031185825708443,295005647204097173703244188,27747218096864454392221,295005056800169633320155550,37783111678449780799903,309521317409705588227324320,229723652944902799149250977,20771604159083880686265386021042596,309517479982482315373722021,309521907705524752689805734,309521907705524744099871143,309517775202445088764475816,309517775130387494726547881,37783219778036588034474,309521907741557939702282667,309521907741557948292217260,309513052187373504032684461,309513052259448690256656814,309513052259431098070612399,309512757039468324679858608,3404994008987875763,3981597723841149364,3404994011135359414,27893711073366799956408,3405128185109559737,228505427822304283288058302,3404835679313476033,265987294922175630145370562,265991427100947726281357763,212794558642941571084335556,265991427100947728428841413,251482546378114711788468678,268409573888082164520532423,268409573888073368427510216,34831632582670418065865,19797929663126354065530604550765003,30108635455098540308941,552017923553742,552013628586447,552013628651984,552017923619281,552017921391058,4522104459341281747,4522139643713370580,285334240503034159461448149,4269929250501966294,4269929247278512600,4269929250499738074,4269929247280347612,516831403194845,4305958048057801183,4233759698275678688,4269929244057287138,295012584026615990945004003,4269658764196854246,4269863279804299752,4269685155697146346,4269863276582681068,4269863279802071534,286545526587043738820196850,4269924866682534387,286549955228785302863788534,286549955228785299640728057,4269788517574785530,4269775323435252219,286549955228785302861953534,286549955661304605766629887]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 31046329876491689282135344746395061893789089435643583383979021240209315581313473070747012330679545298002787394990964439506229629329222046000934884705886157368990706907120157935662531097751494884927305348878381651950671687382797056560393039066780651630076818890841738287046547670054321905611805752443541683103519265102435702826660215355247301336287610027788052653859859571760130996450528630463718618869977562806105275635502229997467782939521947040036154268543273133085343738515983759312181257500801641722428166892459221046293018676127771317006012631414248913705177477029083385310542201436927229405444774102455748694387377964552120522402349073842675642942029526732584139291677024407405270440995861837879829151775029054762308362481795264647225959396951155466740025136941982651721009294366389889243700110818789650795632573663208449817599397431377800358667340605154886341462774492756024518113141447433218127745076999651136298167905912545155969376922183937191026632390676065496465256820646048831279216954181407633886082004902389842630840968574537519576736658841630455605925729286915138970339557710493732738449611631070801761272130269756966213577957710173236963371605683582571714130260478910340094489579786566333412309585120010951099486255782175613817611638035008752343912395312211544330968024017012047584617063791933144809562244128487367745588615272962329208775517542726132803129670267881777594870908726389934326405238961050840690711219036827631151648340233406806159338792031951613075017599584007060454234760378272585357425198676728956238008865522792735288281452399407694084652402374158685649887350688790291939077564762098788192835832940915560096820307702431709887028753504677838090686071043646643088294015374157468942620959517195148183296839403884348294084141882005228407568383749188254773516267258608866338273046941490324194839985138750774701918130983971038486590022497387376708528410764951500606428149828112232968270143477489371277638966509642842131888967223020014049263861160982774272851689300359710886244926281248968913221570465448659732273598077061611369111209281048877415907192629592030604220296602037084995382680909739941994467473717403585424123409806241888760738350724999726250300394092193069637467068718023914976685745558983136398123233328722577249141895460417072449556564673509102699250783528993781361618817085686292471069394252038430869640137513893030991018413342829417300801157384142110834669998010187356118496065527627061668141436029348121235236719677812079288110429203023062867256863040507978667706112087536609123664174264611258332742612400330171254078941595908606652764219341031768135335150863646241430153499804655287486372760047519125140823350900477506709699609727508758638514558436010139848149325605514060502918024315790859683668788933284318126584176411361635074977081440472723436686270486505681502634118145606411588553222921967520493271400055024245158351833698747338807843509659853554817972520660123976446384017103454718172143932938740165539211070910611753922995458903356390585282682084567203480972181811015591117568219825336195530313572486141852200369225873084782170473762200677760082945472387146138980573197533346103155884429956845218995666710776786034435993707609337989974898562757770100439802215984690482428997350541743771989424227084779396211223884397407167199545481038437411726444465350461294671002447983272770313997587063997637608767777116453313363097939652953520373177399993874326562740506944242358641776433942418866805728831053260447721)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [286549955228758911361661441,4269801711714318850,4305962459794520579,3188794838594632198,2540322667446680071,3188794843963341321,2179001769039697793960267758092,2468265085219912206,3765255598414248465,3765220414042159635,3765255604856699414,2139341748600321390945778547226,3693261764239571484,2900384138240997919,2900458905031686690,24794892168196845517349,24794892297952102758951,24794892297952102496809,24795396701117885364779,24795396701117885102637,24795396701105000200751,223678138114639618760292914,223678138114762767283829301,223678138114762767284746808,281713661005989281802795579,280502669871779273676962364,309520136601859309996358205,251482546378114710714726974,280502669871783671723473471,2540322671742040640,3693261792425687617,3693261768534932035,3981522957050460740,3981509762910927429,2540126954376936008,30107626648766975097418,135596509685301224903184765609305324110,223678138114762764062603857,26861179736819384498772,280502669691635288582142549,280501489100014571170839126,297427631382417280946879063,297428516934219210062248536,297428516826132819005356633,481642737187418,3981663689977641564,3981663682459220574,3981663689975413344,3945494130235161186,3945494157615643236,3945494157615577702,3945494137751353960,4017692479480085098,4017692487533476460,4017692479478250094,268409573888082166668016239,302259497161586142177213040,285334240503047360043432561,285332469507516692287601266,227304030166014491901704819,281713661005989285024021110,4143749286165002872,4143764709392562809,4143764709393021562,214005550966207418919860861,33945342142012089973375,3134881389465746049,230931693140550125918075524,230931693140550127528688263,3711348761387055752,288967807336567059718847113,4215751927169661578,3711403721937435276,269622632606972247679154831,309520136673969689182354064,309520136673916904034286225,3134819809297480339,3711348761386597012,2576369085911153301,4017551754606361238,3729294959841917591,25476885430105614927380589228997273,2416686261009979831313793170075,3188924607005866652,23761586234516103379613,19797870205722967851824703669189279,538793986374304,3981454772028717730,3981454775249943203,3981454775251778214,538793985325735,262354760872077488655481516,538792911583918,4630239227298986671,4414040056906136240,4414004872534047409,4413934498418932402,327677015374516,327661982071478,393665163967159,340888605833912,464033908144825,3981393199377562299,3981659301863242428,4630186457182517949,4630186459330001598,3981632896133642944,4017696910007614145,4017696907860130498,4630190858450254531,4630186444297616068,3909584125302160069,3909335605341076168,3909388385120828107,3909388385120434894,464035518757583,3981659314748144336,4629946733313407699,4629973121592474325,4629977519638985432,4629964329795467995,4629964325499452126,4629973125888490209,4629973128035973858,3909335605339503332,3909335602118277862,3909388385118862057,3765255604858534636,3765464512067812078,3765460114021300976,3765460118317054706,3765460114019465972,32173914188804359437047,4197726519855430393,4197862859297274619,4269924863460915964,4197862857149397758,4197862859296881408,4197726517707553538,4197726519855037188,4197832090420263685,4197832096861141766,4197832094176787207,4197792495115189000,4197814485347744521,4630212836872174346,4197862857148480268,4197862859295963918,4197726517706636048,4630212839019920145,4269924875272469266,4450068853925100307,543207871757076,543207871953685,4450033669553011478,543220755544855,543220756658968,28188912916191249414942,3909531332636326687,4630177654647831328,3332995813542214433,3441165780369029922,3333035391397411620,3333066177723906854,3333035376365026088,3333035391398722346,3333035376365943596,3909531336394423085,4630107283754335022,4630120480041351983,265991427100934532141824816,265991426992848141084932913,285334240503047353600981810,285334240394947768404556595,2476107382894164710101504375607,2900529273776126776,2900379739120745275,2900529272702122814,2900384137167256385,3044734649991183170,3296967015181073220,3296966987800656710,2468265085220174663,2468130931916421962,3333066177722989388,3909456565845637965,3693384928871070543,393660597943120,402469310053201,3333057393710480210,402469307431763,309520136673969680592419668,309519841453954130643532629,508035310173014,3765460118314433368,302267467199971058545212249,37783183744840985623386,3188911412866333531,2972668238117616476,3080825021809441629,3044796200899722078,2972668251002780512,3044796222643256161,3044796222644829026,2972595670350183268,4215745300034665318,4215751927169203047,288967807336567059718388584,252695900208876776013216619,3044734633616620397,3188920201175382895,3044734620731456369,3188920188288908147,3188920188289825653,3765464516363565943,3765464512065977209,3765319387536964474,3765398552374164347,4197814496086473596,4305900887143365501,4269872090124401534,4017688111767108479,4305962468384455552,3765398553447906177,4017666091199183747,4017666091201018757,4017648513778924422,4017666099254410120,4017630922664786825,4450082058265377674,3188858635233541003,144901349133823219849134191889670355855,3188933395314916241,4630120477893868434,3441156982128524179,3188933382428441493,3188933382429358999,3441165778221546392,3441152570391804826,3441152553748609948,3441152570390690718,3441152553747692448,4161781306925267873,4161763684406016931,4161781306925726628,35274102256442300447653,3441134978205760423,3441134978204646313,3441134961561648043,4305931677227498412,3441126189897169837,3441134961562565551,3441134959951035313,4305949251964779443,4305949273708510132,4305958076243983285,4305958076243524534,4305826106662468535,4305896475406646201,4305949273708051386,2139414284150363155545570819004,2079920626715704056644019043262,1584734937823747352389596232642,2436561007091750084027724610502,33945288105411482237896,297427630913880183925652426,288960574339203587943447502,261158970269240612908383185,1862017788374426322114429467604,309521021829217317921045463,2139411874859382312565744090073,2535586537648440792181857598428,227302258882196275537263583,34388009956585591946209,222468621639056402794036196,227299897410698060177751016,227304324917506126621850603,253896560878381844193491950,295012731402221048802196465,309521022027578026697702387,297429992673582371053255670,178940503226575527728790522,215210638998255837792582654,305885389230775277746928639]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2289519768438687818796189575371016659933714482993798565370174172161007323731407669869773125139255171193128362415745120123801195340718236433750442433537340844005712967485344222049150630104325731998214683768868710193389256040177550633819820881470015563042339259414137613750894825425915317565603109683264053748328970188092567035643939294595240121364281993787612064313434158734598339029550246463978918267631206594275559771152575482803804048987785297329461229680805924092565440908738188614635484865177052193184276023624421481078195323328960368239865365001473073029368364503831068168976563038603124663450186337006364821411110723648564324193565180489237407965238158117848485882034431586297921276409745195923113803757622640374171905754687518064137803329363954745858947073718490689240232013379377303758259598152311106421404962309960130520689269052941620047063709371332139955310975543339392324807986416939834770097612011191537550662994826461006700735341961413628957823947404022351524225571738230244061843618415020599611092244680530726696615380017896541643504739293883392073511468172735608779281844751378227437161299446557628547231322734164285371593961973968041639430802354538757020658157484493607311253849342245232675099539073196654153695205490363875102777198917390540811222560333368065567742565565492663757370050237607840090484338176701441245349327890720073726422068465800066478118458577513797512736477531199979483439433751581374398236730257808661864805845816355074314630552039122366910305993625398070254193604434135559575961052560897767623163312417289283311057966808646370608839419211275072008548459866944368757408814696570196798966486115557674984071809503087787537765646783890267253289255933428947531023203866426463904696698724570543544287032816654812031598624920902784305928762900581447117473468346137842114183045912690485125395299599529867137219504973802481400872948008199237794759238840192687162466669150776371978081963525215294881061850246264705907177937492301150825362041637952601320194439809752850846016083542342057803716674119967462252061309972574700232806941996244144208848155780405707901142592193504897970027555867460831690426684556264898165084577309155844816118197252137380076618954068878479572029551603986834337801834020083660580425823066770664579573375118650334336161589088656792655837022654385895971942888926780443722722300487185224508587722995851028889993683781566745435767986134344686256474602420455455354966553786192587169321089189690859001716552187525188528604233907064575175257919251986655198380920006443730422408253617854229787742075753107901284934253549294399404132907830611426177747002938568900516766714776936626868114853226061803829897471759090196155133609878950131918177088498291935772763862628335576923705537439694352636281529173651190971836264655432701410216594850937353302869389853599066138955945405683339866042880412237185799590351577172558834545967263775552704317146211006100525671233281643136965364057303949268490179604816155664615434274712468048886087069118747087942560046213169916344990425051056616676565326079249264067749992218251932454994824704058158887909057559091936082242261817749764648750139029798855199291087930238211267017480840870734246540494067238410223450187826477766951363684424059325678832027357196572835910948398099286848087863279251100068938350999022817718420059845577200930114907248314023511413980685808683430623632595357289889076458378010471449486765801719202975458499590046574202421266688431445862641759211512390060958665258922083980726794244505235609582515416955723968941412166965643261980120200088594138027079160770113490007092253778268322545782512248326452852278005727264667025517755550050407105881725048366941039760088132694871622460384993534597188565151346965346462452688666144712708211172655645858079042396554233487568576567351014144711230207286552375061025338359987165524011573837965204841084547062624450495115103071504086893886566179091404026283760)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [222468621639056406016048129,2139341748600753815682359770117,261155132806010540784630793,2139339328978659500904604515341,261148049256180663871880209,1584749446704686358186202905621,143569605772624238988365413941470870553,280502668286327467560156189,166828499292906827820227497280958905375,143567333845580147722294597092966448166,2139339328387931393361793924139,24352170440183073258541,187402982973017837766491183,2060181287704068120257170521137,1676988604602991792820275881153107396803636,261158970233207414619782199,1328608592659095868902732495505557891365946,295012731600467404611927100,2139414284445511014554293713984,2416724939404651450613618490434,227305210361248067991780421,2179035627817570763241108290632,1393962747637560196879402538445858148465739,10927887876829662877327499025432534894545878094,1333970688089558456701622625842246547815504,9634608017436866785415495151991032642443295827,170159033932141251440337205470414126166,28041321078955369512026,287757109908769475543448669,20771623968550035493797628031810655,2535598631334360073257549315169,2535603468218824695829374123106,20771663611648611601989458031819876,68698784151515046082427232771951635983069549313131,20771623995127216659456479262948465,32468071220708540955765,288967954964510066754927734,1393954106114065040293544507804626042174586,2367204931050850553443844570235,35273904049691459271804,20771544684763355480449786313718916,32910720952708175346821,2139382852079269301783479729289,1891728350055127197271007902861,2476109802223452991498623007888,309517774391616823043767443,2079954477524385385892320918678,3981454775249943703,6277850110828690433699075037393116337434977442547296255132,34536322565486465268894,34536232504485276040352,11419342826653051267887532238575831983011675305,709457110850014017378176800633736704932205871294463161,34977260795473318558907,1290433157317732867077861960576318361451709,2178967919116730649118830902465,148219307371725046228176305033757539523,4522067079435599044,2535552680641041085551484878024,2535552680641041085551486450892,309520136169463166354865357,2139382852079341359376980786384,1214212565989171578701220236793348524653778,227316080436573298571631918611824426196,265991427100947724402310357,208701371739604289151116393565360372951,2535567196014765604528758209755,2178953410826303723212551109855,4449939106989620448,298632867258570470497598691,2047284944861694322636779961655707525070053,20771623995146403237001125813042408,20771663582629964478425108410547434,309521021757291681923480811,2535603467923172352289665989869,295005055701117575633976565,35124870803259837332729,2198842661361722366229431205117,20771604179638571621174652308569344,309517479477901026290973957,2535523666421370264075031690505,37044827386399963757836,284125609867331494414269711,309521907543375366842170640,309517479982480116350467345,4269801719767416082,35273453658931121896724,2535588959633141468272687070489,252679664696085744502947099,309516888839801699788668190,766326697141670814857593822318827930429691814159203617,1176079669838243009654616807993906097700132,16949894967448704271987055250708890649181699366,24351954225629182442791,281707020430324315832630570,2069015164136825738992925721650736446192939,15253837913429559394656975781248301,13738544065495780246155582180547462574132313391,261155133094205713235590450,78926708726385678420308743673338620322253067402549,33945288105411483811127,1176079669838243009654616807993906097700154,1148857080484567932577546839399364640783675,332092513107260,340888605998397,2337443590205144230533671566654,83085188219319142924822189584050437448,13738544073474069125600190647202798552849464650,281706577618392367849553227,10385831768338971542009828029906254,19148654818123022965204587353259346,2535598631332954807236491754837,16877005108871725987103547402501462,35274372424055123098968,3723878399419406515654096600409,2297877871589615669211180842330,17850550866327872476104103329414495,1393940811561922637386066330777558029450595,2535588955499953958034035719528,17850550828847777651038622180982261,696981374021505145368362236227499430133240,6032608913903776126355904639997464396706893038034591694335]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 176119275405814183234832333823467314787920556595870808715860940106987594899850493635427669434772072927735428240546480558948735495885879605691918875519245980345077795422137440855977325729827206961847696027639245531269989512800441823534460308460859874457707301913719985086921066053251376923718068026852798419183396309468161440517282631579168016512683375522841461900160738754411719519110681258252488200379668988030609891532604272486642902059180378182816618614279158107235648277574197105149046058962771692169278724282370228209708313196654290007132971885612543547763119064244791868510315382134726460375139112796429482624011777131402340050191238418963203160704022633031422124805841927151680289757270059148664807453370599417936687681465330187090178773033534748964020193640124908134041059250016085882921554154524701286770995930450147428638925885904152105799944655721111110236609215632384545327378821034413283082289244954991962497472423311467752850281834737763293985716738725225984099153739413092158829110259247179998880670038762661490599398778810042916796295379459115051752918803949345669992534404428119258148914767518563314225441197615426454693208104479508745379579339567999194624400866679005225148220281534617215512847241287307479838221277240255772338668329355909654911501176086280582189617467496279754987427787352778418370008048884992462267041648026786021247097953575285498914549368418487005377038318885530001602096386384741545512424466969661667600435824331140131639711330988633248778152049734522696523114840154840084499097251797460775704936402131532585540999462812583464811245977131823040650434464892280935843041014228346520509391923220617252064552062566615345302096436108949562114404897648864660299530557645916813824192666741931225922216220568275160651735437073964659601921423198852888585745791840973889947407260129342966725439986567848771042952880678862581501615432503317636231287379951043537428083132547759122325471676775120544142971538709600040695861786832847101520951494212660506082469993995825779475030008175737171217182450304423262150796396560320930569399522899865878547474214652324281094040015063376794547671189905692884822865093968918963936025540577485301712729073322163640592533223480874363595169387817785681473573008707576596353439078931863424890031357742230392742459172661352187442150201731780121770890824327586898743352562393909280223531972267387801866163678177394417250870967878177397636078131570237915119962323606982519971774435849910915887061377390475571429235965292720549427905124934210172072153450558133510721595354201991626038556632368831860813303688656744581073871665374630053891682529063418575927092857481272520659963041379433819846215406438418728419456330399737228867787647985939254888477381526506915088905181536031650267526767662678557003917988157420993710788768607805867116493602146927868169211594993167237964471419113456704036950075932765566494871062217408747702708357040627574991306516268088466604162373335954974958933085993070667605939347036425454777066036779104257024106838051283727535409518323384850780209325046408981251079113707488023971448013623101448480596508833259300939726532125474357579120971934543851926239438836781444146088032149715862797816699025908088942670520317)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [766323777662349509022188151624091960906973532580757013,227305210901715202279620135,3733773452382399262263991385644,766328162301223841343420758992870374228966883296296567,288961460539537057539702392,696981374021534855929304634939154931465859,1203363411144443282389293368076417704148626,227302996751809671010336404,309517479045548845933936353,2535530924107241687664913039075,93909866286049974149907647263672397996089828327145,303475654573278418782076655,1393950118429958826380440399029102621769459,48599211619944579267362327745781493141956370513713,30992789678531565876372490521919311,1257898213499792208667982184363,421287336063017420677591195229399562824854758275247467884347277256,573441918966790658385644249675572772513002009492053748463710105971686019284569869547636898204115743686655]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1196591672675372234996705676895059525514022769536872023473107572222932217592769240150130278782410003379904566767468504589618817870968470390840858658993224414050591302004541797236238108849032018107711765959118301136640415883269773675883529493798088425949569334384951036426007677421118495449580899387987353677857681495764279369807052401406361700290034056952124202071601870389240435501986851342024515534107241504965932808304625277850570974605621534171120042127729791793239692613217625798149013521178845327911195813032746181896155935255011183000899455462727055091040081328512076842024248126492128322964575864426617893429240472427774746786011690326498482175999320304285642619604787034785948105679953751525853468656094613468824082787115608930717780869978814697712551165354158073779268068911821681698745860565890773872317142818925700844565963140718282197778043331137317527392720292229492920573121849678471193752286503063713937158037269277478388285738940050261851229961730823022025219908245797064488735502662996332467971734423568797529667354832161303130160849540723793322727027865330347692031586172811649957664915067586738730460592149935179558123747605295310567686460007009259572958530095450851231332540314796096006863907076950234500937262065117891187904896394864980696121789110343892734967672456920741879930421747240978369093349391841978506829245217092998817399837979057343867059005862571678171894601349248054809373857941829853445290473651683556848154902308514485395823306823533485471853168816330198753891302445953020321661750297165475906842522391019104261980716575047734607478954982417126589246686996603582897886643128833668743235854456485732332152067512229304679485616204819982069539336586856231395628486029946189082236376798521089713036373660474169197234405769643203593493590088969697610878516203079343035636034846085824106235682841644399733420825539041696909369414264764936125959661434387305420123493450503627076022551357231514002305244919122277352244922972992428625280602992740352154910259521876627858670108973917697254606610369566575666741204777687628664994874577763482375383820711079521290737929354021134133948654124098496010828995339664089555738051566051455926122903680766219378187155998290186604984737036818189881836289337178909294708947576053502788651689223812069244314930778903451975439492489115943584357779859231376127413862862598366951380209519456645152994621922321192184095619833360939478075620755668588347753640754973468733977867645823559497831900500164069763502800128852024787572080004905167534129677125119077112419187242087923696195756074850013046898279879235126406890165013699539951480655934771959338000831219840593929150665535826567739587403774883341354550602833311487259168863703125010506308275495525802949766689059882642490037780300530513488862045616933253447628375565665679973157892294)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1393962748367885433997987246779476648935605,766282850040789762065413232804673136308957608281260464,649549791263895884182648517845958178962998964208681433,1904743703688574803848859897574198304250712939082647963975759244622918483706790378,170087301614115400434365181207557009234280699896580070570680702041020961800701,1176118887256930526819171293669867546788351]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 578140557059728297367583655443036970295852824344907376942713038579788670400077527345724391030861042006179833022971406319781241288233698328115327818730286089077680518512642229027800751702496764403103621525224229099203947423974688156174105110671339566846540244276520281592820612672531477831642859768511777638808818916956441597818674223784258200428601532576774659362851602881874185713004835547293026655722736799272199219617873904208411109459384385542820300628038619877426946891748259096688151738036751353622199176605537184044655966514666816889473013323002333692714953100148059779510877550827894399141703092613323365593899551087682616220271680495966855797316666468420394911951936663942310243905284861372171163798344660879551289165252166563709046821993752159308997383379770329579449688962919526929133567702074488053737751764980687937324173328784925389349175918809791382952264871629194504729893262939330765593756117265043635812145155538246365625238865741473758079702941546025817343144660529002404866012825960963640997675730475941907360501321887265011017995860746917742713400412595134170445134960825022723500482072913437542242069092039210333922603747600281211759224890424069271411516621353843262980964021948569263850942747832039390936485543408511288938141636822468296269241630547908587790421959821675400268783307531948339036772211356031678018911078033104833961568662408400031027214905300611937407412947994098738800781366736958534434304257003289386599660982311112334163890266559577114901819040401995935340345412519792005264691148515034995330942129696406497411931520173775721812122093728317478044310564673623464751868329015920504499406565704287926022187374301073610607315974441516041470827903292729720647387978160667045083339691862009086261426200446306629893760744545129639665287565265916505520959327623133207823226760463674730641750616834751635319410872420350885216600464139208489411822778772892219958307862144247994019829286808947235638726408489340097790610345781552979742248981338592902223517627565860752834235485071231832736451818288302567172289088981796298376735644312489270154393979758605222719925483169691817397121937454431439323107353718009059358623568222598091051532899741576149265563712926357829347872712027142372853330430768558830948439364975247253607750623179704519563037363729691914398534344025015988527502083414360688716215412653759622552022177778098794538850823730779315473669062812324239469589421046830202380655993983955930130005030916624049109230495399226348764457647838323768674936665969502917815139253124372198557531337340122905239938042548682303224063582100761566563808167759790164150397258860944234586309299371673616285860080692975524511210839851147186032881014342321329420727225902179779265620934764441347297282242634121416008885402133668)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [35079607845332886239719229518544499588047189459493,3783299521305050677263134081574,295012730825764712262681128,253228318989209752806616308317693297198,1862077027363117149589393523251,227304325025605711818474037,114634506807,215211524946524076824805944,2535528504486444589916928033337,2535528504485831964019036930618,2179001770810855669714056528443,2179001769039679858728206484028,2436553755900015486608018260541,178940502614072778361291327,227304325025605710206943809,41522631664591106466024691563729207220209288534530048973549919773877486234,11419184925000570179506708031067646754269446815,18743006656268116523824427928142517,1002331621541793810192038402369633608650638131044478928457720520544299538526895555034719863491,122302606976210525231227183333777130317,215211524946524076824609652,62868275123024976572203896,3763492480381300654491941323667,227304325313897660352906132,610657773512280527936915655571323449329305528666571674,3783414369405650210799482782619,345591313376772760643843138662314581768480245688011737230781807625706026451869,295000774993570393043649471,2149291208982562845188321854402,45676208345282772457339875983183048499981285737458,1808379355592565891087391728518108418954531447527278629574019296637164495210431487]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1236364891201589010446484891310755962641459078443740692803320435672693254088831266768555632765133105304401257537136450339204650054438519387883902341958604623375843917745033030370430438484671682185745061830522069824256450488081104591419177362473799561454855605761528861033831472633980643627569896255178923154838228310755813256087941247636891324768248137502694799678696115236733580134171731199831968237267132561532098631694643471247417093969733743302508614375824055477134880701141583428754106308818141860476532443508175787866849774615477239333092873230468796663408032683307861628594413499718525147007545667923967497776891345868553610609943648489038199735179000985534803419875859846996315022301507968929280189801357505522027461254847873617985011771873128923099106585606441287463140132939979841646924690538460869686954476548975298577412729050859785754459963493110740605349393357594522801834039463243252587925494474474150140722915544564458002325736312287397709374753125183934818480930767314249434885792973036746051826705574971720790993956751781104823541827966773446408709654222671403981976845209824860659083115496387703297239993215273961320809691886639882666025912379116345671781229271285967066897415638016729774246033123228087239257480220435984201110917037518673745478342226006674725747129417214782948072335563955395441362065847684371100275188373521970583904412757756094281702755581462642425356658645903750286043346710480960414846345299111742956128429217515461475890959211549685930098509005850477330688523800441436299191895798237939015514056288446400707597753596172711634208706960273876196014997081761816086095201323497430006432705082630949360648798093455865394064900669912473072578309469919543022445880707652004300194801112807650888899317916142343131272332416106683627758379335230709718594951537266538834094582026253134399246576076323341671088443911242303373496101165491345557448435196595945597851361419318325663693000319852924476496325783892473774766625815773625934941683836219143994059508079720497341385152442921236718775068213682959857494208449020766711876981558223964766758808389441575570222932115267697696543824868732347734836666101218768027778136047699022539167606983155007871818211090399834634275659831345957157045543308923869490344511970829741445320812365832871384648779326513876358746383640686624047327189177282331978125905564195649332545963549746856711911180299196208600737916282823306565854542594979661130770783407223095757174661987306607939008781153002145712355971888512170849961653130416947547952227620653182873466763112948916286036293109731668707993285905765232767464445264357284255869105433559837809102321989121035720320777302409223261464017484804878868732192146133824667940197086777648079522740383234995952600218864324656569054788066638498628076245277825663257634575238493065702438173075084030014282848741865798684118260545807809)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3525789856442185996880531571749,114633655334,113022583847,102822036520,297427631382437072156181546,4282178692056263474724960799204135733393769534,143571390723706983691033610798794294337,2476107376105762890976389383234,303463109778391991545775172,278081128271184132114957382,106350248047708567896282029534594483272,295012731618618142563157066,20771049441046023515519247469790285,261155131941134673973363792,250273620558495683493512274,2535528504485741876639500747861,302263924560206647998694487,2179001770810855476200010040410,2416724941175538743136236749940,45310832935950046240991313618777180940541309895839,288967364488604090190808224,170157735154665437418877463789403129005,19482031767178800022707,227297536119247087384544437,25312241446707847726127894542340354303199582274657588632241427,282921259344760264836662548,1247959625923871986751011308837,253228318989209753544558128860113290534,44193763466750983463745949127349014882835467451605404447032648,12576401373706770079071150592116046,56274414776579302472449381479082172504429048907097,383170293335498164294934427589270824533823187444221297,217230909275357924825369527186196285481707393630590373816233510315,691536856150888974615161574054600120124853,137390788555235932468236178149551065898082968028605,1624356273226471383263620122047,297431911243254758980142541,5607868035519123012916684299147447329851612375761505157730143859525092,418681792279255426437112110482365070448246155051250817040827182779389258176424159315052866768104510955782335629510143]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 453861854268261106298838037133405249386789738757172822805686790625202737643758362385515349781418436357446633404465180181359452921591222894065218051633991721878289856154908852577668855237023573546564559351266327217435506428854660071824226753727693895759485294468031413490658894246209952988136006932799769743356907797364421345604716157370579786209583660679219964466370661946276098522948857457634809673024024854334568152225789354873908900948340392123558379651738001107138829771115155393737595315506546137692604237609950588896183356882433170590171115016183205663999983593908969657656302823731124917295071119546760928913802387256183075641152619288912512180617985688033192268608969615821938942983608833436924424191152222897433640761067751563855566145473777997027896690185937385282098521740015515812738090009619478616306937346373191575257811122450760285665635400295302166124296262495433810375694900417190897360776140977914944847335601616069683087997992412217375297691928531652560702754256426684263721360374302743641979805565860071585559053944807179816225687062995167686616519069441323858579494189896115427490098201049203211928787455766755912795955009567871249342193098664473588147065401860484215563821828350965126772465140936077518297625042187534831270241298155905815048332435085273088693733140172510130537421846203817807018360748809280505779478000176697082538708736616978581342959862021870714510702443339565468282164783674379210370853173789546986377591157911408264870576416478316725731685401048103263274616443412264671239375350449285897357478503228674773454037045092625236873954642971895854706754808170655270214153812781694613511311737538920857105203023768925411565116497005710903056581530836086510577187001006868368857176427236374602431529888505352506081420149396432496588827480145906753980825844415108015744166532315118950245788311888153614301852623452849071841382902632651364977419424907982901429943046398828391958393698054184944477791908551456775198911697021284134879590100566801485961682657390302460153840912337434156836674413259575008258554593286437516784088376500917295494907392391823697691106638126019925346822518090059140361273641883686481357083895823255371167093784807438169918077888034085846744942712088726132268616219221616078806595579945867084494526543634923236196262345976118815759927974106064839085332567297780156292520829968644411067492353457428640592440761872997852642892424960367540831917073681964691208414256320795343978560268044334263300071532980421330083670919888229037383233482693771102573955753429083433341466506775957983092970482433944659889989212017779362639208393566140661000035071488504014316048710182827145614875838139725673653361019036030776848110516090678666719112746755664612765822147155600827108303456773287068314421071921339613069595328281903579351672628113686993178436266139039208157994126979748245234011411788717444976999405747806138288449)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2139353838155034767613926065692,3923586718493364975011037562194194742228730223461094540834,12008493896337467128834197686208036,2535530924109241540995827779109,15416493375809273989673173392967319,3773388737842498116878146029260,84416120135610191061536125089752270615,46773717464512485918964925420358718931311211464486,85080734133473633745173506402570389347,35079607845332885752921588362317702783521196754878,522729549657537947190597301999779545499583,6735543811396081613467667966744103789863389124,83162476960589230920265738258153930173263899152998450554095569,43392476775150768162391983703786296794139766165967922754897903,3853663996000722646597897590548822639381036675202472530656567042586349815458457313798846647218172111000093717131771922431]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 887622759903139299279031313743364172523053579598145913892714228781119183466618856452471086736156097819937982736669027364071484030914517703453562486217176063184684529276510767723306056518268418718649582494524217621168412630875463117453585784247815599950783715069718722992797527030568033860886230888400158650426943837672134765641912044888954311506261590081208084572165861872948197649781251571515193127553545053744620884859685756244240289616922195747826904606485044071153880817102466884967620402642780335217123322930083568935732562840408882296821060646879874116587892068201566585143396702485068986476160063359786422146733027462128370855201655769009234599144195332477377690163445631072451270434140215264454476174430497558153977276088478391683253947786787139015174891462925326366925745353819002955050137445625542820518213353896561939681257949616636558533167595561487555113818879647384002375435553244174184836295927661445496629886645590811186190506628075293529350817417152301097871083183880679896004493316194674674563342930956898515465090723273742602467456236504768093524168232861798517965274376960025202943244597667714879501007191067856479412864641986514049657280786388883882090274795399933047906991646982582942161877473154041518530025815708063823903835232233559813211756442985887772941232037713828814168985728196170096059580383438386271497698639305649341509040711967850656202955493042056835336655711071033486773124358787578646437382579041295507172082429527015915668937853041032742543200176257493069228032735599456043208019496289560378905612249681055691425079559074543975742528246740421471369333015435104754593375059449868615201865230958562667000808588655114373321217407397934054061390486787554220608276654203215711829922696366153200956746037570877609070734096838948089605389639009674802379057138237893347470005142303758976639576129239231343259751284667537837886048787329494335624062049237242582281723708397257993125384100275325724157024074005692726567447618438892351591581991345307987948149897509619698902736906138949089118998206979793801494778520858017110141328712514890438480662124228504699822434333196865858502480090733799277172412102307224692327656533138967370196306560814101639900490923394389221394185575405810660917600250016983900607007201070932658808216432307346755194361953658741445766725098158248204479671633967602952288920674583517951286944567584204124111880359158534599567174260284892952316318684868949250492787607915998653860749003496205225422008767675799599289023370377405132172761192467688263537541793671077586419177532283381032231133734659187245382608075683224789529243209187177199233646659922193508692335690180943974336268376159876436592915177179849443466836224939952381834593644894233872811702226353949472279230847407302064499599607494616174599472016104016591361416796424710694371636)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [44214706707951869052338549994239968675799360489698,377181423841263455381488734278475617072399355710949603,261155132914114527249058026,383158964824317543487655691021191994896047120901622085,3163444984615682613417833271625979227658525692192817826120,170158709047117440191325819968521390411,85080896432364540968573728845349570903,3783299521305122719465619835224,766282850040789750101712184102211752666620593682139590,5296783548170481159713207941293123588028440380570902219209,334752150017681405587308636299257422012217669585963230926236063912480268143060,1043073336079540260856411074399928458604493531524357842184549747461535493944899829003599366637,28272559432561930431116905523591268758153880159977894682893082821656726015]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 31407040992969410341452287132949453727060344129008386329558441613842316942799856572524417560020443827279083307792297975549525600279014876329130658502881602218830890959473651158197841344968572974743521073207880201528433989904296847400090513661855098863826794830284571397922029611577736731686553054463142715630032519344882421382382931248266029292744096114058466289092125438624228366138732408727007673896813381465391180145062938651819478237258029475326400386709779116814906417476381728691726914654766490039634838971272531391127942517992164563669454145934486806461207898279329348245486622851040923523198353625662131260845482347276803284563661488575611540365365479284593835337383907817487311033015033677547377361677251868638435688998721504466479900148045991478021946083526681144185538660952518482167829045710242966606372332221296871870032637269053568889100677961033119316740957307230216306695700649757103932733789889643161620933922925091094400350718609051624813375664307289320384471638797061679699149580453669256024705505857165032596398944475681747155714663369152923705663340215144570498995653103540697925096488040010856392817036718562497878764316314294919706940423747118019776880177743871226390423354227460020652465477783347562195017057012285710948286698133499810115724035042884312220179499197700139149574978476540654499269435660824680628484193038287154191067854080361846738006015603776041980870858164298800725476629103195547444026772697439507989498620683758745463511878152375457129030403499602227088290854000486113150563103926146311303027555908313299396007932739430985314401574372756480707206345820590042401752623449593771421568846440415813044951842622344624497028389812139954664300948997802643270900608368366373361822582819516049624424414377312548539604721966290092830083562754403233472279784411116367909823007731202523532300535880494706505469350548676521821544921590286190757482178524005060625547563471696810560370620784586651135074351601922821020940062433429601501299578124874451612770328275060715531090296695492531845734510534871954737407916989626033427047021591405241292781370207140066298204177062212935343325979267341402899903466597650035398504871189972090002080166705836684611390632867490196526719002275641508574445842594275898705537370010344981731135137287612212446746489845979547874284735614629263064628957660060139581374152015559496452777178027672778748820546749440843683069620956766413850613121354844408346313551306572855113712247901098823841729700197107352490566584060213173680118922419676423663634141072871969585988637277507437535931518692573926264283101226250617422883968536988473306141353501411596774095844895758857160557168727827248186576474366111854415000476623864828826170416335792838404396142602049152662071405807651453470206549063165)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [4282178692055776677083804572407331207401065208,27155877354625513442044,33913100087572523981766689873873662,85080733846266708632088552369308715783,1881862310573683169057360005897,81488440516912331826547758967668107009205654571790,17850540996659252407963183596751632,421292558611649278449184931379065608467918943819010135388072332062,146231631844632595875175642670782008096,11419250258548051806451735543653071702133885733,343941590068181563437806104018896891975492771290663036822680128363,1393962747637243261255917841398660347644781,1214273716805753064185319942016451041315704,282921554708838226303339385,255079121301509142362378407487487703449209987447458630898775378904,19229903306032594525466783772101594,41180828142666235975832830975616221609889202694688611676343282,93545918227871746282735359787696529841518933494783]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 646046548273868994105707649372017241654212151966629726849320888999739945293716237992849524932876801082379120509374736824295347562968335298288819193721815744912892230397738214388267255451000597378634811209415077117333756381083088000251087131550730244167164998897292304999297887704998606282045797761985720738241368388096109158565216998066514122969825512205301075349523062997792682713269487550995103193392361352448789718794664706574123943170189006923874417712793612730026677960343155540576231373945622196017663580562476451736582579412317174663885266745124429151416995266452553363524045862694775637557541714264166361623643948113962676675507941281043875383551746288976006948688085521395039030174381086660857314544418857649096536199849839469548954722061007651458724515513955046504483952681679458641167602809709874149519768564010770346848115645332460840116073490565661151561708972121733355421948918486072976871710640823478349931360057448428819522047338004268624345849338999587422059019825097556653121689270356277841758366235174091567616293019797333446719420300048340063579532532517941238399181061016843681541225588339090751144666957970289267022447622984181191472772828476044871329336776413945749982019170022220985833015574346987438237458365244633670219279712624645311749890604835684190124411601212467593839221599981351360727905274949156445377801668839751246659072304350527573814135868514230617875357414275249813455739188194749994227966676472909713735412560352806950467053226918103667929115083040343545235510150533280537716191764087471759024665998115340413175649614823840128011215358993899127774338764662768131658028083868044666697722483194713562107603669153043833572824450308760720154840421798802203240547865717073998464750661713874568786874489582313702858382543884503172461556236302083337863697776110292422988943546483219725537141585338993957604708905360008804509411409833233281597928411763647031491743551134246271801760185236045411311005244392325240040062795260899489284709761886489016889025125176624709393476426009699983510892814937988600164148764255566385188793760829843142573931673469264054069703214183567053217496572783312521723092408563497889676627464746704968423445742883474044173248090283419198154851788095812237923082004654614378353463251254289609569931569508185885090166240943472832047592772991247275140802578890368553995829836759323627942669652674594674226807044943230002627393493006149702306996895074179479680518652696365553713821426074301462823693832852324686519831957383121355390892615437985658464051415223825871691131098719774721485603267227200688444479357171425276578454094121605272552564985566326672943830477265395794564811761037119792011383335634052823853223261058878328083769269712175819753775954598242217804149701492759057019040697490587678956209)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [16551674418184000769398235051117571,80427056746302973590760540080161868821,3040758529610165070052359373929920257750979004545271745688,93546676540340724245679851678708480390840759209122,3387273556539072474077889088680,1023675710514405512932405553099498145336495,27748544975168081707646068865158324,1007320886982410251457752455051406848183479,390025559359442988365736984815007283160777773853612355897148984719,27747218061667197406619,170815939614012699394866783866659425708,2750123563435437160192740120502879319399039406759916251147021381160421,20770772142470139824442782507388406,766317565522209083379312885625437796211130358253374975]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 31913199385370825881708083738092070191306414906751155721484242309155745235535578170028712063911468522906197629039031884786390479071282982036381567712128900243131671264530754038234097375681421340239825413009153184731999060031171934213120344574034735404854501010010819392315812544432497807973790743312303287527927663744088674298885525346009368941557568810065731341152172710600281949028268824291952134052525088823434094266655190306715316895171748331365182774390514951835893332025162504622854572327216521478531236620662937915695459239554278554892414844715168351437098997254420261463021319897760391083303606194319502903692232798857894041031424472968758955954031276846888479674449786146438844604710209665175734749261953572113665302319695705555085869131921110886784616905567101644765075653971327082899335057769451121434519762859050692778225275641945008564061830209944880609297391035758487906889141991939784732951729943704158974830164812751051601806071000488027182113139991395226685558085785943824256561505251110702543784924700850223505408281648480464296919219030863991587368180995151255646965018308393902494699527191249059931387485056113281045734919145262973351926137788094427219772311308549545792239701839716832197061540131358577818187916846875938954470051129623420576451983625522681694190422985368133448535307338581726791040260805859705447952075302105098647192229895978046429099252650095299105640420346664455824020451583452184719332202839689922461683495456971586305435113660194362090428672197638036482574601545405080671388282104720887577716103099896929916101781578000605020248565312393266415899363790282076974851317289429955661700217401310260246788576724805024495301589167792538723690090822161926257510106763070401790900684036299252034267313282942283324555632600068664785737133273873246448348489539719791205573319414342693599014822657858634551415935158881776409513919589191359937763335786082977702132570410994214206300566294763076260301816602136367618120146979993522854180142972958084633165391041933404040974679160286566485148349968520463859155027672094200306221530616239082592620014314140541968592578390481354842263807992608521777849284384148407599875446309318008160580160447997738071135215418161994122433854999709892672120639743469609547520172892771045505013924020502523225215556206273558325301405817366275744570708657676579221001355551285581044059267061138654294434484448047520683528733520762468923482454835523594325553922311287844075371233314615874485029470481625070277798573891235667009596741342922502461406538368294933979268658572433705599013269683330558496351416095126457496096101349779150586552346914563191803131158417496499401872657613305992154665279474289310608752280322485186367830889190149175297326752553789615106457862586276410676554279652784210972051314049728306311484468052)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [20771009875323865203289469905423876,288959394504172196780887557,2367161405736433252528250473990,766334008129285576809480287614196562318130034286054928,170161143778169461150926210684360347154,93547078051767582522187787124387058048439151382039,6277808200441916483776026494205626639878358328701331852842,2354188552122982968515560513833505057522112467066228461220,30506011840789780536712614140759718,137388290844547119432824893310978871421217138429722,106350248156689607299379294258108059442,20771505126306263556753721259872053,25513108651355119226633499374632583020456909805828516719251304,309521317247553995839917930,1393963412008169172878099115097922611335022,377181789930383755387816067249234854794643748917137281,658863765047480833564429114803056401862531,1059689901629140391963401099589171803913240115777294229,2070073923553399467178153267098,2020556327442670837770473983899,421299389349075267984132935474863579123764506285719335492242919337,83086567423172195223430199457789431722,26395432709213491957753026808347666578897073163068400421038569245252931575,4197832094177284089,20764793700173625761124701257427571302698537965572821769478938580293967035534484164607]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1373831753503174721591157051530457732854840413928947029544992968698021111467046940012102072791666076424884708788407890443652758104649402570335813906763581561615393888507129491875425430111703423554879327325771824283345185430578355753573691514617422853501849270502046118981342161129263304413426778793751529076216953768469028888680912495708135214235445245273998531278205436093957111778489414956855438662986622621012118291984702511927807235267356340960851878004333846427270480913566470750013506186726244954871592355483514365187875369908913941081102958617640042989954014684550821858018796424357275581493302252183987378331520508943192687800501569447124159379666936097108731689638776958788107908349187792782023501812322857307387600243406266184956122883839381604427441723650532425091632451535858528653852192520052654532314834828187345054433155648737116735859871756135526160547447182821695352256215906579605045834123276351674606206852050656646906151100158146477443486292019142408794302769904155124114356288918840381594390179584573134634945332241919344203011581127974841702444671953615292841232166412852584272722854437096758934540711903135774574501634471510699489301234579626633215041417227246406422262007960862638432771837441193250013526812316854570304220484414614138913483980153043635048429583080914867529010611407539964745485152830935367303598720441079886707819595488636993072832381081017394237524317384788886788315618741296601872344995444186195346127940739421225386933062277620995804101009756552070961423420807122118326018042866494863614610407762114549728559172415210374040007753541151767184849950705213164872323924062500124610716587520029711427330391846855936995074625356013058691181878276969516656171689671216629085325292625962522125650376528231933223122914182560103413326630208790152595803169441326701126208442592699968703740514661880460732634722035992611085254998518687285952336780790421651578882917404099976143282568951722878844736283447574176752451340371371588044023041481179450877896296280189130255730099818940197838652639966397985968666350240206136834405115255530672012561087053788752145840332134169451671241680442003849585925306204039460191061951474969483972324067658187624530890889807628482319815083945376014593431075690841549153127484641770791732619814981665497518659409313557009397768604912338984798450678557016838701708470483029451108249909455440662139679692187239184668347527024537111681303171150079939703952933895573085824672638649552247358899249275849049046080371538348085064713749197832274993518644457353688136312276911062194611056607436100156465394333360295847313387419523624119867799679849408854164079528418579156843339741766386567371579755835836525094770382854694195646292259855450037263829447273254007190375745516812237112847471140248891707203134574436405281292908114981778485833221910527804110727091402761913)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [309521907597321788165476370,5762850753342395101197921613021796962080326594239642095714,29856974733472189069195594652209257,2967198743648602404851158716626705416937279526680458842433,1279545450722970522794575584202046189523283,204716121522546432317279392719275905367,309521316905196859665043800,27586226269962689858565979925827989,25312045236393514608416884244670462455566131232998028113760724,421286130172812471436473995173291695785320184706810203630426018277,231611346242255782898683149455078207283717822233415373252010161111015555748351]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1032100896292491657007138689351134106790044210053932694990477240407985756853687293643976510120434901757401545218123168056178376821469512422264490116478647764562915453880386250123599486036412832581791757827321785516044565856715594336585656959171062811143969503883623228790963863083564689990932987994705629125585271941354218553800431673395389627575397247524665911972953193646121706367125451029357724597919545085935531569495712106525466864745977338460698706120626688658482608853557375738240851027931901517446295356437195936345375032183702666086527495771315097996727431386298048606365147195725067196376955698749204270997549807448921936143992790227544497409262381918712418130080457496778242681456394171124709372248296588878962703524116756501328517536871362750507803887678211875929022786793496078395379103968276890099027279817055906805126499539317160857659644430137699031460946481929774086519524058776834189647848881104345705371434674487395239406001511512264045073690024307721902831611800463693757240245213001026943337858770321741765209364521483600285631515313981641598866136844318269336279777881065620018920224418378461307323619872357158295594030763288600616565961688915443038054334014487069628165746551930301470337797226215559248985164297359210536551692962272168021970732867889707154132210960978701243791399263595849290370230571552108719004175005801374574063224332291272079414571771635667905914590650659948516373043389955961320207317327656506174043216204215536082981766213023062740917618128629730305630702775082985892558931609530744331479343369745068542731286574741661163859668307855594288333023047379449367642025407983893657830353028765512292392730114789885706374597203316634373768777663997825564489585660674972207489373976268232773925957234665707755537898577946428665272782482823281952680084571860281401117383108384930628718108340700818798537652331293403524364033236177505794345171117622718737725974436297702398221113600919006746043173101100582271778598913892599048536127702396528835408568541467813402676028250800915909640519734287414001248324701520532424012292623652669707543729680029049369422143269854613473635287426306377791020561543015107772964354344207900168833541587348479667520782659691460377747993880178726615373193225678563406474178527933626814969286185864200959418640497337472108901785490805941964195258320374656315127265777495161103965081863051791228986506600332957566280499902087801712903216343003019878488956269997421251248414961905073308643549256284566249649466449582033689425780612925050759075903220560093008109364346314833245648484174754841094328195131769991751421882522075024723484065780215486073098271799643023956624304086601373180326499642243407940363435067099401143527581137410740749254174412994251788129396466215357249422211156484935920682293071988046332635206013947452)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [236611995357477056886263443175060722189,236621487644028318372981568469512671760,162184964378315542895138662998074642962,170160007675944926353579140730567709209,84775346932452681655967062449632304376296460145231,287376532241575069398872063706837451400586133005030036,309521317193286483294442134,2535596206102581855908178842263,2535603467922793871792564753048,2198774960039219646396269220506,85080896432399607344208680686349734556,170161467454786049934808116672653578916,413485543209087237142270631,170159196122080137613480484889288037034,178940502614059584221762220,2416739460829466498525267514030,3050424500902124420003460174512,93546988843340275389030909641097106570318193414838,25513157691209869084198731288756882733764248521265819227935460,697738731097208968484936414791578126690979694454386492381907014374,696978715322273232442685178436080498791157,25513182211138522938420465022309317138711186421091774165570340,3387157494051966757516339893032,17039163253214016248940709105919130666702754653,651915177512189613408557715065903285847628388489509317545113617736384177094144548532771771391]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 325975946564733146428905851445551466332295200800620816936563726451165181168900346220793216739412589104976875613091283455465222997954524128475837416675411036705483015300705122418444059436597610593173679774791617574797213280718472711921732659515983747715923110211682766488641223450462859135108194648833039969095134258537598297353775705629413857373947018652058313026223880032642655213338204635758874591615290599177959619488653642749950405140820012439285200228845350217761596923080263969109685156035000535773103634329333847136518514829955557071032782397394758533132782644966634594867150141290329286489980654808771145679871926223786717581399480556294850147687637556336720633197203967889251910560495185003290095113465209342032055341932963800110544665919331551640635523592512514831987729594809325697106992060475981935667105143838018364143788023465309801368851120582729825321092592608611550984114086307376925683120109537588676508244402728584827947138599779889786826836807419116438018174192556733070450358856355613815314175413771279839709999921832577345404459606687914607067568338201810714041303514544662412496528342440337192819974758069001897320551311603962909161099484101781049863052398095614515210850976946136214022069718614741335239714492637355810089606669213828921415688044346899164267861495127987406943637628470321360163022347389676017707316196721279488844401206273007234827798228424553375333263689374329796059248445117684365185658716152260002638457292708544313606710892402127599720796086422382134131592585029699316047729030733367333501075219069134460863632502950586660907872476446424783957726217222413955075154800057189961589066778443315702721875588732680774964788401855461026466800269136797782248437500128732170930778891679177751668626213913897564871480807065868905627014106052824231214980174486984058307304149754663243734297575647855709830934224946079824597190492845606349997412741063005350935736854787914992986050933716293615653776567809005356638682753768308569954114895517192988292118284138231163285689502210198916989144997347672509940258096760195749110371094762505049288358716478574202513997616475463334592932872666248967554469458356979393123769919985735435320750180643019252993966256884478150074827280316555072048534596163616216843277655987338719206879614348544577250681642946190470357711072551531052558464237014303055823423311707267452895772107382253372068542209982051541450612656194502674576342305062660607345552675719084710878513749039300253414136893840721039778270389035666662204289038165289535032917179154368984572822503967420083081790003335304080199224217858358134103373425963734444015347227392957427671425680469117785344247063816309043375195998804865927144373829699887459363722021788121598498797143534744749328783338307840898641649891863835857174138511300703393300524879946328028175782002982641489906458791217068386215809860561784)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [262354613460140125080572948,3114318313013876857018007050664038512027594267802718065706,93545918293216596827508197420268712624887538701356,680631866995914133150873128832839021384761,265987294922151439010518102,691536856232048346562072438830242864878681,30830520495764186554722439661016163,36454765969963087647913,295012731618341065364526267,170160332115212391907878313500628931860,28964152526570973050110250131805461,3114390152761707461124698496953717602023943630462369551710,2476148492572930182280358286687,3194962678421545148112256030139556450308136812263605593429961231979925,2535567196015630330859840886166,2179035620733156281831045223831,231610352862729012767468421384575632605076460724738188827599303704502734476715,3194962678421545148112256030090548478068468125417323540505074908419563,3763491271455481086040643917293,2178972751277585727135343859182,390028774804911714151041146712855469101496540894186783664683668988,74329222032143741393127502532797393730260045518464168613271039]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 14297602252110445061642017180231423347572092208755228862227933819672116594786162370638994472627895048794202670374389858032694186844709816940871312569667727154306834936647422054366279653595572218904269763339239107216939547208667619998227072720074210936598478942190614605056182084920317607597757306836357255363543640244575983354487692206574163410750269325857190080869029547889708615179377462661835536903884777524477886518862507176459411070150054771548314609547418668549555864272898248212432882219009406315133190214137242600569635444613523358352533142241524362644187220609486601226646287519472146274092307044963445572540411421342026603663796662307143184868974573216411231233300036287039797701466987903040805230443162356061784974314637182412975182531400208425283799270985680875345108737777837749564887945725419400973006315329722389519216631909294401131576638326333546719013437013925299621813018902206017199623008803038129248667001744738049558710384543645235133471432601880255964159917376118719609308343745293562615965625999611813399145021635076594328125964969335105804621808308746209459392922842630371195353164482287087606048708094930316819731889901769143546021771345214670476668237137407048960543530148076364800859425502384491445565302773631633658896501808808201602137764349875011342596097437914574671873763075617125127715325063144694851408815293909997479002471731524499026583193070983525550348682146355088097941959397951779089357535759628988690718270859309454290067385777808586957546677337559028843300032405713435929946305036360369486290238571601285011282705362134725034745676172486494382476987536304068799839007366067163521444907005731737513986218896466647639726551431936706485151853079640669237379155970934855637338737592034705829582765921640306239985641984387462456554566809012254596993286823750075337618813551845719501571868479173100739705976053630418572786528852686471661759197384518174539112203316876011253122278918388064125715269971381620204004621464613002375651786943098611266817412053675183993135649530353954225802845549745632938716863204080090910420142846567737299930834162060012545643428615150897525660622847568788662026115747572654544262279122220187821380145883059298212797092920053321036908281402790495358468832712022683894836945254538690187114829572874484520596713792054008365195467274638915212245340696399141761213990258671103952263395092889385959521717966503193939463865785979546292463650072224729595487666221865902180738656194466112976599859228361892517849751376264221546593696578027739788233235650403099443800489028572234546375704506445511986668555131217917838753077609805556934901882342683390585985167692488872270259618165455281750271293148709891049110503536207891593733427442023022790078692350692635125812079630944861543582596568827108251890676488005622211170515099552023785007804469519431430859999825)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3050430553942991833956418377338,30507051718885703751330304679925410,29074608980639240214179,3549146580727158436,309517479838261557001705128,380165809694076764772705810051161544035521634226034408,371186343634315697243262370438952701162755584681989911,1393962748367875472442148667154574142265116,866419994679069,7553036052384052405337149813215043434320528370988997302049,5811785839249693102699389982702805165631373849295174391760,391668254031032149950911169824096271960441313581377999860721145826,17850382506483413306589835585705958,411423951524479947993312241527375373153613257451469625674185988091,6277808200441916805003245806087982265667166430976684218364,631635859511721936074180364258087423858687]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2926187371067590869664514505246999298295094071057260801363228184207258347973766057243709356645492467391282176165714324715382136659788884554947294558362971514677069943562351663464418522633024390190232609333232021366386049684101331826552042044076978408558426113840166633949611093870489457967500999891589137258865249506984339162306927413873092887929804660402861909138944878409692807519486862139804162333653948510427487892138544817226637079667770147119397414551697290863419012684731804410911676008643047262788578905202111317813013839896068238858577782733475899571054349878770030910157159930351569542646219036508334841063876782417755234271616444170173376552915216568396675289184860605769013005740946714633397205191014278705969018310442363865522310393245072252312346953724353836039434147682535638833366718814916678177124819963532403770590243100066712208735128202029226851168192892150425925726352930762199871645787567874811838413316670309150510997954723923622403952768061866073278757092371211754821337257282714736109033048754323005710994366755532078390017403038640035870375370693148029167892580485186746833482983412729713463412237131358789503896118286636469523225496994630315960845534892753062790078761339829438467783468692176697726147960411994746406671547222130811441687624815947554199217381500786161146225710694541042883428794188134318410973476346147146161259730110130926803338981786496544406615283167017578023311560844989461289076397313527394027752985918671916616011112952649776966095174022750261885723433065642224522785340608466411235836350244172598552646758582188192752474696076172664513965588490361245815326251968466921683967315571138215819855121270215782577874250379798915034156848995857427848655682725825822402960782763574630667902299511481414828719137135672493032594112310693355224145991986182225232398939200762074674373746501466470508676548627929423151180383022758357205791213171245556823005389612339612872617251950211396703766310808294796262992427314771761651875032921088830647388127990351162202814465752831591821842223902169382255077833990511702864716890430727751791404489671151163003643391107355526832856292714085455883256295655619692521024625255818872610430109052187482432952699137267789318248596275301490344535878482399492572025114082848406578467250079872506103909641748618320541391101240618091182910024013973691011662260664418398182262303591083045549317257869656608252787885323750054888942106614558114833232611457920396333592723878512346906617268485807815064596931231535840970374896040088110227567954900367412814852989154147277876240173530897438835821345565544828291755244814229819442368282529852529253086521296039620978926563741897959244535693345279507260332451003193608737868222612250514511744964330427624596536248120231005655652735364518713704778915282860044329615946080403008931887584845)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [562748286242551804538055748832741349115097974954940688,649560389024257834220826121539349949875608321800034587,680631866995914133150873128832839021549852,649560389024257834220826121529676182009349064013404481,613631927247864520538235239968591458727438922371193244,19797969284462346526698982211901853,284130922385447976535480740,34388009956583444470206,228504837508475124804639167,5394994977335126084332739203526752022339293911061308922322,5395033893104598703617467942593711546035294537277879638495,5174360963117194666684139023187884317865040353,20771623995141681014752196869380578,127329684418563308451555772255915781063140335065159000904204175422935865685029227111963135]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 85757440017090273652252760091320508355756133354093412056584863189967744102714016295125657263344927410150580798529394719350537405131280522334079040847423155626338651993789706362279540746520918197881575261307030449259042123778163279801040620267104307283198036594149651129969450906077371080850578732230405449854763664267781961503302759312773449275954619406163976011864137217431850813615144765367468879141225856905009500396723965407442311882152029944835766199045344206768750995355480826597297400783023669659692826280379631763108095340607919649258395062236543800318591008452461996103070654246247129607008934560679661234627745183705622658344594668629148196206843161651028991100019206029751419047175483828965759069003791670494580891656304968135091807580428111066535461797709580752306045471658159856022753219512774145738710650485906625979317572312332036172164245600187890752836808996952361834447686278441000422318508750054398373499962889909457014063066905263737739648666997936668644521792500601623751705458886947604082548959622065162543208016502454858189209845862552755557442526597455682718471906082134306322413302163902804550162908964229277499451978934691476465241162449856417797424737481246749560755633304210641464862722934017242002889812666762060080619768589492149984634484631288900012752362900677034947320792654498525803101854177730978671699433296806541575114960712499196465807617068535786014845127208743006999991661856081068392827573230274440549602950006095425338534878135446737391701868572332892843112867577646118358016995530266051881059009269398327510104642518101413551891845468902944707500830891707180602417467810670288651929328581563254892365033259480203875011341712682214599807797965974932073376284626340959773756915031256300177962993593563771404419678646099015402671837215181562262188270504586872803122502217839640023568003032394859981284258280801399008609204736063728152559110775533186026404721483151009545070410258151220785576651284277175722703913308905588013866474096212795319870228090674093714234620921550975134322194055835234816708081343992834783538313761887610199709228568558952493751623311705778635617726387751485421988380503972204274658438800977008900113967074860529715257556648608088159361699302741251791971891574063333110415246782014332093471839322495041787355970384405423842876397904538960107331865495650276577857936636358325111022341265206136893172164986379138353681701292345836478474894932436056608785030518010244972216755812823104370867956075213130907811677901938155412613515021882970102152169178447201558258109258972432192268139387597506208329050987219741210312312741035661170888559796481571914099113101569067168930214637749326039097002448845544525289098902681571189961551538691768424431564397842345655767316782441025926165836706301790660587605448916676593916605571286830843976642406010315824319992)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [17850679612090334842163211281521234,1307417024586530142936145746629,19482031696802539788998,67233357517692328788460691616784707281991606885063,658562872574966642057558902591798613665053780241177289,2535523668783436422144662133450,208698694233674632574857093867522317003,4282178692057237020478787806960884414278687445,83086648750906403705342397664388897500,1257898213499503969488221264649,2535569614457565370476894116664,5665069925586703216749051504324589887200713543,80391868034408859739601633415799401399480774908748,3451228644165054969352516227817993577980181809830753073086955279768398,217231712940539486474389029869045859853714168807679094147801832446,76005222065760160964342738968841803970459385551871]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 8037020815977128689003554454349285392218268775090150604980489999687125932653832156431972711979079550581836456558201314968934147859118456683510630281912597238262246349460293860295646436747716270794687724093247650879072898263516768965510770685050905879639216907215739567616334059529516817017509558537804207476107001649873120933225178937371289206624958313146010788242070590190958271900886278440283142370705848350712832003692714011044255681003192143996832708406861981573487320178677376290331736256196711058690713127929706395671069747078056571398368362202637416169442118925829532637979050978928835901063752643172243082103901884317981450870199005208178565950444263141677351725401398650881748476891717203523697547939541387731112577061969240845500032061697758509236303027669953406459945851406600781455913282452391075700753884171520465568973169426911874168998450500980287278188204706693373415613397723761722193908294301194870512389307954788832008343061090773728388550268171361423319413798734930029371252580965376588248407714736887492460628641045474581946250526915356358759018669187667275986347963403777519365603732405171014011768234196155890049749422543223225711222298456797980969188075262080329012813815702108687630332207482431033332379697437041733848137355010493053638828700852947311317788114719483217461809113413561029900078177897956598292122776944264994359999146093750095141386944322909729019203777666473111909090372172936057479223133221532437451567176136733149858607559443238758207221531231403474213434482509196901763107653784133500856828363797507594829542193653557111910225884196669524693199094869040227060949363506404084342555561739328196415340641413309600997762065201222674513611907613683104778434242286034079631420055060720013405182684317940331387551891657802555541221089887015764348274721498032495493693799868301121038592298238808714101836816403496311280524537951087913941577466287331851701660745502030259916068372527388467753267166455275095104227540422960628602219770538930849103099594402941741627603915972671968536610638568613726477750828364313924812698008700348714582012227910886175543374038315979101829450083818416198280629228789799282546618795457036430423745998425641930988954174447298492022820589435583368689495094288827669578575142480829518897267141799152283032649426813227189339414648750075878905667367924819985634363333192931967025391236114272607431459829749500546392238629859241392910493416456344726089052999960316578962000115101855860889180575021233994342503975376664029398174039145248521661538720165653074475532872432184291980246554413201998910648315773640730579039924796667688687216980435259907407253877249419980388949025939551109754730015121322498263126713921414126460187496933313007100343331147000192411603006063981074290643553599538922413064914469933947026940683847921957403851905335200770981)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [44214706756953197180427719279208520841330476342316,3065353288609129258439934837338753151997040422925549853846,1584742191379025358923307441304,374184249358507106221901457395326862646557380951825576,2060145019929353439854069308586,374185345484735104399090110158951399858822122901232924,222456519205638648858434845,625318249349673768377930089295675083879854384477031450825145343317,6277475924020544182934720079276116241113851060812783967701,3065353288609307669856010812054491518743164405790839823844,76533489711123021358761762246804908568924406924498191668895220,363694274724172452835226285273048592046581651653222665604167523839]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 9668181982881090757034062645970648942249177765064192069924206604440841001855894539427863449891100925174284374542207785352142488157836865474412020601803766619128530785946458586615279631280363136717212142154776132455078238081738531657023874155803720231078812205522571680988652892891470907942512835237148176371069257582699835684362775596554863234177126991815112733227287825581510084336745100474288588966695015170693574633133894781852736415818689418346378819546765951982772235150073232195589474689495499253847023687343705230905808838775807349839430094861917634417998345514399280286130771121487549579037580542686823422889730630282757587875213818564240924473382717439143187235936725964003716370060433659108214794948263258373360642632175627016940821139742085139146038217417637666229551146646224256641185242487311848171536820171071835594660480628739670650700610302478830430507308399284443208041323447425636890927112888083634268385857380087235056004617769553002618677443952338459957463163535015981233528344019361376339916600373039738075807796316329757763261165129990196706711994460009566533722279198967666598255295207746144912026334341316648721308793638612876115311647116062090015499071613675904043980930614881085466348488735303712481071223703427798177671520998441512212373759134253438055018473756196416154182568349229164835809016319221344286539867183164751212318406847783409286517057211683750347219946373746308092856011549589201743569484906640446622781482047405477911775848740094555293237251771787253255147599736294756711775782553217454683935107633594906979217557926166800853413215342890060903054636117970506906447135388808196015618302134451543297047584831860301924344957082216624274663290260995397472914728659006970185472151074503406423629871947577337031797770910930256031240337011653752142030822729069743761815780185298175279565819415451701174517970020204952164873492572339741304493818037272633271222202458056487472165690292426955202376897344896339035953634200010735507515031103127968917993547252920321140022961296939238093235046147421072083575455202445735476512752867028569598348915237537895698194135344960076353774451116777855953048697355816111801361393513040240378946974586930810381946797679333442278930214712430372928268218240238657578736802690964651055911229333440799369648051537645289284279703692438178668809253071891427425896314639377723705765597550932481304412341231944903496125704827366115507727638710380632828451824138078646688689731095325590491089806289484453084765343328101613873714960725195515058672583447634911391273475067996406764084820658920982458135293483867883191371398546916486138483169075829378733759100148005277217960977335713127088766171785085850266385810884131158438346189565230151973184000564386422331592891502927557415609416186631087066579091944)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [45676208345282773430954959289274746717273680141866,653405954247681529774873410978710124912225,3367337155829680722554127015744,2535598632220019807639113588545,76535034478610336775723200693223888797459342373026940271615965,9342832193727102974628349011841034945785698658386719563761,2436561007092903023124517249010,3120246738655312114727704845537108809437304089917468102095156430532948232964825087]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2822949213047348683746745172858957460637342638694769023874051265659083155962289434845379759283169918252195529404727373533649818382175475703361254853304452365219646042895854184109789988721362328581156559899258296711559241987702108555728333267537859617854039486772696975868551339517387356022252159079472180236609508290494081854331512924443115949524625114686497287840400429938867841508071855064727475602903616368285692731463812433738127716245557041961000713935837374737485095237989069683912635053962655151422173307379339528205659156931098336445342430780236531065607409010965006159313751456841857633211161440527129582368813875336397881274054988230101316070444341187477421735282858543208981798371310541436753752307720412361486169861766507364764191305090092847923556073212227129814092488249015718528425293151456208677291966438004897806042979940976712020868020834740913650768012395379245463545769241374217092666953413489319051710480483835923249669664707736103607640244449927240988552691812375098871187964037073525656687124499754637513663279101430280230779061510468981200051069217056441896622352590680669346958863034563991639336708541775777396779326974877807783708029423423931823296340537641830327550073405370361294089700862528016217432521027667109933647182620434713507222642062726997746651313440679483205326342856247488862847713598097313756624305976584229766937878422737097247449962786123336914268662235768358025331694732733304256681836936973398094074525145989422836922812950571020263720940095444738985954372619617887782426958880457298869787780683827045063115725902686202325025203434405947087388910955153078384069068316461273199628303001362905686463186684803332326181334734209215249370303740896559012393732873565462550790854114450671923472312026882957664606538166836004122228867967232800255607564571630789906583266775489211082312940697198694292775600336557448160982325923084068071250663889629611186600969865651099670033996621691533044736365415494534040579048384108345876261579163312288913953703623433210014837588676885817337051925015845704944037072755909041472817670873103144474716779310057343344049077088248519672706736653160343134652014385027995074492081743968935723291414991784131096991228757542144292859039306075235634861066312084148410260570502076069361400878726927810941857773680505887631286748469296486049936974742673662542141812894995012527964393219025444242601697464083627861555559889700155897347865977107585614736758145473796045784357534441556214711759856330908017844420477832348880261568111410327901636266593558743075378775795589452641413762133162250070976331915397125277206273848393714303234064784024254146808505627287049903700623586304543041963346429215611793848994075843882344086372970190551136245526323233417830672646527386183094932185522190636728824348251532094657)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2535598623364970281461831852281,1685194150546749341245314623061951011110696882760813031409441755521535]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 20734666155947229927418557567257919514178825685571720679864463121071789753878363285250477732289344699899056512463220994960521495369374589907765044341361008508062134987316320444735851486586213523828275021765833404076664926031447019975138236915293718204433857951508711074580442617198777955965622834834185875024132272882007983765846539025601874577912002179209226465279026143602749585555852061239716011069812733784085596375516232313494088283725422265618283353720867384067517887023634951842065642509730172662738948889772425174280192255470873630842790216873341956954934025541593434450720282071837999107055989931426926482142611139752648409736808468335073159463349644504589734354416279767153383088933393349993116493031222013246132246062942033971496329222757746050448956139673970961765191110509872302231131897385885118669423561059709952206731348384146721738463082854165624811296409919981350186331591023949240251125155858237701989029629849130790703397859385765809013825260750708985592362587440614585663545274174762183750827994240305480617534068557065935126363375040016178274618639690858821637639469639069772477601244510624142280396343712372314178758888182140809327077354059860088216476974571523870636844721950900411014852227217209103590276027971915532482935920662616224927852770756451229498623774539071378496203823204985486544332585661872977698694504070911893082408724168607913320548405339953994399311651716517553477408782384525479576220694616418334570141669717966803903065816210950634496062730111828720566435775588725243563340337183398641404025651039748775205757833538141483821903274432073040773039584374105602912418617267763341654950851585646719449301189406011162550041379315526032453986826994152016420161354937002702791651145294342073055718590141258850567585998171266877285223455316758980225059172042791907197601603283089205200700891716266880419996984240615510467798244455836609153404646210223287370679730619360070709006175107438205825672675751533020813521528453817733584367556119404556142709055351557673375090825813860882807881101564817521888822169703602001218904658572763968085824751738329623208225265815152451891923826580915425044040537693884181013538191374016597602264476763145366179689758562378063974592152220883461296255141677284886668854113018122333182467924973427988166044825170591078615642003433829128200113326086629124459932144397663053486063889332282674167798182537806999473501013227594420617052331075108045346254457744968539054495477801852393570066662148325575667329556341618265150085062436020277220212934763207435387471308890906588969217045896818954602116419514647684953669451822948114150396910088486513287046262116544510760185637941077263372511430268285007090957824510329627633733772279622226733768152023796580933393691291220776004022196925199065793287438205)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [34388009956585592349189,5575709026523776053574905982689307281330430620,19797929626853561205993386574242462,18824235340775347997534425465774757,265995558306801545015485096,138854074704104950524659403341556377037163889877677,309521021180690184077533871,2139382853850444818098602664629,2535598632220019807642335732406,18596551996449538073311,5174322840856977451371709639765039052998992640,2337467770493036663659427947265,2535596196657344416641878745904,24795396738501280457521,649581946128670837766177236561364819990435479198786399,34536232504480978461551,2535567194687464722361937257329,649558926362758503166921549890896192927108534766822301,19481311094466365252510,649558926362758503167651835478871424458877026129044443,287123064924724095604334960205500670941,28884498559839123862979032716600290,649560754354929539673863283131290433886650468176913394,1760186092633045609854454641249038965873060841355657660594369266618416949793259561570720703487]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 162052131633300837747818480441683250484496899644635319074672451133538660951428314307761191968097722536380818887415896215626028184443607009181359843700841940789350841079356336162171196620708878477518100879490474177854203505335333245077291479124054387099793042158209304466245141112342922198026949858845496234370757775934406520747791652843865800292110034427562862873194296893888521326721410026237292813579428193799622956964907146719144271867723832257069520617499968400779772685972335948446957446967429943384531386539896669860083227351452438368999022344428114877037462833087551033485044886969808318417706589520528344554074963910175888171217929446843580371676510803865678635720462276711371281212165072207912441522584125686650125585506296134649385906574415567078829577801964999922518783135247432767644702718414428866837814602673749661218416767847017647154723885359840791025837487735120373561029705798632227656100249702148695766126914188244939034255956533396170185937414594472854748678040499278269852693786838572900166275784293138855563783516489360749484338397684653079569248610120146448986815162171031827724242583185142151474142396922281644633669773187777716745275131857098036121380279614978834512825647893201976940632265930229625856814592029579162767038710803788677543544134999736172249030478906737708796670359123948840340510694676257526355535810319423785911970775463767975960957064697331574787487052663764400660841643043876903487705505878774652384025982416898368139037503541326291036038361958206844342033598834028638640317176246935076219549999057213836915020605886289137150674995920522747277745877199083698841505037148348115397624367086772885282740297444630000350606801713796171508429990227468540001568989348424187492813872076436585656156593170678353261240902340928047664159390058791256512337692450115988409833539554047765652114882127991458223923277117135263389848094556913904131881476040256028150972983079650511848390444235640716164704047710989753437580152102062359545842253679552403269939061561823502413743444698565582708946447419504158360549586197683696254649681615833158647566111415719878752462928597223601934704592534899887056427234027818534547438208684204417756783709697792250750790274184205301226518710566328776884730685601110738852189356338805413290184629559882358677874176330382389874234885540609562721622677770756413860262620327805753897914722279966908342129974304689066866505250096793103236513478864581680009955164523863604039476929488988644109763317444500945256345780543329689995404372018711301921005591093330704004934906922934239978929085570251197300206369981146198517212478692539134818685765188797906073293736061527696934587265896778857813377607329170426502837837395875593229180286824634848462786094870806096687536894717986116853871315729762937148154836802629818198249790347332310518121068632535142222258659096051980568956014757510135245652)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [658865095573719212306296994030896693797961,2139382853850444941243904975948,20771534851374907582130056791614546,9634597109790959818734866823169946513873986691,309521022099644417903715463,20771604159091850724716283287856264,170160981271278016495393566037111694477,1393962747394171297345124245850389884724385,34536322565478410052770,170161143213603510025399855116448654527,522726891120268190976414527216904835327196,454574999820965605759804637,3783299521305050712449117709534,223678138060596423231857895,3387157494051966750932156605698,236630168396481928782963299904695985415,16714448743360997212434284463809800,4282178692056993770217665270838561053123699977,4282178692056993710796543385140307857965737227,4282178692056020075902568706735447579201529100,5040491141759040949625244029900113617291994381,522726891120119638171700281583916940420366,7895383987609429760913461799316680396685600015,7895416654716654171005954283278993846433899792,1029077687003869118125810673538589396198673,4282178692057237089809475816721967654962881810,4282178692057237030382308121243939807879652627,7895073650090797865034783201674702624076752148,7894986527170960860289783799084563660525430041,4305962470803563802,386162716778071186539579928496725355298939975170680091,2972677039846909212,47139003649071723561742266692736817449151582332189,27156814112127991047454,565752037973292537127962012239893656605541649122223391,739379166851960983438951165847396779329713873646413088,34682941583427567248673,80386872253670455052293841811866593034061138257186,37783165730425295496483,9317956058026252170889025461091500342145635268972364588324,261158970233192013135504677,454574852319145377717314855,411052636774753270959334697,6277760309225424392194644340374147287446529127169841587501,413470488450011326329349422,273246162682239038474315055,265991426614281858456249648,261150114426746624975332657,253896560373899528607065394,766312082125297505828411775560934643572715996827510067,748337072149632905973824505174768436079969899085194548,268403669200385184256386357,9317953064871791039567252463357456261712617783644269995318,413471373767621662277952823,9317953064871568032115267157126040904529891300029210191160,309521315283707463119889721,372367009952535209028412730,4282178692055695517725157321171673413658502459,2535598632217677814875058529596,2535598628087192530390775522621,3723878398533908750318340203838,1267801729533547841065360975167,69062241696760698178387972236952702061860620494148,3367459261470054914375728948549,4278467070700948196155867686214,3724005336777985952314422912327,3367459261469784698387616654664,18093177169400029696838260629398857,28884458940920835214720812751185226,2750126855449574725080372364929009090151658231354233846836329147688267,45676208345282773512173730595635795407484596938061,522729549657537984668478391754790013134158,67236212165534874994047724873729423562505770394961,3923649565620862802279509106313170265202307430969558328661,46041583787283272215799015708204798712784720389463,2416686253778369684299521615196,1214211236355279976222443255619900640748919,4278468282136083506145896523128,111947933049,873017064449402,32468593693245193643388,56274414580545418535559946771716167215446581470590,9099254001115197957983455062770850947028641152,37780733498543997511042,748369225185654185838024986241088194306402329601140100,222464193483615634893596038,3763566225299019050816625337738,1267796893830773849479407363468,262354613460140125080577421,210649694735789559659392917974921096956956945743847094689925850511,5122633426544356691013177007772568182258533001567990254699199485601169,30507794482909274384905731513836947,9813444097268480998148773625397076922058171797,10385792185696870026214208710010263,25513206790940515439705635574712202827356329313573162182665625,11419097784793466888600653375239019559299605915,309520136601859292814435740,295005056259649692946294174,2535528504485291532071268738463,371192190131503193959922964992921990463674532577306019,2535528504485832034396907988388,33832327020620519832999479015531943,33945450215193973843368,6277748321619783735953607339379514026835386382319119132075,90255621222389488962822696526744100917644242347437,295010369642523277441131951,309521022099574049157309873,412262447948007033103246770,559522975822507974100159328433941140901595751688101692879669978555,124239058352607228393562359410718467345039623873984,2535596206102617946288049513921,15165138365542693555903529611171308303022187971,2198811229291168968606778942917,162180744805114668380779995450946643401,2198847497065253061516075754954,2139382852078620761446905832907,2139382852078620761445294958028,85080734133484514815473901388221539791,2416686261009979848927722759632,3387273555357868333020803196369,25962752079892577412450068074915282,2139382849865011472601759638998,261155133310233358740514263,522730879210062235225573042689609729992152,2476109800747425235229465273817,7343107364087319643197876207231867151008025033083684649441080026500144222354463845681785385149951]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 84465158673073163955774000466613948477371757902590101331589920330750378509469716294594259789600755158664881066062647915567213803149779831426246458420664297893975581423753314276859498787619225544075972706096544990051662080436642250446869374152734951871815385845084743964540630505466538125023675585024480707200891733721328893347654885251597566397148900926161798879481368245970346583111299199043866032183067461082715207656568020033282735901998750137339377765740817118866287843041428607805323763410617652825858809624274285789821414043790122293083502980017670175837142156714668250075938099718053251323647102664375312347938831481181866456252664619899306147013285017285575999885946438979866316923911971850606439803405214957062609047871280943284935847282323194494662606862162480025970159147412477595615202568288569426368289262859535021444891928247627237424436336544330139418938978954918848357407426344050631636626474106642224350878224948459101930670832545505975464093459465323525746678056416664138414098306176646397994250557378265674840327040392733305714936216105888404468596828513516926180740469741212059716671161070716943866735069228181791437517033285077141252100568251600081539212310980619075698484000087901210021692559147067970566667721840578514342458235020892244093162434404165310589430564941253960593556854866544402213284550823032351521278183027643593556638220855305619291088760932519261639464436733816513627555197978727659798890965677887566482304958422669353520556991117983043402655520485586284333853241793196402703745809250504609392356026025001621414330154127006854107563949275346273856502266086862223047800387676849505746136421991016224357600029059054933509590106564274982094380235932132651351200196422805168427349795934895237971944245934379837598539135503280368967943364273124837558009637873666613095953131474530095212380209926808360507513922579551004788938672206920171035109442390911281024635549456516663540520851072680919459870343090641605768033595653298782175577143821530873056828716498660131472769975867206531397732866927780208038113835394109887744837859060888476574404407429335081084619609131253958724750895056476800573974222205914606418836844247184763318066236750541145931324173649675370214336456043047016048369537375667535274327420292924810477081947105640241204593640569558967587447309544164897655079054350328845559187336748301799999022581428441428411908787908109124889022406081047962347155923620416594479320881734432208251577660608750248963502013953169247426277239970024739784526697417599789707741818223410235004557644442339258037720429088829392588381184529532114545530856007655216088295353372862128180041255095931267752213483262365871787277273707091878616600563250582782653082839798583752501987229561043955422130045471251721145190146835771771746959010312071292640637679884780705852755868115475298309023425829369123198801486748860676839008874732408591764410985220549938146605347579622730597789056697336159944142456738088045572203969489532535520243235312849820827003549838481481029486474573570654688231834666236991541835071543301041354180659171516198915951026322857031626049856135536290813741439814759477863489627309782587096866609900449767472103406947908623427581494339724829788423919469823491071422533144990070621162795465666547409072828373007958301424066446384638535616711874404389130127559714409340)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [7847317132555608342754781127698286363026113341847342867981,10618069070441135398666672552786045367008793674755295602190,4282200470794550912912646813932193399374505550,3367308141019678125708656043602,2416724943979443842336330507870,506863012235299055127739192352945361611006038699470889950573127264,2179001769923538232430102603362,209004189540887346142558766337940133379175179557913501385130927742,294995610878112840958043789,2535552680640932999160428193507,25111349620357333030923654977387425661599068699989741827942177,25513206802906924400233399638074731182348386941976035580864384,25714074058439298184676144899617376507663662316198884685277156,1393960087801413921185279660305341567789044,3120246739759200596176373217167079654576552590722383093188069464743521512537090047]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 88194130362083247433143213097361026714839389384515499167287662364806775732011522429326883254723271279486257236735834140083675458467684726535950901749133556176153663511403911049963471912838109362857113024371898636733905023668941823570476167922268158895011355248290843308907563240948638079331051068552305377149965905996831908578840380609715010678860900775487789188904944368371475589549374182895922327379545245836132358272340839778036457911083725653185954229198665766382985488368528807196167224873358268730613824028410125505353828382097805171207466124545617757687306055773794615557531156551053778688424406471970814725864065487834003892808188064454730868023352568089825157181653336548143673379327970678065514882695291151076998691306220018052305542184451005524696366666907619169902455274599870808527308388179840240930607577115730678290899649801277766237872603608783327359256853534355425690381761681219861490986275012841414828243522535461738585019419194618763926956372754611644933377425178397500884689079507775203121424823223588407144705347715714719566690943618516807119033214172726068883417503653453362320869494112440552935829924918685629971163878381362717379875199580600728150531078664489676412187929298993136445997870231216873266077325644893112515129421358631648960711851781624257102563160991046159699497380722493136176027390491604787676400850319044487966508140585144714000799594255308596146327775473173633534687886778219261535297272739520344914309387267284834648325668582857368931660590722748705455257779942774958140131372194084214475086993785837816954050189110709609717853573236597677271708552529748655897158055912962276102935356738127773166570373144024858199228653026004085598317249421100282296620005251927940077205781371188747261234615001244825968132991667122484849615405347338515439061833114785815832816727247335714790774637399427093750204585221623154227569847165096176487394510798975108801140677277673907282863719891001520054465252976924603803644252060450247972455289381763230111402083407886020933675083659819189110983606472647735259035335292395465403469467385974754976188908118536787522268180070365250053214581775264904826942343700135072042536715281831435919327889324604539257002436693936395501706389234141426383968833359649349143928814328856496937568650280722812427127737926250819473385024322225042752217708152574565627721780572645944018488242634955060543699569679922247632590009179358686094919365700299605155121126440503226856194252888672325442009848094907459778318731694383091844348856337145432731567359207101219884490448952080280920656962512787483288939646667029190237752497662731629693787210993129376767511952005093153536461851317240694107121173851526883820163415418836478089983676563931064779076415306137359756637290430162564515372608373264398805953260)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [30992789678531565876339506784626729,249912469606897050685832703600873990273,152332475609761617923696774,23964548511852286174878306055310301778082860680588031190762872898073028787,2178967915869959563756218247538,35079607845333550366889760587462026787850354321826,363682020374789442240648422738831010351334853263895994064361908719,421293362080671395884971636235252678838513575727492777906542897653,421296577035849333977494431421349284834074564318497558131972663807]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 693411661960642755561552339623578735007029041478122247306599875289886907394474178313747695403562405790028538196098616475263098797017875195831109486397819777681720571060019465725222917206305319596927326037961689357013876755603419981511907184359524478439580937656587150211042859492621873625231664829504724940019073151676458796957510592615048764681425338499887734251651780919698262184407817676165746122236210285329538824149922884753511221084025692942220526532412575407253156930809122246157591327511290822172454688105739450199769278229769740515398782846398806533172651444350723447901232423590181357363237865866260869062472738326348256092662348918909234643218303267474882137751666319580541942718699986521051094373906300957436148905019169037474492823871226476161707934079253770282642955589171338198080821056070380048730815514922953609839957259444979912524680217650198040553880843798497762430948036284545420679408058557934110992867939720085261544921172487926733088357974130050686048795597307006926252269940475580575635566089118814748710860640452709927467788937980224535457006776840143085483080504165928377664997867319588250294673197702916675584553537783430778862338061236563154118360224212369212017034946700973999742166318751229503461259609685602704112327896346025281180138320758921774403465553990091525301440117630866170424804521200313374457817152984828862677002356841783264164533501325461707754154060194925185532560785247477533509107799748097039492120845845806665102769409585638015684178053901946933898922775597010900820283045788907841964857123730556209779737174975452647380498054704229856602893427941286726363582770301404521255836932529965756714330498385554950928104418051002572166893180349131309466819426645222336530740501219548362851291430045495838492501389806177796822887077861761441691317195918697775149391169155717924871719566201464574484186981137146224836935540288307323898647533955676807965308578429182565695457436382071899391914464544336873695776605633205659259437500077733052432613936015113590675525673709359471581466451448550814943816806336187581587236052533527127394271322452416674475017167804548723673007885038611786489009500714536867908212101413596737754895558733403800537849735157027853072474317689225812972764220240570411299102632601059483030441541845802214688831012464325379667008547928746899180751835300739945108517026835308209154289416892571793263649126136847273822929936705596697242496799376074396594962385732242558720599772652022426281102707522643085344192770896832525190640284831812969089989234927936166601625547451067290114785923667156633795905544949570790022730008275671909349158582314857854576879739500892621246780567012436864967191236783041170950500901081930686046177971655530041529660784318025406973784603845289699308238068465336114722946747613053)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [3050435389646270299072333769306,312683633226535697776635482418545785495902411981871049750847056627,4282178692055776647363571780279432006418459478,658562872574944863318784458779357922917517408111586138,1881862310573575060661037984612,115806115271080438360263903525512186086500567162716530214382728407291623795557,359213722265902430933912262645445021439949160983980917,23192981438738336250430456043423664960915836813606781461038492825970981281328491817853,43391986376568555979094695367323750341248486301256246519557002,279811905220483191107787495941193788303,68699544070885367615167646762492809324388307490029904391728024,20764645323455401565658319070680234350615968568757656593381562492282415472406817827745,4166289350435950755626501208870354921714234291736783774511483185492699692551246714887514648944175666529852234213600947199]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 283176181284523487039619496838498835458427695781168075221899925727897021317210421285893688468308441715224745395103734778028993229791752917908067215072356896745164245702555104197637976466729410182412985449921353779876132528251139011311637929418947082408980316697588312239200789822992445211394740597133599264742345942145522502885812272258772711852105115962474115574014287512027120157621577068265842051071036760902301035094425987889428089574355055033099827026340022305720568677011994495624747284708965121725475957687448363612273730914094850565599745364549577914662567424093999958996680697987007513445007800534263696191373204470135539703308318819883499457268397603811620487802736831954838648754963247810592782489194691953307109669431540701758959522707100230978417712587237983848143884621845420780642131482647412887528531422567068072498844426723613817569374913803416309703097971769559312711750984451442533842872754860979987421562084561213748270817026131583389890518790790116573779149504599959220317066524266374107007319691367270524797689107136394820957673650698119530297505196271689340566529405021616684197165962842065164801161404553490260645579829342681521557424799339671744771670758333863006988539369716156461842761885983791311343561275555521494197746373515733356053684024819585668507135911348675919783218025878960486389653115771662026446584117292487340848497062991314445835329583322722748422785785787147240568028517292820802269578833195428937340054012198816779246772927629059437589268524182141465804811686238801746991307127416316647842316880034926070922637267654784904758171547378042247076592174662271460744952963182921606990718028737829037858229289612329244084974547685592476095050231403861719476516958740345353643888740605375372476155544100335669042782730918474596559928966523746083413150134005430018079630196623980273249517871791160596935742622899951592823569242492832226222416781526085854371739986860693239544207583683526447923892390650128756952116912928156894727516507574206415541173253980216061783992220515361504507686062867356756935308429882182754372975014951430299201165321930167970097898608319380181611592291933081874280287061160493300163937129379666989482210377583794759133542056253684735007345533495359876145879875068482529857200012779025544742202309362928133638864223467153275025118610170622329897463789454108640763426705864992786562631762334772684783234957347170469558148413853768549475794864426224624722528750445121293872627107787404832920157040066892986894201015403163852753247546116657500472723257957903811891319558039756933822237030560490306660849238513985733067087457505708899262428416677599591034170502949298875568945366916532720073821301209915436902231258652483523415996439681733422475231590633758767919183539626298901987116862960886628805973)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [232515972734888850622404820075396630070651201464189660285803347102050371660993,45677278868165254663509042368642788305899050134776,44214706756953197180249455913551462132532790848765,45676208345282772538469510769831625687969827024265,45676208345282772781858426013651670775336842456521,45676208345282772944117702842865034166914852744667,374179499299817931490098338437960953556553705583701479,45676208377950546486248094500025763995463849242093,15903231575286415233894889966693872,90812775766236405745494547815165047210125538765036452732417699741340343722287758642841227508155033466074477368731019071414594701702870494719]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 29131573577497419112693003179246887857111830043015483934178203791080569851597038015650974050105493141860076486679187604007753548476668113774737196802451026778263127611088164452791219389249520086181632353351520272742417749678822124698403121923587033641933937031726189199464495133188611933112774113469899743400331908895582655302712111693412027358609133055969144949413353071631007840543079941909773942385330408257306801339374354900394152532812967779564303386768028474827724638047990716455414330554510728728478520537155762110448293227082306229498043598827425917369437129981095718288043124705711175333467971514555413290956557433097672966173458391878856698265830964978258393367929151045101564114299600877845388203335709117973689387858410896974152489307277141803497468978722107072495731611533365321742796767610297289033689029388932064050785665108315907879636805819281599403701964911641294947296877826158421701737550376133193960403438422167208734070489626314666320313505322430288235830363723911498276159948306753185629233210194722802050797284330853027542905315739513105182233993029315754016537710250170808020200368871622146060166545450923872699998933358537059050273354129582807874580823338607761664249119855081092900232741420213259994325366434490593768261206256897534313389434015349872121953762988927627081641983239775033114845825787108577570603540655193850571917967679952562221006106259880974574700546106253284455205558754832327777280202179048274483523431151059309675095868812384553614561500765722475213223589686692336905939638379403434718996370617277287442805144008553473524705630340212166240367522722285380692314600300164728732209928454663793902216084816121211639096936771252184607360181542196993672172365156465949443973410512582242842471729743337918755952596341564498160520781020514511980442821141003338921210411261148925445336245269041405249991938908807792187724432226001201682641830272545955511908518941902304817774862952609014243576279358583671209652771007552308640961135214688817143811103412446546358930990262898865500798707815291911366425091848740984056017681754302685001948150677704567708865939426093854817274468721597965995950516910261515245854102834186564793980958331526402737775265193299273452060414371460114890028806278854266161372426249654002995928585130306064467447871132462724616447624852413208138275494935180412225362447175293798069446709120660380041774844531779872834533779803642234868035822014539167706242889968427869604633617885497351713025141942517172420969883668826510426052436605185389007466339008270109199856766564105152134445541723140049656627070965329356983383477176408582455575456679712015844548718624772783823510066232238122824481384641323582359254141853388806839458266020632399015932773579074771703159722833602418557)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [289514901618979201188917229194753191787653095398716913470804369803655440920346,1862084283279506311371218120611,522726891120089922773873508334889722867621,696978712806947380469830963486138557263799,25714073986600281327903604151545877283173547095998613627760605,263306443245451406043291961240678404949148148231337363901220286449,103901819463414176112630361915572939332257557738123737808189244267693160577103416736999289945908735998,85080734133492979067332784662299570175]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 208006818066366008045026383000429989995319810145469582186462875170411386446933022816576622730118905118623492259941835387450739745183186175809159698517000410661510992740027913433592666999021752185208374426832910864173623655603554751489261721929510890138905814356022273909962179204275348719533175182006837074574412297021550248668584591230557742039894945182662372929359572504514493942371050817237160735474355447481761559980463255912776754284504752802655700337958825139385698601591153332869988366309538027830306077774807113261708713863881310954887560091795430339697645312146081527400896918052073982558564317322629588624363711867283325626449275380002780144251019666337700115660886063378129082338525950409199375999286560963486341668884751446561612190714279698421476686028425100703043686121836831279698546426567828139955306005798699827311839618691072030358409533859354181228022968136939630036097947885997821913761626789457449618616218397868851714898879642888847390492464666217067279580696585215967738196956110872859026323087025965360602904138749312841118286620779659771344983544950707245754329616713558853839414769415600204829516846242977058823550395828234748065925490328906548065450150464263417320793937341169556866689943103442826245590625074999304976692478076815130093937842616184385057123653373411236266255641068403131825516132902763813337805335827980062415239201121932504936274702716740254930579442778374213398373913701040961064443564048999152230880534141194977218854507081335179066123499091910516654492304508639275381562844040092128301567902960887410202628791107881048981173175807300252660630067158437497492144008909071786861387975141532933138655718334555002708567604428287433987520071407725023913757895490397140012032328364445547894668918536192213059069461465757586049473155115119574662312774814645053349589432757062540229020653809063634895103322580774362138850528826835494345525271889965183510793288444884125475313612060574189562834555476435585872281781233794259198891877958713603475198715199862875083889475166986288814912801580186004138177323692958502022136552857103731334103551694476193514205051986702110871768692395728013910746577393300784170148118225147765599776963292789419584386820075365570740537419219989205749080329074660157319278594469164162354823056036654628176864473096011340387523116644693020018678335946522171198250832377853590058004338578653569502830970559445493430157369358842262168522128233585156671593607804399471758146865189031342756367516348431799112352658670988386776179314921776203491936686993131682963745731419513425355209686742667088620655901490642021905217348338391783855657171377566132216655798836162905549417064800298153646266062037938370199618181416651915716381031655393143128030891085505055239920697689329493830643738268155951376876829369180781864569)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [522726891120089922773873472297296610881988,461828554846790351815930310,522726891120278095705654629873733203030472,44195480050348927216629014305001628727146720909260312392397263,3451286242650447399474423058915826242341707790318376535109470152978936,6277664507058823015117488825358199123575491868441310818813,210650096543917280320236288766315298976268329952462630280516235775]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1504392672680495588878554227315458695590958309126486301683910689680859936975118189144974967793752712822371554609769934733524323766885994064457500546565637607999943196543655679212539230165523983461793357865384315189087902045524461225955817412541713742791649218037213567485311392594015859965223051936581865932753680399090850741872664328905143960677963231328003742506023380961882346561672000164848438690865907631407647812511408590040661131636132381400582112662586893594177197416918185316736930908172368939001447648547588397662990169299992781078728563425229840480995842572290695434817887966876499646914523273307755408952315378983922327065330899832945684703856388093198742051122647254366948049203700861165275845101252165290605104106007119827595824326457973759853914929740722424930755255076874037128913022821596441126183626206034843797225716405749567119005862139199710464418246671938453847912274753268837841170891297489768790729235730345163122161948435780593148978493710403757063360467597215189121826624062413611131829749356802004990822717979010439969331839863601898233640295063473167082291752467164667631234015257595750179538880510341144854362424776864603208606438988752206748503539574864600008646625103106518852087694823394594957786063853848956130212357121063714231390799074587897880374798834971446480511331301727605913709128036634507062100203386762542161129381307377790774895675249685108080026867269578402012764759943318149344933957469324994418916008654427425045224202036635960060391145859105518349646481069707535124781545781133582786033713997324668269137621523921183755629313420305215423680608241722364674826807751306757837561968366699732200387942099131601632931545179844852024326564786348830430580985871261442096301466236942481508800378245039208650610684336503478915328391451540251032135547459951536406701518750490859789169940134212068759556668064877680879361619280683252646895940250061088446939034089923218840293306708143299473565440369825761251302817749170578980040645525603732910756371767462753483008922761853646333140853236191338711457061505431186570190791649324580998587665421536114123300956686757659711520087394157029322109610999054550670803633716993455631392639283070687615962993000692429090980137758795168807201430931230490385916129720610122482718777378394218095715953913625323174198256013893633742656866739329918917117210291802245763730216632594429784723563085318815788254857920238876355421466306667391827028671487510923671136679693966043666920039136300450991388066118998091553683116391147262478694546065680426637169284318432099442801147067301543515540730063214183062800277651948160332589019650274702656214917917806956433134191709342007122654517393437247702393526836615481945660278066508962013977564180124918715213252145067724927234106052476808256522631327957475554098800545499352)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [696962096889033156024892303621858477110049,522726891120278095705654629873733203030852,5575839705586578938416631148515960968641147884,25914941316964827500783994748190599735665090026793317605471218,778241250414113102563936297611421709285965758288820243242689354970243244687902141032830235647]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 29493124887016073302401197060385969160547432504954868095293135721754116765144712491293815469065668796430805806875740077188851071519370038486247803237037856080970223345889255735906632857169845568989834810581076198278085545027144701415129581505407030881747588644159775515773022492001701141621995793360863613312214683546444019089792321906452611512236177491337008872240272640943134961287138617203717048693943181985883835804047117281758465340674595790454776171833459503382398908959089923284961188472114938408376535055029059264192225405371089316646406159189306599836491553548569641515401283364967782124380850137992985346862322405178184992866941419289454142832730294655286604691027426965577089555240320551876570420825762299835012479526867475158263760787961405521511330257776452578760594162282893587833873636492412280913446531969026646212794980634710271683410972961687780738127092335310916447267397093118030367789971357148886163291159124573566946217857829378480701257393852966019471569083941557614381944324526992666874566764567275910100848769773658379613537121330949018028862296673642940049474185559460418972377230870078461792845381796137604108733597918182080922562577866261925900004130630408667393868799411098996010626184835962838703331994129060844066745041514547008591577680515581087615435238583795183858123165501966096061658905964407555951833299933134078695140992688264624707512891336187252206986194621270474973390547169271490148589276610344756873186185509243349698511781543228651416902006482613935064602506339546414339993925098272832245247243177333367030438673790075871144986288695220366813491978845771976882077624114135988420893292646921577398192022740267950872847019329310894763171443048010711411895521910331769237327101442712828820492095964026954209214673824981620364352792858170036160336667555322740716180001874901555564706413012054118807848864604392081917932890308942571848245204156893582266086330480271418820257569502717704141986094768783924637316588176044995787423530084168101693446758545746818719709890052578728549379462486887799127505780243701323738869146622290667003844590049784598047319445092333419836063305844663306198357151609599468061185488908726493670796050794585161226865498556728516104370551722922014676889099938250574749104166091090775106514292007692851534404529595286664636589845179656933424414221427195231109764060478478425736460237794597324947086341634139563812734716124629431784068025444587258869290346616224904454846575417633724849187625304597952418736229694496882118883181960098338225672043728959252835518089123749586448567214398849152667832212652506190555541753661324041362242372977283282843797513281928503702313038163407955729616111612578471205270046053377663537981048360052779447405485979941313342049281144618039778297333871433718040418897217297)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [63809434951182851901107601597180048496]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 113 s50 29696 (Replay.Compact.unpack 113 29696 6454353973165272573465792003515045549180079368742613569700165208308360558093553952682844678914229715664494902521443920712985523043012654932318372629992363351464058800759759467941552992827889580112454813430406062381892286976006858681072860321531579305620241787857188473799823435685730730930119642387451866995382631542329100826236855502225833311309785023093018099120716532293235336743109434440912594385642257752688910026002831420021343884935044707409901714465764756597510374435497650387457684223799204281769939853207949124233330977969316288686326461711377212145165665116780517211959252126873314775271656)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 79229975902993832113932075024 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29808
  rw [show get s51 29808 = 79229975902993832113932075024 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 39 = true := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 7 = true := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 40 = false := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 16 = true := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 48 = false := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (79229975902993832113932075024 : Nat).testBit i → i=4 ∨ i=18 ∨ i=28 ∨ i=33 ∨ i=41 ∨ i=46 ∨ i=79 ∨ i=80 ∨ i=96 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (79229975902993832113932075024 : Nat) < 2^k := lt_of_lt_of_le (show (79229975902993832113932075024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (79229975902993832113932075024 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=28 ∨ i.val=33 ∨ i.val=41 ∨ i.val=46 ∨ i.val=79 ∨ i.val=80 ∨ i.val=96 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
