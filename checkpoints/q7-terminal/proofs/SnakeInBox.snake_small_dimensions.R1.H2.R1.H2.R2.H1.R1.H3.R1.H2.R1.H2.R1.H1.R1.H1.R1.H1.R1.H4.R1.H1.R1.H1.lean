import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
def a0 : List Nat := [39464374273,28589718409219,46182978195460,81367350284293,81369497767942,327691245096967,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,406864673280033,371679226531874,406866820894756,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,525613539889197,420060422705198,525617834987567,525613538971696,138553229807665,406868431835186,420063108370483,406868430917684,543208410681397,402469310664758,420062570450999,55572860985,58794086458,63089053755,58794151996,63089119293,63089512510,239715280654400,178141553659969,239714204815426,459650896138307,486040249208900,521224621297733,459650894303302,486039175204935,521223547293768,450852653797449,521227842523210,486039173369931,521223545458764,244113327231053,244112788262990,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,525622128906328,208931637792857,490441517404250,486042933760091,552014168559708,486042931925085,490440978436190,244119770468447,244119233466464,244119232548961,525629111111778,543221297156195,512434433658980,525628573192293,244120844341350,239722260697191,239722258862184,244120305373289,525630184984682,521231601340523,521231599505516,525629647851629,525629646016622,31947657327,33021399152,31409672305,31408623730,33021464691,31946543220,31945494645,33020285046,33019236471,22281818232,3664450022650534889795930886265,66311590010,67385331835,65774129276,65773604989,65772556414,67385397375,66311000192,66310475905,66309427330,67384742019,67384217732,67383169157,60941766790,60940718215,56645750920,302267762492004626020765833,274910391472266,266113223659659,266113222611084,274909316681869,274909315633294,257308539654287,556419732115600,547622564827281,547622564302994,547622563254419,556418657849492,556418657325205,556418656276630,538822176313495,538822175264920,538817880297625,279308438048922,266113761120411,266113760596124,266113759547549,279307900653726,279307900129439,279307899080864,261707123101857,560817778692258,547623101763747,547623101239460,547623100190885,560817241297062,560817240772775,560817239724200,543220759761065,279309511921834,274910928015531,274910927491244,274910926442669,279308974526638,279308974002351,279308972953776,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818314645686,560818313597111,552017925607608,295011697808224143180173505,398064284766407,398065358508237,305892473645230301950415056,468440545136854,30506893365331175986269552153202906,454574999821002989960433884,468433028944098,3723878398533656513547049144547,27585315141255268490995351576252644,36011917996005155180776,345287726633198,30830778016307463190435649757548788,111413072117,102286266614,36750057930947762262266,112484978939,468434102685954,111950074115,102285480196,3496097431895766654288593293573,32470161148251430588679,308312981921943310526550280,295005647095979992025796873,297431763849446150641553674,3723878398533872666546276143371,3723878398533872686337485443340,249909873983393047769216939650610630926,101210689807,2828570663971066128,112486027537,101211738386,28558900489821163078034899139006739,3486193907448872443835126157589,3477198968457203990,20284875877634163164006128634532124,110875087133,85080165988320244103218655056420966690,3763492480381300689674971222307,409051883999524,32470107067667943395622,3909597323735077159,3909592900726427945,111412285738,1911606726309908463647973577004,193451303023440110634832173,36749247256602929566001,309521907741522755330183474,10385811967347694962967165753135412,2466237714718169757560147808565,2972668251002507575,2468265072334999865,3855294611787321658,301055737060873274921718076,379621450422038109478523201,3369037809532735810,19797493850193754778274345730052422,295012731510465797989470535,2179001770368223919152820293961,25962752096817538851023880478265674,295005647204097169408266571,2505882022072919871009362153812,33207976830610420044119,30992789678531565498054730271527258,567352831906142,39195906402,319167042423459685991584099,24795162540335207420260,29517817253581004345701,29517817271173190390118,29517817271175069602151,324003336069786156507730280,30107896891158669955433,30108185121534821667178,30108185147923100733803,3134852824983638381,3711348761659150703,3711348765417247089,336089347386791491111817586,336094070185633119124132211,26861305980577678692724,31584104822205959606645,31584104822205691007350,340930363327552033328271735,340930363831955191593767288,340930363831959589640278393,32173968282603196322170,32174472690159777059195,32174472690159508328828,353021097515452191935172989,33649960036470056161662,43388579648772437709184,4143711926126645634,43978947499132458471812,4215778316257694086,120960507810183,129756600832392,402469848453513,411265941475722,398071264022923,402469310534028,411265403556237,31289353326164871090574,33650536567599693697423,3855534333513404817,4143764709665116563,4143782303461773717,48701314078768254816663,4215848693592887705,191337842971034,472847183614363,481643276636572,468448598135197,481643813507486,472846644646303,481642737668512,32174977212080062009761,508035851194786,516831944216995,516832481087908,4215875087778288038,20771713134087215073809799312282025,3109936306392582184694204404139,4486062474086584748,30992789678531565876379095108882861,38223563444901229498804,295012731618618168333963701,2535609505025602480425011155384,27747505070471363116819277444059578,101211410875,111411237308,102284431805,5709469946223156043013043959928746906203984321,104429883842,609134273761732,101557443197612856434627013,212794558696984766614901190,4060585995976298829747195679175,19798018802064361204413032713818570,4035508973682332107,10883961592393190390954299728041028269089624572,38223491308133763256831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 188718398187240181377189138937198880652213298674942764466449283858940369199453549877173047670031746321053147997458993557938301668062099613899138675692864099573343173127183504058384081272192170996858225362038768154272590799001221487082287196796558563542474667919739475274284865143323925894405830647673936468374310763282324323218243142483895709312997057461844921987836286622291710591239056351056255473046601362868106242138456782063126344979789177182626430923802380795029523649429238916825099905115176955075585633962710205118680988613311579806085448036858200646035674517726868576201568237254916175686732967583542766644986284069529954897672578902191838062242677720838647464717069682767108961097739518357864245834172623077707007271218669992683802077443440006010663622019018977031831404354719937356319660372887489480924444322042949153840483791078424483446233748472968187767299066621699550876153629166894731240774757788018403446242146470767552133311547204976938372119826985531073931732801496076110898156462819815415310714576116688941176311496585928333687975319838159704977348856873676749002284015983717961929001073782711765248037567825493201134261400305471104728186983307562579880695587697820753535655933560519984615486596904370517279144913598877084452152942815268301434059621605336138261084724707374175171786831956844221406536001344553673556733569000073334840183826740630601691299328721171678344227966988733658185330304285406960996271190809703564490208982230748310390624335624264851902585592130891038071963099772424753397831986863326694825513558284003609433746415955700962436694217391133656868060235075244398547184134396648464872842160552117268280816444000174603753868442436862257685645902548264131636888993039895276577096773228373113098760803837659973472833869438248994688575686550197831972664005272240063908644898061823383533514626661458927553602913940401582715151006123141682501715877827183846189353014584548890490804073478200293206943678414234715330686909463387424079839652710643356943052533090757508928637838661528760384312337123532956704439210622378993415294111790984564711275296594757666302868167294233253414886616321555808084830647917946984983635910801865097620712786699456560569528260116836247197345129919945145350752669441525272249799882933171969549539759359645205302667971106057875609401361944119918874617559483190794709564173035431403068302789342321463954192553157435181469157640061650107500094362722785496125683646742397756409110449051434240340267470652984529667694885585747383463700845298143324453381172349691927888931103872500217837960461129021893571411996871906867295400898405895537618569000938491572766605224878915204726040820488846192204147901490087935508661628410980462830809922334432013278580539815962621129578937341067154060622793548599201545078674998773208204587430067944420742782301365188445093800236809177341532941339081874484177052530024336856256076263030049040321433394028436391870616212330503588478953420112323081606059712441399079934681271779358880773149371062590560710870713481850638599828474242851621550946033075234308790793360044489981162813418258901277279491208218616092633754624090567438630880624348784267393341905121810842234684706056046097384184085544349442257155015213842454608106849288474989084375711363249584574759130134965420482686559575237603876340923464052156588731786029640798024493587218326631830162927819227063512191760147644419886220912965341095290322961786117688229024331767331321692012268746950496724703746363808931607334376632081617268978327922820471285309615893081311694204798596274348116769614643723878788965777006556357915165697958468017775444947732879908075846793704375894218634232990895710838812706908113064520098834788447818826253664644279814281477492755372369633028116146759520688759970314167118285870675141576281033238958212898279287480149178953594478296252442184618187857281671744221953791571662999497998876289167108111629251139966713592126240295694885640493124593550773749088232821711333269726084508370920540106477423385417867886078909313514797354379538403307548880042356224509838480583010974002143598307829484834959392770)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [123318403422882315544695296,37635699906033354150402,92082573828,32027385062549857800710,2416692306082340262381890441735,3050424501049752422387882791441,301058541002038669656855061,459410703171527897864081943,3763492480381300654490598871576,3169357424292756897252252848681,10385851615283155049269660640612921,393640733708859,547623098323541,3981650504696468074,275160580959274943604685319674409390700,3723982367187467326350918685293,295005647258146966304592530,295005647150023187554439827,2476113429001218344078231376533,251482546378110312668205718,272039746142385536235868844,113023685293,3496097431305398786334775841454,218036108144396020681719056144184383930064440574859489677354201175021692359344,2416716486811801317281138250420,2416686261453242209024809800390,2846466286233031368,94766928585,36750256177291491480266,102821302988,3793203032468739777818262508237,696982703330798930958641585321491863442127,9087618921352024811394728581337811,379630158402146802114302676,25476885445823421776092824539730652,102823269090,696982703574227489305465317472948042207972,2109658994280714175353414521577,101553901350693110162789168,3723878398533872666537954480945,20284846161028591721209543445680950,4219006047621419924979259282231,4248716608564269051576838263608,3405101791461774137,309522645683396082896180026,138856662036971860673801454674907067695233898451774,4233764126655845183,4630230433353634624,297428516934245611226207043,295010370129103360006689605,309521907705489559727772487,110339330888,101210493769,110874170186,20690533973234595540424794495193931,4110115682525797128192438309708,2386957563523451315283724342094,2535609509748563508814213518159,696979375635865440794415236090391373353808,890609250472786,657512785384275,102284235604,2337513710559841927693408277335,114634298200,309522350427347328759075673,20284846161032871924516318848422746,115168023387,101209379676,114632463197,309517775202462680950510430,2535609512109710710468713059168,37783526058004213338978,85080409446555293239122726224929231718,112486945639,4149729772638447439435330884456,3733781919438559667069225145193,3486308759976618446889656783722,169494257635361510844028435956245074795,3387146614605051960193750602604,20771693319789193640304440762831727,25962752021863400147132920974054257,2535592584787088904005767172978,261155133526665655663465331,113021457268,102284039029,309522350427347328489657206,3783299521305122741461758972791,2416724951801295813707712205690,2900663432448316284,233964330687431858985564340726730331008,141575520350374014049023051566808634243,301054408931359562184463236,1785945435263309837466267668918462792864654,3477194569871135631,2466273990020326953752115188625,30992789678531565876407676505527186,298635670749404501880968083,20771653708129330552812377542398868,268413411711560619584590743,17525992690126003298043480203367323,233956541588431926896805751359568647073,302259202013680962824377250,308312096280054001072411557,2139414292858685480646556488620,1911588588438081488895001269166,2139403405146746744934171710384,31732021037371931005875,36750112053307322602430,295011697808224134318658495,1922085629826206821500234785965587107156930,2179001774795568617424694121411,68698918304462632763477116951501514838039696315338,308312834257920928134239180,30506001942105612290022095569294285,301051014243997454774670286,110876398543,82955899856,92084540370,113022505939,91545834452,309522645737434884141355989,3909566521305732054,3441099793833661399,3909566521306518488,2535607095586705494845100037081,94768894938,5174301066773746465569330091920469180530955228,309522350517476503427224541,3333000191993844703,4558164037853516768,2535607095586705378292838962145,86177911778,115169989603,91546620900,631622565933907760608991022519300987163622,111948764135,101211345896,309521021829358088429114345,2900667845796959210,2139403403818473021456029717488,111946929137,20528264756611389824956225522439159,279293744178296237845058553,2505885650621626557101383455739,111947715580,116243076093,4594091676042859518,3441099793833464831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 437727774550997072952933562217880355339891533888620083838029305244253699428523187590245143212930189199476367123534840624372411919484091613602309600590865715126109014232985768106020133417365243607339439374765721781173461623829887719315311161764270817651715521200264613079408938741193745886174696591785429540262575214474789697104719279494908510263786753590468756874337725393359722728384240768252736187654199983500452712126007397756082674267078252128538149538789295282100729224616697652644366610280633463456015052250541592221406382487834374695442582171730394145945398680770011219912851786267114811274988083875315696827855310762619327664861442561440512979549830546266842113959883022107242533074573303660118340519843316531035111044119890282094619780721498428160214690480363967025325927309415603829127014461065106833064073594434172011344099786452642498221571744082015659221210484911828100473749921494255275127844277645789089319391894780141716878594967753987752271498555118659190834242751210726696771581243388383384656075753116832620124345156718035249983560629808817202248706591367087364165179493579047709497771646920388149390180915031800959085040769445814570335520953984306255226694740686042127044137738061790433906105811117107227923163263044304753076633117262719144427967944034752338758281768460692175452183561716890053169998437980178416764901237708303655259967141325442658939796956331358102230792530249186486715084302895370962197086468415891709211606575730744309987564626944490513281184956370353044409044046309495947117626770019732422581495955154636143139726705530025296388071030057710075504175939502444699133390187060757203548927226667127412494377125695692933992443954921088711556947557967158871065395775964572028684846031810324408128451020946152905883184245090612349664021420337726192089239395397222021942142107833167790967954317053015241362701200769360130151068806897736377075576483048963850429472267625791153188991512103562976859093534838467908037522916094838162367417022132118435669406248116282934404511148044191510302395718186541622310733095656945665373922058179133068387588092446862260605591449039986831828748637049313282939695478753061471096544353698026639581006891365867154962230861705499541872040815072698521689748728328586159226970374681922956703508114981884584164765216189257138427227960787952754026931866383568395330618758391408082418078531910340884988750912052937005883133899055082449058267074323246632806575718796919653043152582811643602428165964571070179298185736899913472319372976553405677614545164108623662461812612521035048777205774342000464882846789433897249952858895894752868583697357207936488693266101873930173894518694062739491934568908552641744848165337120087615127665098201929714668987439840851407080295119976835189922171891544344344864754375522431842844840964188237673498609501784162162892437540543071547842811494880069391846145856376189717313230200408712886127745002925426914420446006606344149761622657974359909693694815097309020139429654303108527501443289041650756277901255886193483610421726686344050113019095249877474854886160105296812346250178625025799804786792431971908185372320290526292198165999454786063626500627147209544645853430552383621548126636006863123665224509494486238408894923947990672606373804204952929525784376990441134505349619922995051755645675420798777019174618239869928825)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [543216461878272,268413411801764561581708289,268413411711560621195203586,305890702523649436389348355,413470488450011326327755782,3783299521305050677269577536519,538817878430728,2139417920077911419181570364427,2139414284149948771611616121868,309522645665377284733539341,538809288496142,1822466579672259847426824639505,4558137662458434578,102283252758,3367343204000553657863777162264,4053725690921358361,18255753396360871402773919924130844,101210297373,3923658566281550892597317580972216658683540697970408821803,1225163413347464398971616966073839002457143,2139419128709628192471013135418,3733769825604958437173826884667,658851137543780129513743149844033109103682,1355828522015276652745439192563917984011344,3367337156567550485514051785810,2505891693922505007149987009620,409774025950262103836431446031943054247430333270775422936226075751,2466237717226872897385677886571,642530211840993306454961979872010243282030,4053699299420673135,924967223257282963825217566537584527335982922650489981,18256080216156691928506827013493889,309521760167592162865583235,2828601454055199876,2079929089491877701312470160519,13738402495404286789200062148796603257789748362,26043881727981985266321210938627217,278081423725371495029707924,3060342529211794655077980968085,2864630251074163862,393664624465047,3367337155829644656380692010136,372358007887384040822150298,411048357058066173695497372,2047372673909416101696358834950747172672671,3477168178373072032,3477168178370843809,2535534550296134325560849863843,4630195248981480612,149553809368458242149785807251198350502,516220180421524912612185256,2525703573944166763373861180585,308313424607778891958719659,27585225974511820179247453560247468,9817835170175732827109433073603758,1911572871959650584556224255151,272039746142106232361489591,115170383032,3981650504697386169,17282197735385591222424451862402236,3723869932510838033847187838142,15744968640374217482894302666854972003862582473,84567299274,3060335275214119078536250463435,116241896652,4053699299419362509,110873253070,43391765781041312338456198232527255566855439065396048174912737,305885389230775280165590243,3733781915305984538622387295460,646599390632283280168765286973482695849559587313128692,18554916981897254793004451798469615983517799669,309521760131528172884661494,2466271568035752169513573979384,85078462236196931347891602451451221245,4110115687248740142191721059583,33588541916203553834712629387072772,9655298583894582734454872869573895,547622561387784,85078462236202976420017857306657690890,85080733895791564201593695254730118411,30505942512520507606339600282031372,20203716492392019095966614821049617,4053730104537191698,388074043542374220093330710,2525703575124884535462131930391,36601799413621196592409,295009779743183624014009626,102285088027,85080734143383198393100473984323556640,309521021829358072054551843,116241765670,308309292032646041167402280,393664624661801,2079920626715974224237244028204,20771713123204816301605542233117998,1393962083753946938481796895512651570550063,17526111601279579430322238547596595,4110115690790947402684741457205,268405146561409287078221110,327668424643896,85080409288095339661941498308821914939,111409927486,91545703743,309522350427347328490181952,1225160094902656701037130306925262658475334,305885979526554850129712455,2535602258555117275268959966536,30505982130228542017157719531492683,3783299521305176830838654833996,2535602259293131199588933604685,116242683214,2466237715898202841750119159120,113020540241,162181475298689872972451217160874792289,2505892906979944852955986400610,301058836167914263832040803,229719520333741153487623524,2178993308330280545306609063270,308313424553731295431005544,18256308063624137442074996703794547,25962752021863252519082159650936180,2505891698054791874441326794101,115168154998,3763492480381408725489834431865,2535602259293131225977212671354,2466273990020489103136084235643,696978715159736631650144885105955707688320,696978713618332922894503631139159767913867,295010370147111160102131084,2505891698350282099383929148818,35569466286038946715028,2188929472002876404135522211222,658849143133859179823835915022408790709658,3050362845242548135563302147483,28558900526089675608296515823441308,28558890615315806407566541582210461,2525631025554398333770639775138,2535573241236033216411201967523,2228558066273594718585722770852,4070614040667678711781740516775,37783417958417406105001,4159633288820155353187686028714,696978715159825771800767841024046118475179,1203380024952541197647945583918601238222256,5149654998974351459970428601230814707279317363766657160632,301054408534926234663261626,50021243560770665339327199755855700593182809529524606902867392,3356868831231688735238457480320697163241145911187006631604207821133260,229722176664692030702523853,2505862676308218940559023150550,24849198876509940779097469673919088714583034423517738200743260169649657343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 21565964689759211341864386365315687854090987661193130843638609031918869931246356127201805915533245112006612789070146312250722191284689186802482767116187753450810106274164214445293789210847888014858508973146452129752549462594049753338774283379202750148334576892753581146072702885469387438227236321867155105679224193831826282972071955363532576625678216538442575100709087437894446922041320490805449742972854440109051912715762818141207528721090557680814020541810542859720495533706434762701427957909177503196884507296371979304719183674654915278883494789619583078692386985610283760017892427077519697555758156485140847188518310134058232087217341325386547098897971563986695652936298553986295551948549079994366297746455930318838185905512508459900367786861965390679556013733963664432598207790477207927920778542085338846048194430019309014429502825517139275268829782030841523228859854045311724593042981659047393713314740466818173157660977603820409473980871157660573005195138580313756735029533141376657065969217834093558415550710415370803396881102979710460283784702387033101556297627452179453064515414167477433886665077246142590324193286468746351775198703392797554171662674029047266219833377817315007533769710063229854223317627359682817692640669191346806671969766845791752320547432053597731514765447688574459035897558864504689788509758885087718987493396335787084551542142606117333156395332968636681230791969054875696589950006629351933896364711356553559026827743569690648381295664879991861334406790828619807355919495177399223100212214158075374084487365630904424798649353237049407542979667341868291283974354776645708235908192767373899050718094073843855022844129914664155972392445901347595114055612279497809552047007726560552281006473473900456862780692429027431323272243786232047422782254418214382421753316687758821574762880273540167369381386257323074172161574658089848377371948931425214626163611858868192587818592769731885990994168391373620636483368584698578394729740031126620389957613247448158057118954761404231493795232549323861164856040197809596595704168780144810503721560453866422932971012881930465302007104283927060247611271828621836329724300879636919532491013992029188873552617927830958515096450148619538637994624355881955610130006987946753744981886932266204063512866583095274948616285766661643525851357491792963790886194432560384652753089906477638492898471460251369636492591621791558321310915790995858625122684321430755944795254562624775329399196008423847023124669504702576886226762565740201726300319382828458241875219533785033463715413075480631718756927204606247922032217645407961159276909539842678332010629522748525383597295130941003512634162517843257947178973082089986304875678052338228729981040711245001478382649574784567061326469978052183600748024472946934331425884096312032125808672295975137919147769245486805892343500944719392526032805701179549520965846143315085704030687862876033128905353497045287495230981144231673654826471838724201511760645716652554986412275337208788553163772355461429162442122756980905785660169952250162568170688454911734487380659424390658645219105641735688195550676026165430916298501715907126231427388661790940899412647478934707499351250141279914356886355092253646179915202944050966281712346087733179565850613900978243832680169470)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962752096817538851017276697515546,212697332108907669741083651975702025757,2466248598445738116050577987103,4630248034129548832,24849198874864436221863066964153153902225567393389534199048077834694825518,1176158104351267937225403544191090550904370,5296933217996781351791397896293832422521050139800162145846,5517510795444204282820854994068799569340493240488847611461,4125695326173927005,2416735828444918131139349452382,3367302095947641991225313728095,3242734684593886818,222468621638926662837900899,409775835202408298921850879136713105239094867901283613016517645932,4100212171067032228439365916269,2846554257901983342,45200429442978473074996440791047537422683023161349022235104898,128285431239443295781565647435125495432,18256377389476297719883186290267787,3723878398533872664338930374284,22717170371062338806881139238246029,4017683700299798158,2139420337929748923379275765393,3260977809439725207,78433863750121253229365445259921331864,80427868003075456252084547428352136857,455778612383807453159626394,2139420337929586730020476229275,309521760131561166825887389,115708171939,261158970269176840963724964,170161387157154585189711884206973064869,2476177510334736138526879454886,2476164204180790063686679860903,2060181287704392399250813884074,25962752021863252519130538699429547,25962752096817538833002884093712044,3763492480381354750471275681453,2535573240645719407059767662254,2535607091896852215377641346735,305894982168248144163706544,229723652836803212342007473,2228553230421985696149980944054,696981374102783336584288512231770889918136,2466248598445701970702373590713,538817876072122,517448143281023610044159676,4630261234711533245,3405119383649785534,14686049306118177408229581032953536,3050432971794649077610860648129,696978712888096815043700384670390925530820,85080409377229438570808282338099336902,3387150241382492785279350118087,4486062470865819336,551988664080074,309522350535479910310221516,305886717450398385488664270,20771713137713254212412011548120790,1677039787589046457981567451123103757375195,9220166701406193881372265095791792052451241024975831570156,3405132584231769837,2505862676308110854167966258927,1911601888983568734815933765362,272040189260608449105827637,45200429257380550463143150472059729233398238440263517418461067,43391079190109909602101360766059853165744688516060306796091333,4630248025539614662,165504545317877232624631491974562486216,301054408372735060392056777,41965974706687013948980109332060824719418646240739244913273264117290538963,3367340786149004507199608330196,2047364698541441415170712255066095569475541,205376111140952779020607747143664015323,309522350157060982103775198,2466237714718043650172706363360,409770812466492443585949662874470177501432250818953339897727555577,123848421837800835105382743531649396427173532173315627229296468977556208204326180420720639]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1502207998483253579967613824400322025147753256061788697144523928509964655966054574595433685153998620867388657517645583474025565515604655245467873928208581688240196580234840001842030243001453007596188107170399203860273514755808366628354454317784856086649796927025180793544621412068402912248282064006106100415481826587697094216497301346907455723610692333649963026643023493895796225858075578393787609230096918356191813827510484436303772345199148487683992500096610260526684159615292104664409117113063007325136242591266948554353044748734962427926840695397310849062811017777886445750608938834086167256273641003655624430199662795523569534791390400850405571548697352614945743510239455478337315007804626042678975171412129380275463043505790861812162639287510118141671460320001481222322241278374324251936917291346055172332213053719031859145335422500015263236395532781176290548786436724648092041854300506649331973053876062955509266385587259800419080371632603521765390446233100439726600652542152174941870561393194054469482542609254972057457925854515288305442369123352780686661250801481744821744314758531986524041453733068943139432183981311581367912382034189269149347445982725578874822383568548196427439377631470517519245475138573625587064158715555395355650361218405891199079080200164607733786768536686568356267212874883280784551441692271703592400255712095755483061315771320361076280955647148480370443503167020861071186524297032609846230352734583077346637173393373692300756383729561758231045015368519622450241836885112066901424847039797956362256018242883191244220423720551294641650051918248416719101953979307730824792108872608461548050116368164439876079450527891520476365088167048864984458964325600975758334492033212977649209663649431389904949224743644723712903616529473591664899965492025337683602276923241009951366171659374325552825998683854392632431110745559638499421140951121482345916776899041100845980785587747887834959931707011446273977350064163339725044512837102723051783160644921819768535438462811956522261284949448452898742823594989907406590643379122556216084436449354366777889009179984779258842152770564551261652224740003151914212486355090071120673627900250481312739748920924077875942204728990729874147886946087134289774919943864028800324175364119200524459871312122175309949060616967464294787469229369317377090353639758131890823878579066369404830722704029035644610451301468507719823514522316557684611657125080580943995402970116325122398779107383487243099804041241345226273280782392165119914467016195417936552836294126250728693287349357824617139922729939725202609878214555804842032788481279403275718637081689462502061120341734461777776511560162746103839659035347498827122731128883250229519460225014373496072879260610069992602369134685501256154593079438547159822671371407273195321252497058595418341169531544909634314523315891462271647109012194020355062151311595854843641801410075983761010042911116552354668698084359448474604947258090107975615659678314463094610582441007768529901853683422806348603267779730030958703561233054572218)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5296762596448963525466624964531037461279240122468925610127,35274390528624593082512,2911991853168077938910895670495294621889176958904308264193295472826582,85080409565408419409273415886410094807,243022574271912132051638493,3723878398533872664343494793438,137391190420599654524171460926016194129685206800612,149555675637343867218898176021951420649,3723869935315049426208776001771,2525669720331436369244125239532,28558900489821458297999871284517101,85080409565408419114035370538346453238,2911991853168077938910895670402729842475278451976145955078676198627666,10036511496777868567400359551052592476600801630,10036511496778679863754281144069416966545348972,673538885071745976042430540937029080466568558887311742,3763604910925408868345191471489,2535592584787124932802786138498,4129922732009773215860739905924,3773395996563116707419159271813,276875892503038181134440839,5296882326682580183650730177519344439858560200274665413083,880105483343938758743079370762094514034988418643049773779708957279868702010134269904325614060,3451228645169538486337005189755068210438888228151173313307225294412287]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 91937664973213027939615706294621006214964216003446566251371742415320984397835845994039847169255702155392170653184235994170449966916369102255801158234827486728439433665626584447499710492821774560036408902973831028913947148190723054402839585140898792600632008549443457581899153887915308463535111815311630828232594005775936373619308854028743366149407791534781625151846428024731614965274661281237853476520525147798782142679957421317257530024886496111046328393696455343184943762044872855041059868799465244176771077513772082338411848397288924335998590703909490210212235383482934613779165463091081644045481646070048637844416327035689453093520859964032698324290195954028238795564442602654054021240362152508466920579353380698797392983185253931777977730275180496852300451169239397626270006568747794843579422353284586709981306279699299995509714805670568804469284106590315448774587350261891039027066600790429852665599237978922600748316163307091772018435935998519405561100384332358570290241040235496095393427137290483309391012259313284842465275323471477584806348484795142735814042727194439230994752690651837670183270078923441586068877761002637410105471855177934738921648800131745782154544810825542611116155907970230657227497421667806076812229056011003265582144809106986788211028062054242446102986275030982024960522993712845742223872113707201715968708332798705703510227652980407114118619680372556667943778257306948780797020069210703371169945097413396407536673192407952299402009861348012065034212335484550943222702181432761691729275310631276561284354001671427559571107754932759559660761290700636307502710756676565413591964436601675027327716674393613892697674837462083188390538738689057363060067408102747335723152803399865286060432945792025865452994469173730339147710170405489552653152362895303670947801910019462056613012400141982979327482727285776110186983230999161898269736253233533541644458569147836985080078523171865890465514979298675627300531640873271557723253212656176142534912846961272871098464660762829789705415366744880239141978670861972560262953860097146919548745248986199377351666760647814365222907262882735092827514806148070374295078997342068779596895007278761469907421774723527827851255160191977651869196838864095939723437409137443125860050666989359252507678655941564308205557555158518284738440211567527463867145979539215946305540042732275761361691380788871258329516052902397549149601634098594616275948249504140603079159667111447631635894503489178017199727464890958124842734120953587163135563953129977336175378723054294603759199615777107612256236789164825601972363201436397207396480749797224428273944668869444434403948875961622800594870792160721554139893471722717027417543402612582222788816986823219879598545343022920200745349318885284501457233516803617450246338860833911046789319669298658227643939840082400)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [43392059999228685183985466814081815513233995006119903693544097,11062394778565036960462012813493161023825812137,19960169131705718057456368527973037,449027385105750686963470716446264914542448056587655863,478961130935345065479720733630614901754827761978579649,298640689741153570307316476,272040188053505202720512769,45200429257379087891070050039671614754851045070122509198859215,261158970233148043407825872,3060299007143878265346250644433,61149761787264295569414107318605978579,85080409377237906365162722457415195604,46004094627531450615340294730905979847930136891249398479231987,464033369693172,10385792148216774912810595511835639,1176157439899519416869211024256411308006399]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 890682671496451728065737134626103536392153810592672712771775715559294517281825966921366180155599472571287754879133711686581821981889865075741276288122302275366722216136339886290289126611427405234289036340006157233127929096583670326147121980031663634166004862016503227480330712221986755552808549686646789770318199159876963514146127185750547643252527771291840504369744808312840758579108965744707514981853330106276428413190972973468905104492173622836741318456573987202759968891969318449878999183693991719718447001824288631166698283337511432602416118276977312633397538598645032086629619562104064879613127495894557768331537567769920781702906628438097924465481610434277910600899538794528006795167098575645572959093722166148558223985433499409147280454512875314406071348024674095273486990568050458211460759678805089925428916040717666979087718740383725731645410736727930160317123517128592446563413160573892629782593098018386898605205776645126984553123951060516825396373066957301698494288678766345911854337207591590070297118267728764627160193762294730505864993792800318934749198917079966819774936517972797774347958201518114774930317500642696271950100321378497151407552942510692348763981014841530063626539845228549280069166386820938727445369299416889995691334186257911628820860501401745777201725845067633755948961805205816916006217582542230972388100835095245742589504337509535356599999226143705390169798066058310164359594214667898797507938704430120967483364001441704167402066281794443815203164261528946509450115683292867068410869063598186112791495145979649646609719997855062662363957270056246551639845733621962056083814107847448547945876638187189221113551965316994998282147176809996661390642869258919037075472728984922671691350130589614196840252926138295835762184373288160088496461947285016620343598444647859058181209682588105715790467765755529009064519904420723381538177462711072037329944911575407373780988195497510803410032767642391975977042436697518438298297886504092770190387469402463722626134288515664567902891019261436372187158235945581030681941540206283038250821526168986385591548552971707151860543579288295765633697604260848855899356535147090876029842734279367325128329509988822954379577817408625620581157843289154744616679472149939289238781884533364417627906417615362731705478673760573503451874882593588110166611716369838507120125905250841140282755880944201456534975881063167451377111443682738517096882275733887259510072300299447404765583862233329600771112659287774658159432354136509352027251474157784782766969432359282078262215706648930244060702732351186706262413933742115090432636262692746278392201781174259071068105707545479506945062261028110538015879593656713206979114290836593409950033893692569945900920047712886801748011591265853155801751328148339064114912684)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3405119387944754395,32470161110855148248285,3367343204000643734258934488287,5296762594986391452366192576416558914085869981460706008392,103776251315868329384338292603204359471398482746698,3367308140872104142332653870442,3356868826208830309534879128607453939264462025679091855603818868153727,301058541290275644221693313,33945288105427861020035,3783299521305050677263940033924,5296906269367421339877998977768517635481487398917562867129,2466237714718043650173511966139,461828554846755164491029948,23192024779324015594056168806965617531289838739035368620093586449006501326,23192024767805081467895083474084245446697255744642301626748342092087598546,305894982708768070848749011,3060342538067312797524101570004,3751992124015292617001669197243363379592938030634383875557,61149356139072222536005628373580258790,253902021222753659859344871,253902021312825652406754792,3763492480380868238557358759402,17931789507548154728430298143432172,11107018053016729928604054625069119962089561590,2466253434147467120774536535549,464033369759230,31140752326333375159807]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 26652587568245768909616954912332007656055672761725720549607546484101295899154427367314714926965219565406766680467345348536318862632398931743035021390207059324993899580120034296931363166408373584870217461977624209222615884581450954429173160613968782738083048504745834489353678523301691576484011675402819545534373495257094083881949001810693735027964000291553139083458375846778425280419826593422248440185402592689072077897995037047330328769892618416045091987347762556620802710069361653366436755961682673116970799832402449214023404878656593520065981270264677283834086681913591128959960261840854107779532385149052703523034408727867499095421459347217178674911804286692758476321550894475054208219218287485192502654433162400848411618787231987116840117964004566348790419290511670557306533734182107495200405125408173727807551362364900824758173179084097307044971810139281136065334206869412568111145762289903386741652703500928406649313870896938983876160607484074268707669367893527687058967120478224909643324936774818807861384490980015837424108713371722173642587178169460982192907880904919116354254317354063834681999885113579186710176890163487816523436008419209274285868123098367768623172154975694958219885066205186655206369990029806042355579050713708974578354962649820621938023407801560677350885039395103655473443562411884823968812952776505079127464492069959494701836505021178474854070105680286596459653614285258407878154755296114784089316171573809645766064598698586863885585048363832758026994207898927833347254905200073893447812991802830618287495081747309923811338498827902889138893861481047396286466959973996975041394099859227342522422732814844131623833749822902497920637079098862922861210890673116479066318645153258063295606368226790182236940744576331886466840689491630379841173704337504033039940131087416649525629738432518713604767194664371494740385419762894056055306150348218209476095226723298998358740030231835391016102896345442458323236313518074556635750010593369304622137396530957903810787716999121288948035151225773511941588391333913263724758885999826195441066216759603705714039761332610055257441531516549516520280500934317668281706475252330418005109464351347075094249262624405854171671641372803072369551960981848015609981186769206418133524499278103794703476063420980069822037283507780487939618020296288381238541331534506839583323955084701364222060808166447363187039250396476412844749529729962394698440984586981088863123648679892518530996721418930980435464157072448362761619028711147708915919009232885702556202152553404875459729747981862604956105427310870688431872906044306164652987135125741139007146544557676794556461615347189376057233105688843063853389258771886502190195123880897292906621175716093899400860909392154849591961367813373989811910247655396339522929798222534725431573213989225443912929476352399784942077)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [261150115777978264850505216,5296762596814338934799350694081958669458310877382908747537,227301668694507496554766117,301058098532389076026007335,5296882324124595310364587128596218411900493356118778748758,5296858378881769280851175279423919188319499313319994630057,1845458154441104253301381985550323382805931333980206716764661413770775962740596670,16949922188047217948074878024024687517584203714,2416735827854568211588647886800,8311318749086863439517501566752568454022350096710296687876760953028439343033455186809242495098851,123847389757902895422087898062121098460245902998036283536349574127943724820127510046089215]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 165008878150878904299843549477186332022645425098134984470281248454256914985934863448103205571553072273383791784056572962681038239656462997240969387226325217877003649865992995426531919371976803973680092650191843962202569120436020594957980285113137913182368274536193785764017900238284974721795636690092522112769634231362788826503855407712237199386151232481829978801033124760122541257063322052882885065569216170582117867341120689424420154734269290585983342116324227753459740227477637961922287812408476226529188527219889898879221604080219279300087013664039831409766107594000716824456339683216097630406717187183948560231442276395584526507242145952807788673986402591470965241520570001656805466177597558677332582610147878037475827520603406146007046141077364006194140805046571972251314159929928862733320687349103579568713345841592320291225465329963549595093782732589502964504971804643869103076036724862505361708995899297543524965059305878016376192010954973254799112313949467965489383810414979154962460943348042080294190713483724319207748686396005458080584363339123559004120924596256333890333588143099185292297789049738288195202752234248999687809721262139833538600321305564258580893168963759760178066609413797536848287419442634848641611224585591840567724550198161931236846826975446057874822954408467820879661117257081278916586509414235174037725422229256868038421830025637956654371671281818890710407574656612083749007134546262977974275889564886898851767399774476442645634882943463336456587257081613953586684726497573829622101186970224734001033995639675177528106576290383303007492663772256414680971838445857185851970478488778939184931034911974077137095134173706371199292672537977496074982860785975516954608772163481951865896274154673157970097472813371547662050431897239572396823055121282218217854258338023007985017018659418523966678184095266979193739991226705594191322289258977650526738470523103231374422664220885426580280693217283239041665004243090664021804388830938620240083148903891064816348567042471102775339462132278400143740402873866306938021589193532171446374801786564830334375491989714551885303362647553446892868172088102918755717949331864607575896734711337200838234479843767131000862750453019152090177286343935222067645549631723766807103996652105314592201143456183928628663976003132743034909163440419512078374089507796848376817434595152030438633854261436127246947494946756879013750063476376645913627014117311750269715654599930163775726186563143479924054155526679145327340666883152863735040191801975970991682557638457682069899627666897652381646520792030903387742421295382942998757704772207721611658517091982090194908761636499774986999348836067164623567333998340416191015913942742612269111681925027507299194950123292685139838448357810213404554690249382545)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [646577465208250729198869135110141109488822898753970313,646577465386656690787114120242426855670009790801813645,459410703171492704633397390,124600151675812013389686073755288864640169014370455,1911572871959650584529111261339,6081588898236428425927325544874649880363838230066708521235,3773395991840173693419876524308,25963326538481764924612279271989532,305890112173789270858408250,253902021276796855387791675,2178967920740494672309856379196,30937309344100809086975783205941933813491651447113667856998729,195416048085267587318663010474780291781450806100762644320649179799316510974337,1838047456422767921350237337068369253783484137816209041361662859098693233167999487]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 207606163524492498102982762213858056169522820282545274817291217081086136882968863594360760815229842692820143205940798689450668561141667063815164791395041283945472243891970277782451776806406072518804103275226366866967722347985406141155447280373736747626109829484748713181463507772294016914037430978121677120613477140827445973007679400575145711821788003581060351627681062521931514873439445495386681650780575891008562048937739589457356179274419113649420642902394406661835098117380907252111274845455180079246794001501786081001233026309013061172808207956969863482195147423088052960951608387345579722110206067230213591556191943171125163055947657183957902339742144141633872584736789182153746648502040546284627681534624087901355994006171920152200539513898333454703351387251791159914397061484696057989823859814818807738756455389916182754084620801734042309664158739537583048447550495305640451206530883539498961483417101789165910567396465010298763264918135592654884423688713751399360292864041868449374351699195964791303714593597996046530730974462642828590855481572295511974207111306298565161027563274765041796155506336560058184556687640290335532758833685319634853103290076520220382205075922023758410098131497532682455730534393855188153227640791652531368336586480559245303442689499773437376332858293604263375215974539593131004484940410912493106996579985533459239860624250720900510774969258906164217882600192826707512197634240339993459437889182591312352531914638954121244444347998018151542210825718503065646659388787300346333787842296423078444046735295266720830846221895316833262191106448716976764111078794601026426509030530791362787587287720494221512023940475375839423182022160674941019837807106547955643167411967081039811522254929700212557022601976713336209009383692147156743475759168920570674285922379130742544191680529480853355716729428458973242404168154708676553970630310362744141137361681465114013252586927804597697907218569852337808660277681398355200737055482548020434213706216336313704888896727966789600557001422723763234070752944195358214494913217230576745288010702567355357667465030492413480283034845432350845640910851830351504322802270443702805379115628612017787794097090801073904789868450340071896369212522572488896501742142709625132255437704385911447999970553133734660561401765541272717736893740409061696536563057868081992692769744877064032441195935579858695153138755286435036658203476893754897516219416810550802920887950335803609731537573214466762010801621478334400594063153482410402640102953578396116926972829654457021575737131593329223697224037325699183424621283840373002711535904363238473093440489156568463408676721899099991834964435614196635114531612912198305312405390081817388999635837949308805362619243640666348009816660188986928346817764509958666341176843822763498028836)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [742381455519968667743717502607722207284927458923684419,2268178188763101799856175227466,3367337155829698736959615803979,25962742186043669650287302456287820,2228553227175755047148752347726,20528215254728656816774550814499411,261159413819881673613484629,212689218214041012613627259220384064087,213350911158652800849216742856032133728,4630248007016653409,646577465386656690787114120242426855670009790801814117,1742393945000874939382005333612955840815735,4485992089236021882,3060412656207626294195643916925,301058098586432271553438335,165506411458017094789034281427580101369,30992789678532008598214867998974715,370281917628922064291046414327807951916319891464600745116220695305,5296882325586453759618666536770167816109138749558806979345,646577463736336190613102217917827915654924863335998317,29517763210385475904366,36749247195020614607729,301050276302176912354681715,646577463736336190612777630033481479131051660113257333,646595003584710623210377549592705197247432554040173536,228897800852581785657887872745306978915947403410714071800327597187450649846776,1030864549952345614731787488701409451950640185406439885723117851284009089982599619989188781055]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11060280966380162858143627192559552621031457659497288363657923532372247863955832124698051522270683799066480357731771216256163186769279185083239324081214676760992081781607509997058692858146519614049748664177750520848474717392254486185731984792398582682548048568537714302138779647200325356111816196322804092697555656115350212942696912620843465433019025967565284945897811566651414314579551303709204727234899416440544877070993585791969156293934941621563543976504389507740040343747914737044948892469968536625700937993653274617094076566514543693406119062489368455838552216722017235987169887219981243536805664177741356751721817123761629682093762094672705990124859961832400361022418267285389331970189347220398318610185187224072889546165115230225132440631919111387004976109627116359937958922222895525643181943821776730120137523794360641424863887059092995577034402491313797293983498720223351350942837179444971521427294428162100832928748107822662932181724344684498146857187138301653710495251972597485418182456941248633657835123178183204549308469207206921210964687004916736111462777494061504966132042914853273791072052926008759171235798853681440889670727077189174845061852560974827515673284725275231295511817383040198812744348466067550024560567444831051074039817716372447034195225353677874548493378683719381365704306093966585491762727937250997732941114229460852381568408728610957675255860098303569061837040304366663680526663778671516645121531950980931205191818631784968716870106801591751768222088325588901003810228160305811931004174755428370559801710801659672447863256956129117688971509748844107330720342753391832351740893957984984521374205035974637021425710759670788627324223679294101847361429944390616156939479556577248072282414243387923771205431897905702306362359659079192850282901558279280982499383671498691936697692350063410197947592574423068476186738264478136042753638650365912934547349911857572820977618011414751814596603755160534429479936964457105742343338420331730320237182289413723768840715607118802641214048517092844348595143853615653294481141673826750581919655189757955138237479182255524342332321902003142023216540533738352275590477547561327300740389554596086065466162244244500564020007563013934295969701744260920818644800098308946044444380229420934127272132517155234030422044997621100277548541304997299997730240748030854448351354918058868523846694221615033669685326149775715715536033614662168764639878476475636956191465564360959622369078617320630441924971312822988155234360048996900374449400025937063468308385615340107458014590613791099607960249284652132747168094983202951248265154169155425640883271939289962682739750546318116339436357979215133359334714989574488496507360635278287161971236010473423774365789437684923928947440577249909072458028409868868560264777457618016338232210634777722267447924864565742288888615704401331343299986825)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [80427705743796209186721612236208448577,3179184782133857213492353770562,4630230441943573594,252571250958863290673269543918372562014,2525669720921750189614031709279,3981527350535791714,146892432085930503468685570847589278829,268414002115584923433706606,696962762638974782829834699979537490388081,5709649634588562268607797672161985380414727286,9634755011444333055805826634667537791174485111,102823142520,168167706273830821572112055185643938942,80757600544266084901756893431337685036722810922118,628619994813569410913279514215174440094128969337676937,90988112005579744682413561112357473600455484515493,90989360890887612697430911022711485025384006821039,85080734143377154207030551772196119730,277818063068330149456789276096889234613,305894244658814945802495159,3377240671421092814961251067067,2846404714655753404,276875892503018377040209086,2069121502376488532259658396730630276261055,189425375231147869802389764286326645957,2900654636356609223,23762162853617411597513,22717170368644487167638683527587019,3723878398533908695342758241484,308313424697861878548538573,309522645521213707139392719,2535607095586705494855033201891,169496123834922489874507117809979106618,309521317409670403855230267,2069142770024421090913625362110526580729148,275160580959274943605189786606227825982,3367456857047807555323187471685,27666474501114692461457323891500365,14273865431993353348070682093730044500532700499,3369037809536083284,2179001774795568617424693634389,20528274693987530789730627412206937,295011108088938316237153627,309518217924320462598317405,208701534226686264848368706165713479009,170161711527160271948743985524848076132,3909592909584803173,4125765703511385446,3733781910583041524623104550247,85080409446555291025315261403993482600,24989127030200700483504968248894826,32470161148255189771628,3783433712218764044866279122285,37783490024808610932079,4594166460012504432,33208156686498232378739,4053593749522490740,4053593714894316917,4486128434318419319,30830500685096632955806379701871993,295011108088938300935808383,25475914766627096899847910121710976,25477232093217512236695174521988486,33798488866542830003596,33798524890939925079437,85080734133506275479650433580506326419,30992789678531565876357098164430228,2387020436816935488611519833494,257530865419563517665387939,291385068013400438760285604,16770857370669050256147540917086097514274006437,10304702164991478401066422056658344,1388479008453439567994210603085241280013765,763324407358723901857303225934546763275841609453184489,763332083186034589522622617760997032370591855477695979,25558054640285237789668065663690223,31585640326768326398993491855626250034841725449367320686158294915281135089,22828479173666057267733964463489986863061853152285584948161783034752707361787138090495]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1051171704394986344384439603959657809463724721050297391818094018812502743972306086822914918752784711967477233090420004569716956656201338031604744838503961000012873343273558837660349387300040648233364868014464970373034367188733193218226657357310606635874461060779505918774562069644240243202013642782370838775930474193685657021953697065280752319085534162210754446772106987726613150903008036260091274519179471926880657163940711001936552884244670621286244757237913398269202949695115692401431875479838690027461811894799630073950719482025205256748966956239027001173392757430772593765593779461447645165554145569747879295029631351807210467313059904760010523372373546509224132101903628878811550150798711406925167248196183141870107374731081477076326771842578450173620460755535826082045795374696712314601049678024209411550726471507232199705929383864120283726053877354482609495037176300052707483793411308308529473136969669749043739138032310668717045220280106544393651900793696706889614845826219959657616689230263263413847837287081608673556844082541711334247691987039638553361741879711568293790808330207255512197414872127213790370129561728302784717934824825148353851166954201921080811079361445670040741590542858532995141640959406346214933102985931200744015093612004167754779008386158421457582238159338392825974339051825083950007798611925585616124141777690787907200691335339590397452974107438166745056211972027508491038041507470220176303510278861945250453217697699876584917202201678255053382536187086174839683702531087285704550270164222695136326765226894126653261937793254811631785348766211143105378326129344691769563388091299627454287568092901593872824399417741123198430989803690757919546895748911358912122972172100739332071171716815133215280571531569804956505310339281292958127057978586393644217937866431738587539350538644193347933786454457411812267230390493290084424937279559597955730858535910290117020357521652245201347590110800571168867690206846749762390527987686492347453583852740071788477738552119107079732012151144152617512487174127558831328606286073406802151428583267779452063901711614682125228899303299693351716144192532966073254856368785660763616473756198934309813744165526909705765105564980186017514106326117214177872826331743629022672816003686079976293112106153753304811312850520725288359020158657101980969135307763933347481177037621953758341593680190451794188943535387083045835359310870932870942702081207367321110380148397161957013404715765465407362929875321281839821062399851407977721366563173847527855558134674324226658899185226495225870946796634073666169185299352588743308361225777053490808584908912495798672389208257251242853717898732415202373559615278783787447983892700130311905568427284192065033051195604038718807436349054364479296469978430965824996006700135986735302325969145295111048246661536389606171504843450700144575702756295987123745723894919876880518823445940520136144214299752204160247437892706869316218343927085190086275309235452829223661539186642991965198621200)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69792279033161854610878747357520046958790264137262,2535609509748473419240485955120,3367337155829698741366789121585,2535609509748473419229479872051,37635573774458804381237,251480184870609704674928182,37635663831053085713975,20771713134087215055784415351219770,227318677565578017557153854616320648765,302259497341747723753039422,2900667843649480255,4558172851126019648,301058541002001273374516801,35274444571820121531970,82955773507,23041728506161468258095874416715335,3367345621852282965716307158600,696975387951878086046353748768245974443593,102822356563,696982703330798934589699265315005591987797,128159419940173977735013974,3367308141019678125708655863383,2436534410725430145578361464408,3486192702064917774345849054810,4558164037853521499,105503630940,864220971411037,3729330174547207781,10299118392886800373084010324998935107471047885726455309927,472846642587240,225993748123297664182642430146966595179,4558164054496519788,4486062439458416237,15165900697084577683212991300057834766845224562,20771653708129330787032541903136373,22717170354137377332263135310554742,22717170354137377278219939782108791,186110175490105579411574844420644284030,1393964741804221002479084519859043618006659,115706865288,12489468230074614684549103394635011351605028489,3387157494051966750919270114954,128285999087451177309632143056010094219,3152895787706754701,302259497341747719458072206,4558164021478565519,58441194949686898075280,512428528084627,696982702843813091484814840602585442428575,163513948826715592325604758328233830052,23041728512206245416510369722672807,2535609513438380744113234323113,35274372424054317786794,33207039987321870984878,233954513109726622583165178580992698032,30992789678531565876357098969736881,4594223630059447987,2535607095586705378276464010932,128622001972838703565266767997045593858055806625472,27747218134252147844802,265991427100954327112656580,308311653612226236653708997,16771385552043762138272065226210347490375116495,2228558057861086761056303720144,9634531778233668678184325019540241622105237201,5517621558271112202491519629294853066200572272037123925727,3723995678507222218809292891877,2079954478262363281442927650534,3723877190198438995841274095335,261155133526670056931206888,25475964356764217491943253638817516,3477168185889269485,538817877649134,2179007819424666690570567657199,2228558065830872860816693536496,5397411971243194900738650048891019547103504124,69794999740409628959107060961391291215618867898110,4110191854149645906175587264255,3050428136091370625695794996992,85080409278156758284847949072724272898,2525689064472805861821340198660,2864621454982063877,2535609509748563508813944891142,105019397459156566454308576113694746375,1388501613280131897312077593726989168682762,538817877649163,85080409327713050205361769213288130318,2535609513438380735317409572626,77102688326059419759988004473973384982,11374757678449827597987998877273241634593220490,3837508939080607662,265995560126508718927521712,1225144804480041928744989557814811765417919,80425352617808407616936885752469170112,295012731618618159744034753,19473341764272217500552294321596362,2505862679702257599573681907665,35274444560822589335507,560817236551636,2476109802223597047312802490326,631625224633337783838457141342288332072920,2416730996873926539914798475233,3723878398533872664346716022754,309520579431803472500271076,37635916076618324092912,309522645683349901532932081,37635916048028336596979,20690563658404404846986076974622711,3260969004756772856,37635663806857926158330,37635807867068273141755,170161873994413447089520112422731655167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 62137016990296185475098786734049111629652945116254540113471066385684360281357619981017618650597476762797238794198445674730166423996919461477952609193715496316009896463974483293432721379680803593339717906601716606757569266642650106440010721207195360523338057915511235726568212380515365700788189599629301392798350279948450494893365491222212655255231614572710437089301277227878056259540392176708456175579891449169730076563362698761879504495798449176389252746611787070435437077494220672351563078354833280836671187661820861535802153863253160611697338805487127625154834865339876786418051447030717339090077959795182932146404257275691463998821102013104615759557088818401683691138777051488136421364086219308847525619372225451794317051262079298840232025905329300599480572735173400573090325629818793479033170014015051806794603443481081911430932341735672986008859534063185890045032046068575662403324381717346202547647209137910612965155243612702949602284052415553381357426663009812803048122171816629819351008415423899552201461156494114690001838196262003359412917358114361200092797709269526468940671481388879348137573401569152374307945714261993839268963321344223631626400359805507536450244277637414079079349848107441985014292654911570614692021405766794417865664426425413702648226138463742130716941590235166808767089780097608261723775038944254791906285798839449901373561963192328782722860345546926727282487063181754975788490960957472425620411377173988746410970468420010665832742433484258468555482006518804300089668465139240329691983337174641338932503794430164764967355237136820623545508754207743221739968459342949025441036778122594235959773790982376649308939272308234585605509423818727054882712717924907217631343647517480529002720613051065905671040111460653455617372756128456709212612410992356737174485966942054675144601111602641133235254934917507820027464543526275143167624927260409974466797217711842874310216963250957888488594312770903356540117399148661290271388734123577272909148490723052211546037210305841238214185929944452562242598101520256408472684725572946773222573981604192614254610229454799447536032391448907319949636437886425560824454992721080550439928856985999799285733847444944851025938122154305489872867834590506424798022732444607034382890893079269576763011000389728004467622062944200942017864490918271577630514915015696798077743110207941997795383278086489383722998571936359374605445227961741799374977263742109873929220533742872219415862603080755012741841952910203310602175438863893321821585449577645008571890482319336292667077688180034917544814590186845624516439883524179570537172743083304719689757909853042025290581268636029398526208215442434197455601185584729081987685877404972568767979782147667388963802343681961020666680854710536746808767725349571676920201832178148807158495105136216319235427092956000932293901269281468844401356154430713690563249304533103623117031016208530236091640142562528193215555452597495771243062720461503865690762579085230233936356176126387493032996671932907824541634418149726433723088358279124607104867315794774943565828766234847616575111035605543775676303034047751930138402202563619980580712770550520289196823463916169846273217807371410777001603348201298991704)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1393966071762383533127007692584784856623108,36011359356102146697229,2228553225847157128276899801102,295005647204103766479611919,261158970827684766871889938,25475914770253874358691797645830164,2228553225847193157073919125526,51428270728506546939852306861408601226378705302813453405038665,261154690570570116933527627,152007589652457156501589629229416287683902421379158,252570844993723508733944868938359679065,1388501613280131897320932553352704697346144,3367452008653097039534465263713,3405119383647168610,2535592584787088904004961871971,11374605215990840502853080362509074617657337960,421300393342038008643005772925836958563026396579303976970849396850,83086567334034467470276515978724124789,20771713135295107641551540827727993,1529994602086104729265390968916284338382976,25800472935574821026614766023420033,5608090207160797723924309727503687739593891820512463246679048278812829,89161636388681852389971976653016188381845709727905,28272990831202523395442440400384344936200616570908128265415002606235199772,146892432125550629354915812790234786096,1128513115656149547521669260328633063972963357056575801,231612340889211071657769647369776375435061383606864291642349065716053827823937,231612340889211071657009227265141369686578006052826799250544675737731447826845,275160580959274943604685319674408872351,137392573279148135108542838493700581355850187942316,28272990799937133337413180364520353644080347518312804581557498133791517124,6277865072216803399581873743095860003256461486316508031443,169494825839859850747184156176257067481,8544987153392101592996796549181723980171531187765536032760643206704152839546289972826773926619639,3451292822257828079592227153581444403578542927135409863706321913260543]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 864152404839220157139204111284125794686403858628910070699450310812462768676301172098826184862262697284404827695120852934324672426825622847470853946255990239872486872048979724214339281611765902225842633731057694143144341272931810318240783957783413375133335617480087348033517941324025034275004506712903964089873033906956203258369195135292246877864711683553639790972813526225643868154801024441979701996125814954458868489449605316365343179243919369414991691113538064372720404604517639665223987765974605240990497910086764314860127152998588542366254273675434535211625649993872979377902958175703164614143913440092909982711390320286856499894980696663659271979252035637635730874151343530942240912182356851755204899254412189422882110094056313836248158542745481738634153820362412231109241632786667634476512450079225975823018574401011125678294411066290607950984662599809964910247961798433745476533976774980424298461339587579158656833602142703074141739817116422617152615034441146676661365759661420864167200128905389415120669072346018316146631553556786400205840003257264320258503963593873812338233717276265858321964602979823908650939174009655840525802388545012514160990709793892720846815949965917952560122414043083074289911182442955008902799005271282308793983989838777416568495409477653465114435834292770540563229025130528729096068159223479318173967173543414279046533543776009141311614828695705743743877574116477003963358254448557485855936376222886841321099131034862471709050319955404197951682431380320988016242208967228388804803851280401378975550253578664396303981227549133438375967251299735493943872077544962537934626021559349467916790259438707110188455428123291631983861442395007899462750207320107169366564264079852354350821312580845746992791703251218831753240625524574756753049814767155492829789222176176212132011912067639164508199796573820190243935445182780843734878741497433139532522526573578386165634947940175191713924836693337173012177044132252040479126582521079913073871720983663083989852620471922361374786618368369252868223246845029297688239860083937790298450960838231566491064109185039310664506349028020612039192304333324408047302847931980244598516788900865507690999468489767839002290907922255953851912823486207939750368103827700876019698366634317176363983566709456546894905126824803600225254819467956813343146379415328450861292476390459373361390276910061792850720090148407875150153798556977944509263021160708105265041208502718231679982923381394059966252588843004701977295786686825785392076314229120537881280785443721702154494988163846590328926162157005293207489319337678528522419272153923537790432213245498861367215776779293528794598211893870928564006345437572871322357409652745710814056895783756440833539886357344242405215936866504083506855927420509387462731436635710402755893407248339171000422734352863392554574017062550942444620491036824728)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3451292826074526781696164640872829704017751650765562418562549250697855,11419370043255929390374747372162514315795671687,146889511369394916912506330647872023176,20771713103860527412232169717475981,20771713129248412454085742837115535,2525686645587860659281306331877,421300393342020049341318094455090980354623556434098956578639882999,1393966071437825365387176421834016080833399,308311358410295443220343674,170161873994446093104884662605880503167,696981374102783336584288458179772557339522,28272990831202523518326462658782692817321979208524587670434560860098046857,35569538438201992588170,51428270749465576946971334221619354024194879145768070310308766,170161873835960750757325718839895239598,127330231023936132940948878284460743489489078305226597220167162443326175651431784389553130,20771505129933927540410186091473900,15543241091790404119595807746833127706895273352586111262096575476413654620621434039295]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9046821297740131129250420485846404002547609298941893218840990987175475306595280822047203435859463029180794783836556898545333889267480883207250596675267424425339813146116065839461690977056517655178042232578226959548023734227092914039017648083876567661797156275602943614681804649340757546078925502109421393632634021732418015552234346507390954858943260108336223542274372573270097341014226744489736559019071245057657675665687370947705625223979873952003785334056472910678649947227239670611219136242353482474106246929825129596652409673549408507575204813991329787651475387407802681370762620140059251234341913850975168241687645379731864494141543429890975441853970691854331211669799838575009026539692402814476039186566793481178581064344589157077328941088007649283897893578837497609379428139512362371139100636577609773886847854969487222744254747542657279290529010896121942156554434742070095201524130734807822049225553166324544881855983507611874858733794881431509510503075734183786571196736775538733584596809974212061958699854710818833681338060435711878936737524986061266864954310276386081717160172818076809038916762603888059325369902469699599942206775418666366525787096888371348988291216305796309600313434535863389573122354465282675335452001620048258194604596190842982950929140427906528507045582012848141706083285993069584232578103688160367911526401101403419185576099723058006947909189348056784927833251703697581791474296854050218593600441154821169869043636441832377860196462090763537296783627379015339702167495502491227937111588677963359369163958456732554509406502405009522528620156431106061772710018153130856164681840784033749753336691528573741106018636889419257278067576446258390575674403905096012128629962784396820646287353832312805213806784625265210900194286024423392000345016090271806471014235099161734357218488225735393235063111023301787474140276421669292947026443428014002741291742038427257306396796523511810331087696381123414767721789940786053259350813144703809980369298448716604050479989897560679210414293862738550201006551419939458676108240105179073320238024946259759187258442516803852458226755517224139445465394782096906380144350105945557493013404002326642726252609672655485762420205486249934773778820028959652295170186766951481880249684993443629310501095730721899356569199624130324536429019685903212283981968801636293853400755808962888958055027444346475366890523328718450775579178242210371724220556903876179987572804366845282927399160002250381932161211047629790272193043858442505022976057088638614547510118080585852857760235691615649610163614970204703432122937763917414387089817815687455181671709423682046262504152184988118143902294395380315290197909669245571111894261451397403269971104813125641980549925575108150550296944257713666255219338506634158128302534774803089043830895622102069591627978600458418885547004925)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3333000207026236442,2535609513290770745133011086393,295011697790203145453448252,170161873934985070762307389257678892096,3763492480381300689676313406537,4100212171066924124448875195466,20771713134085296324112199046671448,4594197233455869038,20771713134087657903736380098129041,309522645683371894986714442,58441194852920746945867,2594233920774253900,1524614555018073516660421154983380152692048,696981371668616879535610481117577068817752,3451292826074526781696161429500176931949230697768116454018640790334909,20771713129248412345909183505018304,11419370059213399892184681947863272733923814858,295011108016880720856886736,10250096518263110997791841188269404548740822137074471022044,33208102968782306291165,1137515965741808398540953747967522177425134961648381412,34677824939102871846100968916403017397604167947533443427453776337302367725,231612340889211071657769647393160401632355830298083631256741949270362163686906,2535609513290770716517788167677,91354914831417137678428382218892226488222730169855]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1295848649467774887231474473231740048048029026483968341484506289770339119745445773826458543361233995766603781847435680898161903813276203501105252475819859621720217365013481353997719723119109027710183037354154838173496978932069362652833174253073639213137137528102418439248986945024610877553247431756087306660920245009100080717168471609717079029274463232262553514783941657529258254051596357564723068820828412300303333199729277714493675985561538417652356172593758465655845900404621892113858591268594320161673758390055103173772925639869747046446230813880046094974206622035320427496654417453881870436551376995013748961956763447920477729053900638671176162220488679301303312724175948119327913746908080677543921504646893437742314954888440484146606543698496001436161037085547187147812570465041015375362464983628932039237995768262263897459144466568950596483896979077401150086242222649652713386940362061471714439822920095715968811882960607400801976558110888708553877395768742831403276112896969834264013130236635765572546631214526257115205655688453806320973324969050090217799645337725848281554454242654235847885842163305908541406274081785259160455231835247189565945724550191808723255637135835050717514202478358276843390228969337512696129768674977326673481199679838204400223045950782464407471302773021684089945980818566505694044978461110378600041559723967673990728690091083003380757893689541557664795843629920489837989381172325368522968412057996308877459349959448046233405808942433156526306200289118667800676308816420958872065415436405106718510476038237972691551264906240767555706641090966645200448495859470985946407934151974620580905272915974214644762235462421342710154974359157125202297471156631712227266924952816456336103446746476698221245228845176304900542438623095134280787449030255195195034429307557737242994104992964466883098916310529010169871129667162966511036111852417022684184209244226213942010382787580134225231022555903327212943372762199056174464387238008338284833944086075324016303189314537363366935768218859634654658316370893812711524685555941580968518065808849294281113455575370206954375696403694819548279854967632879232395962771003253187786425015131758534686807721654844744936839193030913053944152416169748319096497657060864620891082162278691414870645715855008712251074315363389348257500008080941530188826119160529074965323424961379898769247904785743127466790238840704545773404607944148518626592177591755645352767628299868918073700380267569708536435020720081627277571249341414094987981265261622050662641693791769661051865305285156083921260075273558058937810399889900298429307617295391351056280332405923591318053830384597413435403640132652493084494441335392710387245509539229938161848092009383222150500904293061324271249057997144587284003702477322293378762815202593586470079846411531905912558509546261930423261893276387295789746567510654337532)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [295010370147117771401080405,2535609512847940792173610348120,250569863037253999955964889059222498941,3773381483992360453135567302353,3451292826074526781696164462466868115772766518479816237375657202855798,93547479530520688407931705631957871549893429997467,1361274370817997264504687130654354963312558,766340952314036387086604493055418053795068056506871730,231612340889211073063864893180110940117864373537132817813898021508866581639167]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 47181034966956778579766997560512645904694800996812364624000878851848382681271512033924412952210895756757325619433108503642095533532645673197078337522438727889014448593805809340381470004003034575105488718729776750033148913651134332353176713949472720829463975760303619525572026495252615146033262941347178850285337369224305360664441183469380537956612687839033528875543063644586227770286593920254550148333820526600057800142872383065584055825621807446276133569553943163575789360391320603595203944242894803414969795626971026209081043940303445551373124484266987596761098927279699839080361585686572033911443012405196737753144675160981100234655644440262371115856196468845716200392029486966493482756959419328935285617637767280646083974744571558192307692974497245788723442372962352181241820312547357764506376010574453336297243643421150555319324743010774757732687611020206608991678942359152814590503607746266120253035906462439223095591421190053943490191277226650063401820757895715979155519963089153016157509470697227479314195061047871597033022660784081442737748590575733128769446747852993252968333868898590926367494713498940290856376814893281248344598192902882524080226651836710856478719949591687259163568028409556517539926745491921902232746275337866392810311615949323030576189655311166168501643588247987110209644601574325231585752966559223858994596063392598237760605151773068981325586665939031141368090508247651962953855327883471759625557051719692375555786444141643986954720199932127360607709570355867065612280407290110720095603558639818565983476960637301914086998659346132330845989318048329148222242442142916380132060948330352425168353041701935940120995610329247334335102104258539755671083346203300463501918234205960417404868413193722510664119656937071832887925386513509064697825519103453670913077114597988938879847410197857585094466264132362482261855529895366673803445937176848647906525559505122102362874570547907258817510362612397206319877155758960924255761640847899123595856284900653326896338389976010267394241452561456996419766577745743349150874137333268128350312195362260645069864456060171588941245692773637217183714328763376587738699374251181935262735646136593409957749896054368307810875475384053984507541605619353458232743294604321093423218160538000509766073950483530070536916436403836350573339060537791667497492747587382814229498424394679101754795905621047633205607375660739277761239622038837878218769840777499177285448145838341092611765819870604776448003443458363796690169574523885884993059339362580680579834926782768565030375341168957589208933192038483315275226828282955517494293521352715452280392319339170138804829810163229402929981896321145950446604179036317586763827569605252461986718672726366923493350846541545853286991035229301460964853)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161873717110042143558576968635265107,170161873717110042143486514976281899101,3405132584229154910,3333061792829812933,37635699906023689302341,4090336455013078189851198173511,120899075936034172304503151,22717160465124173262914251029000622,4053699314453066159,309521760077484973330575796,51428270671633305778476831180827713829420392742358838948573629,149556000185673378618320566381085602245,2525669720331399946787579736521,294999742732520198994538957,1225160094821091209797438253944898201399759,19797929666752393258261807511515604,295012141214655439283827157,2416677796463207175065404617175,308309292032646025866490332,21842746550680366232033,3621195402294604258,327668424520164,14273865442630990773737380889439085324204421610,261151591571659518334743019,538787542872559,20690543876752105810274801710051825,3050424501049752422387882275315,299847991454552811915325940,265987294813891301225673205,297428516934256610372694518,2047343430893508856515712272018072604029433,34831632655246777528827,3405101791461585404,332092512809469,2525669720331436369255936471551]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19029604766880986397561630177331362996408959210271902322192704624790072495414933661418066874647380484137281932439172287617085343917105683435859517990304412806346427575636079933546415594042451828570844813141542003475592466558552650877487068459585827655724409382326786733668416395244574031463125218381665688644957533231215341299274284803635604639681061263489512833468656924207463088114403315417980276723397514685554092744298051749383062149056215349773655558838485479769833825171916509353188440567787172342601300229680913457064328293853757432471260287812082328307315890826752950606270767331977563557022803861087558080405201202362792809230513434071046720708213519442514732001177801074246479257035950765197332823149323850514855790619910095210338654118003535813353380879478179043042131139384536359654650746229074081523723617632513641822115742801533377577588952218098623051597007955816370288874321078084688582840792267983712972168323442489542554798807114448748289943553335981634200761813846224558547898104929611341412161396351313201147165949943839696905035353230235609992698214943200036163927945762132528288044930833437695518890462963423147743361311261102526576155781632452926027922704172871714787972172870410084399767678298688197288112790037486029992616241130046150685832682946683672661247055690200585969449437408063317460961596298968281202675404762294011279693207615773784397376004110677473987153745888678680627803255929481470517240591879970129221479264322914384293586160167460657260562802743319872266208018852392829360853990230643534418780026635309442378503855074002590153011915252773972708211899446492510740282756191004047149107103442712338667566529799912477041015972130990650112084782193743857132167636063478275818496074328072880202847939295194057996085804366512784145973372459979423046223088294540777500656396636356706825030272060532699044669644902840698592170571151136245204300439877363891915312464371346219358197163209968788440199420114686986941391341648402563689489756351118276762195988344943146076094630608424500568224888467499406001838080697966805235152756112807852356719793680374392714340063195824229135291299084711187994707467547810163192731948538624382318499333281865396938330746440739023302915320463136445831523495264917364416553319941592060777055887072361581678791219396928592003761445918310547164053552129942052730961066974884071041058263945608067044359811741381952903038525056897797791506054294176963805237189041366414949554149697696823904929315888267110420392148478791705981035435440868917541633086838874078486940342987738476427982514269655552079850440941970943743860239831101036934084543528769490262785407392244870067975676543245913052914608707004756004123945992894497591213908642367991584426120417416497055075526622636396953777064606545581951759824492634763340804282054208845048919259908679595602491757859623963388229789276086624918147991980900356567519271136127661812)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2525669720921750205012561244675,10385792154261403776670171677897221,6253255345616961134044225910510548709896941309468218929671,295011698258590702987817480,25477232093217512236695173716685352,51226667791301818493686285899628701897189809761646223158587971,33208084960996975358546,28162374138762015129770805220728255170591391457303168656567568798291767921,35569466310229545759346,20771713130459698934467073844195957,696981371668339547112164735785372838671077,3437763481979654159164172257675168384279980822519821341559147356140543]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 60795114708745702904686893614359002847300801796150270573998727073710600986883719052417753166076084819347294151948493967282326303894541843880209229226995090703078076865531519997936878178317996535424094258852280536341265454722939033754325230994001134118598205099348254528295118088371780363096560078011716289881722456271094762397060005845987255955815739183387206185117979354738603746006286497090860709863147550825243017742523652900898248386145496935132573320623466537514011198893269351754784710457594087206163143233651923537011906448496901461989186145059368477925300892750395674193561149775927253331184834469856259587142998503993051608953517318366392571117180859536800477536930110185190118814589979115133347129269585818218171190562812154075971066889923844747612634245807701342222330984526957760691754161925742451432026457393236954187489960854009183781576543142469953785792860896930653120716429495819315306048122753550106048883210079311367875426088978299003310887526365803472445629683644500749880035351429419378835986750824512266774189056807605871244139924747598913982736984992313136913129254520138872980330351902621688878190892452114616511175312330951847782955138965916310963324284134684679559817738499628729497035477047311059238735932189737256605922982795731697375753068027805695501782623722561275551029208226437260907381987065370599713553295693634181453172307581724210661347923882778687436392292912999940157467966207914118337041950073454907943493042946788008726356678014148965545114558519257413774730004616168830442150709824660593189278915990726711758112544573367111583590320517628022797485760122495176296042538256611311202912762884465826583019762735064985732149138801252873593723493281946827718307539595164486859372089265924940443869050952513544310323458313392737473641352339380227826389526299327727512986732547331673138937207810901638346295441759802536399714545933898585633254185322800338274226638702376790661155402122278745318502301697820457373547045161564875100773719667415898773254275284165885416727522025595869773438481632053156123581578179057732655827250565601658320559099212472619162805395180858136413674504809142634131689077672128488791288771080511662556707455159720001611678046394845446758353762976785071758548397822875622547532526786534871875590022000163311935355433270968301114293160918030295447962006213195657235696818032326929271721464073965171130118091645731823370278903545710917916449558748150000401586734525340959118637937856127786413894757339287876947680879384183875128082924505834288590113786490499426455456914839653714793216667981199177962230242674583545506212537378193579585031233690620273731604418965488039469145838189674713528197708684725054653553807063513603754130515325217527617376542568987692114837362298489752053858381205381)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51226667791301818895165054955844578657373919826727117284357243,3119749143249679667988829713532,169492229374514297495761654409570432130,3774812182263734004481471109811599037145735203411563253682477703017630,30506893262560675186564740404753568,464029343233185,464016995136674,3801475731665138851,36011575443127452578982,295006827147071980487455912,3909313615108519083,3909335605877945518,3909313611885720753,295010368921859365391840436,3909388382436471991,3909388382434505914,3909388385120892093,481642735678654,3909335605878338753,4017487970317317315,4017421996933461190,2720464469087761609,543190959207627,3909313615106946253,3909335605876372688,3549128999011890386,3693384937729832147,3549129003306857685,30108635455094245340375,3549129003307250905,3693384928871462107,327677014586589,88402749229652932729642625826260858080,538792912631010,538787543921892,464029343167717,538793987552486,4197618765568029929,4197618765567112428,3332927621004276973,3333035391398327535,3909388381899207920,3909388382436078834,3909388378676409588,32469800785501563270389,295010370038993982719669494,295010370147111172987041015,261158675986180504375538936,309521317409705596817257721,538793986897147,3549056431244457214,4269685152475919617,538792913155331,4269929250501571845,4269685155698980104,4197601170159842571,4197618762345886990,253900693057180352771142927,3404994012745970962,3404994012746495253,551988125054231,309521021829217316309447962,309521021829358071515526427,20284846005062992234076530401064222,393660598138143,2792522055609627937,2792522055609693476,3404848873453008166,3404862071351162153,3404848875600491820,3404994012746757422,26861179837974454252849,26861179837989486638389,26861179837989486835000,340889142703417,393665700836666,3296967015183103292,2720464469087958334,2720363298985620801,280499716879306876570187077,297428516934245598341313862,3188794843964257608,3404994014356583755,4629973125887440206,3404994014357370193,4629964329794418004,4629973128034923862,227298716170479831587108186,2900529283439932765,2900529283439539552,2900529283439998307,4630107279459366244,2900458905568949607,2900458905568556393,1584749446703605406305039693165,2900458905031947632,3332927624225502578,3332804475701966195,3404862067592541557,3188689285478364535,2436561009454662877050690352505,3333066162691519867,2416674169685748197033971168638,3333066177724298624,3333066162690602370,3332927624226420101,3441027209422124422,4629977526081435017,20284846014734398791044142944171404,3404862071350637967,3404994014357566866,2900529274313127317,2900384138241258904,2900458905568818586,2900529274312996253,4017487970315482528,2792522048093435299,3441091004450420132,2720464454055376295,3296967015181268393,2792359320372524460,1862040760768021310176846820784,3441027207811511729,3440890868369667508,4629977527156749751,4629977527157011897,4629977526083007932,4629977526082483647,4629977527155176898,4629977527156225477,4629977523933951431,4629977523935000009,4017487967631128011,543192569820620,543192570934733,551988661925327,543220756854224,3441027209423042003,222465965343991384744146388,261155133346521670568654293,261155133526670053709985238,295005647204031185825707479,295005647204097173703243224,27747218096864454391257,295005056800169633320154586,37783111678449780798939,309521317409705588227323356,229723652944902799149250013,20771604159083880686265386021041632,309517479982482315373721057,309521907705524752689804770,309521907705524744099870179,309517775202462693835421156,309517775202445088764474853,309517775130387494726546918,37783219778036588033511,309521317301597208548685288,309521907741557939702281705,20771663611648759644268030440977899,309521907741557948292216300,309513052187373504032683501,309513052259448690256655854,309513052259448694551623151,309513052259431098070611440,309512757039468324679857649,3404994008987874804,4269898481625085429,3404994011135358455,3404994011135882745,4630116075552388602,3405128180814591483,3404835679313475070,3405132549600982527]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2894765963154846556191786118712620442339498956742083582294666957850297462427135417534262714433099553475015506675182321602955734575918310020356939163459856256659932455963052394184067147175450526116473018595820056531443774942943315109880188938332968000020089410806544183174941466490015947167980019794763234678843379753008389218188428409632847604232645378534879432958764137167335385720405193251419689634873534716174573525072398902669537892553567961002592351003705655281241826016428683752058713720804749581554798419535936768745764228398280258827768209927128963435613412715891825689805719845386238265293202753095113495059954233606915900464331212691468928827017961456642396372125778950087359655356065297525536269196177098666734268244798060173398273501395703457414567801852494170834651573205511067811057257032456095009013180643534271602013943416643546593402589700733242925825964831226793109401313803493645856135332276297847757355656643422578074343985874461829568104165869282992729572211119462292961018430025853784243316070236527467803917005090313546893666264096598005127589243110156429159190886578880203296177576036750804275250838809442219203284254576559524209858290948901640850889639774011378692355892437722199787372787803993635524012972903973403872086157788405015936836377852804394757570570129992216403322195506631059050932505581479919743594006567218091402188183054444999035726492498350670548506095915816729314119608930032299397362723302362930774620339319313658701938361108122958351896158734106934248787948700254430082237412604316930451231054483820309499167842532219513884389610713686204124000654020238983376827118925663613403643523093879678068199325920836974743905953722334191747686877641262615669762991484696162975275273503875433785530596105766393401127932904307757890543724768676286179247623328796265156043471423864446719252009109510412664806860598543830595860592574011544830648575318241403820438175354465779887527496654485883998198895369875741448387465312718571080848244365774818116258951735257583790430060452609523756514572751147212594772993750986352186319653431328127174308101864564470960015582362112233234713426301413078871152260862233550805260207101381065367725318734178628619687758458883526801420832508265983438243600257317358833921568426473822858653815791149727099260281070162176582213019180967457449426892768454852145474937896290526130591341869155247904397029331278860231448505503752048479285067750159401346507852605540212425870972235303550407176977439327456333553513772857181006208354822388305198576902542690995732195372618467450119760292013725356490308477335825548179568886738763087079264485163354566906836783432933738915705025199150926813834872281458283007615261625395327829238333719664380889360286284203906515509807316873032503223837929077765255305771013869687145473521518103136329985374371040057344984596769768908914299117170315411476161021704132806411659182217352078248886502601158375890427338111688051222771517989145251073908648234669149201985666150001443294633434910724419403397346493113631133160833353326214605316326365462501178347734851061026218215489239907336531727768056214587925403651945658204945258332482174531003307821623921991221071100627898749111438223195450906979003254110737182343671527394992678849874242699515955033133222043749948408951109534711218951382484976764975196869431431026033941560423414207961510658708629961047963656926104231502912647153944564243367596305686928029471959074480125)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3404848875601016320,265987294922175630145369601,265991427100947726281356802,212794558642941571084334595,265991427100947728428840452,251482546378114711788467717,268409573888082164520531462,262354761052225871796811275,27303343170230489757197,34831632582670418064910,19797929663126354065530604550764048,267204780931709796950390291,267204780931648221076174358,552017923552791,552013628585496,552013628651033,4630252431102326298,552017923618331,552017921390108,285334240503034159461447197,4269929250501965342,4269929247278511648,4269929250499737122,516831403193891,4305958048057800229,4233759698275677734,4269658764196853289,4630221644776748586,4269863279804298796,4269685155697145390,4269924872050849327,4269863276582680113,4269863279802070579,4269863276580845109,4269788524017235510,4269924866682533431,4269788517574784568,4269775323435251257,4269828108046448186,3188794838594631229,3693261792425293374,3188794843963340352,3765255598414247491,3765220414042158661,1584734938414475596268090963528,2900529273775863370,2900529274312734285,3765255604856698448,2139341748600321390945778546260,2900384138240996951,2900458905031685722,24794892297952102757980,24794892297939217593950,223678138114639618760291937,223678138114762767283828324,223678138114762767284745831,280502669871779273676961384,309520136601859309996357225,251482546053851139497539178,251482546378114710714725995,20284846138062690803795623184709228,280502669871783671723472493,2540322671742039662,3693261768534931056,30107626648762680129138,3981522957050459763,3981509762910926452,2540126954376935031,223678138114762764062602874,26861179736819384497789,27303361114260523234945,280502669871783687829599874,268413411711666180753929859,297427631382417280946878084,297428516934219210062247557,297428516826132819005355654,481642737186439,3981663682461054601,3981663689977640587,3981663682459219597,3981663689977247375,3981663679237994129,3981663689975412371,3945494130235160213,3945494157615642263,3945494157615576729,481642735613594,3945494137751352988,3945494157616559774,4017692487531312800,4017692479480084130,4017692487533475492,4017692479478249126,4017692487533147816,268409573888082166668015273,302259497161586142177212074,285334240503047360043431595,285332469507516692287600300,227304030166014491901703853,4143764709392561838,4143764709393020591,33945342142012089972401,230931693140413786476230324,3711348761387054773,4215751927169660598,3711403721937434296,269622632606972250363508411,269622632606972247679153854,309520136673969689182353087,309520136673916904034285248,302267762383909433500448449,3134819809297479363,3711348761386596036,3152834207538493126,3729294959841916615,4017542958513338056,3693261768534537930,25476885430105614927380589228996300,2416686261009979831313793169102,3188924607005865679,2416695927988831702742238639824,32173914026069122266835,267204780931709796948555478,262351219097215336421570267,538793986373340,3981454772028716766,3981632903649834720,4629973128036497123,3981454775249942244,3981454775251777255,538793985324776,262354761052225875019609837,262354760872077488655480562,538792911582964,538783247906549,4630239227298985718,327677015373560,327677014456058,327661982070524,30830738376838321070445464707151613,393665163966206,340888605832959,464033908143872,3981632903651669762,3981393199377561348,267204779508510738827097864,3981632892912416522,3981659301863241483,4630186457182517004,4630186459330000653,3981632903652062991,3981632896133642001,4017696910007613202,4017696907860129555,4630190858450253588,3981632896135477014,4630186444297615127,3981659315284621080,3909309213839210267,32025871844267962447644,3909584115639269149,3909335605341075232,3909388385120827171,3909388385120433958,3909388381897635625,464035518756650,233961733657485314798940380381366466348,2139414292856811978797349844781,3981659314748143406,4629946733313406769,4629973121592473395,4629977519638984502,4629964329795467065,4629964325499451196,4629973125888489279,4629973128035972928,3909335605339502402,3909335602118276932,3909388385118861127,3765255604858533706,4017688098882205515,3765460118317053773,3765460114019465039,32173914188804359436114,4197792511221315411,4197726519855429461,4197862859297273687,4197862859296880473,4197832090420262746,4630212836872173403,4197862857148479325,4630212839019919198,4269924875272468319,4197788097068676960,4305953663701497697,4450068853925099362,543207871756131,543207871952740,194651372802360576362461033,194651372802360576362198894,393666774579055,3981536154948089712,310712679785004508343482229,3909531332636325750,4630177654647830391,3909531339078776696,3332995813542213497,249909873458461736281574923807824295803,3333017807532865404,3441165780369028989,3333035391397410687,3333066177723905921,3333035376365025155,3333035391398721413,3333035376365942663,3405128181887940488,4630116081994839945,3909531336394422154,4630107283754334091,4630120480041351052,265991427100934532141823885,265991426992848141084931982,285334240503047353600980879,285334240394947768404555664,2476107382894164710101504374676,3333017803774769045,2900529273776125846,2900529283439802263,3333052994590619544,2900379739120744347,2900529272702121886,2900384137167255457,2900458903957944228,194651372802360575288457129,3441156977833555882,4017564951967119275,4017564950893377452,3441104198589953965,3296967002833041327,2468265085220173744,2468130931916421043,3333066177722988469,3693384924576102327,393660597942200,402469310052281,402469307430842,309520136673969680592418747,287759176700890805498820540,309519841453954130643531709,508035310172094,302267467199971058545211327,37783183744840985622464,3188911412866332609,2972668238117615554,3080825021809440707,3044796222642993092,3044796200899721157,2972668251002779591,2972595670350182345,2337513710559445538330243381195,3333066159469377485,3333035373143799758,252695900208841591641126865,3044734633616619475,3188920201175381973,3044734620731455447,3188920201174726617,3188920182920198107,3188920188289824733,3765464516362778591,3765464516363565025,3765464512065976291,3765323785583474660,4305900887143364581,4305953672291432422,4017688111767107559,4305962468384454632,4017666091199182826,4017666091201017836,4017666099254081518,4017666099254409200,4017666099252246514,4017630919443560435,4017630924275398644,144901349133823219849134191889670354936,3441156982128523257,3188924613448316922,3188933382429358076,3441152570391607294,3477198974899664895]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 648190616761227631093061310012668708794600756770172253967177139307587649933081474175316725018865839940322313153661683747406534756346087521900127030226037255667702733150011344088716056953491081058007073209648910265726323004289281687201710719561330404990451734567021511582640806565434908341606948193802384666165050169944737675356583643652277453849142471149007416595584042299570479299963965719632471358851562983295872709000606393453838095441530048440493734193041654386150474092036651799809286812947734353631953746504016774637012464397058570185376975032929407195883944192274438868937769237622371787966990574462172070778187692613543631843544625875001755575085076894546289685888694273196941565034615716586499576430386968391426239019323839586111630440354088902912572095199851792298719943810769204795113880729456624175677206954972881445939114117229067017300752169800183562890534656153918375807494493488296819233221230827968032674355720987267213563774484655280496981138211656971826845660517337822014492419339734858505056817034947490438795302176068859118317290432307687450340848118978781297493924297251383815770430578066697558014893779285226726940509537677176226104745133231969271960148507495559856427614979345004610425418681683891105266323904895699318484676337558313763386654260734566679975050474550234801479740792922092039716343156229440393110151471858474172259664667271386871136187988874206926915621899889384626736547476982751308002578947113870004229642061150646560240826118937704942557464765400614563845658834993601280810636544998134132723964310799127790699368024339411275111738591881117105223640551958071764248431383530239666846080301828471653102446401120228869774605090104162316906528546009247275661304553058252795934392196029596524409492144472392429472454988150540041454063995045111941670518697818068962370767530311005122375607988115538677968448604941032617497684317908250132287190698152852830270025696077136535766924374477639219710146163849235512780484310263148575474499543976339045686824100950032069722431132201518748442986872686253996578543464293161104379131604939185864358219424538780166526482678711969503612220667019042887027685378362490411111316569806627725485394750878611596937198798090095646254959863904010277231261208527000906932710974597849020321737108617203330634900104983274976294314749168583502834117421424259770407982991287292840273774738211660438249942867460708133211637106298193336261811770666379536166782732282808342090324162708893902934432619352638470020449779044369828737759012386911297632696988745775801318810368687948518822704408516600214275207988827432159207427112655429864492058888336630381844273859546857561667058619083130837523332140547311428786922013119562371938044267482944848336302444202062129131965460721041950212271510018149937281111909017464319760081079292998800123070112309578702281764207818578840861571046252479321897749523419524154634197800294938180200023581495611778784082248565301506125608513431963201309871712651382088249654970674458977074620637211511965215990700179956963602956888747634839215997360822640467311485040842136468241066427003515465408984448402802750327877698430778260713263928677349856321572667483578355413025046978928753376522665609438742434861793202538720230389468321322309203899095500753319608586244794718941605275588533538792037703943061775071793817441789551424449620094133825808976195302659926661947506627712651905571920293549825522561104287200952775298241007791828881380784844666994671932474991782270276606215309720960069258483570425011304787653390257381958155975746912128728231843597930673158878946434237160781010664654988898734768262659331057040639206685553822638340918890057850112353566289040648029662060815801936686244900529840055569779981042149408658374687201852680201604109929195392734517224980789851445206454998472428296208198849252211663796327810523845632114568941079553138795345204930516593470475172366819729305205067363344051649158754601437033635943518979229181)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3441152570391803904,3441152570390689794,3441152553747691524,3441152552137078790,3729418120178448392,4161763684406016010,4161781306925725707,35274102256442300446732,3441134978205759502,3441134978204645392,3441134961561647122,3441126189897168915,3441134961562564629,3441134959951034391,4233768524702365720,4305949251964778522,4305958076243982363,4305958076243523612,4305958061211138077,4305826106662467614,3729365358919301151,4305896488559982624,4305896475406645282,4305949273708050467,2139414284150363155545570818085,2079920626715704056644019042343,2079920626715704008259601807400,2436561007091750084027724609580,33945288105411482236974,278081128469113808173676593,297427630913880183925651507,288960574339203587943446583,309521021829217316309973050,2139411874859382312565744089148,2535586537648440792181857597503,2188929472002606168336065116225,227302258882196275537262660,279293744088092273029691462,34388009956585591945288,162177823979665749057713384890320959562,2476175084216973736292715477068,222468621639056402794035279,1881862307326966142293371598936,628617437096413976125208966921281306320816194844506202,253896560878381844193491037,253896560878381844193556576,295012731402221048802195555,261153657138559822728280167,309521022027578026697701481,297429992673582371053254764,19960169120815644304629995424495728,20770930606057578788956996522096756,261155132806010540784629880,27303343091059478247546,143569605772624238988365413941470869630,280502668286327467560155266,89161457982718273548535276255307956977545301997701,166828499292906827820227497280958904454,24352170440183073257608,212689055726960237283932125160844867722,170160981231656687144048347234068347021,2060181287704068120257170520207,261158970233207414619781266,252571250087309975635224767052653672596,2139414284445511014554293713048,2139414284445529079530338072729,19797810703602904683453160223717531,227305210361248067991779486,261149820359863701973776546,122301957632066269356291094123054119077,1203318877138182205433531314993798633633959,1393962747637560196879402538445858148464810,538787543922859,538787543922860,295009779653006064391698606,17525249891037974626162557064722609,4269685155698981042,267204928253599367701543093,11017771450274985278399935019940020696666257592,6277724370165843471061116714369663352196805929928472803524,2139310312545325496947902658759,1214212565989171554516800363926843030124745,571738715348881167390089037662226475724429810276415690,32470161141624292915404,295010370038774063212280015,261158969818808070590871760,1393942805972002060325963785051956774320344,28041321078955369511132,287757109908769475543447775,20771623968550035493797628031809761,2535603468218824695829374122210,295010368723722972020095205,32468071220708540954857,170161468177813165923924059079623653613,1393954106114065040293544507804626042173681,15165900695090572202071140444275536405828614388,35273904049691459270901,25476598186909184560250470242629879,295010370146974803480033529,2535588950776776772254004558078,3723985993964836054261940631808,9220546866848326504032018803593122535940049342799601613077,32910720952708175345942,4269685155697146136,2139382852079269301783479728412,15497038643651601819860536080152864,309517774391616823043766563,2079954477524385385892320917798,2535603467922793871796862073127,20771663609228546569633141534505257,2535603468218752640433017272618,34536322565486465268012,34536232504485276039470,297429992673586770173770033,286536229554155570980239669,4269685155698981175,2178967919116730649118830901563,261147459050506075830663485,1524572014448781902403053922931165847304510,4522067079435598143,34684058707055683254595,126955472542069346786373882226288507204,2179035627816958242905461045576,309520136169463166354864457,227316080436573298571631918611824425291,265991427100947724402309452,19960030464274294592935722260117842,186104982232517322365671068917446621524,208701371739604289151116393565360372054,23761694406671751461208,1465838286044301806773513763171,2535567196014765604528758208871,2178953410826303723212551108971,478950533442668299686213921838775737403053925735151983,4449939106989619568,265990098719082874792458613,16771358268306999891059846030299222730137811319,20771623995146403237001125813041530,12489457272583550074175723276909843560140519803,309521021757291681923479932,2535603467923100116571523135871,35124870803259837331843,2198842661361722366229431204231,163513948826649093879038051512514001290,152007588950047889452217253181082104753582970288524,9946829340583293572720397065254828850918603150,3451187500122290870337127442415467478928793120862067831267242826873261,2535523666421370264075031689649,295012729672812405223930296,284125609867331494414268859,309517479982480116350466492,35273453658931121895870,3765255604858534336,309516888839801699788667331,51427314098055422345719133541318229264830803916554525917755846,1176090304960441965988949483417619422329289,2416657242362676021826424551882,14273816436651943170311017570728058301887461835,20365975776477002337445484609944014,281707020430324315832629713,5296681767733528376346586401025984120308115505155188111828,25476598186909184560250469437323734,32322586938345965369817,33945288105411483810267,126951497169917125697488933090860087773,15543241090886109733218807111028740536788310202870408443233321880440761442569453746687]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 324863629680227082142331753591735188573825112607876409815457776317561477724662024741124256435246893292617307209151305312752701057304928992768740960472210788362132820877309294522054413014113275512054867530389385425438537655635608484751134088123379001977124656385879687829852202744666393283363826327555814134389738146904568116530810700227844252898671551788165164662991894666767144929674102843573207202340271844343712358480286872821984224344158313711530021481721884825395084861735010989730212521993784830570322642890124323308987481363287479602056447888149609641991397509129707946185536992303451964803123054590707217325692800919725868167164948127528599228816940858855619047436252605458088678584753706100744501983354604060859815409099915452136813155097152946676286485597841798168424179103238084234566759944058013493409235467798205811738643495477939736233465960071140561972468773452516691409125677782456944628468796213443286491095774680067127940488668661858723456446532510770231680518298323162240640595398869934134224142495135697691861175171324799772913926083125465348539728417145411551350402456456868375471146814057054050178859647720385479323880132141828019687591167231504658441218061966748775900614100618813047234228401319752902115989981704646117912858744239995586228191825212399603623107207920602056889960746095375642048626304964365137593998598911753033656327998704778515624715052837445348342961223462674474886054673810696682400854862861171699026216615228778825346459421067876898194705346126755750444392937867196478105911357148724548648341436388716452897536290241776933538435963556856138536108055674549131869116352965356744354688640094618998737502577291619023240700006184673599943874579255449402524969557016169693360966473383557032297885479186174309023947410728278803813130473079109090316417439230151733180386520908230188545084036311638789330654762985530689694878816852365250376682732978277774373910013974495768834948514165236334894354301987778773213915262352843052623352270049806642507344157373808504890688338049685921370988597886421828614834488637211526947308182270743200400411555101836204467802476830476102896904583561121792523813605826321022526747808892858751156177973537858438181934542883934613246036667066214980645530343153831576485939272417609272502933788287883954969291978892477388435753738244120517118740491838619402006459729295470671170319020461597383988377286706432003524380337649026470111660350480082994739415501662717124593096758395957978294619229638433380040956425603541637404956311904030575446876430171751407737443295782451460481115856080869053248199406760895979299872065989150492942062276694888622374604022263567865819459615617344571578069695669501248446786530225261239593679166755751062684992622157057504483996969158403245612382631275842551782415421222588185932644109466544632020660029900805846603106505881786930876706092085797145256522730274402703216687275061112022486389323252748024662492242627455982219665394818510668001784552146005607273377035282402493697884544918743186111936711464429618570028657073317618218800603879882343580916450425759282693911425098048813955171289540391109375892572998679862945796637598623934575937300487722518651765950866278096792787235163659067218776807984216759734482637185650022906848306805505932803408820923980956691257316744142600845244489918706941675745318270827318701613299581620733496419989930041512387467612521471153661)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [5296681767733528376357220468381178691111391049004446300827,140242641065264651772891101177194298012,332092513106589,340888605997726,2337443590205144230533671565983,287123064924724094276169424281807764130,2060145016977928338897092754088,13738544073474069125600190647202798552849463984,26064135381574223024946131000453096648099266574391943125176091345723112171,10385831768338971542009828029905654,2535598631332954807236491754319,28558890615315806407566541313325904,3723878399419406515654096599962,383446958546452815885859132163863276032086543270829704596672658343,7847113564378030807636852212948810162004630075193984695212,18466302084807199612810847313458456046847310778,109920881417835555490356991211451542761097328343670228647017364507221165860131561401662407,1143471583888190150798023434295987755960530735851125716,6275728998932169737675307534052416429618325037006917480334067134597800788910287627538090821746112437607283711]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 32768827665777636230389941843986474027600336948595614414589777602327739291714918348875443108374871753883150732750261953563046502384406395551484185691464299776210527231334414705212671113122539657913502663171598378340064573892389140922599496357063323668423810091055557688901347128031968770555366609981043176782068397045998584121624612580795418862059863182679519720371025742712661091378038521281533038983561711967671630669938012144217181965839427238053164087765523233832715979860074447135982778357885970783606866005940785479599846211953097092678834195999498751433429312832688249163409555960326649470822832458784479116185358069256966694478829378197973521625160647102113707470292720718405970574503342565691097020520663541286695246739787677114496082326583881711454642483266560593168640929242041705320191297959712319384475397304086208303920403671828963275724596625485552644293893303148199360484110200661245246948783313447525558907695005987357220952866957378517422819241857481881239533322434201902486446730122880801261414123518860181642787128666955273185868809395337607676099370748982169734355482874241135759487919711500997688552733938200153540133563896950071184122904378837080430919685479735055794560531177723462886017698699557577937992572413363325000456107058916209795211242322067065739916433705451116743678690543482436125275398172368392114364395025060120880818934091776721805268518950533430428235959915873678787916757124577186881703791556881093361318041238266070858034255616955267635965290599500569897439437591599324450218528475486042737671132920876741671270871058572047809902206184505615680235297416116950015891974001043605039049028844167751465494923311422469273771505159835656204133297736721728597164255813045422248513298618284467780120495479815414938511499019467679952229460076778340840824949201353016727310281417948648646998253287480356023263945440183988063207332579444902189770986468245948221620530403919901607661875692540418730219324719734093169370595333214482245241139160933155132113081860461201405414581565038153404113879201637930729971133012547331917055849338752040783629501055702088997648825947625312719608786686170142280201832101120370908374430065194557810341821947196375645123506766388524438844771952762194548253512863419715949095787656613886542310910098894255587519645113214558192135485199787437622652288450063982300797338899541540451919212334389941817229403744962490353863517539165575723490430933700865814264019762341910562037191960838682438979915033312488092011204327717177497711021109007133452707889455919863231728660831012807485112839957224609165140920401041446536512796093951561443416292150337854340212834730606939795710326006245005672214561884541213834771627578524679628002016544266107923156470799106842696825581929755944881565661895109595923696444171558919581811221636498640019652420176931325578871097148)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [199944919295826933116353028438511416704022618125832365073763374018099904166944,3367337155829680722555200912418,2535530923371389792445954538531,2060145021258005555851467176996,36454964027177931062310,261158232363391692902644775,30254461931863394761769,27747831922914379166236754385321004,28558900489821163078004112544545838,4090301387899555467252321827888,696981374021534855929304634939154931465275,28558900489821163078004110933933117,1203363411144443282389293368076417704148035,227302996751809671010335813,309517479045548845933935705,3723878398829110705291095981146,2535530924107241687664913038474,1257898213499792208667982183653,74444881401313510439563170597430705382,1862040760769246302469631130856,3783299521305050677263134080233,137750454706969265175051622372359639618893795212525,19148912316904749350100104012774638,309521022117588448206273775,295012730825764712262679792,12488896484581893238355989401732150437700091123,20771663611646397596335467165924596,229723652836768020453735669,227304325025605711818472694,139582773647307166123072249124260756808947792231675,215211524946524076824804604,4364990335613596728830167833987964686400248217827969645829,2535528504486444589916928032006,2535528504485831964019036929287,12008493906012563448923536118922505,2179001769039679858728206482699,267203747914057069894876429,140244263905665686298733594293140700489,85080734083956028926662957468696231259,3237013751871297297848649905123048865056901859394785426852,3800984084627662095449629417604388241300383289355591564723,2265004514635143648297930482963120938237368,88532886271895190056488084442316396071169525970929475474687433798199520919338157336870399]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1834640712778101201882977912609992482002096026367437216777179225705376239139191404927951435840343461634066792959186757245379881169284512000969423152806860756177870582278340404144529059159847225058777431960204806007490525281483208794077891707874893543627623184206880826835844656689604773420372677853713475335632037274405886124300887747088820065589539418946839024402814698024742417514927526429779560598451801173809125329818982368329673438149316188525975494688376642042822127428433095188848597184808612028344606511836008721721158809827219010019693005605816127259765232970216942277149642950339232820217330879595036928523733867050076888099850849249166727701984589566322884604210324038759637368403716399908595026940965409017656542533724655888971714127165507099458702253749916543855677442151743325085506526849699617651985764907475296321105377046553209772357354939570640070210449202885121136957780023060598467949274056494327778415786005020009385685595523116947904135163879995899262611473776247691653014289566586024942667469498203161037195533248567838532464562781387010759738124971805880819734475245607958756012158243660887318788938086623166749111808746086573870759872054891661911454547025689090506378363237619570404179355553179408748532593607348731399703398655595995289969147725027689267288899279793539508801983196258401078624935298386921282525684186194948939581202069320564541211855360522603988796812519730650789412231429149594413426409096659410238335734267212764554174308190276533227667396421795961841254473289063592986007521779953008288475180379176856059505905321072486284733819782769800159006571155743981333439767368967104565169903708986521949915693320149035102573272146712121454546880578054428936341045498664122828530559935893850455796708837968880357672459864299060813391313871526028757845313463349136207046837903084679501391292532214208532887635250522087756380084081292563206702905386148227953958310370232536759335551887326676000201928582195318278998064248855198202307156514867577870657383861477557167574387937881530536599364171926206074664164474722955869346042800509751503046665536465332776271797380249786220884883271316080508982635170394392268642997847184369261919883998251728206710499324688364089713901431198110128357625596528772825251452770353779133622634056363724686267122228714758251818472836150501612764103137869428678438938627287739451376210189670568393276129571293333929598212281154019213241450602195388041392193434676718478002863728512029422535883149490408068661998153102892735870332969429001897560505888205754056908209623775005025375860057678563127744742512038994501944725425635381928674876685787860088145149301044542521773280451873680411806783699643923564165049093872844737539449479779117765177859735340311090194127302349427466596636941681430679188275770219450049667421279392675754813986305760584582567313434009432453953491261873891478613437994657325235383855129628398563656558000810436326850680)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [178940502614072778361290443,11419184925000570179506708031067646754269445967,285334240286808576361906000,18743006656268116523824427928141651,215211524946524076824608602,3763492480381300654491941322588,227304324917462142935252830,4305947072536493919,309521022045592425207644000,4169488446050004713983294324578,23192240448983223952952221629822459090911738781917003187195618170734744927284884848485,20771663611646398244932978344476556,2149291208982562845188321853326,374185345663075716485790738209392785359698044358410234,223676071773181737152856059,1053684230976997821840160498669026543675163188931379198,2535586537500866839592181186559]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1074532978375794497932010910876502257734525732105077430714646314668475197084008720665674736001827048332261190921077472828461308160101143358573238439834809656075698643352527016922941789790010491866698029475687805282995524772901211738938664060351616183425337394320075823129942173418104287765589522708397452019177511087526482318844888994765266255523061348696655942381980631404008491542153676838890535602450611514416401849758899052485445151552759648497225814284788210417303364976967906890796972242343801328249309133335836242086435535503822819386437499300620662895634813018822144919538821169610225464561023517297203897014165931054061094329104333111326843553142444661047918928619363860193037539629370838107265491741717528180946254497133440949700143566194361953366067032557212785668930679095435674197510808437938634318839420888715659479426489155243090294512952712717083829305155083771351891609443354368960048903062010438318390803063011744044772620899212268769883126671699588993302629563009533331344020164671502662372418555686162541738674325574932137061520629493867326233973063466407748462272024659311232193112521636116795642357154030464692258503234834801860769081425211388654628104575173190013496605116459049440802116143210677843460875657417496361609717215568613704478689924323288690120872165738794409436795246937452288129557261152460861993150355751422495701012274097603025707881517311217071047661501594092716069108598101120204751196121183629576765256211195542362507054491857257812366450436760918426588323120213768192599746969401204878218315523278053458314425402334759319041747430567043247725353851415255923691066146868570754041222158185964599424461448231678426030581323805793552680109975702479358462101309554216263754582060471580366423784404677344824509286697684538716198813066996604255272887791250658500513122296196561485732476901868247904275002389052212307830479593298652063412932453817552333092558707019662752624212635283421132502652370634884273192661751149348631746138748416929173905410009266797266830459248997854552494027285870950845813735855003443075978727275887318635666554989373698141750940819550430492702772059344402711130062855287431777189666639292887080899995361591383768901478650720621915630241213661231844079028843048859172972200681751019650764773100115257655146305266480594142225862552766135263754931479169932855642625836745676877419361155509711950913650868937142916214641771138726330002410246435593384488033034195366515820107915340159297095627720558255078072792287935591223677478506145609725324724861321299029541738371992487477171241825284498556172468133967160133210332552062307186953156525496304348696305541386727841517016680057395932577503471236989040544077259366965119810704810907587446938977827320108039336059808047995617542409900296169613245539647956732820624007558419247485021867890953681670544693109064160250578393564)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [85080896402660028639841881043818790917,1366659066207492733503746379583384257019914,297427631382437072156180492,40926506364569425647421034024332327779313356554258,30505962323187913631267886192148501,1214212565989171578701367990889923564486679,143571390723706983691033610798794293285,2476107376105762890976389382264,2476175091301586310109243392121,3585247971820224635,303463109778391991545774214,278081128271184132114956434,2535598632218290407782499500283,3496253383621626832231899873654,696982703249649489134168797501668012835192,696982703249649489134168797521465664586105,250273620558495683493511549,309521906696472113339318674,213998909291661968471900563,302263924560206647998693781,2416724941175538743136236749259,371192190309822027309066173043766632690007534654112208,19482031767178800021974,227297536119247087384543704,12576401373706770079071150592115166,5709682305686148469074583464610962567828619746,297431911243254758980141541,1465890275757773586184419426790,2535530924109241540995827778023,15416493375809273989673173392966120,1862006906713001397262152909289,1897334819228996599729710191054682845206474550114853265404226990898284680192999931,170089510469538698451714828871527985722294636170821411031397545880951865623039]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 403418257867334872592444767382362611124022935985503722581949999047838570528272070969911328206129262030120633920960216018274914059074820597886651256195734029133148429384558607199683120994076326094688782414648533628510494738323277404959261114964711957242625455432459351890568247216269659992823330198040861085730731060379229882681161753750870417587072048642560468340700859200851191928259183334031325165473251280546993110694321862940988619302082418473417869314438128514496078917489506264239147880291467184086232803428358437285389464808811279801158051867759623404062178488005255035233675136044584329483334393302048324399462050910444658856365568559865760885995908314299421440142419214382610382995676689194817397641085883573073179180127535777077534780634890320150595042666327512607815750887008390285125812520501559059942682378040063339780823761156673914863614794118567630386383678430603911471185541700277925604780048808502900904658502853502119972657196889454345547716064059034550545267841659428344383708592248997434550175748405010681656782868519974179501472814092923291653320561548243462368341465752956711800570338710619014245656650590903085233055772549485206147840787021043483226894367747150937167816766019496779428579095544737590601671901314629973578960568377417324590749884640566478600890909565166179915900217749366690123620028862063019131153898996690676913537741468967473527169451500524201079076521896489138320771382971310294788367493126253621156648358350586259986127948225641043335091374024022776328692321985233266244666098957544115713346203177251952585146895332739633328115114870174564976713371519826719296573570453056248365817255415187163902332823801166732464839782752762258783394904554151763923477667855311007940694341127075913287277267160679687116251987482150576048680371043159669010699961512734538617561796143476689910712466298312878494138857587590968541411141729534033371434149092582537686366408950735681689638656644386923666602152173859923472600509249129028235683797047038146000660657516918234464608260290056286904723897009264090337169676263546743045535548764881095688841531197546522104895673231613408794114821129281100187738987155463083498959850703997339431469228228961534904025011247603014914028723539611312403362734273553373514775152779880501474287397185766655210009856418221534823544397654459287250183687176860024132157159353554476035237152712384898940086432112014005428366637881267216081257760026943014966991006510595039053107665753300753596093739021241845779221071139749400342079988283443753886031872762026861528934048783860886937150698679291499764712222827944855967168213632053549953153814052950112538170778496340120754008924609450342298144987296845413927501949372687307287444280877615369848919500149690290451275529430094749713238732842350533603045935688224875100955658465937068343727947090797396105006570863018946424850611830853252559198180593906331807427748663452222428028769341925464954104282451494668576390036333350534102798915509599893512498)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [101555229588330609163977318,383170293469286284650026680444930552832836030652039890,85080734133473633745173506402570388260,335269940138596293705094982420485486925513599132025753,2139414284444898456829077341096,7552587041078631741394681976002097376522845734162364187592,24307684450777439363686822077857435124533821978194496903889919]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 19476536849017502248661041776859281775756074342849871677186854556509591128904128828147161217231447926294938829126126436826225103980597496057979392847835200681824978313496258777472140958464467030002676290455378739076079107143833507484833437943280163741508602225114325581864256898164252363566493973570950094274523898440713456219748925742916700893133760940145954546280437092544293932598874258670249403468504052008875445624374828950836964545252446748912157682583018743093885851750701833017487958923910429917865341393060506344106815388818557610701440594361119047357674787276560716414947441821728419269428077781773467823424587665454905904452938637558229445221806796326580771655322449025175786870602703083456273497530374782988920156457344861309296951944697267190100275944247135674250470815860726952162980255774059240622121732578474386086795956617505335674040045600910941460302330521051949248376679886658251569180977949991958862106447904553127409996947635724926775964751267015957013871602471718559957519499572454901623194245295608412040214622621927139173973408489178822540581164560459729580535558431326954414660854649880671019909797334009507657314138361376928875733762628820464709896481528342173227947428927730307626639457402136112811577869713135739998868947827658928080992534700804883439271645031734091460532646234459284080689602635866349054851491560153991368111397388191033824438603907786098918318329639235163864866474012013389552483651374118066752753312783651517892646154537012377264854410328811579567973701094295642295921014381243166639721822755357936556673154092623609835813624941263164762060690423461753593722556346470361732398208873984387916233024642764387840200277474157373197470533563974191785188291041944381583755840473095217794057600452876206250723835752911175460011393551563522881813299218580747636665172742912818338250881268779333891451781312070878766529601439489663907632217796133821237851464782560847575479062716724196422382186827500753169332171893704761628821138760344490064770133008078829516784305562871183973359175961186541676110959720325599109138235207247410870824018074332473856154435889967490353154766715676373669480234258896478094088990214778428969734379186750767986015433485245255311420633529371979682572018178837626833170401137699483118025893447068565171080883227024197853582627197411272455053679223870433024035746390935000895898177762007608192585658889069858381106057409838273649874717124855679677888208256526351451753792448205892580080576840233764927884869905052016478105135360740650559733485747394280851661689187145087650251916818374934535432419850020909736748852920592725339695860149213997673504219090618034869835933070081389652867032295277334776501823165867478905158406771879741920769032137707391063368876009267005640)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [609852470711388238043874373046138628031489,362212724250060959779622733431557789817241485110068497,25312216923787500733853759857052176205507671139232347350025490,2746531358749944488205557862610784757422757358506340697401,1862077030608663110708699841851,295009779274655323624326460,309516889110017677432472905,261155132914114527249057098,222460947289092198444582219,210647082922017225562496450054057296772672609819876127851936138729,696982703574168036743981425088598362342892,1862074615857860480610784921069,4610189619593797309952199652236433793574884205041767958010,78929028352384656366609167801739552487929704662527]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 776268531290555715960986505937369844427756891094359710522838571049172129269553251488079365282275685775702286340138346296067579880990760051709073166409448768364629837782129452094604155811881926862291997421490668122765871575163222629668491972011565999263889989503483416688733921666261780526121488603392035495069018213422044412119218428106280675837227445920552876586057267971108748054600646653076022803125676036341680683265401327272829449587063119346812736925312202541461764022647096669107704009999111780690551944694464696038828420732004078483483260926942373339620620529804334258931596291999422906448424673478857820219402192678845729347438272693348670778926734654073952537333058813027959165522479874395044769483363447830304478421530958422344478751304851018866369998182941967192166974234394650192811321582090125376844481108787709505473523877763553733602161781996575823377373326261751569144247261802801294338067195194644494625832772983055398475528747477159983563074555462782645909457405853988823143200491396329915094841231922560343362125395201745135584180345944336892396559168517832512081992022383875091302684823911372572597457468587481152982130019136244139749299449623632978153222721879944106131570317851814209230030811125895140771294243483476788826833316633951934996069450453536926193854300510987809202815206449183843534841754599388450477939480386393717705503979826068591238421587317400527865616161752162370746259607243821773153444925600533814954061307568743445446368083270203082340438493052646003570520512986851601831206129223787882757340633413307469476879659734568210689976465480788709802493161281198091905554565921203683939687122786614541309853876552724807494538044129283183564911601213856399516453579687325126769152982938973401993820728094567902169364314248814265575061939939209612615440332644679303287051081403557787697001565241940592703272393368950884314392732821119936538044395508458291271826544536249919133348986969273539100795478821125483409123602649203044876939116434628282581834773941937256425777770420863411192060893060083189041687937637861742529649236715151100807727614037398443425990355323120523162823584621493226211282517516535165080422774586213664019008832344351584486141952742440593253479182626950078803754506988789721642936685998693424523135671846255145035998327478163004761963459756933082520444842973306719379883771542090885650767470138197281789483430803692739749575008622567666813365639395498198863396198984710827088106114191190078486014767275095202234636559734425125397994866450347492399563609820579756753489778151380693777303123262930199658062854378805283219094496603201360632937567732502768462072787680460870555821186540007104777742314078215536189292488311335081747342499685673711140572046994021160525326888224883786232463071715504263496562089051193104240974993277128534720585)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [25914941313977518867638132018291052692195662785319327981028889,57850827002560726189597,3783299521305122719465619834405,28558900489821163060016111441397379,28558900489821163078034907997390470,27155877354625513440906,696981373615817339210677008224256149931694,40926506364569425404002405801127282344153500272428,1725642297266891000474895211241333735605039092685409811742194143774531,85080733846266708632088552369308714830,1862084287411306759111644628816,1725642297266891000474895211241330412535049630395727552224543442913108,28558900526089675608296515554821973,1862084287410189730055487113047,1109311555025278220383695128416,70908887734288158424997393273250282407189870253636449844250471,1833487023060734093317688434024175868199111846230644957764408157063089,1749101037607381629250070761902004829198409241497183758974512288396743688325613511,1356943079636563424587593697237,213513310133487567787137399479047642097613174416132394962336882569467996325882,6275020129540152657124129701613661787070896334661729022212307370636164114374808957565175595452415]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1381242195659796121378953034235045009305535682468693989897218540127724181137267811637641454339244962088536118299406287669830418146243172581891860785755664381184631861030287579811538542277196368439017622574755020268471599073190584311387491077837327868162141932204074811529845215841123954568591050946667697275022629202691241075687693802700789454080764968327851709482728279407592631855583228694205842971676471462577154086742126169145292600190588760719251795529475258245327330848225217803386704019012181230505005503154951439455625852891113741427716166009895993832785403400390754256507513200425355755428246470042080546658307940439904032510859279655184033890454816012142315535183600862286360510379677873929797775835551017529017442159904370013478157757373441232245540274188620517378131283347110530672087575036076731298420960964178178325885896376345391193238256443608453586401538977912954309242817204841122529757414590493309261079791849208842695678267089080615390710753137948681518998279782608274400457724677991814806341069506783124072568034203457225549675883453094998004520350135823262507735624251143673719696020174073405515983906663718180115604590874621221757811914235780138636353926171902165920832520113440888925667347184320391122183207160757706258721638368441850958165241357656788514023219630129420969513132066308538594708242879809077593414763622328436489321961322157481464984498806958448370884042665557632541802698582883706339530527851205642772339076804431073415817761584322439639931151675000338459356613238145203327174878963311689363716895631413800179774447156114341147676067384640517440947178532851285039381745672122430919706391384507995383494378876154573771209697731640961018750681263667030170819800401611289209708225086904981785017308706631065485460289164982245136209661658286924076134069955895333693845484204772854071250601978593471264113562094014829426250015586783040029361780092661016949931100708818882093984159830874241594678314119054399577158698107781804096131680010853101840815469442304946150295539733519052425305432431437731942893962822975032158849033553747227930374869978880335018257080037747204542246434542835858844072319940518336558597599175023018906669029479320359870954011731533233337442996316914909861252764961916201525982665764162066784686748519389120335721701681824037481516208970039891940605160566413943209348218302752547996948740664876957830777161838054767805068857174875404491476092880643737346592539245783857933747616354733117542125661359112734106659610210610754006159874195176414728415158065594652755574294190750589192847720356407415344077722065149966653930699318767414480344211591190736254975992703621968036382640725644195200472199642392041971707695197955115260876503517026141647781263795226745418940434993804761282637285379034262675974427948868184837243663561187020032196359355226514343481802526486801973040252)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [210649694490587280331408106840982391786025497886029049362660116587,1881862310573683169057360005229,81488440516912331826547758967668107009205654571122,282921554708838226303338611,309521907597407550073161844,3387273556539072474077889087607,27747218061667197405304,20771505126306263556753721259870331,309521317247553995839916157,1393963412008169172878099115097922611333249,658863765047480833564429114803056401860739,2436547709794907636436384303236,27586226269962689858565979925825672,309521317193286483294439562,2535596206102581891103826200715,2535603468218554270910697523340,2198774960039219646396269217934,20771663597138697861373962836723861,34536322565486463109271,309521907597427358463641752,170159196122080137613480484889288034459,74901997726,103975590020780489202354336,178940502614059584221759650,20771663611641675229852597520713891,28558900526089675536221329330587813,2535598632220308038011507198118,1143432118660357444349727765742275932859284320897419431,3387157494051966757516339890344,144231542195280534395630971005241444530,17606389428134830858890051387443380,36454765969963087644854,2476148492572930182280358283447,2179035620733156281831045220537,866419994675387,309521317301526822622415036,9679155044045136116434819746128889754409289926,20771544757308350255089959535921353,10142403245063541571758180453599436,2535598628086219735279078099152,28558900518836120690575755157489873,20771544740387521481586836091717843,3486193907448872413047189719252,2139382849275256179978232547543,261155132914114519732603096,19482031696802539784409,17525824290380499710075414828861659,17526081796417994928203347501467870,128621778704027924550415979180253996353027427846371,2925359925763194019254080942364497675037730988590322752706905654216945,1366659066207492733503746379576787187255538,80390975743246777753177999137328467432368438331636,696981373615817339214071695524770775615733,253901430926938898808391927,9367750238351931961673881515684724932446988650798666107132,1257898213499503969488221260030,2535569614457565370476894111999,5149659200424448403741230920019065435413631034468834390040587161651462,114737691882038942499511123993601401563862595946762,653416589369880486109206086402423449536779,17039163276476479889332722964336480395108305164,281710119789571284071139597,3367337155829680722554127010062,19960030355466986186761991059458323,2535528504486714880661361871124,2535598623364970281461831846165,34388009956585592342807,3783299521305050683860203850009,10660888785588778901054776067967741510870911260,170159196122078928687156436324649290017,3451230286053315031204413055474699049332314790229761836101130716203339,3451240164504418286475506887108549210007685504384418944251939338340707,37782931523471180515698,1039986664816476110624374850135957003094402,147559723748140028630487319772477278598,696981374021416008849682349984063517510024,28558900489821163078034898870520201,940938405446855746217008318858,684572081108208568359117673877405845119886013754942778170982320541,5709671416650406979207696902906889940396296612,18824235340775347997534425465768363,143565711104263889972254783546767985072,265995558306801545015478707,2416724952245134518003498764724,19797771170528532677318195191368118,19797771156016109621097509833820600,571738715348875716889069451547828700104481773216778684,17525824338735171113240961443449290,17526081856871222749514195301321163,696981374021416008845697781199944704379343,11151712112845340789462122867077162191831747026,19797771156017880778713777266510291,2139382852374705366970240092628,85080409327713050205361769213288434133,261155132445660990427253208,295005647204031174551423449,261158970233154638063094235,20771366353693719840076122569886183,309521021757291680311757288,309521021180690184077527529,20771326816993160454655685795006960,2139382853850444818098602658291,295012141034357510748785141,2139382852079053137811956058617,261145687928841642823141882,3763491271455481050865130686971,3549230175824267772,309519841453951931620280829,2535603467921640862318437747199]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 501576926347034705356776917217074455084943518660987234705272746708424229949661550914928839975994504304738481657561779919437252313312937059241522763895576434883352549100386097757860908109773931932842273484800469885881387357840531052363572689424087937028250382307109472614384510357466164478572887777955567276418061438395722444492684260121442872123571237296252765884222201953647103073321432126718361309713921901114055107422462251101185799927358929600041671336416326496616791115750748763233482983569121967512365928904809706954429055997935555999567576542558330836532663181221652872217932007074527390781225137291263360053183388430253453637883984346640667230257827653637246255406794668336018115135542784675472328438009942458641412514580440089479526068611880607282497139014935132057563873253718698869223901904149309972486486984000193284978485833803295115915426025213413391296250553158568284403791919338087337291047495789665932818527692996032251641398366562892254719506485220159900313214649851207085179525881878166231866549572633578407959538871696436312796581964736046247582517144926598216933959189314383907434818179561876387318837586072653283087057252363438872129122769129765811525099413587761987563730022591475689621643825996459373084097854009402032022503010999499490107170421593156177106915234796160263748809424238896717794720598072008720030916027085477051721538435276762449630290677970813882442533029032276483423984821577168349000884761925577412510467235660735668999679577722738552356194620492837328421790090406282080407812281988338195546935455468992658568947805118613371430708917231421682578028594018104233688150748888662418277664597837989569099363549556817533475225716548518066268077087871561714827875681579361615927621797965127405961843554931381905816175365101267587437931496209924731161699510112142946510214483071184913213641480433178905928448396959091261705306244028497717027917853636424539857216545915745169132378676347358623609253015291387573143863228285394634737065514156649789026312823687706921931902464447388364258686043175115614594560662487538196107934546951817657150487718396180443735099768064232587705912109786241261960316880137193456170092135970188839822434205418373858980862025759527060841370528796196200154900937854418311261342439007102007153840918723796416623883671877272772129336946091033878103417080196000238636979183375134325262928954782314608156802136366231503218156366394775019925804883083503687834842978618757595179982623988803161393724843623292492550616089754086723798833451456813382697773007466744260329965578493042003121216252392824585596081667355578985805703894009211336141199547748487057213411928656277990079952347414186526266385643543248439254863227044122413157604006019110472237320144740989078971068379108727576921495925555787309145087913200372026668886870489930610505108409627914664753940245657631862328226033532125058802758027904488866806980068585564654375355553683423111463553241412049087857130243239015352756053282812357737963509212573730491412366030224332193462136597198243417175823778188755730807804240283528298882155627721167548767542879494020608681670023913903079136273082033489645519333647008543453770642339800235755296044574203798702678265634793)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [18596551996449538066946,2535596196657632726184479246852,34536232504480978455049,2179001765497544787788338055691,32468539656637070854670,309520136421534974927129103,19481311094466365245968,2060145022143449258196996737553,20771534832029731627527569276619285,170161468306633891232992272972762728982,102314928117172765154336683786472114406683960822296,2535603467922793871796862077465,309521021829408666232441370,2416697142818636353835506485787,20771534851374907582130056791607838,11419310148911515955226479741719239709822765604,2535528504486444453575875578405,17525824338742845138919611322616361,3109858921119466429900986960426,1176098281302011950540724218778245938104876,20284588605422479766244762825148974,309521022099644417903708720,170160981271278016495393566037111687734,2060182498991701489093278452279,261145687928903215474297404,113022126653,34536322565478410046014,170161143213603510025399855116448647745,1181543464516763031997564790421944282171986,268409573888073338362645080,2416721324433108794108999125599,454574999820965605759797856,9244779440161534910760419624682398889352559214151657867885,6302358065398380747788847981462787703270875671105916291710,957874756465781101858724820616612526772784206997015180,85080896155065975563353879781588355730,28272869511441917978290598187580450916849927391522347451731055475730205347,3783299521305050712449117702820,25111374188182318945286945406840015464836986287915986397350573,421293561427583607262889794046339829600401280715092932006366956207,613532320287408,696978713618273499355357021874203723975345,85080896363042316620249683705732287154,388078766485388219376093877,28041825482103433349816,2535603468218554270909085993657,15701118573208193702105767635496302538034006717,261146278386880553826667198,265995560090341356329388736,261146278008532001342769859,9087618921352024595151562152757978,1339494962966751908276563427338598570969831,2297877862733449157974850947817,14005837207231804223877463574611881584445311724,261146278368855160199465709,2139339323665582931502223379183,6866346351972768839476850896023021729844276401777173744373,2535569614163210270363828636423,93546720629981966760006938847089824081539987688207,85080409565402373894641550811883784977,253309110637185890367214930705849329253811825115324487478324609116676871867165,11419342834629717435670828586998769538481212194,16714448743360997212434284463803171,175077207980393006250886291346253088352203083596138336193564606656235455355048069830298423,3404862069740555066,3404994014357113661,4305962470803557182,3163444981692857679374095905276033327629231152362502409023,2972677039846902592,319167042423459687065504577,31879288692395890232131,265994672646913230212188996,28927161102461859154757,295012729708867590521506630,27156814112127991040839,32469494366986883976008,261147016094469927641074507,34241048387993196055372,120906750159906395529333584,265983899748374183834045265,14758908595999746706263,36012007788691680152408,37783183533699854125913,9812937739823211856391623902350846428531215194,37782895303323702414171,17710892081741086608220,295006827147074182463671133,295010368921936332549573471,261158970233192013135498080,3723874771755891354516119669601,454574852319145377717308258,411052636684676875802004323,1465880603761299249136173468516,1881881654272096603468232805224,411052636774753270959328105,265981981647278481251650415,302267466641313578116729712,297431761831604795537116017,309521317301383885305695090,261158970269229623964289907,253896560373899528607058804,227304325025471571130567541,1822460527368811834259684084598,2535513989996182022297066818423,2476039666224727578467227290489,268403669200385184256379770,261149819783396355015101307,413471373767621662277946236,309521315283707463119883133,222464193916022786269399934,1822397661159147686981005757311,3723985993964836027870440344448,3367348036899945031578893306753,2535603467923406563660082727810,1257898213499540007081870248835,2436527156283483226676721896324,3763488853161210035821708495749,2812711000025158366473415707526,2535598628087192530390775516039,1267801729533547841065360968584,69062241783883619232238259462271632573822317185933,3367459261470054914375728941966,2139310312397661472357356456847,2139414281789306021509197712272,28559781940611000341638938524404625,10385792160306327950535919768587154,9817835173803248191738478056164243,23123214749892437849155330336508820,26043812374326155910078478030621589,28558890586300848794992708804332438,15497494193489716553466154861611927,27748544975167638985794910595894168,22717893338930337202840706654817177,20771386279225018552927245278464924,20771604146999492466574563649801117,30831451421832417063107173733518238,15497008931874649060930056977271711,35049202246809978369700637818112928,26043852017422370636793523790072737,85080734133473633892225028234083617698,17525953113526168670173089348996003,85080409565396324542186070927821392804,146889511369403379688679748809947761573,2047223800130499284337253994523660445862822,658863766020897815031573492289668890807207,84415389731118311823644582324145376168,80425758533430589018134332803845344169,148219307371725046228104183661603015594,85080733846231645060448787113307687851,249922448552422044208484159472370600876,126951497169946143606652629514202172333,85080896155065975120127592458498132910,166828499292906827820281540474875923375,85080734083962077540762162490191432624,12489457272583550074175723276909861153400474545,1176138825676867330785133067982715604192186,1181524187789909565274829165110598243503035,5002451608469663779179195523092609978553611045837015403452,374185345663075722468046955315514946222220360211155902,609852470711388242881348755143699003427775,36963498580726738676018247295263484552235436530866466733870040,263311665475276307769165094305428677901582253932111429502966877148,421281308524960206924202446239148061223231141524700860903435193339,19797493790952847626102776651992063]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 633646356068854501486417943038022127702078518859178318274962223450124547366143281288041105859147416922996469786174217644299253174798322337464036337432540745032984443991872347862756013704435730392259594393080884194604040892324559504706563498495195115524281394901375018999352980162316455739511920121883380226853254001310006533091096211146425112667747962946772082091392308463991886158256730753818419461004105815591136153412853685200045143376201498592937968954413046729058965626516113319466402231024320974470100066869504712091029546099820800787038010095931470294752500814664428874993381542763393999851355882556090190502259751570800036834617604247865476994457888076434213985056822034665028125832182593490780806122308382040486543855424209037137162349447798034167614634633409811783999495427790177892337481190359993615259986832246128403392065081682428111906650632536613319217179534978176758813779921981561465578959099239973692770120607971045831975817151097755627958946389263138903238748358447312360922407074151383058265228347247680846054765300166626229343816823887819829826728889629141164948758664770662282395718860542815450218720538517892773019408897150308201920050879819064206865364331993734825818220266426888174989909598855675931997287201625919127513643878912225767700122980054614509569592131231524173874422629777410032211292845537960064847741705359451976465978448574934898555099351911058335259382933906459558488985240592941336924972552105131913260872677723300886369095316716290259100179090581902928100082124538492337504566341051351021780431343573183945599610774043750726842411985182625109882152163368890360609678900374537402029730675437960541066439478694588776023008354834118702854269226518169203947531120768824797440159796918119130099737725523012701830413693496053868962364883490918872484927136875759858556979342363837616927459119711354384118357589972507866286512601312685459177680067836525337467901585467634569429728084909271330742887838845607729552611511971348348917520641231543692348433515589894825617229840042413253406319442921281671702885086183522647565188442864524940567442174329467734609728185157365602594493585817942525726227729092788899244584205723768400196593653986050386466885886077543738735517762245489012910921539651263856594574809421769091183205367130604896995925647111992630246214428347109202551076795029744102786381131715344529853716956790571499874008475073481849598029563983297263015686523978538522492403797752620196145450621983462880944217007619797919031108752666903637202649457547820024716049062454709289914043422313597023720276667284128717239356241736261978357858903603800004429598214038168331494263808810684359245741507112413002035317099488578079147978648804662122547572160484129040918159358377226850594634828542485868138797363865923832669861077215771167130751288455930695835842114143731571011811026767078749453691561462502418285567930564855120511599961851700687165815625751058359304493902420438099090981072389549631845622950871616300979061663378895807261445248236374858296106039173377457499159775216927163976677837733287497191970557605079092023591542227197514105147510133649652695449239433927507654874049661870638624673686751245625047365773029087187200250383678796355513328699803793381621164032440882712424497882998958573391653059536827115878586659315131921162545439350584984896801747317722010531774549395500506219127597073708789427285123222007521594270169294595833188412698469787266697139790325300586806546392311118311481846732558762564464)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2416686253778369719483894221824,855424878398466,18093157356311082485670206654696456,59621714433636843146249,111947926538,873017064442891,881813157465101,31878153758902320122894,24942664259386165578767,265982719535091023790263313,186196418318654434160692242,21842746636452204694550,379621450313938518376631319,78930455431269390651095189229258593047624800619547,2476146051696853665834601434143,261155133040171328833473569,297410510623926146120338467,222456519457936985014422565,222464193483615634893589543,286547592640418585009409065,2979411472317904168339797732229960110969616829394271884832813225528363,2535582907033158461037272189997,1267796893830773849479407356975,2149217459489114976323237366833,186766919199930102154062224684907023410,20771366446786321243175550312139828,249919852403992775761147759165726051382,10142353727461674522191672728603704,10385792160306032874743317551565882,14136461715668630893013797580857002564318162091669794393585796653831867451,1203382021391119100291639982768276772768833,2535598632218290407786259172418,34805872744225563285568462200425539,10304424831359697510227923646303300,295005056259649692946287686,27666464563740175296339029747747911,10973219020360998240373470658198802275475704907,64284387733541290009522179305273311974866540075550400120507470,297428516934245581159386191,295010369642650810051087448,309521317301386068491062367,294996496538027540818054240,20771049508738785756103596741282963,162183341349698050092445177477407362198,155538499742175933069696183466681715864,295005647204031172940549293,2535530922338083682834225450185,2535528504485291532071268732227,3387157493904302706545837002056,149923331644471053466881414,2535528504485832034396907982215,184316599499692914767862054240149165186541950946028192154018827683,199128551020765795958511019875357154642923751833382084034005749177,170161143659307871615044882826491809210,2547899276645235153512627843273779266138508121362729419983294042656243,20771604154251276929176833787710967,393322597826874771896391664428495610871296721526194507300893150719]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 3618066989653426051290549411521757189865059796947516834409974281359409945319368016635059781321673138775721635924941638658761032540612547952646121191578855969738188247221089721806807874866269717052034764250285277685840866339169874003253409362687750779241037594842397874627923717713997064310378189925837274888540973408224972734943404920426463680322696430619192240149839336779186502115873190794573438714220576022699236010856940858165336062983353698057008761556834266127731037531323420748096243674850000357037424042872343449726920557398598018790535130344241178556102112852179408583136580598506383714564263109893783849506806069346317465600955294200309166769878133981789285630808482757639275745924146335614285887966135262664243595361526739398112297559153403338794373334363380940462515481609297779041357286574056531915844795016027569232679872447916863985624510490297031230925363985549233289258607725310726317458635308812109146383792933935620942036827087562940720950121779046562914662334817511124818184070286417074766819976406065822826236161655782385174240413466734868878519071834436456246528060714421527074749308945473411618554661677263160897420693162407638367532301906615573634117785451704180486979814566088213961079330084283883948791423691404074568100937546398479965867827291014963841916819218199793378489797829501627443128558075123580005394998548379200922801125798953700789002392023050139736026673132294637283882718966656152523392261732028025255902254695462929881310033929314444469301713050501389781233357395301288182435418051076535203642485632386211627789775562704814587945148900047104618043915044050305242248149315007612001525923709724673583117647689091195181808044501984544286467664655192649955029945947158372293887215850066378168697597454282644250589762057132969950842212832271486165148181414077241911072555943351954546304479275049100297288761454705896164462520588944323165763734738623036150568877730065818561133840013228985694920294760568841269805965756854907553496249287359238041158438097815943778553205775840315488411504590830733824499876426175378338709039376795042681248245882821495039127004647565672601636373716212707676716255107707962205568068403684839252198299269182310309849430170576906904159973923286681361369063833717104308048614734039878140129221930078991665665301041715095774025708465119580737326591374309358132744977638625272101355309709025580820926486947492364964425016157662088274674381128980604598139931259147031991376726521742016427446279360155004197568086876356119109783360930269984996784216574914519019306750389242653713458194644297815196713559933750128948703780113036225894441868732304310386596890592829473302569777121992483317155986195413355172241612396429224579581910287823432704741243304761810901840320121744672304360077708850539407014394293377658249970002496203788210518733611712333494987021781049096437987177558133615481818376177571086315312405014397181330083191105746658309772470709119455647814978399727569786987047754516471143667328495278076929677594780244076)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [22499584899864857759748785917743540012712091718920568824057395,1344958095141238919487567035523473047604831,309517479477894426268159589,9946829341247988720058309941968798556655374047,24307684450777074701966671913398638594827404930541238561984440,20771604154241683505321800661094333,294999743326995349807452095,2139311517338515957516159864768,22499584899864857759705227116321668319557033961555181932302276,166172404917324255171428442548179718088,200851200603291962518702386531847078094716411397843115375690872366322206298081,20771485302336689307704715984130018,1897336631572804681626759608571521105077539353453392762494886166993359171530412012,2060145016977928484033164496877,60427073763671857031750746720203346303179014143612922953137509138643640347220007807274919278374473721,11419310147574498602906571063192827898444435455]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 25029321459512499149002333073880383744966354548042438506304045777845659659701538730298549036273009161813123385595659241397672324619671638776243487977225069562565310048106579187640152875499782836609308476719793493143061833423356540341394931681026343567113242725029956839189366941924831021709951557458657140664615646678841033321564653448675448440484692034353115827836299897051059762948505751924305523565773542086468246548494190259469776368362722739672326310868453951816806661099746354362751230634276125386074540445188876508006557125513376424378890880680716840468143360876375617295851271235403877597765957626230251158135716961738309788073048939674728136720794119399635119071623630924138828876151888931296917939086592973145906655885412243194616025495093486035214128701608952400985385724474749944417582172862498726220138366835821731113962101753386976325252073944893076352890044013547465570066093577591223331971695908955644271382835897890252643916142422717461814457067054257698972796189636629487576484459227089768977629449267467424773850953617903515156634561005493535856300440151264957062677472279689537838157103638683742601567941096736461011929894683991450266376901310968848430844909594688829437956832018226079312752946317464234314169849035645054508532631311798606047803885354855913706015059260766977427151398772481203079665854109716377396741114217888422483583550962673606473233292501236520600828090230614256547851680896753513113105525329635867507259720890755470083164284111992951700947656216974874245363697828744360546816452260000475664021008219827311557880284459188645723460417419492313686229252623031267915764331370025872893688078693112891614765235209428695809982644357602606639211839501892440420386907418450794132031601750281335019565958664993575285526684381053658452983882859952620758288066488910635998749941941592930186860685027585609189547121156247642304813765628599547898345259522606368464715270140518320640188466977318145443457465726787087933388739728925724036607845838322981841428770837578068263475540583878848788770841217245093103477025041770091584119022528295339788051813652344599677863722466464745994954229771251185322572191088027956660908937367392422024517557076494968925556746994180722304643924220923974539967083764806611325504618793895746970307015816830156576072476797528965645906304077457865537274823401492255126060075820563753158946032120871613505613435550730363356467747582175564133746696413867595644934603867521296252862607159208657686103385779937720034224273845704869448529181871727642109121927481902211367579843053749555120158115963128637146989563826246977613560325406669223510878727375375694366447912973708307355803328832840222570433465355172089668926284180196413237314319107250139856436065870404047201890764418966318468641803827625450475644009727964023820385013628833455260292537876)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [162183340676215143111669282402397376524,2746531359846784394495266738554231679084649576496928051380,294999743092821363323719896,2476109802223597269421936038125,46408252716072062080319375641638059791135080894703,421274277827701648976293247211706659132138012261317830096177254804,1238086333625235969100424728983,2535453542820622310416709996955,84416120086069619604328332739973501359,33832327020620519832999479015526834,421292757934005623575526145091260095474803453723524201038127485393,11419321055227220538473621234196741818489295323,8544942324669500063052551578657306050732434351571248858054060741875384101316170065791468230332927]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2738771725032098157534644292609450029027665300016920398507037014539197728561216092859514374028720320985351716459275355084512027711316210245849502913107900631128624262901097278111070070250365666581878285567334859090302016849955685538472481832969609249598413696673028095685331240487343022763619589424365126429644628284106380818758694115271934054687429330479926124880933674924309100009111124060417252749816715244684427316240447193809559485123502091117853811418467724000590520601251927652445077782432403662690192723770100916625244862720721709429232105294961730889986710008358430158180735962561999068649223630235210874960828630818083615576214405561397078594531273601883422819773165933882200122022213620134659168343144198291943890820248943910499455873248166782028704182264746527122667007626148291129534001393254252159576213966724284831232802771883370137828663106371449272311696391803947138489063529221424902070612716493906242643152998962263859081788630434751512224199099296274143766679883418831655114239416983424867329721686336832418719174577691271022614458879055521846002286041453689688159116213257501814988281483188896727669917063297414647697571036822250464658448888464974292843749477948733239816910535092797258412528736270455003103594906236611107063445322943350775615381599876436049132861618301282454665628136133084216349832314289039759787247018319256653735156590760565958359826693218397612690649766946204686123242075745169291916737115813862233633828716206730177976133244054726897886732536993035407295807752212981673452506890101715727739843989061463072185741644513064416543506093216492441644796709467100600979142344574038285821302890124177531053363458802659080766073135044032971170783075699509675884705190436373770277441372726289575295364823516627523360041464098843626543632911669986558040310590106867172034756412082230497306247366228371664686982069442822774123927356060816982338202652904300710429227766105730068542412907868175184903622253504608644932567917778165063850794685291506631464241243164849067413231848907815654356414721151985864958671775836676522033237668987304403759722734438615604117420584184731981208254200707254419863773259624835909396505653043220760869114996659150137978970052616958941782019151353802313729933891550377030947657824513612809427528402308348518490288579506658396171632965780308117419496999287817066179218604208332376811372578642127529186075808556783095256700628782615953629070415093323114776021376661148227333776185987680523693621300263206608815662292187116863918051981635066593193744342550432110461649378426062127792874117871581291442611207221784883840099783934049176008960608664422074182459132887846902636833296049590206154412613741753299037544260572549135020975092400514602589041872941245407228472058631824307765089417172181214428160087078696320322427190)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [10680929328265796131373230795450403708007168483119996021590738094552061565930031059796456636863008,2535596196657632726182868177570,2416744296533159259623604245191,33945450215193973838538,335269940852241918129557863011290127643153398021673845,2535378580268996095571789665148,990405230067991939520802378621,295010370146974807775400830,36453955102086224302976,84416120086069619604310258960319697793,227296355059295987581735817,25962752096817538833002878456484746,696982702843496172789981111226475985130381,85080896402647935396644543494500569999,525619979146129,285334240503034133690635154,1862014153184009048573556347796,1743213021155557601495448179607,10304702164987346168193954175964056,1725620903296454021905118484232803395292149598026753820451320478749612,6277850110829404150121507167329903128104911536307232461750,1725643942771448234869200495289611073044981651301093174786735410172925,209004190153981351133235833639869801403829267674090093894277977087]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 60636932998318675384982390761228768004340717091220031394541382367106268420865560208653932695814108989151915544662254763341488270752800962187538797785520060972404147014968462754029594188638267452047596684483142562935768946473832306075074982433769440600053627262791222598005555033422049623237477035786334679407947912429051869081473753686438049063088629110718162012884215800660042079450752178329648218275766258672261991226684544829301783080089146631851486147913694390442914371028816906174664029370079003324445597070439593349423315814509970710017251360808117505857698404202599346884134167929663610669711289495758264391335893921398975050137874602141738529362164154286110373656719659850769208209097638249028318416256990743902224835880873871335105131080919486010514882606292794135920223396451541022021000753006640015230453679804146691420789633342563812114951606788982591602490525844941435707819762633964892295131169748752514169721284806216015513803444816453985187026398227532874789468611568738236537498770847174628587795930667509487336227271960667726126196750517012122286053084794408123835357351356303306011318091875041216733533716036822774870635646721868469650146573677250842217300286751295577946303692367503539559199550016958856122579488502699192643069062756370608299050911274444980090941962744518461552892188894333023206358125883676219287987601781632891309168498935591170258102815128373253547288301846552388279213861965597888838653426594040243183220654742473006144351370813394874852029103873760670311172877969034404687856371964463780503653224802986397090453188357498256603326795001138493892857237966608184103600110145861143020009576169869733405874655648723361813559294201173096797373112767946264559221451920989796434155224017755285241477258592012304826064532994595779622780619504055316162412495077662945074118283538327820374372714705915757925629586083563389054502760595081366605528520960238887871521822609784088646348225854612048397970050631994083709464530174214711069818061995912380659763116547648123565566656837101951827184761497392643738610499101794530547003081481507030713691757303555843738735601620185160198858061438664668026898898913322362107269168914111468869589915942050248880065036427094934914882293057910306596313071495100448952511939669270551948139934333552489025701072902011005636892920410152658977265092512317410849951546043532957260897091105687021967648940550201164011469099460940360324819611973299591639702920949727869152367560005113264331903761695464329618057718420382970867358222830767954359916416944109492932164671524552410802282177457678774564772265455337839349554600818173337309948657993373012417333188315044660083670593648034095278828036487918311867187510650321126420483914747603953190037995285955925464459239289541168949774153537344981268065397199130309346205682699163154358688847807852925994435369350471115571998525783932450034527770400)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [261155132878085723250512922,2060145016977928413664420320283,212782898895321977332225055,3763491271455138766296455205932,152342363298803099098305638,28640030157249989430477396732695658,4129916686052077215054167692396,10437859518309386492311753777702895610431427699,14026020290854835419179277337253362785280883400780667294261950914582992035,696982703249461316202534943670637668488360,23123214749892438353622262155465926,295010369642523277441127736,309521022099574049157305713,3138886137633478934652798384714560538480363887041790268848,93547077441907800083267032380534490709768914228659,3138925053039003457634380258923414377631510001714052126158,25713755239503690479420264319734275281229691850477980935968243,63664902962151864516045210881688574411689787823925329117812635516136146540268937250526717,2535596210824984429158768989695]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 671664845785096874932542620989190087588242623546548928096363760824013883551738657462609487718898563321597553919505381398853988922415914450438983818371661813485759617322666021244639093918321993582133572224990274103586587082345551804196075211907324430785831010198669921816885698171746512192424420548568476601700369889198567035143387371952217187581787181729684491862725926765436435661812780409022702025148571445964417696213927725177114337976181266213107627840173098628227117253141999087874104319389923604414750127277877562527232439692277344444563127966688068461572871018331860287287766321885346264454437840505318639076561958242440032328493323069456845301580591762619507430010552531781240705086809827863490705558418152474909434249340979965688938097132478180923677873205420689930219728220341557101568142998337777395617045178892737758735625930919523933061303720253263560130343888311220341254197388957904945279588318275636104581342411064140357112676083237203618866993902669353441400116649854946380531947639555772129983715593090813253837600124520403502642892188211250821262519396993703686818788301039470588565123726969696114627793049761304236443146873495652739721951890414428929558589696805684715307580589540731554636432354009136710337199651356443992152117824926747394071824558496248870033208211423417329084814485142569234642540338098604686213900978904454564549517284666806444410401024913977121271377434691352640877279999401715644933615420041448021205651662214420406225684075658712882454745885795037879889251119984313316942905301240917897465526037777752910972719630308241739503939483726556419613097404406287298441245257271401615323187342173139330092472266814701477023575016881730503145627605671250104440375031869517831178429149130452249916310507007619231446906664920864459194081336397630121158362858869597116873613324539593465397777370755021410746850884361661916206042021683748815822841707082442803289778555156787400213257395675466029618220616734313524884043783906199424434361406009717923793210502489642860261345001049434309552189512460109509229707962807659301274325991488787844549922884810483429927552626047364925552702761553549291108128446702599496284295769863099368353505910386424613189916019689157302855219822295938665550576370715715976541914478746016936185470521220204271495099197949515893596638798373154218975118175904632960170041303160576313622519137620116693003302179259871985360385736803016522027526814212718216902966506461941370055907963655704365074630434916922738697987142789075492010116966617860606101088741654168532405577925913998242824414819208731239092998549302598457372985236216254424289547875955598061506842884729454550066528211017690257120799724219978115877089921757053890829928238347824352136252599202622711090444528530143438682394175400760639049402625556048994742675283837687117828646431920601691202869204475400410225051735536675127329595911204509275776605806655764108617638)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [383164811722836784014990759193378423205045531578914482,2535569610030743232707168851635,412262447948007033103242948,25111153472906569126097473052977074320699279721528341914113839,19796909477209232944519537159984945,335269940138552734903673110727330429186164809773012849,4596960540662671325366578755903944014866655573976851618236952010479523,559520564042286661939809213802647917115376615674712170494637299630,25111153472906569126092028535106339305283865727809433622730715,25312020728438942910534773796648984630599141102032282727143392,309517479477894423046936545,3451182553765240563438882546905202114677341197144233610837137142994938,28272734695252732839566457871353082580091618962075961992849054173573568511]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 827301284633698152603202979459931941472840526856201134359467712496420655683117326173386249617683411039578401189540633821066659505046829543525781576153863677982891842873233379753348262440221347576116762772477919949231971027419101269069158811418118974861557975829603483653962035857371439267021121169562734982123084187709759516675550000432007325709138874201585796035203651643450906173113186250111525646039097207152189549941383769145076600150949332372874828647142026262897909598979869795070493888613536822536991596831523365001649144959710550674921543087996743920017599704063672140773748528571874932504794821881272648640170226803727799780497217031165476972649749464187030586868619065149888105839402593381059320376057541770258130552891143444426491246297438036066742445090794428297024640126247946244422631223052266924772888276714658785408863458269412872609773810782822750541790996828323886040018578806254331239119815675129420222170007134626900575682021020244092506597073310329752757479167701049893478137569953090438213151050328842999377969865500436406218490702577266363902374697024718431707214015330032858199505703472319315493789819595439189306106803790898300639804599867757606525320825472796925728445542731819389063127237335256470798090179343369696846868364086195871792953952952630802575078706966821300179424777868384636565529466652227094146310564196942720521914810006842141891025346062025200165581261122825725031678774860122704592210677270274398039800341554068212061259632805972580354291786768054481033443948135209253485855203049155381533505805972328052970405129380867247389219204320190141835023898016543659920621803701954499629309931511467133651813926545430387035174191254928949709847939329136107968504417573029732223863396405849016023033431918747596273059750328976496096741739134054255658992360863183559614860958869549813705956584668525823289780967649693039409399852780428259893918292459161274116643933233244453481232092473431672955795060738412848857906110038143929200407301140199245448193416526425890702641216475631454138030906812794444450419265521205777712705002320227064533917913601113847779393860029138802973660668579593206262812678655454034672103244327029162928052167458671915837599437002572357954603526370101534547774165834275043516827924338472942651115868283826808984125003671611581869330237900896098277037792530828772168246599017539098386251079479820660714333914049866216552001028094642149735673008729110628563955020625409419837975998443292839814330028020484675745340989939261016711866924197099305581973570366522770378412810482879720879435875781883628401745927603308324837288828140617447213715704657323416847916109258372577245907262452923601870986091546047264703764574521813619128445617241852659658464222288684434164436931298202550311968237741252532939924848050299882016936202065155681111604)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [40926506364569425404002405801127300360751033014429,15255103678543313638742456420062008920461072542,426769706041897716916344991,85080733895791564791943529023392471200,2535596206102617946292346837153,3089846280327019485373583767225569485034641322212902492329,227305209928726561501763812,335269941387459808211772738729692489556146232653961506,696982703330798934589404045295049543506211,14758548294833269397798,28558900518836120690606541483465041,10142403245063246333712832389962163,51425082769582144845120468746074157652180646483983979065563606,51425082742639360733655799348476417178818661332738442386659838,2535528505667036179848014223871]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1100289392130292523288576174387290647963708411103121889371759009189612494807373042084755054630397519340563682104859374761059526238638474023726924261083757081435751595817829129003832282313872191751892846336429258438901990634242029721274918410187902611914186932132119409238005455820966059613650984485037033961001508263168170577645294480011644985604084344572094578259752284921193450083416184033203843991075766053425037564457256285974825961147166856244389737476442373892814278023734930512859403143855580672503616084049193997570563043674092150528221518883280362722089825307476888419881913768115633279286932518388414934897307190246497949740042489737610830717702177364719037743000393534214837803583951336500696751178782710323233736958899900624161459572222081432933390108439157458113587356909482514611745298613416335425895107979800820853218695648665313206677269870540818960091634458781916599930134841290875289194228277096175597341869234645417312947751564897009003916315095927813746284250381593928046340936368880940459943393371604289425253275699182902127274477800033851746834441801587267992315452811618734385770348843723950910534053834255662338926406213096651858769450656776425844024806376177037183199939564300743637838594064020002008659962274335556407209921937417214940987031102250913582023793275469414885294615981735316022157978693651671568652897774460174576822797038459273770856426659073304607831672315440483261727039663752425469755564743046033032868141626768003456045142559963849296101558261437799664948215223011752662619713997754992414106400005581224870336346798116477863223850666483716489427308064186479154710333207290119384470303407718513658819152010229401957904714976334789160518767256722772199572816687347327500150393716725206876370999198488746462579214185360714987185998602224975128832881226461029456102230461146610250323545503402791781512624466087963504102785798073501471306061005492765285302825897371536862103935866033216516720613276595348302147952099543683802785898607331327820094932771556823864949841385564410425380445173109406946782314547476832121501739223480146595479113530580787222042920979271152021435599423403528777341857994926537132995013596867926456421537795594254523711797950590383892563450936193379685702328254077778564341496334999609590234416622275709662124505150590090012495378053373103303160485539874953856749185193426868328705621213280516641557273752386148911189125522273715764338281617814201504728476901423663369082204632928892532830882788937399255937752525361869750051405274338773830119016603232694434699563703972333342237254431566054779967815970804801565119151701302280570470972138341130992674235466305578741113785498513131682053500691200246716531759385024331352360796476276149069237228798351905858642105641901695610897987545322418746343608907778006366697327108754779480578716186260574366793239636542056284242247110641184)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [295005056475738919154768416,10304702164988674459927425531796002,36012007784290412419727,302267465182120897683020505,40926506364574742883922727346250669792909521771313,295010368435477202705603395,36962542264593834085841833039851793402761013999207668542528353,1685195795247935755957264656299717969627482379053045114057936171621262,101557443125555262396717979,2297877871588480788506247715741,261158969836807070031829919,302797949921290095536961237529984838665767987551136380643430554593,2436534405707068896059181259747,295012731402225464567684069,12667324224241945682103595378206967505166457831,19797771156017879625717491373464556,2198845085706867772596064836592,302797146231552685908213021600660298566676784453970617544187763699,295010368525626168585640948,152342954459396956242992118,253896265442083553451727863,295010368489570968790260728,49014700232105068438337750470847192468277897252676078589205503]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 51876101827774600471632647227131888516389312726056936384393073647980075226772139741130505115992224615546487709382116113430462774097769120508387201126031556515738849604709038375280190025182283098392726423681814471477023707432673458329321672593910765464745863448004844352090509706407072187393214694405993975141668744348616916036561364107527558650782986657510970001909245378984957214190966883737286863467924163888827467826496713258532871247338063520142762737983625754024745088986279782492655282913800689974425970714864001196009188357824964615815538156904239375448688440467625314124911034948514577641011899161299337810318647122738820232141952451269828431912365127508847876404306541032307907628702807876154510510671487819535920471413780102334880322473530403534985382789107149504967698515911343260588313442776614632922628181968913997607921965215738089390383601412352044643234090495894213454638160139583049770543508268020384969092244101941782050411101278941015851593014205765792370360365270361632221380809750858244278546466276664581098103529792890945556345270389883496702247174639041299794181551430797235359094506739913281617990303227032103432957791074782032848815819933510132835833196394106387497894142499281187745765601104686590537987066159075974937124978493135296216765938078935988664778941355331010101959777231946702876218346530017419719772909547233946986401858410482776590753941433583322703865325263210464777677870974173124893827655129660111909037546153220377541152150723500575934990948363427737538607782628189651455109448277600148720177853239926873769844492149333879237193165299585058776865121363540311124582038270553704715354727734373189990577549304000491685086944206296348970082617693822937194857894127348922026487865135090776759940252382282381065928852854725646125540374374776169621237132916529963425406502513642626980507696874705778782404823386099367797886877852138850185611216124919356343879751657963887485565211203999011928313670898281746061346251147104831331311280236498828320680479425358403955234957975853418001919775785614837004364694928404504863772923219353719944833577623620591302201435085087766770339467013912825635420644479773063637302709750823136710428914762627819982389513377697079329451750476483089564630027650085901214706314082121494132783811586326217271901193842763277950995447726449773352298834857914082236412521604719924511813125406962619920443237502397308062260673206768566876787542808684495880596422525120378093801561656191171371016296493619666992838925765990946706016149438706885502262763283235891841470380350506941486034250747922293957828008653575033627165817721465903621157127796916581168812288712434781531231062101559238345242632077687738571567306598785401806191548957089084127625471275627168410583427418420541309069094352999232083795811207912734772489689582029782335029796848213860076094966426425190228405600101118468434501682034738725021642151225883485004832495048)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [147562158191966977749711609868688579623,6277754317795894018606107528745059254390559808418248416296,5345955096275116910142360772721727248643017370496037575721,44394753354860471217683311658100324820899112896486989123050538,148219307381624932238080345750983695463,4512029085033426947087015138336079817856479782602879196271,2198847497065253061516075752560,896403756440361004078211757552438549193874651970680964751217559696312898823827817066173750419,27156273680172707110037,65286421910163812320959638,23964561991825418981046333796547218928724611013223300614209733797135965363,25475914766627096899830317935680704,4512029085033427012421229587156264802824404409502375796034,22728766788543378644310,1363681639501602455108931440188469329261856354905814759085979062296558079014526351,166465154312414504594935042488128480173740609216227153867608937745960910904742,302797949921290095536069055264908841256213718613457693944534457800,357111451480966304980465182040462606345097320033218850454159941068,4512002142249315378967125374126512699023557769941662227920,17525824344787770321648858065296851,302797949921290095536916548919326153165975115826541955870053817833,7209811875950603295661347096980206448223555673192526027195502936258990956421298998770002788179455]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1927417533523159708397306186339542719951187485797754266104185939999526522491074521626126227182059382853764148081927807807353081795289963745690059668853136982011063456162068459730802316421549418236182808323702218698660213856942351926683891621074535316791272584458624243574467908725742609884252922997232014880899880710338250139487988187758484548890798257278630969934057077072315204507951326499584477041934348606963162837103915247947011003588071091328931100094198164516890835194887767419957429715640119108136302676821280469774296742421518122242480011742629191278138910096705322049428590961815647577922441128273830698560281672461218548604250257983656625390900513103770445707314208923255114356514989754331643974630154392379860513442841545164746056250241750522676984749919727955179548580101256209562069410379094955943299553117513620518150583615823992064833789493248588292634449180407490717228944372114815522516084108499533041958408780137835502576931973140427512280013507936819369206833833216515500574789953991256986774724978307331246333327213984703606341943470877421622483320691030274772812397531326062527825820799146421553961699675438386405023975526987002834397209808442387500765554471577160361284497869479080679610760226682419563695426892286773226061616919220174452519616190277235029209279423724924330153834655143614645345421640371839726851966278787965472940734588976259360244649254853543336747790924384807544363712572488477742355476918300441061351982597698222811846384795041318629591208841658144432642131917041665864457100484488453102731489568818880005849323337907792292228294389627724513488425066324866214709112382781970727297742334458937276334855304719867435847500141708848411917620437794092199836877789112882571317472258869264313322255570463128027523613566070588644487244730748568977801527272952584600074764343361816337792091084081954985521693574039808711202072957964849093722541012270788620654557986325438455660959368753548270977940620524192418297359171124330800422670357695891604997220080193651315048962530236060733178935450151236181785383249142690755683538764711952517579635679190617081082792080339038236072325360481969702829259478940125014783952125066646374343300372046761202272326517561780784509843637689401105889515109318014686339408465135486784303367465938203374288483009448063068182186017762357610670267252923197089002686262424141884244387733360503407430184730907449696810321727433248670572560317404652242330261141103207998177352134214366997214182348124743838324158458364995950517887756396106834378687234928199167830771556369784697452706276574135417766932647248040950449866565007283875710331315261451460522892158278167059134071795657455803556687899597162752089313232299662282758760111245888550914438307468559950250341934454290158985283398622451779010722902779363142502511906182235486264742077406310962040712794142834734027474974617176)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [19797771156013747356886596829601303,550784800419119489742035311360344457319751369433210400,295010368525626168585641705,178940502578043981342203626,2198811232538048215144958811887,49014356881259415965345094680033923246311705002363727789874964,1802643815333760995982570381078,1725635715248661643806227988349475071616393109469219429207018442252167,25111153472905473178291770017889030363829935699027978233503627,18823541949264540235793133170352017,294996200885657632695410619,1725635715248661712648801113184326130682763469737014787080064946593771,17039175239502735727575826860629996,1698675768581511042924042424009668814605834900689206617438902884425723,805873057824495510054027317722434486689791]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 63115730542222049989141116581844394468854793085664793485489459831751970466502999046779902571943107988417189286279626013126082476288227551491665712375176637807599872851524379095895717387038856463803780784045846869248794857667629879836506383095391816617719000558875212352420601893394616902234755334651319854276527484434138722298670628902856646394881317911149714686579831386014158978717831190224281203433034268463830787469887065535760287211812713949151972998525891180703322349665562883946863083618276855235557911553087722922919796043369495100491350844680304441190109257838721161461350849623138931541979092172524721881125674126392216228541565123095819817315357418677921915849784326192877434396042441300791923316193598279760295056112596754498495853125487894056788520185665727722300642894302085041440240179929148589016747207692012591476177085955798627306802885697066446055566766499493523647078532935445892640896803068366316214191627183663959330864677126084940682262297133809328214769400531649987934835427720396953887278877194263780351075168463415970593960379763080158083613034935948835148405890475216775537937184880728414943623538196542079392454394220463609979552797720312161040610299705121628032520402020771506404387343960773319716687148547856132904576715814988979246160835442352712405739191508901218787069960382916718937046398001597360797380903421243128340500619050365517681695316614506536545883412961143720494468124368886312005322914154510136169008669266769779743459515868419157368806103967138197275109035975118430967304384732090007375127380647764892545723200154614959634385387428284250417557573604750817077639518915675995966972170391472296806711701771142062898057263904518591635856383113499579227036802572076294898848660048159478553278625379793140135104604291545104737802053085336356417018866445220428779180757008340879534493295001052408765609908411339559448425521168917856685301449886997616816956796347405075099495417225997637670976384191317437893341886473157790872436661617626376232585656468846744728781274426892256049536347527304121355239803865881843577202613320661968545718721736246646777543592085759742336278274256852300276509073114149469640978757399988706156686305768062184384127825987166710384023835975808545732503605929608263568549826011166830236357905704155314503091096751190172570442480098841329492010994379134733714235150844426158320080270799817601343417926546120762465024431692107895124913386017898033930230624640784610958130345573499002652669611871763660955995665715853755419663693376737077926063001399994071433193520255872710262813796227109729102148239416239260722112675141463159626889485105772523581148280047033107282857967345386843391046263434304871590062832186402118890510671909700162420817864789844483408425162375663879580690672562830347896507315635377362683374140999981567180324039373129111921697497338500)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [49014356881259415965268871429843633030495909090299011710509096,14136488680551811715617210374336997131620887243762424531059017347487949062,4758636299129437525291437789788753369107182232596322984698788306149723,362212724250060959779866152059780994862678843989615042,2476175084216883637907594043844,3089873223109882151864683545960777880426214504115992977866,24517914961350997069035536730201235326571962067495913212960686937492349394,25111374188183780803659972912257634039590212989151580176966135,391744450691048784803919667832047197919115915810664634718832072610736102990335]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 269337251996777937559875928445749055225890182985612153387656967930373112646130575137428132588072338646467501109700696251442870662748964968157945727637434594038511266391180081891130353341529304959370788873655284415903763446809800172646345420090526989500896413048030246592221355042450225637219405979759189181047708375646468963615022575238472328396528024428580993877303585155606329686390525682551782706826497541316667781142046382590050797729932140285982365010725598081274414848073853146191519527154984814319535840281726797350271412307579656299635070117639822205722765812622036231691649805789217827758590559368487315821089996692671056320536613070318566240368192791938198626338905226903520579183411218758344043312232037909250839468358371191060664349937917746619599665401848477291877187709475120457950107104346275229377905070754086356650594074967514509365525646978634432080879870017271430528942538878283158592824191396289629057726874761299858499678809248617544424560831970898862594054680561880751440474893123394975806139772611385692959235120508957509731570214245128831949796065958246115040942544794701400351845834580723106547708606133015311195496658004905293144434450077206309074322339321566252113148351792419849468403215926717214059129282116843760364289529301056199156851750503430915112265342055569870875815909680118262096890158639352407617799357661369570136456012816800793131535633720181517452036460731055554490479729767482619218835024861301713016924574382249723059319971267274194463822012766372558907585694634852964882760536569658602276049391693758322714156663461119601154756214481799855283898930461583332490003534676494394254167970917549954206783372613505674026812369854160984790478587460360945880519201492897358538133412521121152116342673817736043255771281760190197924876242980367928434116420020303423814847590090970954150485613384607084951949541027795507739870916175603207272525620632226510262148498741860123864601230266257813952432012829382918540409511148608046851268850544335120099588731471213143411488653424635756820679358947343796030750225887686585708496735268875185080725991578446596990931512391510927047688705189026944119523115296308767537516427586630863711520968923648558640974962283496731701746452314242970842061744439121374205067864030216487602507470494309596995730030079118568504011235908567396994413846565998176368121688581772461883049192207355505568911543141479477034700742950978242364079880642190421932057505127028790318202346278663533663288776831114961648944832210226840519305737933026364655298667466570137150643058223065754654225433501805198015121743421625972825885043615574488138298565181578253531325744988590477379951508809963826087093779077498288533689042346419526831330790780293534396559380081401206832859084055696838961674444307155749814825737064024732164695753628356)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2198842661361938574202359800546,2535588959042431353140838294243,15254858587497750125999069780969236939250688782,44215420440681269504348478202094456766997398479753,355461125888797040372549975993566631519214612274090458475489846157,24295872771481519521519377156226789398604636547196685851335367904226370483,11630772799127137437381278912842641166892386922196366946500412261186791260895457170438416714723654426327722317277739023391667011742786559]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 16847100071522741019659333327077234806356373177634301072839863430491533538268499459280538512485492399028753074928770770948078926334715254287774512502413975897930700705509839311519298306344779809461229893321221813999481039520453745760636115612140424932500030064399192193983140859184472221669911281242120053422832287511536008202192245858453539935130397425790790425364908443842781402429562749563503673298899690107048146036835895434493831341472593994977593347145593013130432291032130324551963219254609168250144056084892279198741307107132800601766210991919643938735756672846646683218178169258758072512987204784159106817567814660228469663180900786339313694771570794687117468277061830672195080388636519474205876149322317001505455093983841061969849090487951842609510405697009695797344314943062916513317663517394193070766767627415721287480945790453493453221847446571827236791404207541468594441111295263125425921467374611715530781815191024286393010327293277601150183574745092157741410129343365587132351179798240053972529176093632621393840064307758930819489032855026595108456027288543166796794079039025835111557317038802127077868584743547714871341422832561221258774804337533699178731226943162927612047059828881107177736043043031515088260581406182922984361124773238302614280767695788928254285019215143635282157128709378291692627139051763169745923400384410702630918494115554798408397635328307266268958757309710725413948179458680026910224193602948907190433694051637508959796867034519327416402047207726467288044573348646646675009899859828604834806244761390751111835978879308643868096860933641516248681778807052486338807496150109282453384748134188577524782825551124192703209463567213812739081195290454627348096461186760516376600253641634311181482856288310098915964629864758234827871739616165122394074957731913804399428077362538831667066945706411939708548187949665590334982365589083771839158104903265871034101816021404876247760954103040626783129988635779731942646834908799716854410347687808162548729494315929366091036571619411411063336735792177653391609058157117054195103925662867039306874652275032905226205936830529250802831471509586595125530019277827808368279116275748691915922339376019238860243978185731423677179874068335240099804780156702367355334146355068553152934825384226457047674852628298147965180271993735185233593678791775472294828848192696612431853248649568866056088570758339019172285677865262068461744244075125069704673589872938182406265735290497250081703560504985169786258341924114219679516688771791372177727705826313707944377604430484470664790920465347525161848035842546053682952325996997154894634526202389049698831611129664994216876522957155217683708035125914644357148393930897326332612578706241799694130345102520468843720108767911975893034762483922531454368517017449417396)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [93508907183219291728489705792252257864556449743257681444851052722540246145311213166028219381918917699,40926506517023901720494728809588301536462241195356,37163507599840822930365034576984941098707962604079461593179588,40926506364572749041929049972441314082319101257172,559494049074085974313623093318361460549056190584530932528235079127,421298181031110002552991234684865633621784328464539361711271372283,363700300766253579109950962168377693193938133303396706669801432575]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1782784711444339201554433648511925181740129890566959956393502984516714031552280126535364621569625406273293184887766461869166471400423656358075440674746349723712640216271518545728316974029861119625320004371391707269441781507459675025173193078714164280583363324690749176674335939924447197400294580622302315109639103752176875974436262437080696040287665613641604176511458509775993523778925709822677604818992472508547303010572197445908588220420779797652519170658040782512429508060530249084348024776101756288332170672020042130757950605811574049564163934536786907492605959229926061289226143390096319433515960741057350542194984675984461718214309019177114392791125267941304777736370202220878422664381976013490727455781355945556703647016243831960732634602603659907555466683135398391404569174337509672445677602652450207544674987087587912144251688813472222012211490667819931987512959775034476083950769201882489605098945910611828663587374554606725280758412161099295618031123139500308292861135835684107393637279936801822994618155060931321275551342568363290864534903121200191720562663674324660929051950925100235348957707811230112492916943365223219398328438799377923865416597516941496397342925727184492707065406910385875509403869772210254440762962498307744561324147484800369487267635576059995078275435049019941868131779312290842764649397008602805165254203668110250964946802945575716949380449923290764461962930481940760837909565895344895715569878047936956585399987602485044877067150087203992049406403258656924969769423873539489245316914114741692615993598305752685765911853405266039658586296943799450511935929020028689691072009612523204905472463182704822231239508226645694974741310638398588714065141020079840322816720025056944093677984136059743439366836603606590070891954338791584625885688608405623706347589778061444729775388499081476510938133344539736629403700858478740700225548591698738919927794658178957847207268794259543307629690083069832966006113857070759006003558432220984340983642814381941712465711898501944661782192632111875959318799602102170963735278914600334310404650749217722190917405447572655238231640680366674480606526724152295609386319505795410484626992428942731065403072023191275159294507216056515136230485997649526701826556790516074686429646499804296591118859844931313979438655887974233067025751302260403419056615641048592084444846263237588483442818634250138450762883270277290461541421817597467225655109723928547070629391304073035439039451857424934793261880049829802307427714592309982412591363133915818391341224436204721797948732491642287077588345156317904544138776897475153995026958755216365546135134363458018257821187324508004354839744532849813650448981606846372184406161681407278083414160045448772316986701695872568345189689220665838263464665892537190481043482974218887320700243856566105366184955901662671919143187428989476)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [261155133310233358740514359,335269940986046389320741601860504437297066761660065481,421286128995778060126415313594106038198347651683211872344042039003,609852470711408064429087156603647485896433,401540074307923587255180246840126813000665159177410539244948481994,2494002422785241522901314871907442273196309799505526981312180021290971,26946143358773657921585775631670366148768690384422544479555298099580037094,3464754672340428457822301701403690744806834961549132353055785126127592,212686865177167964631685059965526796265,14936075513673164694260142750107310494256388245332776707318105115519356003484382619647]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 37758775402698589617934662544576109049074133310382318476653102836614151433537797044719893983568284211820805552311471043654251857220603326650353750426432705255913231418553474428144678545172510916876773135959183571130538236829877460034872927366686860081583139418387668608100863879055222803624078953008416128738442943587196438498655546575608509001557266270611580846445452134041842106149679170541998469402613251080323408610745914166012361749583083422625280604222893389730426001560511164779406071041755752077586061880088471176513636087998006804904579212169268319314714516135702272039983114028285372719053664969823240886746939478990130575697385945581563643847775546704694442376357152652465308992757180952898802547242663633911763400764426166481400288401752729051089395977204294629033001617323910941864459978131030413947602520164847113515119802399078143537699831676174223419695512982351816032059702332597704574017883296783205579472345725339663877850408459624731889280239459121777578456869869451773268262574028745869146297257115491600964549547284774551442984681429899886156706436128364841750954666352879637878027594103531244324257656356092282925525944697249372471400609322318772658104039892822079224396832381708618957834792415259963764478138914296772280736378419974723376940293985214268737472368824379118702044016752380629664646287545147043599088455803569051491013674344985971998540511180185860372543212677287252922249894845532733393968001490494190851271278659679045755352864306915280158181679131593548688682649741623395811574029359875518482918979982933978211561601573417460666369338251884411290307049471956087594012416150148235179151941110800132840063442568970753867317724414693631737933362271120506409570196711643263660782135309566564991650956020636777033208581559406183276744221821618112953018018366052419447482075346268711923519682808796700625164979032082626086400075931032444838952424253540537778206116059395538690134992465803848846932750634276095724549677280867618594766247353989392868833031484050196435020309787085924099283824033613033307190921997871248743405276351866277477303306671696579575568460265606087224931855081541470286311834845716294688795471062042196400839604315928959739198910649987924830805327484626798948907951648934322403406134164396208862125663736934286630583901680150527669063956624825445084611739450108293399945638867615986516236642840326437655344719467614587490859370414202501602544216547774747885998362284754097903190579148974435869881492710428088969369214500801330366846707932556871151255827030740997098803466047586011737577567493673774888155715318486418032947042651531037784094966934299133412274856222986263985884015609440653903929675090925417413416433315502328077724065524226820278378776113823478588154979499906952378717574636956881683059629528923998321886348066737019046172694577960818033)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2476109800747425235229465274559,49014356881254665148294461609654447157250888585353030042839278,261146573516760339553347836,18554916981897254793003240806308420325017872655,649561485373487827235755832063880149168137998030137619,401525611571238215433192787704195129169665232265293127680256305623,696981374102783342632902305183213308930520,1808348594232408243778789682029805064269142465428787953841802475042531831819201023]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1015866658814319705186519951902337780747931232906646914721645941458976182850341990851178947348446884285116500238564251686990050156469659325365557466996085550080649464516104591406571033178754165979852621438728258687369642003738476137041037758166795287949536563042301471243502537737996909028276314470178686432763548181567306681217342669010722350962223774509881908475364986452666228727309651136938896313033607656983048385665043289675686341312889669440944903968531364864008786251255398169374458615943622947993698952684835078300202975182396124398404461442025412773751346377852414002060344745098199572286785328793200052899672252569261774470331963768926979818515962448771719578596184170264996645810327796725034402479067923327552792724852597094699558854567300282711024797184816026387388905302451094522543734660200408714838066229606818841548059473698521332791747534895371677518430628785228110302073826623390419601469734087935631277195501056017512240899981987491976029966247787763508690666128814451172335162827351205639629436692661426009210923549017426882353332054431436579086337703412128390468492398124608185940183987311737733675016871427890485078970767924253972153351111263727909154980054554074095090010752698706479732042849065518092354971925910650284036659613485835016728139828974131821389733049586528943716466663706900079630052764841089184370029466030690057012383165147809063427574013941605820406929833731425512339128761230840439579196861815324392049381418450541413336411716884156574795856690548428431952339033845874076214698600478582179061524978145380389696372450646751798454882867504167674748655795012607610043175363792463810738359496776386097947706236124631112842229179751565734997003410067412396762331645114615137278477205752272871613626240120119712705562168266699198688846798150253195079841570649211693540730460697566216849241052795485360820962681790468865708018546887895175921259266996737879985358446458780565016987298086686724469466929887837364060848330867832277546065102728444039029465978196279121174448428956912895448633605319282871108815451623626416886098764068089672378700590143271233331834848432030991800654158069032477968156632230953347230517120853435459490813208677330103398946586053743940534246884055546489757678578016294704215130110000506373714070779241605185852319836859203673217952630705569012587584965682195897733467368731282389615436311002839110020760275757090998894719857815930210930176303311028494610986076319407710482315258455830307772770964091801131508211657331318209233437881866832353101306069299012233811878548375335059937618740331873955983510381811654408286204146063450243294640717529221991755765017617654706746328024703235037437861140049703915955862871312143010025962694766446840573582312271845747537794441386877888145027959306191500741671227280374645956237301209057528688793933427586905199276)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [335269940852241918129557863011290127661174393600928262,295005055755220153918581257,3367308141019678125708656044568,85077488393303639970873769544018356772,1128456109642968070948133144180795224760052674223074006,152332475609761617923697384,3050424501787622185336264354588,2746531349615425439522535157234900180625572678980321340239,25714074034495517618541968242605374103380195181045370726050713,209004190129461422479381590123412224635388331897404897017819753461,3050435389646270299072333769718,209004189933266072461305497321620194994330255590149185868277410815]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2039052874647800011595218069690773694603366549602432907228588188854731523563253161691154931085368098453909054001639707818907504119559279884987203646771210509345064728482919817723028368938273853217230064788423620593101069239823163787712461693459531243477661718335119401287508975687048625897888022436380161688062821001871111687771337044589448913757638510118856960389050928273707583023533227555188668556519914268626726031814887965701613194073507858978406571442641400187268822684341539174799490941533680487816702380902916491875585264539913356757890595379201530641568200915587835540163769048569384964801431763543258282133005349075435114806524021231637793344677371627822111297373923048780994134783376790234768200711466840267309043107842685851569153513380852460643138888169303047777397222644115694660289204145187127476759615607898134693453394516093616822502825459923906927786945711018549111594575247937362111022404263623916168212375445400199189598940726094883221791596056113197713067486844683522860854552226836732302498923820023096112992996123870646670505017140495975828419171615155620274302514973448783738050165562261740590013929084236688275854690970461454289451600837253177676989533739520607141369783964789825168076729007260756584139801819782206795692033508859300389374064784744073181793200749235763495817629099103524741397274333920770809159930383384627654936086220729875132893010228814118323918099891270952440730699557336342653264996029467856963162266342427133430508410884686683750612327943119022652943506256625043426039597940428984820583114438550281712329928308515397933151141651996731084545280068087104711226857072228255139551569665686918059574962345912442035431451571705669921083185828612606155089706838554688048765144227199734304988867174074618928827151545013209839942615813237848578708705998827298146134133209317522130515414470364218523404539896894031925878209949503716153142939907850265140571850415370673868295579264545087186849025909072724352786375053642129526650526829911660015341020964269500867633700349721091469156564548351467711494055985687976695551553516960745511937105241178443206529595740527282620052784249082664849138340616833441506706749551108544147108067846113902726809358462319583001073117292397595536039246254421244809928749464712967658739461398555636607699591937068730129474385116832135394505996754487920484029334566074350350681308952932475165225477257626150202904887156708981040338013875240628655599718926380802071685603863225045562223134368788053600544535331039508260943236690965330341996888660299005712320277771606791030986902073242097179821955120062353193676972725802138721746082728495485959810855615070400641480251004405024148881942599067526908318690455747483864721751557408707792576309176925527535509564519241418174970420758777023855117678992414023982245663643289860673736258894527370159995033209189872821708636)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [126291913704898454970292506001824083066,40926506364569425404002405801127318381746612268225,1725645590887574212929323394068919668038026080323200242223782063172805,213351479155282403686107757792408136907,696982703249649478249851419846925911846104,3783299521305104727055732305117,17606716251562299090001936396479785,36011359208764097850666,14136488680551811715617210374336997127632635319225795280647442041877753131,461828554846790351815929149,1099418914305411901283685789015,25713951434852247812122856012463757742352419889422888520314200,146230577040490960002082851671205899614,2535528504338870500986199633274,25714123098302452791731413021497765116210110459689216218951116,1698674123076953751654303681942263587768761927641707543577390710451699,2519867470279534123056629768748636612011240216828904805272922530609094679106874874,2535528497107098428905513709051,114738405522237460555128453656754115749169389399551]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1124696952234192872228617213263917335447990998782689331172995925783075311767542937180637085663576697500381396511509895530017008397445527377038724412725734878982600859230542043589189661373746254672096239855647031627459311998046804116953744866687867909324127725230054275359327297653510124572340055916395166087281348432983652349744783761020141798815037177983530515440454107429794493400604810012775979871458759094996203038161727380427868600134837341380843630400549765580919158463969970086560172044971011436893584055751391884043304144252142032981748817342378323693728059437458061334196504432854908945277020458489689869937544185102437833854364859263025812567755738156179386549518547229735277247457737203551849054813769520282065079698340679988692921306460636971707192855971475112883033887739632661672017896607797457970239518618095808592809541236535491329676971694672459187689698922013182015558953931252036386476291299446601593009424190955356341255934393138004849963836766802252809109221079326920758683597260959528797482739832153251459822687921840855478248773596264470633928589361963003258428060375232382265628022604176034585386449900803665599783286484943278447443527448557543977909559226284094194348414627849691345164120036159085409573199185784725235421745328504194519458998332468661863687280078481233106835360701323106628514384862234529796035301597609130487907319893137354508685764053046939322862771025555255054635004186048450799429023434536900380638186071512220858392241554810006554334866218576355200784024443049087925313164670979555012353509517284831923376632426043554102307808848557982364869908534016707289085556950974499342981473212965843808543538990984837578321119941687198063630911074471555597341766666317357558235417334698839416276959688319907672555819776094143064721182385454960008540573912782550896794592107817941832312152042931766625599467321101799899202101803362020710637227941644477376651227801483509769220438073693205851221221021075589942808757225761104329712210844174429879851923984424491068640541407804457127442241059206243950133396620061017573948576980519026095546300291098124098349270761034982436469830861891928514623756438288715559682267641580572428127593266537818233541930535998270320638477364627676182947928078059440719737106873567642042525755858364322259878873431644201148755403552648316690144192523066015503108274723303224441000796170445762957838234092636252953577524684186665249224625089253071920885507546843347293831610519973435757015803138477799712775248920742442109914100383603030914306012161329525514575802372900058174991547829959088199868108814153477317356990068233009112542052492151901273207836628234575086643722223077424197151793907963435385531216376096806318669563151353535559670403970941509802956060073218230967369657470444109083733127111479840702851057573930994667298142854424100920224323988541522002615925907205610)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [383164811722929348794729166346817330275311052558626578,383164811722836789997084677407381483026379021184593869,43592142542208674999939347987593976232243167660477813302718414,170157816987490069197901438281520672727,20770930606056988493135633035194331,14136461712376818015086158142965917982047182989221211923323654984411049983]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1298136365121972845052946031414127507331753359418645242668076242900399433375217423166074318327061555801959294025459091204125016067921390727036218564496130575449847201007054148499104778684689662521780521757488779033293216505100181468507851320903528372081458128546117366750693116088153917932338115175064439046773646897727743340074228161604006140884689213825547326985622057593237620152364105922235712250861223227495010907065428277161125537697689444043488981777172334417878762859199188360924884048211630712140070894653188870134648225341734961212093476061847209085339521560355716656077495669118514907894296350225560215074816754368171183258716372803672850399297814705349325549929169640443199859399338045011814426732936015773727485214780263231876054832522515757216233693222423451145773654134984127403607032719252065958546269455303612497635489829275148694037970537870494020477967162068613928762903924296103962132634764276810036606622570351338098394997428250264427888084915954303074376423600243715318839517176845712235226425911332795644573650370466725299150397415876518218001324685028655130195887291940503840616605754193606987833586861782293511858029404457420865238948625433703713907637715269068222880895826350452374280051710976118148504072273594351820471503697780843781637940967496277334876222377544914654196721501880176290849789693790813690287288801760065490506396693377565661782642023857924153735459576261962263187164563574523614088836989477546805265970050918091742098161158955114635935466038405975564210061150547499958801419338675934230541554648409583836662370865837552024278434814840140971789480506873283713105989253136703788503098950375466214320872633403513463853640643652946157370890690997309469799058794815557634103926710266002553623663836357771221688704648797205843081160987710305680412696312951691586633903027303729892374157082961518602328309674568180704894153511344452706945500770692751588015679732630979527801057585059536836262674239716353200410070766091213512104011669481000505646020017830286297054704484150719828983834046711086122989085067551446021685249904008600161628419361631686288340024969214915779390767407226577888762780930076856592700080779070555354426869028378138516193402331677196120080747809918778085877791410826626386322243808954619685050876601991110696276372966074086598238175325974116681273152500261030607590485181233480378160205683604750453955136011769116182511300223073611823317778440016303920380017685847738790398129890157417433183995474631920216675211466283659151350260977407247559706157582251179364191244941286863875377877221181528722650251634891700209291415071679613977144537969104212933206333141735313113189470754488835172887426853068732775318845439165430587528522421385327298638141939000894279404283536768012395510113628671636202772004957909545)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [46773048306010349611204926659347952049196257177911,1563861223294016124640725446977290912199368977126041801099838598082906,362036113960333584401042723736010265116021518682401520262406664625,25111349668255126994105063790215266102699679559247048724640191,25111349668255126458794620227835821766406593766754341207077327,93545829024892947787603506453420067813595066823125,209004190129461422480139880799029580584626496281119177848203440639]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 46774564338117459230290301448658462983153351962159329254689662767789917398567918577942933187888834371523424597562213062907108520420325197606300584317551981795192053524393343103706108218053852516269563869010354722722072312126152504103244777769227065608180892552260287531073372708218112681425956856338023110013548627445487473139508681632314974581111753598219232013371656964188100839134255159549802337915188932135541040927667152420657410884544994791932811074752416880131380033877377442298950679769454906390118840999206973039301593882342725819360062798029068116974330981886867307297406395217106727591982600425783720671345074973414842066567161763298560964786557157399876389967136371483542581549595607140913059806814030592947025865681597933522544992733327926716511577338091010374630664959750914838015224125120772591419459920073728260866026710888368702260848346596569161892032378765292861824044837963966473796150251110994196043058571822496175364652477815160013114747873155643879942062466979740247215102357712627545799080375488991876664534329272561669705091042798635839864741396970424570306473401316823913590824961402119171054714182765339770571013667864659430713851513916038235460226329296685224626109012470215282294824042587375580688669596536268837389119554464600772727249848960644492147874639022770892719093560712363024121369243016191797565903143613449717918424331985572061206394045061172216530132115435275482005685788515127620391565872894271528872646055175226879053060069951668300188475620591158430338318900508661148468793102793183107867480728433562348042267093316805228903475622666184078833792139932839520874059536219363070390110543906373043415928881555671777301005801689315337166235203081949550903368699948347179664081787456841496632939727538971958815940031617204257365660460904820479979624639702114101428585607352286754202352585542397176490770855604045005374175658046426333150757195202844655328445410178355116180845312616179400109054939009890113598568440563146571137834813469862739389875968395873289153749848612374304792440322655384599943336376483891746359582273119982992981306104586611377216538828608522600259927027067240536993653910521324714461656392277094641817559912544831967011464391980152150217932483088167514347207097655248208730977590663979190514100914370040172089346673106184628345436096938438189217787012938351706703607959021359593170222284044570042141457730476400605450775081737431360366534981336347288233145664239019286630343227203040124718840163767517913526093699683703262718592448284648581075500177018932969043078196936453486688696675221203471187916567960843115562500924499743289047800218313190337177722289538539603875368205302037983730064992863596354342686564404233654282300875919088523591847998962428984239549235813916298202926248851495353551738683124399544914603089073)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [4995911421456228687012012426895413609346036408,5397390190512850281292538843029108489112187578,5575796152101095266424824589210295381160031106,10927974999748444820393396974645902142595330948,730370832700368182302283674334098412487371297477030911]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1659919578781707663760701091599169021540810751162487340064699136137182317763941148333952072511574277224985230336218180600085877372773040620980481311465334283892600068734175441941845553727812330765857896631957984013328483023304592658948986274121122070181671774007004193554170930923256440731299120286307206256698413222470480676408626428331296900872725928757253121262538607142464861244138848875616509224835369141392160607863005558482293651214633715467555725427512784200355191685190472991804896093381509862057183376607786929763743556224585833057222667822296498724630514548049951274547833673380700667806568074953220767412591632001030667048056707315130933477254679497491533862971139842237702988228864071792910788648875066135145266230302605607820602504658280670090529774992185894184040654958022278262272999611971850292998505861423589577528003144026310258205203795632108192028673725718897735095805941191774897941068926964982458106306413727470242385829541133890198364574423388435432835098864298550875054349039035825645815681449408049242950064156303172120798967790283780553534983050935575155514849515399191458213321471987561399078493139735365377815969832702435596546705488053367855141038481667571519383162946953057623895407804113709388836137569613293797941357022425483676217988794632857402792895480903146576859694553237981932959762941551765940405211956934831638292354874576131856670286199981348653257875669381936452124897583923537381313816007652647018779565005781685136090783644130255635412985261591752311002425039993805270719525391168118002239211463834273120460843998543683724166338268646517871888292666343582989716062682305902351420646402047385730318888979071754762874286025353086497404902006846679967941323097634849714974561698779509121844947111797004482152203006308860043445556627663107123917588717635690066417076098306714566761068231508012997513315250503925657659946128637249101750020519325578545378592399983615056387039827862704840737265968300815911614355520739842001754723213316304313409104928067360330811392628997297942490851159638048426394282789526441387276612001497848511751299510856023109335731819063629404918508110966534836622808337911016442158702888742864456916487156276553701864040869396121123361852621640891336459123111855989613051089595467421041587467528078564886906800001307222923552412678232970940259642851304521631896517724312068556429683109248050795218801341385401496192463710308202795405503287387456196237201522211890480521314936005011256134349018896763679456008284202245760980739480418804948674149381189794667973120568238737900924026321242868784551858921799899021546433148329579944933808785253597145339425289033258218419424143669452065619993943387607670410741872085244609093150103617332560561746895974709718949797945740127784800976075886671302405826398249032876862638347067530835194777)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [609852468439481040895021048205004664927248]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 17 s50 29696 (Replay.Compact.unpack 17 29696 1039494464500045356579784325586300066243010378613926434843433477066608142491460213888490342576412206419472)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 5193564509135351078546776818720768 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29712
  rw [show get s51 29712 = 5193564509135351078546776818720768 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have choices : ∀ i : Nat, (5193564509135351078546776818720768 : Nat).testBit i → i=13 ∨ i=18 ∨ i=40 ∨ i=44 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=68 ∨ i=100 ∨ i=112 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (5193564509135351078546776818720768 : Nat) < 2^k := lt_of_lt_of_le (show (5193564509135351078546776818720768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (5193564509135351078546776818720768 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=40 ∨ i.val=44 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=68 ∨ i.val=100 ∨ i.val=112 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
